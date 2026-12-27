module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.LinearDefs
import css_gwp.Magnetic.HelmholtzLp
import css_gwp.Picard.ConnBounds.Basic
import css_gwp.Gauge.Helmholtz.Classes
import css_gwp.Gauge.Helmholtz.Df
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import css_gwp.Magnetic.Covariant.IterD

/-!
# Section 7: the smooth Helmholtz decomposition of a field in `L⁴` with gradient in `H^∞`

This is the decomposition of the initial magnetic potential used for the Coulomb gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

private lemma hinf_sub {f g : Plane → ℝ} (hf : Hinf f) (hg : Hinf g) :
    Hinf fun x => f x - g x := by
  refine ⟨hf.1.sub hg.1, fun J => ?_⟩
  rw [iterD_fun_sub hf.1 hg.1]
  exact (hf.2 J).sub (hg.2 J)

/-- A smooth curl free field on the plane is a gradient. -/
private lemma exists_potential_of_curl_free {c : Fin 2 → Plane → ℝ}
    (hc : ∀ k, ContDiff ℝ ∞ (c k))
    (h : ∀ x, fderiv ℝ (c 1) x (e 0) = fderiv ℝ (c 0) x (e 1)) :
    ∃ θ : Plane → ℝ, ContDiff ℝ ∞ θ ∧ ∀ k x, fderiv ℝ θ x (e k) = c k x := by
  set om : Plane → Plane →L[ℝ] ℝ := fun x =>
    c 0 x • EuclideanSpace.proj (0 : Fin 2) + c 1 x • EuclideanSpace.proj (1 : Fin 2) with hom
  have homs : ContDiff ℝ ∞ om :=
    ((hc 0).smul contDiff_const).add ((hc 1).smul contDiff_const)
  have hd : ∀ x a y, fderiv ℝ om x a y =
      fderiv ℝ (c 0) x a * y 0 + fderiv ℝ (c 1) x a * y 1 := by
    intro x a y
    have h' : ∀ k, HasFDerivAt (c k) (fderiv ℝ (c k) x) x := fun k =>
      ((hc k).differentiable (by simp) x).hasFDerivAt
    have H := ((h' 0).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).add
      ((h' 1).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    have e1 : fderiv ℝ om x =
        (fderiv ℝ (c 0) x).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (fderiv ℝ (c 1) x).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := H.fderiv
    rw [e1]
    rfl
  have hexp : ∀ a : Plane, a = a 0 • e 0 + a 1 • e 1 := by
    intro a
    ext i
    fin_cases i <;> simp [e]
  have hsym : ∀ x a y, fderiv ℝ om x a y = fderiv ℝ om x y a := by
    intro x a y
    have l : ∀ (k : Fin 2) (v : Plane),
        fderiv ℝ (c k) x v = v 0 * fderiv ℝ (c k) x (e 0) + v 1 * fderiv ℝ (c k) x (e 1) := by
      intro k v
      conv_lhs => rw [hexp v]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hd, hd, l 0 a, l 1 a, l 0 y, l 1 y, h x]
    ring
  obtain ⟨θ, hθ⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric (𝕜 := ℝ)
    isOpen_univ (homs.differentiable (by simp)).differentiableOn
    fun x _ a y => hsym x a y
  have hf : fderiv ℝ θ = om := funext fun x => (hθ x (mem_univ x)).fderiv
  refine ⟨θ, contDiff_infty_iff_fderiv.2
    ⟨fun x => (hθ x (mem_univ x)).differentiableAt, hf ▸ homs⟩, fun k x => ?_⟩
  rw [hf]
  fin_cases k <;> simp [hom, e]

/-- The Helmholtz decomposition of a smooth field in `L⁴` whose derivatives are in `H^∞`. -/
theorem exists_smooth_helmholtz_four {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (h4 : ∀ k, MemLp (a k) 4 volume) (hd : ∀ j k, Hinf fun x => fderiv ℝ (a k) x (e j)) :
    ∃ (b c : Fin 2 → Plane → ℝ) (θ : Plane → ℝ), (∀ k, ContDiff ℝ ∞ (b k)) ∧
      (∀ k, ContDiff ℝ ∞ (c k)) ∧ ContDiff ℝ ∞ θ ∧ IsHelmholtz 4 a b c ∧
      (∀ k x, a k x = b k x + c k x) ∧ (∀ j k, Hinf fun x => fderiv ℝ (b k) x (e j)) ∧
      (∀ j k, Hinf fun x => fderiv ℝ (c k) x (e j)) ∧ (∀ k x, fderiv ℝ θ x (e k) = c k x) ∧
      ∀ x, lap e θ x = ∑ j, fderiv ℝ (a j) x (e j) := by
  have h4' : (1 : ℝ≥0∞) < 4 := by norm_num
  obtain ⟨K, hK⟩ := exists_isHelmholtz h4' (by norm_num)
  obtain ⟨B, C, H, -⟩ := hK a h4
  have ha1 : ∀ k, ContDiff ℝ 1 (a k) := fun k => (ha k).of_le (by exact_mod_cast le_top)
  set F : Plane → ℝ := fun x => fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1) with hFdef
  have hF : Hinf F := hinf_sub (hd 0 1) (hd 1 0)
  have hBl : ∀ k, LocallyIntegrable (B k) := fun k => (H.memLp_df k).locallyIntegrable h4'.le
  have hCl : ∀ k, LocallyIntegrable (C k) := fun k => (H.memLp_cf k).locallyIntegrable h4'.le
  have hBcurl : HasWeakCurl B F := by
    refine ⟨hF.1.continuous.locallyIntegrable, fun η hη hc => ?_⟩
    have i : ∀ (f : Plane → ℝ), LocallyIntegrable f → ∀ v : Plane,
        Integrable fun x => fderiv ℝ η x v * f x := fun f hf v =>
      hf.integrable_smul_left_of_hasCompactSupport
        ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
    have hal : ∀ k, LocallyIntegrable (a k) := fun k => (ha k).continuous.locallyIntegrable
    have e1 : (fun x => fderiv ℝ η x (e 0) * B 1 x - fderiv ℝ η x (e 1) * B 0 x) =ᵐ[volume]
        fun x => (fderiv ℝ η x (e 0) * a 1 x - fderiv ℝ η x (e 1) * a 0 x) -
          (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) := by
      filter_upwards [H.add 0, H.add 1] with x h0 h1
      rw [h0, h1]
      ring
    rw [integral_congr_ae e1, integral_sub
      (f := fun x => fderiv ℝ η x (e 0) * a 1 x - fderiv ℝ η x (e 1) * a 0 x)
      (g := fun x => fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x)
      ((i _ (hal 1) _).sub (i _ (hal 0) _)) ((i _ (hCl 1) _).sub (i _ (hCl 0) _)),
      H.curl_free η hη hc, sub_zero]
    exact integral_curl_of_contDiff ha1 hη hc
  have hBdiv : HasWeakDiv B 0 := by
    refine ⟨locallyIntegrable_zero, fun η hη hc => ?_⟩
    rw [H.div_free η hη hc]
    simp
  obtain ⟨b, hb, hBb, hbH, -⟩ := exists_smooth_df hF H.memLp_df hBdiv hBcurl
  set c : Fin 2 → Plane → ℝ := fun k x => a k x - b k x with hcdef
  have hc : ∀ k, ContDiff ℝ ∞ (c k) := fun k => (ha k).sub (hb k)
  have hb1 : ∀ k, ContDiff ℝ 1 (b k) := fun k => (hb k).of_le (by exact_mod_cast le_top)
  have hc1 : ∀ k, ContDiff ℝ 1 (c k) := fun k => (hc k).of_le (by exact_mod_cast le_top)
  have hCc : ∀ k, C k =ᵐ[volume] c k := fun k => by
    filter_upwards [H.add k, hBb k] with x h1 h2
    simp only [hcdef]
    rw [h1, h2]
    ring
  have Hbc : IsHelmholtz 4 a b c := by
    refine ⟨fun k => (H.memLp_df k).ae_eq (hBb k), fun k => (H.memLp_cf k).ae_eq (hCc k),
      fun k => Eventually.of_forall fun x => (add_sub_cancel _ _).symm, fun η hη hs => ?_,
      fun η hη hs => ?_⟩
    · rw [← H.div_free η hη hs]
      refine integral_congr_ae ?_
      filter_upwards [hBb 0, hBb 1] with x h0 h1
      rw [h0, h1]
    · rw [← H.curl_free η hη hs]
      refine integral_congr_ae ?_
      filter_upwards [hCc 0, hCc 1] with x h0 h1
      rw [h0, h1]
  have hccurl : HasWeakCurl c 0 := by
    refine ⟨locallyIntegrable_zero, fun η hη hs => ?_⟩
    rw [Hbc.curl_free η hη hs]
    simp
  have hbdiv : HasWeakDiv b 0 := by
    refine ⟨locallyIntegrable_zero, fun η hη hs => ?_⟩
    rw [Hbc.div_free η hη hs]
    simp
  have hcfree : ∀ x, fderiv ℝ (c 1) x (e 0) = fderiv ℝ (c 0) x (e 1) := fun x =>
    sub_eq_zero.1 (curl_eq_of_hasWeakCurl (F := 0) hc1 continuous_const hccurl x)
  obtain ⟨θ, hθ, hθc⟩ := exists_potential_of_curl_free hc hcfree
  have hcH : ∀ j k, Hinf fun x => fderiv ℝ (c k) x (e j) := by
    intro j k
    have e1 : (fun x => fderiv ℝ (c k) x (e j)) =
        fun x => fderiv ℝ (a k) x (e j) - fderiv ℝ (b k) x (e j) := by
      funext x
      simp only [hcdef]
      rw [fderiv_fun_sub ((ha k).differentiable (by simp) x) ((hb k).differentiable (by simp) x)]
      rfl
    rw [e1]
    exact hinf_sub (hd j k) (hbH j k)
  refine ⟨b, c, θ, hb, hc, hθ, Hbc, fun k x => (add_sub_cancel _ _).symm, hbH, hcH, hθc,
    fun x => ?_⟩
  have e1 : ∀ j, (fun y => fderiv ℝ θ y (e j)) = c j := fun j => funext (hθc j)
  have e2 : ∀ j, fderiv ℝ (c j) x (e j) =
      fderiv ℝ (a j) x (e j) - fderiv ℝ (b j) x (e j) := fun j => by
    simp only [hcdef]
    rw [fderiv_fun_sub ((ha j).differentiable (by simp) x) ((hb j).differentiable (by simp) x)]
    rfl
  have h0 := div_eq_zero_of_hasWeakDiv hb1 hbdiv x
  simp only [lap, e1, e2, Fin.sum_univ_two]
  linarith

end Magnetic
