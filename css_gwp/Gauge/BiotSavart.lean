module

public import css_gwp.Gauge.Defs
public import css_gwp.Conservation.BiotSavart
public import css_gwp.Magnetic.Analysis.WeakDeriv
public import css_gwp.Tension.Main.Slices
public import css_gwp.Paradifferential.Box.Slices

/-!
# Section 7: the modified Biot-Savart law

Proposition 7.3, (7.5): `ℙ^df A_x = ∇⁻¹ω - ℙ^df Im(φ̄ 𝐃φ)`
(`IsPotentialDecomp.modified_biot_savart`), from the identity of Appendix A for finite-energy
configurations.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private theorem conn_e (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn a x (e j) = a j x := by
  simp only [conn, Fin.sum_univ_two, add_apply, smul_apply, PiLp.proj_apply, e, PiLp.single_apply]
  fin_cases j <;> simp

/-- **Proposition 7.3, (7.5)** (`eq:Ax-elliptic`), the modified Biot-Savart law:
`ℙ^df A_x = ∇⁻¹((1 - |φ|²) F₁₂ + 2 Im(conj(𝐃₁φ) 𝐃₂φ)) - ℙ^df Im(φ̄ 𝐃φ)`, where
`∇⁻¹ω = (-∂₂Δ⁻¹ω, ∂₁Δ⁻¹ω)`. -/
theorem IsPotentialDecomp.modified_biot_savart {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hS : 0 < S) {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}
    (h : IsSmoothDP lam T S A φ X) {B C : Fin 2 → DSpace → ℝ}
    (hBC : IsPotentialDecomp T S A B C) {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Ioc 0 S)
    {P Q : Fin 2 → Plane → ℝ}
    (hJ : IsHelmholtz 2 (fun k => current (A.slice t s) (dslice φ t s) (e k)) P Q)
    {w : Plane → ℝ} (hw : w = fun x => (1 - ‖dslice φ t s x‖ ^ 2) * A.mag t s x +
      2 * (conj (covD (A.slice t s) (e 0) (dslice φ t s) x) *
        covD (A.slice t s) (e 1) (dslice φ t s) x).im) :
    dslice (B 0) t s =ᵐ[volume] (fun x => -gradInvLap 1 w x - P 0 x) ∧
      dslice (B 1) t s =ᵐ[volume] fun x => gradInvLap 0 w x - P 1 x := by
  -- the positivity of `lam` and of `T` plays no role
  have := hlam
  have := hT
  have := hS
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have ha : (X t s).a = A.pot t s := funext fun k => h.slice_a t ht s hsI k
  have hφ : (X t s).φ = dslice φ t s := h.slice_φ t ht s hsI
  have le1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  have hac : ∀ k, ContDiff ℝ 1 (A.pot t s k) := fun k =>
    (contDiff_slice_box (h.smooth_A.clm_apply (contDiffOn_const (c := dx k))) hsI ht).of_le le1
  have hφc : ContDiff ℝ 1 (dslice φ t s) := (h.contDiff_dslice hsI ht).of_le le1
  have hda : ∀ j k : Fin 2, (X t s).da j k =ᵐ[volume]
      fun x => fderiv ℝ (A.pot t s k) x (e j) := by
    intro j k
    have h1 := (X t s).weak_da j k
    rw [ha] at h1
    have h2 := h1.ae_unique isOpen_univ
      (hasWeakDeriv_of_contDiffOn isOpen_univ (hac k).contDiffOn (e j))
    rwa [Measure.restrict_univ] at h2
  have hD : ∀ j : Fin 2, (X t s).Dφ j =ᵐ[volume]
      fun x => covD (A.slice t s) (e j) (dslice φ t s) x := by
    intro j
    have h1 := ((X t s).weak_Dφ j).2
    rw [hφ] at h1
    have h2 := h1.ae_unique isOpen_univ
      (hasWeakDeriv_of_contDiffOn isOpen_univ hφc.contDiffOn (e j))
    rw [Measure.restrict_univ] at h2
    filter_upwards [h2] with x hx
    rw [conn_e, ha] at hx
    rw [covD_apply, ← hx]
    change _ = (X t s).Dφ j x + Complex.I * (A.pot t s j x : ℂ) * dslice φ t s x -
      Complex.I * (A.pot t s j x : ℂ) * dslice φ t s x
    ring
  have hcur : ∀ k, (X t s).current k =ᵐ[volume]
      fun x => current (A.slice t s) (dslice φ t s) (e k) x + (0 : ℝ) := by
    intro k
    filter_upwards [hD k] with x hx
    rw [add_zero, FEConfig.current, current, hx, hφ]
  have hvort : (X t s).vort =ᵐ[volume] w := by
    filter_upwards [hD 0, hD 1, hda 0 1, hda 1 0] with x h0 h1 h01 h10
    have hF : (X t s).F x = A.mag t s x := by
      rw [FEConfig.F, h01, h10]
      rfl
    rw [hw, FEConfig.vort, hF, h0, h1, hφ]
  have hgrad : ∀ k, gradInvLap k (X t s).vort = gradInvLap k w := by
    intro k
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hvort] with y hy
    rw [hy]
  have hH : IsHelmholtz 4 (X t s).a (fun k => dslice (B k) t s) fun k => dslice (C k) t s := by
    rw [ha]
    exact hBC.helmholtz t ht s hsI
  have hzero : IsHelmholtz (4 / 3) (fun (_ : Fin 2) (_ : Plane) => (0 : ℝ))
      (fun _ _ => 0) fun _ _ => 0 :=
    { memLp_df := fun _ => MemLp.zero
      memLp_cf := fun _ => MemLp.zero
      add := fun _ => Eventually.of_forall fun _ => (add_zero _).symm
      div_free := fun _ _ _ => by simp
      curl_free := fun _ _ _ => by simp }
  have := Magnetic.modified_biot_savart (X t s) hH hcur hJ hzero
  simpa only [hgrad, add_zero] using this

end Magnetic
