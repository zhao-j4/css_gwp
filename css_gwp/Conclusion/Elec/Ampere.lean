module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Tension.Defs
import css_gwp.Conclusion.Elec.Field
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Tension.Slice.Data
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# Ampère's law at `s = 0`

For a smooth solution of (dP-CSS) the electric field at `s = 0` is
`F_{tj} = -ε_{jk} Im(φ̄ 𝐃_kφ) + Re(φ̄ 𝐃_jφ) + ∂_jG`, since `F₁₂ = ½(1 - |φ|²) - G`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Ampère's law at `s = 0`, in terms of the fields of the configuration `X(t, 0)`. -/
theorem IsSmoothDP.elec_zero_ae {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hS : 0 < S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (j : Fin 2) :
    (fun x => A.elec t 0 j x) =ᵐ[volume] fun x =>
      -(∑ k, eps j k * (conj ((X t 0).φ x) * (X t 0).Dφ k x).im) +
        (conj ((X t 0).φ x) * (X t 0).Dφ j x).re + (X t 0).dG j x := by
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  set u : Plane → ℂ := fun x => φ (0, (t, x)) with hu
  set F : DSpace → ℝ := fun z => dConn T S A 0 1 z - dConn T S A 1 0 z with hF
  have hFs : ContDiffOn ℝ ∞ F (dboxClosed T S) :=
    ((h.hinf_dConn hT hS 0 1).sub (h.hinf_dConn hT hS 1 0)).1
  set Fc : Plane → ℝ := fun x => F (0, (t, x)) with hFc
  have hus : ContDiff ℝ ∞ u := contDiff_slice_box h.smooth_φ h0S ht'
  have hFcs : ContDiff ℝ ∞ Fc := contDiff_slice_box hFs h0S ht'
  set Gc : Plane → ℝ := gaussTension u Fc with hGc
  have hGcs : ContDiff ℝ ∞ Gc :=
    ((contDiff_const.sub (hus.norm_sq ℝ)).div_const 2).sub hFcs
  have hφ : (X t 0).φ = u := h.slice_φ t ht' 0 h0S
  obtain ⟨hD, hcurv⟩ := h.data_ae hS ht'
  have hD' : ∀ k, (X t 0).Dφ k =ᵐ[volume] fun x => boxD T S A k φ (0, (t, x)) := hD
  have hG : (X t 0).G =ᵐ[volume] Gc := by
    have h1 : (X t 0).F =ᵐ[volume] Fc := hcurv
    filter_upwards [h1] with x hx
    simp only [FEConfig.G, gaussTension, hGc, hφ, hx]
  have hdG : (X t 0).dG j =ᵐ[volume] fun x => fderiv ℝ Gc x (e j) := by
    have w1 : HasWeakDeriv univ (e j) Gc ((X t 0).dG j) :=
      ((X t 0).weak_dG j).congr_ae (by rw [Measure.restrict_univ]; exact hG)
        EventuallyEq.rfl
    have w2 := hasWeakDeriv_of_contDiffOn isOpen_univ
      (hGcs.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn (e j)
    have := w1.ae_unique isOpen_univ w2
    rwa [Measure.restrict_univ] at this
  have hbox : ∀ x, ∀ k, boxD T S A k φ (0, (t, x)) =
      fderiv ℝ u x (e k) - Complex.I * (A (0, (t, x)) (dx k) : ℂ) * u x := by
    intro x k
    have h1 := congrFun (iterCovD_slice_eq hT hS h.smooth_A h.smooth_φ h0S ht [k]) x
    exact h1.symm
  have hdF : ∀ x, fderiv ℝ Fc x (e j) =
      ∑ k, eps j k * ∑ l, dCurv T S A l k (0, (t, x)) := by
    intro x
    have h1 : fderiv ℝ Fc x (e j) = dBox T S (some (some j)) F (0, (t, x)) :=
      ElecAux.fderiv_slice_dbox hFs h0S ht j x
    have hz : ∀ i l : Fin 2, dCurv T S A l l (0, (t, x)) =
        dBox T S (some (some i)) (fun _ => (0 : ℝ)) (0, (t, x)) := by
      intro i l
      unfold dCurv
      simp [dBox]
    have hz0 : ∀ l : Fin 2, dCurv T S A l l (0, (t, x)) = 0 := by
      intro l
      rw [hz 0 l]
      simp [dBox]
    have hanti : dCurv T S A 1 0 (0, (t, x)) =
        -dBox T S (some (some 1)) F (0, (t, x)) := by
      have e1 : (fun z => dConn T S A 1 0 z - dConn T S A 0 1 z) = fun z => -F z := by
        funext z
        rw [hF]
        ring
      unfold dCurv
      rw [e1, dBox, dBox, fderivWithin_fun_neg
        (uniqueDiffOn_dboxClosed hT hS _ ⟨h0S, ht', mem_univ x⟩), neg_apply]
    have h01 : dCurv T S A 0 1 (0, (t, x)) = dBox T S (some (some 0)) F (0, (t, x)) := rfl
    rw [h1]
    simp only [Fin.sum_univ_two, hz0, hanti, h01]
    fin_cases j <;> simp [eps]
  have hdG' : ∀ x, fderiv ℝ Gc x (e j) =
      -(conj (u x) * boxD T S A j φ (0, (t, x))).re - fderiv ℝ Fc x (e j) := by
    intro x
    have d1 := ((hus.differentiable (by simp) x).hasFDerivAt.norm_sq.const_sub 1).mul_const
      (2 : ℝ)⁻¹
    have d2 := (hFcs.differentiable (by simp) x).hasFDerivAt
    have d3 := d1.sub d2
    have e1 : Gc = fun x => (1 - ‖u x‖ ^ 2) * (2 : ℝ)⁻¹ - Fc x := by
      funext y
      simp [hGc, gaussTension, div_eq_mul_inv]
    have d4 := d3.congr_of_eventuallyEq (Eventually.of_forall fun y => congrFun e1 y)
    rw [d4.fderiv, hbox]
    simp only [sub_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      coe_innerSL_apply, Complex.inner, smul_eq_mul]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  filter_upwards [hdG, hD' 0, hD' 1] with x hx h0 h1
  have hDx : ∀ k, (X t 0).Dφ k x = boxD T S A k φ (0, (t, x)) := by
    intro k
    fin_cases k
    exacts [h0, h1]
  rw [h.elec_eq h0S ht, h.elecBox_zero hT hS ht j x, hx, hdG', hdF]
  simp only [hDx, hφ, hu, mul_add, Finset.sum_add_distrib]
  ring

end Magnetic
