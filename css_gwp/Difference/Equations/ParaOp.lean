module

public import css_gwp.Difference.Defs
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Section 10: the difference of two paradifferential operators

`IsSmoothDP.paraOp_sub`: `P u - P' u`, where `P = i𝐃_t + 𝐃^j𝐃_j` at heat-time `s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `𝐃_v 𝐃_v u = ∂_v∂_v u - i (∂_vB_v) u - 2i B_v ∂_v u - B_v² u`. -/
private theorem covD_covD_eq {Ω : Set HPlane} (hΩ : IsOpen Ω) {B : HConn} {u : HPlane → ℂ}
    (hB : ContDiffOn ℝ ∞ B Ω) (hu : ContDiffOn ℝ ∞ u Ω) (v : HPlane) {z : HPlane}
    (hz : z ∈ Ω) :
    covD B v (covD B v u) z =
      fderiv ℝ (fun w => fderiv ℝ u w v) z v -
        Complex.I * ((fderiv ℝ (fun w => B w v) z v : ℝ) : ℂ) * u z -
        2 * Complex.I * (B z v : ℂ) * fderiv ℝ u z v - (B z v : ℂ) ^ 2 * u z := by
  have hn := hΩ.mem_nhds hz
  have hud : DifferentiableAt ℝ u z := (hu.contDiffAt hn).differentiableAt (by simp)
  have hdu : DifferentiableAt ℝ (fun w => fderiv ℝ u w v) z :=
    ((((hu.contDiffAt hn).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp))
  have hBv : DifferentiableAt ℝ (fun w => B w v) z :=
    ((hB.contDiffAt hn).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hBc : HasFDerivAt (fun w => (B w v : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun w => B w v) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hBv.hasFDerivAt
  have h1 := hdu.hasFDerivAt.sub ((hBc.const_mul Complex.I).mul hud.hasFDerivAt)
  have e1 : covD B v u = (fun w => fderiv ℝ u w v) -
      (fun w => Complex.I * (B w v : ℂ)) * u := by
    funext w
    exact covD_apply B v u w
  rw [covD_apply, e1, h1.fderiv]
  simp only [Pi.sub_apply, Pi.mul_apply, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  linear_combination ((B z v : ℂ) ^ 2 * u z) * Complex.I_mul_I

variable {lam T S s t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}

/-- **Section 10**, the difference of the operators of (Paralin):
`P u - P' u = δA_t u - 2i δA^j 𝐃'_j u - i (∂^jδA_j) u - δA^j δA_j u`. -/
theorem IsSmoothDP.paraOp_sub (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hs : s ∈ Icc 0 S) {u : HPlane → ℂ} (hu : ContDiffOn ℝ ∞ u (slab T)) {x : Plane}
    (ht : t ∈ Ioo 0 T) :
    paraOp (A.atS s) u (t, x) - paraOp (A'.atS s) u (t, x) =
      ((A (s, (t, x)) dt - A' (s, (t, x)) dt : ℝ) : ℂ) * u (t, x) -
        2 * Complex.I * ∑ j, ((A.pot t s j x - A'.pot t s j x : ℝ) : ℂ) *
          covD (A'.atS s) (ex j) u (t, x) -
        Complex.I * ((A.divX t s x - A'.divX t s x : ℝ) : ℂ) * u (t, x) -
        ((∑ j, (A.pot t s j x - A'.pot t s j x) ^ 2 : ℝ) : ℂ) * u (t, x) := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have hA := h.contDiffOn_atS hs
  have hA' := h'.contDiffOn_atS hs
  have hdiv : ∀ (B : DConn), ContDiffOn ℝ ∞ (B.atS s) (slab T) → ∀ j,
      fderiv ℝ (B.pot t s j) x (e j) =
        fderiv ℝ (fun w => B.atS s w (ex j)) (t, x) (ex j) := by
    intro B hB j
    have hd : DifferentiableAt ℝ (fun w => B.atS s w (ex j)) (t, x) :=
      ((hB.contDiffAt (hΩ.mem_nhds hz)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have h1 : HasFDerivAt (B.pot t s j)
        ((fderiv ℝ (fun w => B.atS s w (ex j)) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    rw [h1.fderiv]
    rfl
  have e1 : ∀ (B : DConn) (j : Fin 2), B.pot t s j x = B.atS s (t, x) (ex j) := fun _ _ => rfl
  have e2 : ∀ B : DConn, B (s, (t, x)) dt = B.atS s (t, x) es := fun _ => rfl
  simp only [paraOp, covLap, DConn.divX, Fin.sum_univ_two,
    covD_covD_eq hΩ hA hu _ hz, covD_covD_eq hΩ hA' hu _ hz, hdiv A hA, hdiv A' hA', e1, e2,
    covD_apply]
  push_cast
  linear_combination ((A'.atS s (t, x) es : ℂ) * u (t, x) -
    (A.atS s (t, x) es : ℂ) * u (t, x) +
    2 * u (t, x) * ((A'.atS s (t, x) (ex 0) : ℂ) ^ 2 + (A'.atS s (t, x) (ex 1) : ℂ) ^ 2 -
      (A.atS s (t, x) (ex 0) : ℂ) * (A'.atS s (t, x) (ex 0) : ℂ) -
      (A.atS s (t, x) (ex 1) : ℂ) * (A'.atS s (t, x) (ex 1) : ℂ))) * Complex.I_mul_I

end Magnetic
