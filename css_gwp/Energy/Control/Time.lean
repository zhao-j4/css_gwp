module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The time integration for the control parameter bound

`‖∫ (N₂(s) N₃(s))^{1/2} ds‖²_{L²_t(0,T)} ≤ T^{1/2} (∫ w)²` if `‖N₂(s)‖_{L⁴_t} ‖N₃(s)‖_{L⁴_t}`
is at most `w(s)²`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Magnetic

/-- Hölder: `∫ N² ≤ (∫ N⁴)^{1/2} μ(univ)^{1/2}`. -/
private theorem control_lintegral_sq_le {μ : Measure ℝ} {N : ℝ → ℝ≥0∞} (hN : Measurable N) :
    ∫⁻ t, N t ^ (2 : ℝ) ∂μ ≤ (∫⁻ t, N t ^ (4 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ univ ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun t => N t ^ (2 : ℝ)) (g := fun _ => 1) (hN.pow_const _).aemeasurable
    aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    ← ENNReal.rpow_mul] at h
  norm_num at h ⊢
  exact h

/-- `∫ N₂ N₃ dt ≤ T^{1/2} ‖N₂‖_{L⁴} ‖N₃‖_{L⁴}` on a set of measure `T`. -/
private theorem control_lintegral_mul_le {μ : Measure ℝ} {N M : ℝ → ℝ≥0∞} (hN : Measurable N)
    (hM : Measurable M) :
    ∫⁻ t, N t * M t ∂μ ≤ μ univ ^ (1 / 2 : ℝ) * (eLpNorm N 4 μ * eLpNorm M 4 μ) := by
  have key : ∀ N : ℝ → ℝ≥0∞, Measurable N →
      (∫⁻ t, N t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ μ univ ^ (1 / 4 : ℝ) * eLpNorm N 4 μ := by
    intro N hN
    refine (ENNReal.rpow_le_rpow (control_lintegral_sq_le hN) (by norm_num)).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hN.aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hN.aemeasurable hM.aemeasurable
  refine h.trans ((mul_le_mul' (key N hN) (key M hM)).trans_eq ?_)
  rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- The square of an `s`-integral is integrated in `t` by Minkowski's inequality. -/
theorem control_time {T : ℝ} {σ : Set ℝ} {N M : ℝ → ℝ → ℝ≥0∞} {w : ℝ → ℝ≥0∞}
    (hσ : MeasurableSet σ) (hN : Measurable fun z : ℝ × ℝ => N z.1 z.2)
    (hM : Measurable fun z : ℝ × ℝ => M z.1 z.2) (hw : Measurable w)
    (h : ∀ s ∈ σ, eLpNorm (N s) 4 (volume.restrict (Ioo 0 T)) *
      eLpNorm (M s) 4 (volume.restrict (Ioo 0 T)) ≤ w s ^ 2) :
    ∫⁻ t in Ioo 0 T, (∫⁻ s in σ, (N s t * M s t) ^ (1 / 2 : ℝ)) ^ 2 ≤
      ENNReal.ofReal T ^ (1 / 2 : ℝ) * (∫⁻ s in σ, w s) ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T) with hμ
  set ν : Measure ℝ := volume.restrict σ with hν
  set f : ℝ → ℝ → ℝ≥0∞ := fun s t => (N s t * M s t) ^ (1 / 2 : ℝ) with hf
  have hfm : Measurable fun z : ℝ × ℝ => f z.1 z.2 := (hN.mul hM).pow_const _
  have hμu : μ univ = ENNReal.ofReal T := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have hs : ∀ t, Measurable fun s => f s t := fun t =>
    hfm.comp (measurable_id.prodMk measurable_const)
  have ht : ∀ s, Measurable (f s) := fun s => hfm.comp (measurable_const.prodMk measurable_id)
  have hsq : ∀ s ∈ σ, (∫⁻ t, f s t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ μ univ ^ (1 / 4 : ℝ) * w s := by
    intro s hsσ
    have h1 : ∫⁻ t, f s t ^ (2 : ℝ) ∂μ = ∫⁻ t, N s t * M s t ∂μ := by
      refine lintegral_congr fun t => ?_
      rw [hf]
      dsimp only
      rw [← ENNReal.rpow_mul]
      norm_num
    have h2 : ∫⁻ t, f s t ^ (2 : ℝ) ∂μ ≤ μ univ ^ (1 / 2 : ℝ) * w s ^ 2 := by
      rw [h1]
      refine (control_lintegral_mul_le (hN.comp (measurable_const.prodMk measurable_id))
        (hM.comp (measurable_const.prodMk measurable_id))).trans ?_
      exact mul_le_mul' le_rfl (h s hsσ)
    refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast (w s), ← ENNReal.rpow_mul]
    norm_num
  have hpair : ∀ s ∈ σ, ∀ r ∈ σ, ∫⁻ t, f s t * f r t ∂μ ≤
      μ univ ^ (1 / 2 : ℝ) * (w s * w r) := by
    intro s hsσ r hrσ
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (ht s).aemeasurable (ht r).aemeasurable).trans ?_
    refine (mul_le_mul' (hsq s hsσ) (hsq r hrσ)).trans_eq ?_
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hmul : ∀ t, (∫⁻ s, f s t ∂ν) ^ 2 = ∫⁻ s, ∫⁻ r, f s t * f r t ∂ν ∂ν := by
    intro t
    rw [sq, ← lintegral_mul_const _ (hs t)]
    exact lintegral_congr fun s => (lintegral_const_mul _ (hs t)).symm
  have h3 : Measurable fun z : (ℝ × ℝ) × ℝ => f z.1.2 z.1.1 * f z.2 z.1.1 :=
    (hfm.comp (measurable_fst.snd.prodMk measurable_fst.fst)).mul
      (hfm.comp (measurable_snd.prodMk measurable_fst.fst))
  have h4 : Measurable fun z : ℝ × ℝ => ∫⁻ r, f z.2 z.1 * f r z.1 ∂ν := h3.lintegral_prod_right'
  change ∫⁻ t, (∫⁻ s, f s t ∂ν) ^ 2 ∂μ ≤ _
  simp_rw [hmul]
  rw [lintegral_lintegral_swap (f := fun t s => ∫⁻ r, f s t * f r t ∂ν) h4.aemeasurable]
  have h5 : ∀ s, ∫⁻ t, ∫⁻ r, f s t * f r t ∂ν ∂μ = ∫⁻ r, ∫⁻ t, f s t * f r t ∂μ ∂ν := by
    intro s
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    exact (hfm.comp (measurable_const.prodMk measurable_fst)).mul
      (hfm.comp (measurable_snd.prodMk measurable_fst))
  simp_rw [h5]
  have h6 : ∫⁻ s, ∫⁻ r, ∫⁻ t, f s t * f r t ∂μ ∂ν ∂ν ≤
      ∫⁻ s, ∫⁻ r, μ univ ^ (1 / 2 : ℝ) * (w s * w r) ∂ν ∂ν :=
    setLIntegral_mono' hσ fun s hsσ => setLIntegral_mono' hσ fun r hrσ => hpair s hsσ r hrσ
  refine h6.trans_eq ?_
  have h7 : ∀ s, ∫⁻ r, μ univ ^ (1 / 2 : ℝ) * (w s * w r) ∂ν =
      μ univ ^ (1 / 2 : ℝ) * (∫⁻ r, w r ∂ν) * w s := by
    intro s
    rw [lintegral_const_mul _ (hw.const_mul _), lintegral_const_mul _ hw]
    ring
  simp_rw [h7]
  rw [lintegral_const_mul _ hw, hμu]
  ring

end Magnetic
