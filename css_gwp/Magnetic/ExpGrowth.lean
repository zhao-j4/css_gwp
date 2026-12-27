module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Heat.HeatKernelBasic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fields of at most exponential growth

`ExpGrowth S U` is the integrated growth condition `∫₀^S ∫ e^{-c|x|} |U| dx ds < ∞` under which the
parabolic maximum principle holds. The class is closed under addition and contains
`L¹_s L^p_x((0, S) × ℝ²)` for every `1 ≤ p ≤ ∞`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Magnetic

/-- The sum of two fields of at most exponential growth has at most exponential growth. -/
theorem ExpGrowth.add {S : ℝ} {U V : HPlane → ℂ} (hU : ExpGrowth S U) (hV : ExpGrowth S V)
    (hUm : AEStronglyMeasurable U (volume.restrict (slab S))) :
    ExpGrowth S (fun z => U z + V z) := by
  obtain ⟨c, hc⟩ := hU
  obtain ⟨d, hd⟩ := hV
  have hw : ∀ (a b : ℝ) (z : HPlane), a ≤ b → ENNReal.ofReal (Real.exp (-b * ‖z.2‖)) ≤
      ENNReal.ofReal (Real.exp (-a * ‖z.2‖)) := fun a b z hab => by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    nlinarith [norm_nonneg z.2]
  have hm : AEMeasurable (fun z : HPlane => ENNReal.ofReal (Real.exp (-c * ‖z.2‖)) * ‖U z‖ₑ)
      (volume.restrict (slab S)) := by
    have : Continuous fun z : HPlane => Real.exp (-c * ‖z.2‖) := by fun_prop
    exact this.measurable.ennreal_ofReal.aemeasurable.mul hUm.eNorm
  refine ⟨max c d, lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨hc, hd⟩)⟩
  rw [← lintegral_add_left' hm]
  refine lintegral_mono fun z => ?_
  calc ENNReal.ofReal (Real.exp (-max c d * ‖z.2‖)) * ‖U z + V z‖ₑ
      ≤ ENNReal.ofReal (Real.exp (-max c d * ‖z.2‖)) * (‖U z‖ₑ + ‖V z‖ₑ) := by
        gcongr; exact eNorm_add_le _ _
    _ = ENNReal.ofReal (Real.exp (-max c d * ‖z.2‖)) * ‖U z‖ₑ +
        ENNReal.ofReal (Real.exp (-max c d * ‖z.2‖)) * ‖V z‖ₑ := mul_add _ _ _
    _ ≤ _ := by
        exact add_le_add (mul_le_mul_left (hw _ _ z (le_max_left _ _)) _)
          (mul_le_mul_left (hw _ _ z (le_max_right _ _)) _)

/-- `e^{-|x|} ∈ L^q(ℝ²)` for every `q ≠ 0`. -/
private lemma memLp_exp_neg_norm {q : ℝ≥0∞} (hq : q ≠ 0) :
    MemLp (fun x : Plane => Real.exp (-1 * ‖x‖)) q volume := by
  have h := (Heat.memLp_wt (ε := 1) one_pos hq).const_mul (Real.exp 1)
  refine h.mono (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Heat.wt_pos _ _).le), Heat.wt,
    ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [Heat.sqrt_one_add_sq_le (norm_nonneg x)]

/-- A field in `L¹_s L^p_x((0, S) × ℝ²)`, `1 ≤ p ≤ ∞`, has at most exponential growth. -/
theorem expGrowth_of_eLpNorm {S : ℝ} {U : HPlane → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hUm : AEStronglyMeasurable U (volume.restrict (slab S)))
    (hU : ∫⁻ s in Ioo 0 S, eLpNorm (fun x => U (s, x)) p volume < ⊤) : ExpGrowth S U := by
  have hvol : (volume.restrict (slab S) : Measure HPlane) =
      (volume.restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  set q := ENNReal.conjExponent p with hq
  have hpq : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp
  have hqp : ENNReal.HolderTriple q p 1 := ENNReal.HolderTriple.symm
  have hq0 : q ≠ 0 := fun h => by
    have := ENNReal.HolderConjugate.one_le q p
    rw [h] at this; simp at this
  have hE := memLp_exp_neg_norm hq0
  refine ⟨1, ?_⟩
  rw [hvol] at hUm ⊢
  refine (lintegral_prod_le _).trans_lt ?_
  have key : ∀ᵐ s ∂(volume.restrict (Ioo 0 S)),
      ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-1 * ‖x‖)) * ‖U (s, x)‖ₑ ≤
        eLpNorm (fun x : Plane => Real.exp (-1 * ‖x‖)) q volume *
          eLpNorm (fun x => U (s, x)) p volume := by
    filter_upwards [hUm.prodMk_left] with s hs
    calc _ = ∫⁻ x : Plane, ‖((fun x : Plane => Real.exp (-1 * ‖x‖)) • fun x => U (s, x)) x‖ₑ := by
          refine lintegral_congr fun x => ?_
          rw [Pi.smul_apply', eNorm_smul, Real.eNorm_of_nonneg (Real.exp_pos _).le]
      _ ≤ _ := lintegral_eNorm_le_eLpNorm_one
      _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hE.aestronglyMeasurable hs
  refine (lintegral_mono_ae key).trans_lt ?_
  rw [lintegral_const_mul' _ _ hE.eLpNorm_ne_top]
  exact ENNReal.mul_lt_top hE.eLpNorm_lt_top hU

end Magnetic
