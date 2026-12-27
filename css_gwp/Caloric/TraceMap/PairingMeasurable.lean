module

public import css_gwp.Magnetic.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability in heat-time of the pairing integrals
-/

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate

public section

namespace Magnetic

/-- `r ↦ ∫_r^τ |⟨W(t), V(r)⟩| dt` is measurable on `(σ, τ)`, for `W`, `V` continuous on the
slab. -/
theorem aemeasurable_lintegral_eNorm_pairing {W V : HPlane → ℂ} {T σ τ : ℝ}
    (hWc : ContinuousOn W (slab T)) (hVc : ContinuousOn V (slab T)) (hσ0 : 0 < σ)
    (hτT : τ ≤ T) :
    AEMeasurable (fun r => ∫⁻ t in Ioo r τ, ‖∫ x : Plane, conj (W (t, x)) * V (r, x)‖ₑ)
      (volume.restrict (Ioo σ τ)) := by
  classical
  set W0 : HPlane → ℂ := (slab T).piecewise W 0 with hW0
  set V0 : HPlane → ℂ := (slab T).piecewise V 0 with hV0
  have hW0m : Measurable W0 := hWc.measurable_piecewise continuousOn_const
    (isOpen_slab T).measurableSet
  have hV0m : Measurable V0 := hVc.measurable_piecewise continuousOn_const
    (isOpen_slab T).measurableSet
  set Q : ℝ × ℝ → ℝ≥0∞ := fun q => ‖∫ x : Plane, conj (W0 (q.2, x)) * V0 (q.1, x)‖ₑ with hQ
  have hQm : Measurable Q := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Plane =>
        conj (W0 (q.1.2, q.2)) * V0 (q.1.1, q.2) :=
      (Complex.continuous_conj.measurable.comp (hW0m.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (hV0m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.eNorm
  set s : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.2 < τ} with hs
  have hsm : MeasurableSet s :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hG : Measurable fun r => ∫⁻ t, s.indicator Q (r, t) :=
    Measurable.lintegral_prod_right' (hQm.indicator hsm)
  refine hG.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
  have h1 : (fun t => s.indicator Q (r, t)) = (Ioo r τ).indicator fun t => Q (r, t) := by
    funext t
    by_cases ht : t ∈ Ioo r τ
    · rw [indicator_of_mem ht, indicator_of_mem (show (r, t) ∈ s from ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show (r, t) ∉ s from ht)]
  dsimp only
  rw [h1, lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hrT : r ∈ Ioo 0 T := ⟨hσ0.trans hr.1, hr.2.trans_le hτT⟩
  have htT : t ∈ Ioo 0 T := ⟨(hσ0.trans hr.1).trans ht.1, ht.2.trans_le hτT⟩
  simp only [hQ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hW0, hV0]
  rw [piecewise_eq_of_mem _ _ _ (mem_slab.2 htT : (t, x) ∈ slab T),
    piecewise_eq_of_mem _ _ _ (mem_slab.2 hrT : (r, x) ∈ slab T)]

end Magnetic
