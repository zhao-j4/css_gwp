module

public import css_gwp.Magnetic.Defs
public import css_gwp.Magnetic.HeatPropagator
import css_gwp.Caloric.ScalarData
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.HeatEquation

/-!
# Minkowski's inequality for Duhamel integrals

The `L²(ℝ²)` norm of a Duhamel integral is at most the time integral of the `L²` norms of the
source.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-- Minkowski's inequality for a continuous function `d` which is pointwise the Duhamel integral
of a source `N`: `‖d‖₂ ≤ ∫_0^s ‖N(r)‖₂ dr`. -/
theorem eLpNorm_le_lintegral_of_eq_duhamel {S s : ℝ} (hs : s ∈ Ioo 0 S) {N : HPlane → ℂ}
    (hN : ContinuousOn N (slab S)) {d : Plane → ℂ} (hd : Continuous d)
    (hdN : ∀ x, d x = ∫ r in Ioo 0 s, heat (s - r) (fun y => N (r, y)) x) :
    eLpNorm d 2 volume ≤ ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => N (r, x)) 2 volume := by
  classical
  set N' : HPlane → ℂ := (slab S).indicator N with hN'
  have hN'm : StronglyMeasurable N' := by
    have : Measurable N' := by
      have e : N' = (slab S).piecewise N (fun _ => 0) := by
        funext z; by_cases hz : z ∈ slab S <;> simp [hN', hz]
      rw [e]
      exact hN.measurable_piecewise continuousOn_const (measurableSet_slab S)
    exact this.stronglyMeasurable
  set W : ℝ → Plane → ℂ := fun r x => heat (s - r) (fun y => N' (r, y)) x with hW
  have hWm : StronglyMeasurable fun q : ℝ × Plane => W q.1 q.2 := by
    have hk : Measurable fun p : (ℝ × Plane) × Plane => heatKernel (s - p.1.1) (p.1.2 - p.2) :=
      Heat.measurable_heatKernel_uncurry.comp
        (f := fun p : (ℝ × Plane) × Plane => (s - p.1.1, p.1.2 - p.2)) (by fun_prop)
    have hm : StronglyMeasurable fun p : (ℝ × Plane) × Plane => N' (p.1.1, p.2) :=
      hN'm.comp_measurable (by fun_prop)
    exact StronglyMeasurable.integral_prod_right' (ν := volume) (hk.stronglyMeasurable.smul hm)
  have hsl : ∀ r ∈ Ioo 0 s, (fun y => N' (r, y)) = fun y => N (r, y) := fun r hr =>
    funext fun y => indicator_of_mem (show (r, y) ∈ slab S from
      mem_slab.2 ⟨hr.1, hr.2.trans hs.2⟩) _
  have hpt : ∀ x : Plane, ‖d x‖ₑ ≤ ∫⁻ r in Ioo 0 s, ‖W r x‖ₑ := by
    intro x
    have h : d x = ∫ r in Ioo 0 s, W r x := by
      rw [hdN x]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp only [hW, hsl r hr]
    rw [h]
    exact eNorm_integral_le_lintegral_eNorm _
  set f : ℕ → Plane → ℂ := fun n => (Metric.closedBall (0 : Plane) n).indicator d with hf
  have hfm : ∀ n, MemLp (f n) 2 volume := fun n => by
    rw [hf]
    refine (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 ?_
    exact memLp_restrict_of_continuous hd (isCompact_closedBall _ _)
  have hbound : ∀ n, eLpNorm (f n) 2 volume ≤
      ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => N (r, x)) 2 volume := by
    intro n
    refine (Heat.eLpNorm_le_lintegral_eLpNorm (W := W) (ν := volume.restrict (Ioo 0 s))
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (hfm n) hWm.eNorm.aemeasurable
      (Eventually.of_forall fun r => (hWm.comp_measurable
        (measurable_prodMk_left (x := r))).aestronglyMeasurable)
      (Eventually.of_forall fun x => (eNorm_indicator_le_eNorm_self _ _).trans (hpt x))).trans ?_
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    have hm : AEStronglyMeasurable (fun y : Plane => N (r, y)) volume :=
      (continuous_slice_of_continuousOn_slab hN ⟨hr.1, hr.2.trans hs.2⟩).aestronglyMeasurable
    simp only [hW, hsl r hr]
    exact Heat.eLpNorm_heat_le_self hm (sub_pos.2 hr.2) one_le_two
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (d x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [hf]
    refine (indicator_of_mem ?_ d).symm
    rw [mem_closedBall_zero_iff]
    exact hn₀.trans (by exact_mod_cast hn)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hfm n).aestronglyMeasurable) _
    hd.aestronglyMeasurable (Eventually.of_forall hlim)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end Magnetic
