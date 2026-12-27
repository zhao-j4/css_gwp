module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Caloric.Energy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import css_gwp.Magnetic.Parabolic.Translate

/-!
# Translations of caloric flows in heat-time

The restriction of a caloric flow to heat-times `> c` is a Yang–Mills heat flow with data at
heat-time `c`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open Heat (eLpNorm_heat_le_self)

/-! ### Translations in heat-time -/

/-- `𝐃_v` commutes with translations. -/
theorem heatShift_covD (A : HConn) (v : HPlane) (U : HPlane → ℂ) (c : HPlane) :
    covD (fun z => A (z + c)) v (fun z => U (z + c)) = fun z => covD A v U (z + c) := by
  funext z
  unfold covD
  rw [fderiv_comp_add_right]

/-- Iterated covariant derivatives commute with translations. -/
theorem heatShift_iterCovD (A : HConn) (U : HPlane → ℂ) (c : HPlane) (J : List (Fin 2)) :
    iterCovD (fun z => A (z + c)) ex J (fun z => U (z + c)) =
      fun z => iterCovD A ex J U (z + c) := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [iterCovD_cons, ih, heatShift_covD]; rfl

/-- The curvature commutes with translations. -/
theorem heatShift_curv (A : HConn) (v w : HPlane) (c : HPlane) :
    curv (fun z => A (z + c)) v w = fun z => curv A v w (z + c) := by
  funext z
  unfold curv
  rw [fderiv_comp_add_right (f := fun y => A y w), fderiv_comp_add_right (f := fun y => A y v)]

/-- Translation in heat-time maps a shorter slab into a longer one. -/
theorem heatShift_mem_slab_shift {c S' T : ℝ} (hc : 0 ≤ c) (h : c + S' ≤ T) {z : HPlane}
    (hz : z ∈ slab S') : z + (c, 0) ∈ slab T := by
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
  · simp only [Prod.fst_add]
    linarith [hz.1.1, hz.1.2]

/-- Smoothness of a translate in heat-time. -/
theorem heatShift_contDiffOn_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : HPlane → F} {c S' T : ℝ} (hf : ContDiffOn ℝ ∞ f (slab T)) (hc : 0 ≤ c) (h : c + S' ≤ T) :
    ContDiffOn ℝ ∞ (fun z => f (z + (c, 0))) (slab S') :=
  hf.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hz => heatShift_mem_slab_shift hc h hz

/-- A translate in heat-time of a Yang–Mills heat flow is a Yang–Mills heat flow. -/
theorem heatShift_ym {A : HConn} {c S' T : ℝ} (h : IsYMHeatFlow T A) (hc : 0 ≤ c)
    (hT : c + S' ≤ T) : IsYMHeatFlow S' (fun z => A (z + (c, 0))) := by
  refine ⟨heatShift_contDiffOn_shift h.smooth hc hT, fun z hz j => ?_⟩
  simp only [heatShift_curv, fderiv_comp_add_right]
  exact h.eq _ (heatShift_mem_slab_shift hc hT hz) j

/-! ### The magnetic field -/

/-- `‖F₁₂(r)‖₂ ≤ ‖F₁₂(0)‖₂` along a caloric flow. -/
theorem heatShift_eLpNorm_magField_slice_le {T r : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (hr : r ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => magField A (r, x)) 2 volume ≤ eLpNorm X.F 2 volume := by
  have e : (fun x : Plane => magField A (r, x)) = heat r X.F :=
    funext fun x => magField_eq_heat h.ym h.mag X.memLp_F hr x
  rw [e]
  exact eLpNorm_heat_le_self X.memLp_F.aestronglyMeasurable hr.1 one_le_two

/-- The magnetic data of a flow translated in heat-time. -/
theorem heatShift_mag {T c S' : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (hc : c ∈ Ioo 0 T) (hS' : c + S' ≤ T) :
    HasMagneticData S' (fun z => A (z + (c, 0))) (fun x => magField A (c, x)) := by
  have e : magField (fun z => A (z + (c, 0))) = fun z => magField A (z + (c, 0)) := by
    unfold magField
    exact heatShift_curv A _ _ _
  refine ⟨?_, ?_⟩
  · rw [e]
    have hmp0 : MeasurePreserving (fun z : HPlane => z + (c, 0)) volume volume := by
      have := (measurePreserving_add_right (volume : Measure ℝ) c).prod
        (MeasurePreserving.id (volume : Measure Plane))
      have e : (fun z : HPlane => z + (c, 0)) = Prod.map (fun x => x + c) id := by
        funext z
        ext <;> simp
      rw [e]
      exact this
    have hmp := hmp0.restrict_preimage (s := Ioo c (c + S') ×ˢ (univ : Set Plane))
        (measurableSet_Ioo.prod MeasurableSet.univ)
    have hpre : (fun z : HPlane => z + (c, 0)) ⁻¹' (Ioo c (c + S') ×ˢ univ) = slab S' := by
      ext z
      simp only [mem_preimage, mem_prod, Prod.fst_add, mem_Ioo, mem_univ, and_true, slab]
      constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
    rw [hpre] at hmp
    exact (h.mag.memLp.mono_measure (Measure.restrict_mono
      (prod_mono (Ioo_subset_Ioo hc.1.le hS') Subset.rfl) le_rfl)).comp_measurePreserving hmp
  · rw [e]
    exact hasTrace_translate hc
      (contDiffOn_magField (isOpen_slab T) h.ym.smooth).continuousOn 2

end Magnetic
