module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Basic
public import css_gwp.Tension.TimeRegularity.Elec
public import css_gwp.Tension.TimeRegularity.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Section 7: calculus on the closed box

Derivatives of the space slices and the fundamental theorem of calculus in heat-time and in time,
up to the boundary of `[0, T] × ℝ² × [0, S]`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ}

/-- The closed box is the closure of the open box. -/
theorem dboxClosed_subset_closure (hT : 0 < T) (hS : 0 < S) :
    dboxClosed T S ⊆ closure (dbox T S) := by
  refine fun z hz => ?_
  simpa only [dbox, slab, dboxClosed, closure_prod_eq, closure_Ioo hS.ne,
    closure_Ioo hT.ne, closure_univ] using hz

/-- Functions continuous on the closed box which agree on the open box agree on the closed box. -/
theorem eqOn_dboxClosed {G : Type*} [TopologicalSpace G] [T2Space G] (hT : 0 < T) (hS : 0 < S)
    {f g : DSpace → G} (hf : ContinuousOn f (dboxClosed T S))
    (hg : ContinuousOn g (dboxClosed T S)) (h : EqOn f g (dbox T S)) :
    EqOn f g (dboxClosed T S) :=
  h.of_subset_closure hf hg (dbox_subset_closed T S) (dboxClosed_subset_closure hT hS)

private theorem ftc_aux [CompleteSpace F] {u u' : ℝ → F} {L : ℝ}
    (hu : ∀ r ∈ Icc 0 L, HasDerivWithinAt u (u' r) (Icc 0 L) r)
    (hc : ContinuousOn u' (Icc 0 L)) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    u b - u a = ∫ r in a..b, u' r := by
  have key : ∀ c ∈ Icc 0 L, ∫ r in (0 : ℝ)..c, u' r = u c - u 0 := by
    intro c hc'
    have hsub : Icc 0 c ⊆ Icc 0 L := Icc_subset_Icc_right hc'.2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc'.1
      (fun r hr => (hu r (hsub hr)).continuousWithinAt.mono hsub) (fun r hr => ?_)
      ((hc.mono hsub).intervalIntegrable_of_Icc hc'.1)
    have hmem : Icc 0 L ∈ 𝓝 r := Icc_mem_nhds hr.1 (hr.2.trans_le hc'.2)
    exact (hu r (mem_of_mem_nhds hmem)).hasDerivAt hmem
  have hint : ∀ c ∈ Icc 0 L, IntervalIntegrable u' volume 0 c := fun c hc' =>
    (hc.mono (Icc_subset_Icc_right hc'.2)).intervalIntegrable_of_Icc hc'.1
  rw [← intervalIntegral.integral_interval_sub_left (hint b hb) (hint a ha), key a ha, key b hb]
  abel

/-- The fundamental theorem of calculus in heat-time, up to the boundary. -/
theorem sub_eq_integral_dBox_s [CompleteSpace F] (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane)
    {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) :
    f (b, (t, x)) - f (a, (t, x)) = ∫ r in a..b, dBox T S none f (r, (t, x)) := by
  have hmaps : MapsTo (fun r : ℝ => ((r, (t, x)) : DSpace)) (Icc 0 S) (dboxClosed T S) :=
    fun r hr => ⟨hr, ht, mem_univ x⟩
  refine ftc_aux (u := fun r => f (r, (t, x))) (fun r hr => ?_)
    ((contDiffOn_dBox hT hS hf none).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hmaps) ha hb
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (dboxClosed T S) (r, (t, x)))
      (dboxClosed T S) (r, (t, x)) :=
    (hf.differentiableOn (by simp) (r, (t, x)) (hmaps hr)).hasFDerivWithinAt
  have h2 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r (t, x))
  replace h2 := h2.hasDerivWithinAt (s := Icc 0 S)
  exact h1.comp_hasDerivWithinAt r h2 hmaps

/-- The fundamental theorem of calculus in time, up to the boundary. -/
theorem sub_eq_integral_dBox_t [CompleteSpace F] (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s : ℝ} (hs : s ∈ Icc 0 S) (x : Plane)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    f (s, (b, x)) - f (s, (a, x)) = ∫ r in a..b, dBox T S (some none) f (s, (r, x)) := by
  have hmaps : MapsTo (fun r : ℝ => ((s, (r, x)) : DSpace)) (Icc 0 T) (dboxClosed T S) :=
    fun r hr => ⟨hs, hr, mem_univ x⟩
  refine ftc_aux (u := fun r => f (s, (r, x))) (fun r hr => ?_)
    ((contDiffOn_dBox hT hS hf (some none)).continuousOn.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn hmaps) ha hb
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (dboxClosed T S) (s, (r, x)))
      (dboxClosed T S) (s, (r, x)) :=
    (hf.differentiableOn (by simp) (s, (r, x)) (hmaps hr)).hasFDerivWithinAt
  have h2 : HasDerivAt (fun r : ℝ => ((s, (r, x)) : DSpace)) dt r :=
    (hasDerivAt_const r s).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  replace h2 := h2.hasDerivWithinAt (s := Icc 0 T)
  exact h1.comp_hasDerivWithinAt r h2 hmaps

end Magnetic
