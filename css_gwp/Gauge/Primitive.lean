module

public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Picard.Path.Family
public import css_gwp.Gauge.Primitive.Smooth
import css_gwp.Paradifferential.Box.Slices

/-!
# Section 7: primitives in heat-time and in time

`contDiffOn_primitive_s` and `HinfBox.primitive_s` treat `(s, t, x) ↦ ∫_s^S f(r, t, x) dr`.

The primitive in time of a path, `HinfPath.primitive`, is the theorem of the same name in
`css_gwp.Picard.Path.Family`, which this module re-exports: `(HinfPath.primitive hT hf).1` states
that `(t, x) ↦ ∫_0^t f(r, x) dr` is in `C^∞([0, T]; H^∞)`, and `.2` that its time derivative is `f`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {T S : ℝ}

/-- The primitive in `s`, from `s` to `S`, of a smooth function on the closed box. -/
theorem contDiffOn_primitive_s {T S : ℝ} (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) :
    ContDiffOn ℝ ∞ (fun z : DSpace => ∫ r in z.1..S, f (r, z.2)) (dboxClosed T S) :=
  contDiffOn_intervalIntegral_snd hS (uniqueDiffOn_closedSlab hT)
    ((convex_Icc 0 T).prod convex_univ) (isClosed_Icc.prod isClosed_univ) hf

/-- On the open box the derivative in `s` of the primitive is `-f`, and the other derivatives of
the primitive are the primitives of the derivatives. -/
theorem fderiv_primitive_s {T S : ℝ} (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {z : DSpace} (hz : z ∈ dbox T S) :
    fderiv ℝ (fun w : DSpace => ∫ r in w.1..S, f (r, w.2)) z ds = -f z ∧
      ∀ μ, fderiv ℝ (fun w : DSpace => ∫ r in w.1..S, f (r, w.2)) z (dstx (some μ)) =
        ∫ r in z.1..S, dBox T S (some μ) f (r, z.2) := by
  have h := fderiv_intervalIntegral_snd (Y := Icc 0 T ×ˢ univ) hS (uniqueDiffOn_closedSlab hT)
    ((convex_Icc 0 T).prod convex_univ) (isClosed_Icc.prod isClosed_univ) hf
    (dboxClosed_mem_nhds hz)
  refine ⟨?_, fun μ => ?_⟩
  · have h0 : ((0, ds.2) : DSpace) = 0 := rfl
    rw [h ds, h0]
    simp only [map_zero, intervalIntegral.integral_zero, add_zero]
    exact one_smul ℝ (-f z)
  · have h0 : ((0, (dstx (some μ)).2) : DSpace) = dstx (some μ) := by cases μ <;> rfl
    have h1 : (dstx (some μ)).1 = 0 := by cases μ <;> rfl
    rw [h (dstx (some μ)), h0, h1, zero_smul, zero_add]
    rfl

/-- The `L²_x` bounds of the derivatives of the primitive. -/
private theorem boundedHinfDP_primitive_s (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : HinfBox T S f) :
    BoundedHinfDP T S fun z : DSpace => ∫ r in z.1..S, f (r, z.2) := by
  intro J
  induction J using List.reverseRecOn generalizing f with
  | nil =>
    obtain ⟨M, hM⟩ := (hf.slice hT hS).2 []
    refine ⟨M * ENNReal.ofReal S, ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      fun s hs t ht => ?_⟩
    have hsI : s ∈ Icc 0 S := Ioo_subset_Icc_self hs
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hcont : ContinuousOn (fun w : HPlane => f (w.1, (t, w.2))) (Icc s S ×ˢ univ) :=
      hf.1.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        fun w hw => ⟨⟨hsI.1.trans hw.1.1, hw.1.2⟩, htI, mem_univ _⟩
    refine (eLpNorm_two_le_of_le_lintegral (h := fun w : HPlane => f (w.1, (t, w.2)))
      (a := s) (b := S) (M := M) hcont
      (contDiff_slice_box (contDiffOn_primitive_s hT hS hf.1) hsI
        htI).continuous.aestronglyMeasurable (fun x => ?_) (fun r hr => ?_)).trans ?_
    · change ‖∫ r in s..S, f (r, (t, x))‖ₑ ≤ _
      rw [intervalIntegral.integral_of_le hsI.2]
      exact eNorm_integral_le_lintegral_eNorm _
    · exact hM r ⟨hsI.1.trans hr.1.le, hr.2.le⟩ t htI
    · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sub_le_self S hsI.1)) _
  | append_singleton J i ih =>
    have key : ∀ g : DSpace → ℝ,
        EqOn (iterD dstx [i] fun z : DSpace => ∫ r in z.1..S, f (r, z.2)) g (dbox T S) →
        EqOn (iterD dstx (J ++ [i]) fun z : DSpace => ∫ r in z.1..S, f (r, z.2))
          (iterD dstx J g) (dbox T S) := fun g hg => by
      rw [iterD_append]
      exact iterD_congr (isOpen_dbox T S) hg J
    have transfer : ∀ g : DSpace → ℝ,
        EqOn (iterD dstx [i] fun z : DSpace => ∫ r in z.1..S, f (r, z.2)) g (dbox T S) →
        (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ t ∈ Ioo 0 T,
          eLpNorm (fun x : Plane => iterD dstx J g (s, (t, x))) 2 volume ≤ M) →
        ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ t ∈ Ioo 0 T,
          eLpNorm (fun x : Plane => iterD dstx (J ++ [i])
            (fun z : DSpace => ∫ r in z.1..S, f (r, z.2)) (s, (t, x))) 2 volume ≤ M := by
      rintro g hg ⟨M, hM, hb⟩
      refine ⟨M, hM, fun s hs t ht => ?_⟩
      have heq : (fun x : Plane => iterD dstx (J ++ [i])
          (fun z : DSpace => ∫ r in z.1..S, f (r, z.2)) (s, (t, x))) =
          fun x => iterD dstx J g (s, (t, x)) := by
        funext x
        exact key g hg ⟨hs, ht, mem_univ x⟩
      rw [heq]
      exact hb s hs t ht
    cases i with
    | none =>
      refine transfer (fun z => -f z) (fun z hz => ?_)
        ((hf.clm (-ContinuousLinearMap.id ℝ ℝ)).2 J)
      exact (fderiv_primitive_s hT hS hf.1 hz).1
    | some μ =>
      refine transfer (fun z => ∫ r in z.1..S, dBox T S (some μ) f (r, z.2)) (fun z hz => ?_)
        (ih (hf.dBox hT hS (some μ)))
      exact (fderiv_primitive_s hT hS hf.1 hz).2 μ

/-- The primitive in `s` of a function in `C^∞_{t,s} H^∞_x`. -/
theorem HinfBox.primitive_s {T S : ℝ} (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : HinfBox T S f) : HinfBox T S fun z : DSpace => ∫ r in z.1..S, f (r, z.2) :=
  ⟨contDiffOn_primitive_s hT hS hf.1, boundedHinfDP_primitive_s hT hS hf⟩

end Magnetic
