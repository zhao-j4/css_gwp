module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Norms

/-!
# Parabolic interpolation

Paper, §2.4: the parabolic interpolation lemma, in `L^q_{ds/s}`, `2 ≤ q ≤ ∞`, and for the genuine
supremum in heat-time. It follows from the fixed-time inequality `magnetic_Lp_interpolation` on
each heat-time slice, since the powers of `s` match.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A weighted geometric mean is bounded by the sum. -/
private lemma rpow_mul_rpow_le_add (a b : ℝ≥0∞) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y = 1) : a ^ x * b ^ y ≤ a + b := by
  calc a ^ x * b ^ y ≤ (a + b) ^ x * (a + b) ^ y :=
        mul_le_mul' (ENNReal.rpow_le_rpow le_self_add hx)
          (ENNReal.rpow_le_rpow le_add_self hy)
    _ = a + b := by rw [← ENNReal.rpow_add_of_nonneg _ _ hx hy, hxy, ENNReal.rpow_one]

/-- The fixed-time interpolation inequality on the slices, with the heat-time weights. -/
private lemma parNorm_slice_le : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (U : HPlane → ℂ) (n : ℕ) (p : ℝ≥0∞), ContDiffOn ℝ ∞ A (slab S) →
    ContDiffOn ℝ ∞ U (slab S) → 2 ≤ p → ∀ s ∈ Ioo 0 S,
    (∀ m ≤ n + 2, parNorm A 0 m 2 U s < ⊤) →
    parNorm A (1 / 2 - (p⁻¹).toReal) n p U s ≤
      C * (parNorm A 0 n 2 U s + parNorm A 0 (n + 2) 2 U s) := by
  obtain ⟨C, hC⟩ := magnetic_Lp_interpolation
  refine ⟨C, fun S A U n p hA hU hp s hs hfin => ?_⟩
  set θ := (p⁻¹).toReal with hθ
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθ2 : θ ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (by norm_num) (ENNReal.inv_le_inv.2 hp)
    rwa [ENNReal.toReal_inv 2, ENNReal.toReal_ofNat, ← hθ, ← one_div] at h
  have hs0 : 0 < s := hs.1
  set V : List (Fin 2) → Plane → ℂ := fun J x => iterCovD A ex J U (s, x) with hV
  have hVe : V = fun J => iterCovD (sliceA A s) e J (fun y => U (s, y)) := by
    funext J x
    exact iterCovD_slice hA hU hs J x
  have hsA : ContDiff ℝ ∞ (sliceA A s) := contDiff_sliceA hA hs
  have hjet : IsCovJet (sliceA A s) (n + 2) (fun y => U (s, y)) V := by
    rw [hVe]
    exact isCovJet_of_contDiff hsA (contDiff_slice hU hs) (n + 2)
  have hAloc : MemLpLoc (sliceA A s) 2 := fun K hK => by
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hsA.continuous.continuousOn
    exact MemLp.of_bound hsA.continuous.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hK.measurableSet hM)
  have hpar : ∀ (α : ℝ) (m : ℕ) (r : ℝ≥0∞),
      parNorm A α m r U s = ENNReal.ofReal (s ^ (α + m / 2)) * jetNorm V m r :=
    fun _ _ _ => rfl
  have hw : ∀ t : ℝ, ENNReal.ofReal (s ^ t) ≠ 0 := fun t => by
    simpa using Real.rpow_pos_of_pos hs0 t
  have hjfin : ∀ m, n ≤ m → m ≤ n + 2 → jetNorm V m 2 < ⊤ := by
    intro m _ hm
    have h := hfin m hm
    rw [hpar] at h
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, ENNReal.mul_top (hw _)] at h
    exact lt_irrefl _ h
  have key := hC (sliceA A s) _ V n p hAloc hjet hp hjfin
  rw [← hθ] at key
  have h1 : (0 : ℝ) ≤ 1 / 2 + θ := by linarith
  have h2 : (0 : ℝ) ≤ 1 / 2 - θ := by linarith
  have hsplit : ENNReal.ofReal (s ^ (1 / 2 - θ + n / 2))
      = ENNReal.ofReal (s ^ (0 + (n : ℝ) / 2)) ^ (1 / 2 + θ) *
        ENNReal.ofReal (s ^ (0 + ((n + 2 : ℕ) : ℝ) / 2)) ^ (1 / 2 - θ) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hs0.le, ← Real.rpow_mul hs0.le,
      ← Real.rpow_add hs0]
    congr 2
    push_cast
    ring
  calc parNorm A (1 / 2 - θ) n p U s
      = ENNReal.ofReal (s ^ (1 / 2 - θ + n / 2)) * jetNorm V n p := hpar _ _ _
    _ ≤ ENNReal.ofReal (s ^ (1 / 2 - θ + n / 2)) *
          (C * jetNorm V n 2 ^ (1 / 2 + θ) * jetNorm V (n + 2) 2 ^ (1 / 2 - θ)) :=
        mul_le_mul_right key _
    _ = C * (parNorm A 0 n 2 U s ^ (1 / 2 + θ) * parNorm A 0 (n + 2) 2 U s ^ (1 / 2 - θ)) := by
        rw [hpar, hpar, ENNReal.mul_rpow_of_nonneg _ _ h1, ENNReal.mul_rpow_of_nonneg _ _ h2,
          hsplit]
        ring
    _ ≤ C * (parNorm A 0 n 2 U s + parNorm A 0 (n + 2) 2 U s) :=
        mul_le_mul_right (rpow_mul_rpow_le_add _ _ h1 h2 (by ring)) _

/-- A function with finite `L^q` norm, `q ≠ 0`, is finite almost everywhere. -/
private lemma ae_lt_top_of_eLpNorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {q : ℝ≥0∞} (hq : q ≠ 0) (hf : AEMeasurable f μ)
    (h : eLpNorm f q μ < ⊤) : ∀ᵐ x ∂μ, f x < ⊤ := by
  have hm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rw [eLpNorm_exponent_top hm] at h
    exact (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun x hx => lt_of_le_of_lt hx h
  · have h' := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq hqt h
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq hqt
    refine (ae_lt_top' (hf.pow_const q.toReal) h'.ne).mono fun x hx => ?_
    exact (ENNReal.rpow_lt_top_iff_of_pos hq0).1 hx

/-- **Parabolic interpolation** (paper, §2.4); `A = 0` is the case `𝖣 = ∇`. -/
theorem parabolic_interpolation : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (U : HPlane → ℂ) (n : ℕ) (p q K : ℝ≥0∞), ContDiffOn ℝ ∞ A (slab S) →
    ContDiffOn ℝ ∞ U (slab S) → 2 ≤ p → 2 ≤ q →
    (∀ m ≤ n + 2, scaleNorm (Ioo 0 S) q (parNorm A 0 m 2 U) ≤ K) →
    scaleNorm (Ioo 0 S) q (parNorm A (1 / 2 - (p⁻¹).toReal) n p U) ≤ C * K := by
  obtain ⟨C, hC⟩ := parNorm_slice_le
  refine ⟨2 * max C 1, fun S A U n p q K hA hU hp hq hK => ?_⟩
  rcases eq_or_ne K ⊤ with rfl | hKt
  · rw [ENNReal.mul_top (by simp)]
    exact le_top
  have hq0 : q ≠ 0 := (lt_of_lt_of_le two_pos hq).ne'
  have hq1 : 1 ≤ q := le_trans one_le_two hq
  have hm : ∀ (α : ℝ) (m : ℕ) (r : ℝ≥0∞),
      AEMeasurable (parNorm A α m r U) (volume.restrict (Ioo 0 S)) :=
    fun α m r => aemeasurable_parNorm hA hU α m r
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 S), ∀ m, m ≤ n + 2 → parNorm A 0 m 2 U s < ⊤ := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hmn : m ≤ n + 2
    · have h := ae_lt_top_of_eLpNorm_lt_top (μ := heatMeasure (Ioo 0 S)) hq0
        ((hm 0 m 2).mono_ac (heatMeasure_absolutelyContinuous _))
        (lt_of_le_of_lt (hK m hmn) hKt.lt_top)
      exact ((ae_heatMeasure_iff measurableSet_Ioo Ioo_subset_Ioi_self).1 h).mono fun _ hs _ => hs
    · exact Eventually.of_forall fun _ h => absurd h hmn
  set a := parNorm A 0 n 2 U with ha
  set b := parNorm A 0 (n + 2) 2 U with hb
  have hab : AEMeasurable (fun s => a s + b s) (volume.restrict (Ioo 0 S)) :=
    (hm 0 n 2).add (hm 0 (n + 2) 2)
  calc scaleNorm (Ioo 0 S) q (parNorm A (1 / 2 - (p⁻¹).toReal) n p U)
      ≤ scaleNorm (Ioo 0 S) q (fun s => ((max C 1 : ℝ≥0) : ℝ≥0∞) * (a s + b s)) := by
        refine scaleNorm_mono_ae (hm _ n p) ?_
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s h hs
        exact (hC S A U n p hA hU hp s hs h).trans
          (mul_le_mul_left (by exact_mod_cast le_max_left C 1) _)
    _ ≤ ((max C 1 : ℝ≥0) : ℝ≥0∞) * scaleNorm (Ioo 0 S) q (fun s => a s + b s) :=
        scaleNorm_const_mul_le _ hab
    _ ≤ ((max C 1 : ℝ≥0) : ℝ≥0∞) * (K + K) := by
        refine mul_le_mul_right ((scaleNorm_add_le hq1 a b).trans ?_) _
        exact add_le_add (hK n (by omega)) (hK (n + 2) le_rfl)
    _ = ((2 * max C 1 : ℝ≥0) : ℝ≥0∞) * K := by
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
        ring

/-- **Parabolic interpolation** (paper, §2.4) for the genuine supremum in heat-time. -/
theorem parabolic_interpolation_sup : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (U : HPlane → ℂ) (n : ℕ) (p K : ℝ≥0∞), ContDiffOn ℝ ∞ A (slab S) →
    ContDiffOn ℝ ∞ U (slab S) → 2 ≤ p →
    (∀ m ≤ n + 2, supNorm (Ioo 0 S) (parNorm A 0 m 2 U) ≤ K) →
    supNorm (Ioo 0 S) (parNorm A (1 / 2 - (p⁻¹).toReal) n p U) ≤ C * K := by
  obtain ⟨C, hC⟩ := parNorm_slice_le
  refine ⟨2 * max C 1, fun S A U n p K hA hU hp hK => ?_⟩
  rcases eq_or_ne K ⊤ with rfl | hKt
  · rw [ENNReal.mul_top (by simp)]
    exact le_top
  refine supNorm_le fun s hs => ?_
  have h : ∀ m ≤ n + 2, parNorm A 0 m 2 U s ≤ K := fun m hm => (le_supNorm hs).trans (hK m hm)
  refine (hC S A U n p hA hU hp s hs fun m hm => (h m hm).trans_lt hKt.lt_top).trans ?_
  calc (C : ℝ≥0∞) * (parNorm A 0 n 2 U s + parNorm A 0 (n + 2) 2 U s)
      ≤ ((max C 1 : ℝ≥0) : ℝ≥0∞) * (K + K) :=
        mul_le_mul' (by exact_mod_cast le_max_left C 1)
          (add_le_add (h n (by omega)) (h (n + 2) le_rfl))
    _ = ((2 * max C 1 : ℝ≥0) : ℝ≥0∞) * K := by
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
        ring

end Magnetic
