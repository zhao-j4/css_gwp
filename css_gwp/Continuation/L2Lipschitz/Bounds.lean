module

public import css_gwp.Continuation.Comparable
import css_gwp.Conservation.Conservation.SupBound
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Picard.Growth.Terms

/-!
# Pointwise bounds for the fields of a smooth solution

`𝐃_J φ` and `∂_J G` are bounded on `[0, T] × ℝ²`, for every word `J`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-! ### Pointwise bounds -/

/-- A continuous function bounded almost everywhere is bounded everywhere. -/
private theorem norm_le_of_eLpNorm_top_le {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) {P : ℝ≥0∞} (hP : P ≠ ⊤) (h : eLpNorm f ⊤ volume ≤ P) (x : Plane) :
    ‖f x‖ ≤ P.toReal := by
  have hae : ∀ᵐ x : Plane, ‖f x‖ ≤ P.toReal := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with y hy
    have := ENNReal.toReal_mono hP (hy.trans h)
    rwa [toReal_eNorm] at this
  have hcl : IsClosed {x : Plane | ‖f x‖ ≤ P.toReal} := isClosed_le hf.norm continuous_const
  have := hcl.closure_eq ▸ (Measure.dense_of_ae hae) x
  exact this

/-- `𝐃_J φ` is bounded on `[0, T] × ℝ²`, for every word `J`. -/
theorem IsSmoothSolution.exists_norm_iterCovD_le (h : IsSmoothSolution lam T A φ X)
    (J : List (Fin 2)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x,
      ‖iterCovD (sliceA A t) e J (sl φ t) x‖ ≤ B := by
  obtain ⟨M, hM⟩ := h.exists_slice_bounds (J.length + 2)
  have key : ∃ P : ℝ≥0∞, P ≠ ⊤ ∧ ∀ t ∈ Icc 0 T,
      eLpNorm (iterCovD (sliceA A t) e J (sl φ t)) ⊤ volume ≤ P := by
    rcases eq_or_ne J [] with rfl | hJ
    · obtain ⟨P, hP, hPb⟩ := exists_eLpNorm_top_le M ENNReal.coe_ne_top
      refine ⟨P, hP, fun t ht => ?_⟩
      refine hPb (sliceA A t) _ (h.contDiff_sliceA ht) (h.contDiff_sl ht) (hM t ht).1
        (fun j => ?_) fun j k => ?_
      · exact (hM t ht).2.2 [j] (by simp) (by simp)
      · exact (hM t ht).2.2 [k, j] (by simp) (by simp)
    · obtain ⟨C, hC⟩ := magnetic_agmon
      refine ⟨C * (M : ℝ≥0∞) ^ (1 / 2 : ℝ) * ((4 : ℝ≥0∞) * M) ^ (1 / 2 : ℝ), ?_,
        fun t ht => ?_⟩
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top))
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
            (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top))
      have hsA := h.contDiff_sliceA ht
      set Φ := iterCovD (sliceA A t) e J (sl φ t) with hΦdef
      have hΦ : ContDiff ℝ ∞ Φ := h.contDiff_iterCovD_sl ht J
      have hbd : ∀ L : List (Fin 2), L.length ≤ 2 →
          eLpNorm (iterCovD (sliceA A t) e L Φ) 2 volume ≤ M := by
        intro L hL
        have happ : iterCovD (sliceA A t) e L Φ =
            iterCovD (sliceA A t) e (L ++ J) (sl φ t) := by
          rw [iterCovD_append]
        rw [happ]
        exact (hM t ht).2.2 (L ++ J) (by simp [hJ]) (by simp; omega)
      have hjet : ∀ n ≤ 2, jetNorm (fun L => iterCovD (sliceA A t) e L Φ) n 2 ≤ 4 * M := by
        intro n hn
        refine (Finset.sum_le_sum (g := fun _ => (M : ℝ≥0∞))
          fun K _ => hbd _ (by simpa using hn)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun]
        refine mul_le_mul_left ?_ _
        simp only [Fintype.card_fin]
        calc ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ((2 ^ 2 : ℕ) : ℝ≥0∞) := by
              exact_mod_cast Nat.pow_le_pow_right two_pos hn
          _ = 4 := by norm_num
      have hmem : MemHA (sliceA A t) 2 Φ (fun L => iterCovD (sliceA A t) e L Φ) :=
        ⟨isCovJet_of_contDiff hsA hΦ 2, fun n hn => (hjet n hn).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.coe_lt_top)⟩
      have hAloc : MemLpLoc (sliceA A t) 2 := fun K hK => by
        have : IsFiniteMeasure (volume.restrict K) :=
          isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
        obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hsA.continuous.continuousOn
        exact MemLp.of_bound hsA.continuous.aestronglyMeasurable C'
          (ae_restrict_of_forall_mem hK.measurableSet hC')
      refine (hC _ _ _ hAloc hmem).trans ?_
      gcongr
      · exact hbd [] (by simp)
      · exact hjet 2 le_rfl
  obtain ⟨P, hP, hPb⟩ := key
  exact ⟨P.toReal, ENNReal.toReal_nonneg, fun t ht x => norm_le_of_eLpNorm_top_le
    (h.contDiff_iterCovD_sl ht J).continuous hP (hPb t ht) x⟩

/-- `∂_J G` is bounded on `[0, T] × ℝ²`, for every word `J`. -/
theorem IsSmoothSolution.exists_norm_iterD_slG_le (h : IsSmoothSolution lam T A φ X)
    (J : List (Fin 2)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x,
      ‖iterD e J (slG A φ t) x‖ ≤ B := by
  obtain ⟨M, hM⟩ := h.exists_slice_bounds (2 + J.length)
  obtain ⟨C, hC⟩ := Growth.eLpNorm_top_le
  have hb : ∀ t ∈ Icc 0 T, ∀ n ≤ 2,
      gradNorm n 2 (iterD e J (slG A φ t)) ≤ ((4 * M : ℝ≥0) : ℝ≥0∞) := by
    intro t ht n hn
    refine (Finset.sum_le_sum (g := fun _ => (M : ℝ≥0∞)) fun K _ => ?_).trans ?_
    · have happ : iterD e (List.ofFn K) (iterD e J (slG A φ t)) =
          iterD e (List.ofFn K ++ J) (slG A φ t) := by
        rw [iterD_append]
      rw [happ]
      exact (hM t ht).2.1 _ (by simp; omega)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, ENNReal.coe_mul]
    refine mul_le_mul_left ?_ _
    simp only [Fintype.card_fin]
    calc ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ((2 ^ 2 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.pow_le_pow_right two_pos hn
      _ = ((4 : ℝ≥0) : ℝ≥0∞) := by norm_num
  set P : ℝ≥0∞ := (C : ℝ≥0∞) * (((4 * M : ℝ≥0) : ℝ≥0∞) + ((4 * M : ℝ≥0) : ℝ≥0∞) +
    ((4 * M : ℝ≥0) : ℝ≥0∞)) with hPdef
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩,
      ENNReal.coe_ne_top⟩)
  refine ⟨P.toReal, ENNReal.toReal_nonneg, fun t ht x => ?_⟩
  have hsm := h.contDiff_iterD_slG ht J
  refine norm_le_of_eLpNorm_top_le hsm.continuous hP ?_ x
  have hfin : hNorm 2 (iterD e J (slG A φ t)) < ⊤ := by
    refine ENNReal.sum_lt_top.2 fun n hn => ?_
    exact (hb t ht n (Nat.le_of_lt_succ (Finset.mem_range.1 hn))).trans_lt ENNReal.coe_lt_top
  refine (hC _ hsm hfin).trans (mul_le_mul_right ?_ _)
  exact add_le_add (add_le_add (hb t ht 0 (by omega)) (hb t ht 1 (by omega))) (hb t ht 2 le_rfl)

end Magnetic
