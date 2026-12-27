module

public import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet

/-!
# Paths in `C^∞([0, T]; H^∞)` are bounded with all derivatives

Agmon's inequality `‖h‖_∞ ≤ C ‖h‖₂^{1/2} ‖∇²h‖₂^{1/2}` on every time slice.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-- Agmon's inequality for smooth complex functions on `ℝ²` with `L²` bounds up to order `2`. -/
private theorem exists_agmon_bound (M : ℝ≥0) : ∃ N : ℝ, ∀ Φ : Plane → ℂ, ContDiff ℝ ∞ Φ →
    (∀ J : List (Fin 2), J.length ≤ 2 → eLpNorm (iterD e J Φ) 2 volume ≤ M) →
    ∀ x, ‖Φ x‖ ≤ N := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  set B : ℝ≥0∞ := C * (M : ℝ≥0∞) ^ (1 / 2 : ℝ) * (∑ _J : Fin 2 → Fin 2, (M : ℝ≥0∞)) ^ (1 / 2 : ℝ)
    with hB
  have hBtop : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top)
  refine ⟨B.toReal, fun Φ hΦ h => ?_⟩
  have h0 : ∀ J : List (Fin 2), iterCovD (0 : Plane → Plane →L[ℝ] ℝ) e J Φ = iterD e J Φ :=
    fun J => iterCovD_zero e J Φ
  have hjet := isCovJet_of_contDiff (A := 0) (Φ := Φ) contDiff_const hΦ 2
  have hA : MemLpLoc (0 : Plane → Plane →L[ℝ] ℝ) 2 := fun K _ => by
    exact MemLp.zero
  have hfin : ∀ n ≤ 2, jetNorm (fun J => iterCovD (0 : Plane → Plane →L[ℝ] ℝ) e J Φ) n 2 < ⊤ := by
    intro n hn
    refine ENNReal.sum_lt_top.2 fun J _ => ?_
    change eLpNorm (iterCovD 0 e (List.ofFn J) Φ) 2 volume < ⊤
    rw [h0]
    exact (h _ (by simpa using hn)).trans_lt ENNReal.coe_lt_top
  have hag := hC 0 Φ (fun J => iterCovD 0 e J Φ) hA ⟨hjet, hfin⟩
  have hle : eLpNorm Φ ⊤ volume ≤ B := by
    refine hag.trans ?_
    rw [hB]
    refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (h [] (by simp)) (by norm_num)))
      (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun J _ => ?_) (by norm_num))
    change eLpNorm (iterCovD 0 e (List.ofFn J) Φ) 2 volume ≤ M
    rw [h0]
    exact h _ (by simp)
  have hae : ∀ᵐ x : Plane, ‖Φ x‖ ≤ B.toReal := by
    have h1 := ae_le_eLpNormEssSup (f := Φ) (μ := volume)
    rw [eLpNorm_exponent_top hΦ.continuous.aestronglyMeasurable] at hle
    filter_upwards [h1] with x hx
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hBtop (hx.trans hle)
  intro x
  have hcl : IsClosed {x : Plane | ‖Φ x‖ ≤ B.toReal} :=
    isClosed_le hΦ.continuous.norm continuous_const
  have := hcl.closure_eq ▸ (Measure.dense_of_ae hae) x
  exact this

/-- A path in `C^∞([0, T]; H^∞)` with values in a finite dimensional space is bounded. -/
theorem HinfPath.exists_norm_le [FiniteDimensional ℝ F] (hT : 0 < T) {f : HPlane → F}
    (hf : HinfPath T f) : ∃ M : ℝ, ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), ‖f z‖ ≤ M := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let b := Module.finBasis ℝ F
  have hcoord : ∀ i, ∃ N : ℝ, ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), ‖b.coord i (f z)‖ ≤ N := by
    intro i
    set L : F →L[ℝ] ℂ := Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap with hL
    have hg := hf.clm L
    have h : ∀ J : List (Fin 2), ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T,
        eLpNorm (iterD e J fun x => L (f (t, x))) 2 volume ≤ M := by
      intro J
      have heq : ∀ t : ℝ, (iterD e J fun x => L (f (t, x))) =
          fun x => Magnetic.iterSD J (fun z => L (f z)) (t, x) :=
        fun t => iterD_slice_eq_iterSD J (fun z => L (f z)) t
      simp only [heq]
      exact (hg.iterSD hT J).eLpNorm_slice_le hT
    choose M hM using h
    set M' : ℝ≥0 := ∑ n ∈ Finset.range 3, ∑ J : Fin n → Fin 2, M (List.ofFn J) with hM'
    obtain ⟨N, hN⟩ := exists_agmon_bound M'
    refine ⟨N, fun z hz => ?_⟩
    have hle : ∀ J : List (Fin 2), J.length ≤ 2 → M J ≤ M' := by
      intro J hJ
      have h1 : M (List.ofFn J.get) ≤ ∑ K : Fin J.length → Fin 2, M (List.ofFn K) :=
        Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 => M (List.ofFn K))
          (fun _ _ => zero_le) (Finset.mem_univ J.get)
      rw [List.ofFn_get] at h1
      exact h1.trans (Finset.single_le_sum
        (f := fun n => ∑ K : Fin n → Fin 2, M (List.ofFn K))
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega)))
    have := hN (fun x => L (f (z.1, x))) (contDiff_slice_closed hg.1 hz.1)
      (fun J hJ => (hM J z.1 hz.1).trans (by exact_mod_cast hle J hJ)) z.2
    simpa [hL] using this
  choose N hN using hcoord
  refine ⟨∑ i, N i * ‖b i‖, fun z hz => ?_⟩
  calc ‖f z‖ = ‖∑ i, b.coord i (f z) • b i‖ := by
        simp only [Module.Basis.coord_apply, b.sum_repr]
    _ ≤ ∑ i, ‖b.coord i (f z) • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, N i * ‖b i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hN i z hz) (norm_nonneg _)

/-- A path in `C^∞([0, T]; H^∞)` is bounded with all its derivatives. -/
theorem HinfPath.cb [FiniteDimensional ℝ F] (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) :
    CbPath T f := by
  refine ⟨hf.1, fun J => ?_⟩
  have key : ∀ (J : List (Option (Fin 2))) (f : HPlane → F), HinfPath T f →
      ∃ M : ℝ, ∀ z ∈ slab T, ‖iterD etx J f z‖ ≤ M := by
    intro J
    induction J using List.reverseRecOn with
    | nil =>
      intro f hf
      obtain ⟨M, hM⟩ := hf.exists_norm_le hT
      exact ⟨M, fun z hz => hM z (slab_subset_closed T hz)⟩
    | append_singleton J i ih =>
      intro f hf
      obtain ⟨M, hM⟩ := ih _ (hf.dSlab hT i)
      refine ⟨M, fun z hz => ?_⟩
      rw [← iterD_dSlab_eqOn i f J hz]
      exact hM z hz
  exact key J f hf

end Magnetic
