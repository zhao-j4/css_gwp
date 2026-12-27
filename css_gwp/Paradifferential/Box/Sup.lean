module

public import css_gwp.Paradifferential.Box.Slices
import css_gwp.Picard.LinearEvolution.Energy

/-!
# Functions in `C^∞([0, S] × [0, T]; H^∞)` are bounded with all derivatives

The Agmon inequality `exists_norm_le_wsum` on every space slice, with the uniform `L²` bounds of
`HinfBox.slice`.
-/

open MeasureTheory Set Filter Topology Magnetic.LinEvo
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ}

/-- A function in `C^∞([0, S] × [0, T]; H^∞)` with complex values is bounded on the box. -/
private theorem exists_norm_le_box_complex (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℂ}
    (hf : HinfBox T S f) : ∃ M : ℝ, ∀ z ∈ dbox T S, ‖f z‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_wsum
  obtain ⟨hinf, hb⟩ := hf.slice hT hS
  choose M hM using hb
  refine ⟨C * ∑ J ∈ words 2, (M J : ℝ), fun z hz => ?_⟩
  obtain ⟨s, t, x⟩ := z
  have hs : s ∈ Icc 0 S := Ioo_subset_Icc_self hz.1
  have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self hz.2.1
  refine (hC _ (hinf s hs t ht) x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  refine Finset.sum_le_sum fun J _ => ?_
  exact ENNReal.toReal_le_coe_of_le_coe (hM J s hs t ht)

/-- A function in `C^∞([0, S] × [0, T]; H^∞)` with values in a finite dimensional space is bounded
on the box. -/
private theorem exists_norm_le_box [FiniteDimensional ℝ F] (hT : 0 < T) (hS : 0 < S)
    {f : DSpace → F} (hf : HinfBox T S f) : ∃ M : ℝ, ∀ z ∈ dbox T S, ‖f z‖ ≤ M := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let b := Module.finBasis ℝ F
  have hcoord : ∀ i, ∃ N : ℝ, ∀ z ∈ dbox T S, ‖b.coord i (f z)‖ ≤ N := by
    intro i
    set L : F →L[ℝ] ℂ := Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap with hL
    obtain ⟨N, hN⟩ := exists_norm_le_box_complex hT hS (hf.clm L)
    refine ⟨N, fun z hz => ?_⟩
    simpa [hL] using hN z hz
  choose N hN using hcoord
  refine ⟨∑ i, N i * ‖b i‖, fun z hz => ?_⟩
  calc ‖f z‖ = ‖∑ i, b.coord i (f z) • b i‖ := by
        simp only [Module.Basis.coord_apply, b.sum_repr]
    _ ≤ ∑ i, ‖b.coord i (f z) • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, N i * ‖b i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hN i z hz) (norm_nonneg _)

/-- A function in `C^∞([0, S] × [0, T]; H^∞)` is bounded with all its derivatives. -/
theorem HinfBox.cb [FiniteDimensional ℝ F] (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    (hf : HinfBox T S f) : CbBox T S f := by
  refine ⟨hf.1, fun J => ?_⟩
  obtain ⟨M, hM⟩ := exists_norm_le_box hT hS (hf.dWord hT hS J)
  refine ⟨M, fun z hz => ?_⟩
  rw [← dWord_eqOn f J hz]
  exact hM z hz

end Magnetic
