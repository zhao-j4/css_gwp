module

public import css_gwp.Caloric.CoulombGauge
public import css_gwp.Caloric.Existence

/-!
# Existence of caloric extensions for general finite-energy data

A finite-energy configuration is put in Coulomb gauge, where the covariant heat equation is solved.

## Main statements

* `exists_global_extension`: existence on `[0, ∞)` (paper: lem:lwp-heat).
* `exists_caloricExt`: every `X ∈ 𝔈(S)` has a caloric extension.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- Existence for the covariant heat equation in caloric gauge on `[0, ∞)`, for general
finite-energy data: the solution is a gauge transform of one that is smooth for `s > 0`
(paper: lem:lwp-heat). -/
theorem exists_global_extension (X : FEConfig) : ∃ (g : Gauge) (Y : FEConfig) (φ : HPlane → ℂ),
    Y.IsCoulomb ∧ IsGaugeTransform g Y X ∧ ∀ S, 0 < S → IsCaloricFlow S Y (heatConn Y.a) φ := by
  obtain ⟨g, Y, hY, hg⟩ := exists_coulomb_gauge X
  obtain ⟨φ, hφ⟩ := exists_isCaloricFlow hY
  exact ⟨g, Y, φ, hY, hg, hφ⟩

/-- Existence of the caloric extension of a general configuration in `𝔈(S)`
(paper: lem:lwp-heat). -/
theorem exists_caloricExt {lam S : ℝ} {X : FEConfig} (h : MemE (1 / 2) lam S X) :
    ∃ E : CaloricExt lam S, E.X = X := by
  obtain ⟨g, Y, φ, -, hg, hφ⟩ := exists_global_extension X
  -- `𝔈(S)` is empty unless `S > 0`
  have hS : 0 < S := by
    by_contra hS
    have h0 : ENNReal.ofReal ((1 / 2) / S) = 0 :=
      ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.1 hS))
    unfold MemE at h
    rw [h0] at h
    exact not_lt_zero h
  exact ⟨⟨X, g, Y, heatConn Y.a, φ, ⟨hg.memE h, S + 1, by linarith, hφ _ (by linarith)⟩, hg⟩, rfl⟩

end Magnetic
