module

public import css_gwp.Energy.Defs
public import css_gwp.Gauge.Defs
import css_gwp.Energy.ControlBound
import css_gwp.Energy.Propagation
import css_gwp.Energy.Strichartz

/-!
# Section 9: the covariant estimates on short time intervals

Theorem 9.1 (`thm:dP-est`) of the paper.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- **Theorem 9.1** (`thm:dP-est`), the covariant estimates for smooth solutions of (dP-CSS) on
short time intervals: the control parameter bound (9.1), the covariant energy estimate (9.2) and the
covariant Strichartz estimate (9.3). The paper has `n = 99`. -/
theorem covariant_estimates {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ S : ℝ, 0 < S → ∃ C : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0, ∀ ε M : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ Ts : ℝ, 0 < Ts ∧ ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig)
      (c : ℝ → ℝ≥0∞), 0 < T → T ≤ Ts → IsSmoothDP lam T S A φ X →
      eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M →
      IsPathEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c →
      (∀ s ∈ Icc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 S,
        pathProfile (X t 0) (A.slice t) (dslice φ t) s ≤ 2 * c s) ∧
      ∀ (n : ℕ) (p q : ℝ≥0∞), IsAdmissible p q → ∀ s ∈ Ioc 0 S,
        ∑ m ∈ Finset.range (n + 1),
            hessMixed (Ioo 0 T) p q ((p⁻¹).toReal / 2 - 1 / 2) m A φ s ≤ C n p q * c s := by
  classical
  obtain ⟨ε₀, hε₀, hprop⟩ := envelope_propagates hlam K
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun S hS => ?_⟩
  set C : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0 := fun n p q =>
    if h : IsAdmissible p q then (strichartz_of_envelope hlam hS K n h).choose else 0 with hC
  refine ⟨C, fun ε M hε hεε₀ => ?_⟩
  obtain ⟨Ts, hTs, hcb⟩ := control_bound hlam hε hS M
  refine ⟨min Ts 1, lt_min hTs one_pos, fun T A φ X c hT hTm h hG hc => ?_⟩
  have h1 := hcb T A φ X hT (hTm.trans (min_le_left _ _)) h hG
  have hweak : IsWeakEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c :=
    ⟨hc.toIsEnvelope, hc.low_ge⟩
  have henv := hprop T S A φ X c hT hS h hweak fun s hs =>
    (h1 s (Ioc_subset_Icc_self hs)).trans
      (ENNReal.ofReal_le_ofReal (hεε₀.trans (min_le_left _ _)))
  refine ⟨h1, fun t ht s hs => (henv t ht).under s hs, fun n p q hpq s hs => ?_⟩
  have hCn : C n p q = (strichartz_of_envelope hlam hS K n hpq).choose := by
    simp only [hC, dite_eq_left hpq]
  rw [hCn]
  exact (strichartz_of_envelope hlam hS K n hpq).choose_spec T A φ X c hT
    (hTm.trans (min_le_right _ _)) h henv
    (fun s hs => (h1 s (Ioc_subset_Icc_self hs)).trans
      (ENNReal.ofReal_le_one.2 (hεε₀.trans (min_le_right _ _)))) s hs

end Magnetic
