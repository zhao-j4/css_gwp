module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Approximation
import css_gwp.Conclusion.CaloricTemporal
import css_gwp.Conclusion.DeTurck
import css_gwp.Conclusion.SmoothDeTurck
import css_gwp.Conclusion.Smooth
import css_gwp.Conclusion.GaugeCauchy
import css_gwp.Conclusion.Limit
import css_gwp.Conclusion.LimitSolution
import css_gwp.Conclusion.LimitGauge
import css_gwp.Difference.GaussTransport
import css_gwp.Introduction.WeakForm
import css_gwp.Picard.Path.Slices
import css_gwp.Continuation.Continuation.Config

/-!
# Section 11: from caloric-temporal gauge to DeTurck gauge

Proposition 11.2 (`prop:ctc-to-dt`) for finite-energy solutions: the gauge transformation is in `H²`
at every time and gives the solution in DeTurck gauge (`IsLimitCT.to_dt`), and it is continuous on
`C_t([0, T] → 𝔈)` (`ctc_to_dt_continuous`). For smooth solutions see
`css_gwp/Conclusion/Smooth.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- **Proposition 11.2**, for rough solutions: the gauge transformation is in `H²` and gives the
solution in DeTurck gauge. -/
theorem IsLimitCT.to_dt {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsLimitCT lam T S X) :
    ∃ (Y : ℝ → FEConfig) (g : ℝ → Gauge), IsSolutionDT lam (Icc 0 T) Y ∧ (Y 0).Equiv (X 0) ∧
      (Y 0).IsCoulomb ∧ ∀ t ∈ Icc 0 T, IsGaugeTransform (g t) (X t) (Y t) ∧
        MemLp (g t).χ 2 volume ∧ ∀ k, MemLp ((g t).dχ k) 2 volume := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hcX := h.isCoulomb hT hS
  obtain ⟨Γ, A, φ, Z, h1, h2, h3⟩ := h
  have hs : IsSmoothCTSeq lam T S Γ A φ Z (X 0) :=
    ⟨h1, h2, tendsto_at (Z := fun n t => Z n t 0) h3 h00⟩
  choose χ W hχ hW hW0 _ using fun n => ctc_to_dt hlam hT hS (h1 n)
  obtain ⟨Y, hY, -⟩ := exists_distE_limit_path (I := Icc 0 T) (Γ := Γ) (fun n t ht => by
    rw [eLpNorm_congr_ae ((hW n).isSolutionDT.gauss_eq ht), eLpNorm_congr_ae (hW0 n).G_ae_eq]
    exact h2 n) (dt_seq_cauchy hlam hT hS hs hχ hW)
  have hsol := IsSolutionDT.of_tendsto hT (fun n => (hW n).isSolutionDT) hY
  have hY0 : (Y 0).Equiv (X 0) := equiv_of_tendsto (tendsto_at hY h00)
    ((tendsto_at (Z := fun n t => Z n t 0) h3 h00).congr fun n =>
      (distE_congr_left (hW0 n) _).symm)
  have hg : ∀ t ∈ Icc 0 T, ∃ g : Gauge, IsGaugeTransform g (X t) (Y t) ∧ MemLp g.χ 2 volume ∧
      ∀ k, MemLp (g.dχ k) 2 volume := fun t ht => by
    refine exists_gauge_limit (θ := fun n x => χ n (t, x)) (fun n => (hχ n).path.slice hT t ht)
      (fun n => ?_) (tendsto_at (Z := fun n t => Z n t 0) h3 ht) (tendsto_at hY ht) ?_
    · obtain ⟨e1, e2⟩ := slice_gauge hS (h1 n) (hW n) ht
      exact ⟨fun k => by rw [e1 k], by rw [e2]⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ct_gauge_cauchy hlam hT hS hs hχ) (fun _ => zero_le) fun p =>
        le_iSup₂ (f := fun t _ => hNorm 2 fun x : Plane => χ p.1 (t, x) - χ p.2 (t, x)) t ht
  have hg' : ∀ t, ∃ g : Gauge, t ∈ Icc 0 T → IsGaugeTransform g (X t) (Y t) ∧
      MemLp g.χ 2 volume ∧ ∀ k, MemLp (g.dχ k) 2 volume := fun t => by
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨g, hg⟩ := hg t ht
      exact ⟨g, fun _ => hg⟩
    · obtain ⟨g, -⟩ := hg 0 h00
      exact ⟨g, fun h => absurd h ht⟩
  choose g hg using hg'
  exact ⟨Y, g, hsol, hY0, hcX.congr hY0.1, hg⟩

/-- **Proposition 11.2**, continuity of the gauge transformation on `C_t([0, T] → 𝔈)`. -/
theorem ctc_to_dt_continuous {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℕ → ℝ → FEConfig} {X' : ℝ → FEConfig} (h : ∀ n, IsLimitCT lam T S (X n))
    (h' : IsLimitCT lam T S X') {Y : ℕ → ℝ → FEConfig} {Y' : ℝ → FEConfig}
    (hY : ∀ n, IsSolutionDT lam (Icc 0 T) (Y n)) (hY' : IsSolutionDT lam (Icc 0 T) Y')
    (h0 : ∀ n, (Y n 0).Equiv (X n 0)) (h0' : (Y' 0).Equiv (X' 0))
    (hlim : TendstoUniformlyOn X X' atTop (Icc 0 T)) :
    TendstoUniformlyOn Y Y' atTop (Icc 0 T) := by
  refine solutionDT_continuous hlam hT hY hY' (fun n => ((h n).isCoulomb hT hS).congr (h0 n).1)
    ((h'.isCoulomb hT hS).congr h0'.1) ?_
  rw [tendsto_iff_edist_tendsto_0]
  exact (tendsto_iff_edist_tendsto_0.1 (hlim.tendsto_at (left_mem_Icc.2 hT.le))).congr fun n =>
    (edist_congr_equiv (h0 n) h0').symm

end Magnetic
