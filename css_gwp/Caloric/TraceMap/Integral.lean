module

public import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.TraceMap.Steps
import css_gwp.Caloric.TraceMap.Pairing
import css_gwp.Caloric.TraceMap.Square
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.Energy

/-!
# The uniform bound for `∫_σ^S δ(𝐃^ℓ𝐃_ℓ 𝐃_j φ) dr`

The main estimate behind `covD_diff_trace` (paper, proof of the covariant gradient difference
bound at `s = 0`): the square of the heat-time integral is expanded, the top order term is
treated by almost orthogonality, and the term with `δA` by Cauchy–Schwarz.
The individual steps are in `css_gwp.Caloric.TraceMap.Steps` and
`css_gwp.Caloric.TraceMap.Pairing`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open TraceIntegral

/-! ### The main estimate -/

/-- `‖∫_σ^S δ(𝐃^ℓ𝐃_ℓ 𝐃_j φ)‖₂ ≤ K (‖δĀ‖ + Σ_{m<3} ‖·‖_{m+2})`, uniformly in `σ ∈ (0, S)`. -/
theorem eLpNorm_integral_covLap_le {lam S : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ),
    IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' → ∀ σ ∈ Ioo 0 S, ∀ j,
    eLpNorm (fun x : Plane => ∫ r in σ..S,
        (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
          2 volume ≤
      K * (distA X X' + ∑ m ∈ Finset.range 3,
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ')) := by
  obtain ⟨Co, hCo⟩ := almost_orthogonality
  obtain ⟨CA, hCA⟩ := conn_diff_four_le
  obtain ⟨C1, hC1⟩ := covD_smoothing 1
  obtain ⟨C2, hC2⟩ := covD_smoothing 2
  set d : ℝ≥0 := dBound S with hd
  set K0 : ℝ≥0 := 4 * (Co * (2 + 2 * CA * (C1 * d)) + 16 * CA * (C1 * d)) with hK0
  refine ⟨K0 + 1, fun X X' A A' φ φ' hX hX' σ hσ j => ?_⟩
  -- Setting: two flows on a common interval `(0, T)` with `T > S`
  obtain ⟨hS, hS1, hF, -, -⟩ := IsSmoothExt.basic hlam hX
  obtain ⟨-, -, hF', hD', -⟩ := IsSmoothExt.basic hlam hX'
  obtain ⟨T1, hT1, f1⟩ := hX.flow
  obtain ⟨T2, hT2, f2⟩ := hX'.flow
  have hp : FlowPair S (min T1 T2) X X' A A' φ φ' :=
    ⟨hS, hS1, lt_min hT1 hT2, f1.mono (min_le_left _ _), f2.mono (min_le_right _ _), hF, hF', hD'⟩
  set D := distA X X' with hD
  set N := normN S A A' φ φ' with hN
  change eLpNorm (fun x : Plane => ∫ t in σ..S, diffLap A A' φ φ' j (t, x)) 2 volume ≤
    ((K0 + 1 : ℝ≥0) : ℝ≥0∞) * (D + N)
  by_cases hNt : N = ⊤
  · rw [hNt, add_top, ENNReal.mul_top (by simp)]
    exact le_top
  have hσ0 : 0 < σ := hσ.1
  have hsub : Ioo σ S ⊆ Ioo 0 S := Ioo_subset_Ioo hσ0.le le_rfl
  -- Step 1: expand the square, `‖∫_σ^S W‖² ≤ 2 ∫_σ^S |⟨∫_r^S W, W(r)⟩| dr`
  obtain ⟨M, hMt, hwb⟩ := hp.exists_bound_diffLap hC2 j hσ0
  obtain ⟨hsq, hpair⟩ := sq_eLpNorm_intervalIntegral_le (hp.smoothDiffLap j).continuousOn hσ0
    hσ.2.le hp.lt hMt hwb
  -- Step 2: `W = Σ_l (𝐃_l V_l - E_l)` bounds the pairing by `Σ_l P_l(r) + 2 g(r)`
  set P : Fin 2 → ℝ → ℝ≥0∞ := fun l => pairInt S A A' φ φ' j l with hP
  set g : ℝ → ℝ≥0∞ := errWeight S N (CA * D) (C1 * d) with hg
  have hpt : ∀ r ∈ Ioo σ S,
      ‖∫ x : Plane, conj (∫ t in r..S, diffLap A A' φ φ' j (t, x)) *
          diffLap A A' φ φ' j (r, x)‖ₑ ≤ (∑ l, P l r) + 2 * g r := fun r hr =>
    hp.eNorm_pairing_le hCA hC1 hC2 j (hsub hr) hNt (hpair r hr)
  -- Step 3: almost orthogonality bounds the main term, a power of `r` the error term
  have hortho : ∀ l, ∫⁻ r in Ioo σ S, P l r ≤ Co * (N + (N + CA * D * (C1 * d) * 2)) * N :=
    fun l => hp.lintegral_pairInt_le hCo hCA hC1 j l hσ0
  have hgint : ∫⁻ r in Ioo σ S, g r ≤ N * (CA * D * (C1 * d)) * 16 :=
    lintegral_errWeight_le hS hS1 hσ0 _ _ _
  -- Step 4: assembly, with `R = D + N`
  set R := D + N with hR
  have hNR : N ≤ R := le_add_self
  have hDR : D ≤ R := le_self_add
  refine le_of_sq_le_mul_sq (hsq.trans ?_)
  have h1 : ∫⁻ r in Ioo σ S, ‖∫ x : Plane, conj (∫ t in r..S, diffLap A A' φ φ' j (t, x)) *
        diffLap A A' φ φ' j (r, x)‖ₑ ≤
      (∑ l : Fin 2, ∫⁻ r in Ioo σ S, P l r) + 2 * ∫⁻ r in Ioo σ S, g r := by
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans_eq ?_
    have hgm : Measurable g := by
      unfold g errWeight
      fun_prop
    rw [lintegral_add_right _ (hgm.const_mul _),
      lintegral_finsetSum' _ (fun l _ => hp.aemeasurable_pairInt j l hσ0),
      lintegral_const_mul _ hgm]
  have h2 : (∑ l : Fin 2, ∫⁻ r in Ioo σ S, P l r) + 2 * ∫⁻ r in Ioo σ S, g r ≤
      (∑ _l : Fin 2, (Co : ℝ≥0∞) * (R + (R + CA * R * (C1 * d) * 2)) * R) +
        2 * (R * (CA * R * (C1 * d)) * 16) :=
    add_le_add (Finset.sum_le_sum fun l _ => (hortho l).trans (by gcongr))
      (mul_le_mul_right (hgint.trans (by gcongr)) _)
  refine (mul_le_mul_right (h1.trans h2) _).trans_eq ?_
  rw [Fin.sum_univ_two, hK0]
  push_cast
  ring

end Magnetic
