module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.Energy

/-!
# Elementary facts on `𝔈`-caloric extensions

The bounds on the data of an `IsSmoothExt`, the restriction of its flow to `(0, S)`, and the
passage of bounds on `(0, S)` to the endpoint `s = S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The elementary bounds for an `𝔈`-caloric extension. -/
theorem IsSmoothExt.basic {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) :
    0 < S ∧ S < 1 ∧ eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) ∧
      ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) ∧
      ∑ j, eLpNorm (X.dG j) 2 volume ≤ ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
  have hS : 0 < S := by
    by_contra hS
    have h0 : (1 / 2 : ℝ) / S ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.1 hS)
    have h1 := h.mem
    unfold MemE at h1
    rw [ENNReal.ofReal_of_nonpos h0] at h1
    exact not_lt_zero h1
  obtain ⟨h1, h2, h3, h4, -⟩ := MemE.bounds le_rfl hlam hS h.mem
  have htwo : ∀ f : Fin 2 → ℝ≥0∞, (∀ j, f j ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) →
      ∑ j, f j ≤ ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
    intro f hf
    rw [Fin.sum_univ_two, two_mul,
      ENNReal.ofReal_add (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hS.le _)]
    exact add_le_add (hf 0) (hf 1)
  exact ⟨hS, h1, h2, htwo _ h3, htwo _ h4⟩

/-- The flow of an `𝔈`-caloric extension, restricted to `(0, S)`. -/
theorem IsSmoothExt.toFlow {lam S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) : IsCaloricFlow S X A φ := by
  obtain ⟨T, hT, hf⟩ := h.flow
  exact hf.mono hT.le

/-- Bounds on `(0, S)` pass to `s = S` (Fatou). -/
theorem eLpNorm_slice_le_of_Ioo {E : Type*} [NormedAddCommGroup E] {S T : ℝ} (hS : 0 < S)
    (hT : S < T) {U : HPlane → E} (hU : ContinuousOn U (slab T)) {p M : ℝ≥0∞}
    (h : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => U (s, x)) p volume ≤ M) :
    eLpNorm (fun x : Plane => U (S, x)) p volume ≤ M := by
  set s : ℕ → ℝ := fun n => S - S / (n + 2) with hs
  have hmem : ∀ n, s n ∈ Ioo 0 S := by
    intro n
    have h1 : (0 : ℝ) < n + 2 := by positivity
    have h2 : S / (n + 2) < S := by
      rw [div_lt_iff₀ h1]
      have : (0 : ℝ) ≤ S * n := mul_nonneg hS.le (Nat.cast_nonneg n)
      nlinarith
    have h3 : 0 < S / (n + 2) := div_pos hS h1
    exact ⟨sub_pos.2 h2, sub_lt_self _ h3⟩
  have hlim : Tendsto s atTop (𝓝 S) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (tendsto_const_nhds (x := S)).sub ((tendsto_const_nhds (x := S)).div_atTop h1)
    rwa [sub_zero] at h2
  have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hcont : ∀ n, Continuous fun x : Plane => U (s n, x) := fun n =>
    hU.comp_continuous (Continuous.prodMk_right (s n))
      fun x => ⟨⟨(hmem n).1, (hmem n).2.trans hT⟩, mem_univ _⟩
  have hpt : ∀ x : Plane, Tendsto (fun n => U (s n, x)) atTop (𝓝 (U (S, x))) := by
    intro x
    have hc : ContinuousAt U (S, x) :=
      hU.continuousAt (hslab.mem_nhds ⟨⟨hS, hT⟩, mem_univ _⟩)
    exact hc.tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds)
  have hlimc : Continuous fun x : Plane => U (S, x) :=
    hU.comp_continuous (Continuous.prodMk_right S) fun x => ⟨⟨hS, hT⟩, mem_univ _⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hcont n).aestronglyMeasurable) _
    hlimc.aestronglyMeasurable (Eventually.of_forall hpt)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => h _ (hmem n))

end Magnetic
