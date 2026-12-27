module

public import css_gwp.Magnetic.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A duality criterion for `L^p`

A measurable function on `ℝ²` whose pairing with every bounded, compactly supported function `g`
is at most `M ‖g‖_q` belongs to `L^p` with norm at most `M`, where `1/p + 1/q = 1`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace Magnetic

/-- **Duality.** If `|∫ h g| ≤ M ‖g‖_q` for all measurable, bounded, compactly supported `g`, then
`‖h‖_p ≤ M`, for conjugate exponents `1 < p, q < ∞`. -/
theorem eLpNorm_le_of_forall_integral_mul {p q : ℝ} (hpq : p.HolderConjugate q) {h : Plane → ℝ}
    (hh : AEStronglyMeasurable h volume) {M : ℝ≥0∞}
    (H : ∀ g : Plane → ℝ, Measurable g → (∃ K : ℝ, ∀ x, ‖g x‖ ≤ K) → HasCompactSupport g →
      ‖∫ x, h x * g x‖ₑ ≤ M * eLpNorm g (ENNReal.ofReal q) volume) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ M := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hp1 : 0 < p - 1 := hpq.sub_one_pos
  obtain ⟨u, hu, hae⟩ : ∃ u : Plane → ℝ, Measurable u ∧ h =ᵐ[volume] u :=
    ⟨hh.mk h, hh.stronglyMeasurable_mk.measurable, hh.ae_eq_mk⟩
  rw [eLpNorm_congr_ae hae]
  replace H : ∀ g : Plane → ℝ, Measurable g → (∃ K : ℝ, ∀ x, ‖g x‖ ≤ K) → HasCompactSupport g →
      ‖∫ x, u x * g x‖ₑ ≤ M * eLpNorm g (ENNReal.ofReal q) volume := by
    intro g h1 h2 h3
    rw [integral_congr_ae (g := fun x => h x * g x) (hae.mono fun x hx => by simp only [hx])]
    exact H g h1 h2 h3
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  set E : ℕ → Set Plane := fun n => closedBall 0 n ∩ {x | |u x| ≤ n} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    measurableSet_closedBall.inter (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)
  set I : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, (E n).indicator (fun x => ‖u x‖ₑ ^ p) x with hI
  have hkey : ∀ n, I n ^ (1 / p) ≤ M := by
    intro n
    set g : Plane → ℝ := (E n).indicator
      (fun x => if 0 ≤ u x then |u x| ^ (p - 1) else -(|u x| ^ (p - 1))) with hg
    have hgm : Measurable g := by
      refine Measurable.indicator (Measurable.ite (measurableSet_le measurable_const hu) ?_ ?_)
        (hEm n)
      · exact (continuous_abs.measurable.comp hu).pow_const _
      · exact ((continuous_abs.measurable.comp hu).pow_const _).neg
    have hgn : ∀ x, ‖g x‖ = (E n).indicator (fun x => |u x| ^ (p - 1)) x := by
      intro x
      have h0 : 0 ≤ |u x| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
      by_cases hx : x ∈ E n
      · rw [hg, indicator_of_mem hx, indicator_of_mem hx]
        split_ifs
        · rw [Real.norm_of_nonneg h0]
        · rw [norm_neg, Real.norm_of_nonneg h0]
      · rw [hg, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
    have hgb : ∀ x, ‖g x‖ ≤ (n : ℝ) ^ (p - 1) := by
      intro x
      rw [hgn]
      by_cases hx : x ∈ E n
      · rw [indicator_of_mem hx]
        exact Real.rpow_le_rpow (abs_nonneg _) hx.2 hp1.le
      · rw [indicator_of_notMem hx]
        positivity
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) n)
        fun x hx => ?_
      by_contra hc
      exact hx (indicator_of_notMem (fun h : x ∈ E n => hc h.1) _)
    have hprod : ∀ x, u x * g x = (E n).indicator (fun x => |u x| ^ p) x := by
      intro x
      by_cases hx : x ∈ E n
      · have h1 : |u x| ^ p = |u x| * |u x| ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
        rw [hg, indicator_of_mem hx, indicator_of_mem hx, h1]
        split_ifs with h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.1 h0)]; ring
      · rw [hg, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    have hIfin : I n ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ x, (closedBall (0 : Plane) n).indicator
        (fun _ => ENNReal.ofReal n ^ p) x) ?_ (lintegral_mono fun x => ?_)
      · rw [lintegral_indicator_const measurableSet_closedBall]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
          measure_closedBall_lt_top.ne
      · by_cases hx : x ∈ E n
        · rw [indicator_of_mem hx, indicator_of_mem hx.1]
          refine ENNReal.rpow_le_rpow ?_ hp0.le
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx.2
        · rw [indicator_of_notMem hx]; exact zero_le
    have hint : ‖∫ x, u x * g x‖ₑ = I n := by
      have hof : ∀ x, ENNReal.ofReal (u x * g x) = (E n).indicator (fun x => ‖u x‖ₑ ^ p) x := by
        intro x
        rw [hprod]
        by_cases hx : x ∈ E n
        · rw [indicator_of_mem hx, indicator_of_mem hx, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, Real.norm_eq_abs]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
      have h0 : ∀ x, 0 ≤ u x * g x := fun x => by
        rw [hprod]
        exact indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
      rw [Real.eNorm_of_nonneg (integral_nonneg h0), integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall h0) (hu.mul hgm).aestronglyMeasurable,
        lintegral_congr hof, ENNReal.ofReal_toReal hIfin]
    have hnorm : eLpNorm g (ENNReal.ofReal q) volume = I n ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hgm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, hgn]
      by_cases hx : x ∈ E n
      · rw [indicator_of_mem hx, indicator_of_mem hx,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp1.le, ← ENNReal.rpow_mul,
          hpq.sub_one_mul_conj, ← Real.norm_eq_abs, ofReal_norm]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hq0]
    have h1 := H g hgm ⟨_, hgb⟩ hgc
    rw [hint, hnorm] at h1
    by_cases h0 : I n = 0
    · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    have hsplit : I n ^ (1 / p) * I n ^ (1 / q) = I n := by
      rw [← ENNReal.rpow_add _ _ h0 hIfin, one_div, one_div, hpq.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    refine (ENNReal.mul_le_mul_iff_right (a := I n ^ (1 / q)) ?_ ?_).1
      ((mul_comm _ _).le.trans ((hsplit.le.trans h1).trans (mul_comm _ _).le))
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hIfin).ne'
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin
  have hsup : ∫⁻ x, ‖u x‖ₑ ^ p = ⨆ n, I n := by
    rw [hI, ← lintegral_iSup]
    · refine lintegral_congr fun x => le_antisymm ?_ (iSup_le fun n => indicator_le_self _ _ x)
      obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ |u x|)
      have hx : x ∈ E n := by
        refine ⟨?_, (le_max_right _ _).trans hn⟩
        rw [mem_closedBall, dist_zero_right]
        exact (le_max_left _ _).trans hn
      exact le_iSup_of_le n (by rw [indicator_of_mem hx])
    · exact fun n => (hu.eNorm.pow_const _).indicator (hEm n)
    · intro n m hnm x
      have hsub : E n ⊆ E m := fun y hy =>
        ⟨closedBall_subset_closedBall (Nat.cast_le.2 hnm) hy.1,
          le_trans (α := ℝ) hy.2 (Nat.cast_le.2 hnm)⟩
      exact indicator_le_indicator_of_subset hsub (fun _ => zero_le) x
  have hle : ∫⁻ x, ‖u x‖ₑ ^ p ≤ M ^ p := by
    rw [hsup]
    refine iSup_le fun n => ?_
    have := ENNReal.rpow_le_rpow (hkey n) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
  refine (ENNReal.rpow_le_rpow hle (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end Magnetic
