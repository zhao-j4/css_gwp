module

public import css_gwp.Magnetic.Parabolic.EnergyCutoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The localised weighted energy estimate on compact heat-time intervals

Integration in `s` of the localised energy inequality `integral_cutoff_deriv_le`, multiplied by
`s^{2γ}`, over `[a, b] ⊂ (0, S)`, and absorption of the source term. The result is
`cutoff_energy_le`, stated for `ℝ≥0∞`-valued norms.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Absorption -/

/-- If `m(t)² + ∫ₐᵗ D ≤ m(a)² + ∫ₐᵗ q + 2 ∫ₐᵗ m ν` on `[a, b]`, then `m` and `(∫ₐᵇ D)^{1/2}` are
bounded by `m(a) + (∫ₐᵇ q)^{1/2} + 2 ∫ₐᵇ ν`. -/
theorem absorb_source {a b : ℝ} (hab : a ≤ b) {m ν D q : ℝ → ℝ} (hm : ContinuousOn m (Icc a b))
    (hν : ContinuousOn ν (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hm0 : ∀ t ∈ Icc a b, 0 ≤ m t) (hν0 : ∀ t ∈ Icc a b, 0 ≤ ν t)
    (hq0 : ∀ t ∈ Icc a b, 0 ≤ q t) (hD0 : ∀ t ∈ Icc a b, 0 ≤ D t)
    (h : ∀ t ∈ Icc a b, m t ^ 2 + ∫ s in a..t, D s ≤
      m a ^ 2 + (∫ s in a..t, q s) + 2 * ∫ s in a..t, m s * ν s) :
    (∀ t ∈ Icc a b, m t ≤ m a + √(∫ s in a..b, q s) + 2 * ∫ s in a..b, ν s) ∧
      √(∫ s in a..b, D s) ≤ m a + √(∫ s in a..b, q s) + 2 * ∫ s in a..b, ν s := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hm
  set M := m t₀ with hM
  set I := ∫ s in a..b, ν s with hI
  set Q := ∫ s in a..b, q s with hQ
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hM0 : 0 ≤ M := hm0 _ ht₀
  have hma0 : 0 ≤ m a := hm0 _ ha
  have hsub : ∀ t ∈ Icc a b, uIcc a t ⊆ Icc a b := fun t ht => by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → ∀ t ∈ Icc a b,
      IntervalIntegrable f volume a t := fun hf t ht => (hf.mono (hsub t ht)).intervalIntegrable
  have hmono : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → (∀ t ∈ Icc a b, 0 ≤ f t) →
      ∀ t ∈ Icc a b, ∫ s in a..t, f s ≤ ∫ s in a..b, f s := fun {f} hf hf0 t ht => by
    refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
      (hint hf b (right_mem_Icc.2 hab))
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun s hs => hf0 s (Ioc_subset_Icc_self hs))
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab hν0
  have hQ0 : 0 ≤ Q := intervalIntegral.integral_nonneg hab hq0
  -- the source term is at most `M I`
  have hsrc : ∀ t ∈ Icc a b, ∫ s in a..t, m s * ν s ≤ M * I := by
    intro t ht
    calc ∫ s in a..t, m s * ν s ≤ ∫ s in a..t, M * ν s := by
          refine intervalIntegral.integral_mono_on ht.1 (hint (hm.mul hν) t ht)
            (hint (continuousOn_const.mul hν) t ht) fun s hs => ?_
          have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
          exact mul_le_mul_of_nonneg_right (hmax hs') (hν0 s hs')
      _ = M * ∫ s in a..t, ν s := intervalIntegral.integral_const_mul _ _
      _ ≤ M * I := mul_le_mul_of_nonneg_left (hmono hν hν0 t ht) hM0
  set Y := m a + √Q with hY
  have hY0 : 0 ≤ Y := add_nonneg hma0 (Real.sqrt_nonneg _)
  have hYsq : m a ^ 2 + Q ≤ Y ^ 2 := by
    have h1 := Real.sq_sqrt hQ0
    have h2 := mul_nonneg hma0 (Real.sqrt_nonneg Q)
    rw [hY]
    nlinarith only [h1, h2]
  have hall : ∀ t ∈ Icc a b, m t ^ 2 + ∫ s in a..t, D s ≤ Y ^ 2 + 2 * (M * I) := fun t ht => by
    have h1 := h t ht
    have h2 := hmono hq hq0 t ht
    have h3 := hsrc t ht
    linarith
  have hMle : M ≤ Y + 2 * I := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hall t₀ ht₀
    have h2 : 0 ≤ ∫ s in a..t₀, D s := intervalIntegral.integral_nonneg ht₀.1 fun s hs =>
      hD0 s ⟨hs.1, hs.2.trans ht₀.2⟩
    have h3 : Y ≤ M := by linarith
    have h4 : 0 < M := by linarith
    nlinarith only [h1, h2, h3, h4, hlt, hY0, mul_pos h4 (sub_pos.2 hlt),
      mul_nonneg hY0 (sub_nonneg.2 h3)]
  refine ⟨fun t ht => (hmax ht).trans hMle, ?_⟩
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h1 := hall b (right_mem_Icc.2 hab)
  have h2 := sq_nonneg (m b)
  have h3 : M * I ≤ (Y + 2 * I) * I := mul_le_mul_of_nonneg_right hMle hI0
  nlinarith only [h1, h2, h3, mul_nonneg hY0 hI0, sq_nonneg I]

/-! ### The weighted inequality for a fixed cutoff, real-valued -/

variable {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ} {χ : Plane → ℝ}

/-- Cauchy–Schwarz for the localised source term. -/
theorem integral_cutoff_mul_le (hχ : Continuous χ) (hc : HasCompactSupport χ) {f g : Plane → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, χ x ^ 2 * (f x * g x) ≤ √(∫ x, χ x ^ 2 * f x ^ 2) * √(∫ x, χ x ^ 2 * g x ^ 2) := by
  have hmem : ∀ {h : Plane → ℝ}, Continuous h → MemLp (fun x => |χ x| * h x) 2 volume :=
    fun hh => (hχ.abs.mul hh).memLp_of_hasCompactSupport
      (HasCompactSupport.mul_right (hc.comp_left (g := fun t : ℝ => |t|) abs_zero))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure Plane))
    Real.HolderConjugate.two_two (f := fun x => |χ x| * f x) (g := fun x => |χ x| * g x)
    (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (hf0 x))
    (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (hg0 x))
    (by simpa using hmem hf) (by simpa using hmem hg)
  have h1 : ∀ h : Plane → ℝ, ∀ x, (|χ x| * h x) ^ (2 : ℝ) = χ x ^ 2 * h x ^ 2 := fun h x => by
    rw [Real.rpow_two, mul_pow, sq_abs]
  have h2 : ∀ x, |χ x| * f x * (|χ x| * g x) = χ x ^ 2 * (f x * g x) := fun x => by
    rw [← sq_abs (χ x)]
    ring
  simp only [h1, h2] at h
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- `s^β` is continuous on a compact subinterval of `(0, ∞)`. -/
private lemma continuousOn_rpow {a b : ℝ} (ha : 0 < a) (β : ℝ) :
    ContinuousOn (fun s : ℝ => s ^ β) (Icc a b) := fun s hs =>
  (Real.continuousAt_rpow_const s β (Or.inl (ha.trans_le hs.1).ne')).continuousWithinAt

/-- **Localised weighted energy estimate**, real-valued form. -/
theorem cutoff_energy_real (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S)) {β a b : ℝ} (hβ : 0 ≤ β)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < S) :
    let m : ℝ → ℝ := fun s => √(s ^ β * ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2)
    let ν : ℝ → ℝ := fun s => √(s ^ β * ∫ x, χ x ^ 2 * ‖parOp A U (s, x)‖ ^ 2)
    let q : ℝ → ℝ := fun s => β * s ^ (β - 1) * (∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) +
      4 * (s ^ β * ∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2)
    let D : ℝ → ℝ := fun s => s ^ β * ∑ l, ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2
    (∀ t ∈ Icc a b, m t ≤ m a + √(∫ s in a..b, q s) + 2 * ∫ s in a..b, ν s) ∧
      √(∫ s in a..b, D s) ≤ m a + √(∫ s in a..b, q s) + 2 * ∫ s in a..b, ν s := by
  intro m ν q D
  have hIcc : Icc a b ⊆ Ioo 0 S := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hχ2 : ContDiff ℝ ∞ (fun x => χ x ^ 2) := hχ.pow 2
  have hc2 : HasCompactSupport (fun x => χ x ^ 2) := by
    simp only [pow_two]
    exact hc.mul_right (f' := χ)
  have hDc : ∀ l, Continuous fun x => fderiv ℝ χ x (e l) ^ 2 := fun l =>
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hcD : ∀ l, HasCompactSupport fun x => fderiv ℝ χ x (e l) ^ 2 := fun l => by
    simp only [pow_two]
    exact (hc.fderiv_apply ℝ (e l)).mul_right (f' := fun x => fderiv ℝ χ x (e l))
  have hopen := isOpen_slab S
  have hNc : ContinuousOn (parOp A U) (slab S) := (contDiffOn_parOp hopen hA hU).continuousOn
  have hDU : ∀ l, ContinuousOn (covD A (ex l) U) (slab S) := fun l =>
    (contDiffOn_covD hopen hA hU (ex l)).continuousOn
  have hUs : ContDiffOn ℝ ∞ (fun z => ‖U z‖ ^ 2) (slab S) := contDiffOn_normSq hU
  -- continuity in `s`
  have cE : ContinuousOn (fun s => ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) (Icc a b) :=
    (continuousOn_integral_cutoff hχ2.continuous hc2 hUs.continuousOn).mono hIcc
  have cN : ContinuousOn (fun s => ∫ x, χ x ^ 2 * ‖parOp A U (s, x)‖ ^ 2) (Icc a b) :=
    (continuousOn_integral_cutoff (f := fun z => ‖parOp A U z‖ ^ 2) hχ2.continuous hc2
      (hNc.norm.pow 2)).mono hIcc
  have cK : ContinuousOn (fun s => ∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2)
      (Icc a b) := continuousOn_finsetSum _ fun l _ =>
    (continuousOn_integral_cutoff (hDc l) (hcD l) hUs.continuousOn).mono hIcc
  have cD : ContinuousOn (fun s => ∑ l, ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2)
      (Icc a b) := continuousOn_finsetSum _ fun l _ =>
    (continuousOn_integral_cutoff (f := fun z => ‖covD A (ex l) U z‖ ^ 2) hχ2.continuous hc2
      ((hDU l).norm.pow 2)).mono hIcc
  have cE' : ContinuousOn (fun s => ∫ x, χ x ^ 2 * fderiv ℝ (fun z => ‖U z‖ ^ 2) (s, x) es)
      (Icc a b) :=
    (continuousOn_integral_cutoff (f := fun z => fderiv ℝ (fun z => ‖U z‖ ^ 2) z es)
      hχ2.continuous hc2 (contDiffOn_fderiv_apply hopen hUs es).continuousOn).mono hIcc
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs => ha.trans_le hs.1
  -- nonnegativity
  have nE : ∀ s, 0 ≤ ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2 := fun s =>
    integral_nonneg fun x => by positivity
  have nN : ∀ s, 0 ≤ ∫ x, χ x ^ 2 * ‖parOp A U (s, x)‖ ^ 2 := fun s =>
    integral_nonneg fun x => by positivity
  have nK : ∀ s, 0 ≤ ∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2 := fun s =>
    Finset.sum_nonneg fun l _ => integral_nonneg fun x => by positivity
  have nD : ∀ s, 0 ≤ ∑ l, ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2 := fun s =>
    Finset.sum_nonneg fun l _ => integral_nonneg fun x => by positivity
  have hm : ContinuousOn m (Icc a b) := ((continuousOn_rpow ha β).mul cE).sqrt
  have hν : ContinuousOn ν (Icc a b) := ((continuousOn_rpow ha β).mul cN).sqrt
  have hD : ContinuousOn D (Icc a b) := (continuousOn_rpow ha β).mul cD
  have hq : ContinuousOn q (Icc a b) :=
    ((continuousOn_const.mul (continuousOn_rpow ha (β - 1))).mul cE).add
      (continuousOn_const.mul ((continuousOn_rpow ha β).mul cK))
  have msq : ∀ s ∈ Icc a b, m s ^ 2 = s ^ β * ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2 := fun s hs =>
    Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (hpos s hs).le _) (nE s))
  -- the derivative of `m²`
  set W' : ℝ → ℝ := fun s => β * s ^ (β - 1) * (∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) +
    s ^ β * ∫ x, χ x ^ 2 * fderiv ℝ (fun z => ‖U z‖ ^ 2) (s, x) es with hW'
  have hW'c : ContinuousOn W' (Icc a b) :=
    ((continuousOn_const.mul (continuousOn_rpow ha (β - 1))).mul cE).add
      ((continuousOn_rpow ha β).mul cE')
  have hder : ∀ s ∈ Icc a b,
      HasDerivAt (fun s => s ^ β * ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) (W' s) s := fun s hs =>
    (Real.hasDerivAt_rpow_const (Or.inl (hpos s hs).ne')).mul
      (hasDerivAt_integral_cutoff hχ2.continuous hc2 hUs (hIcc hs))
  have hW'le : ∀ s ∈ Icc a b, W' s ≤ q s - D s + 2 * (m s * ν s) := by
    intro s hs
    have h1 := integral_cutoff_deriv_le hχ hc hA hU (hIcc hs)
    have h2 := integral_cutoff_mul_le hχ.continuous hc
      (f := fun x => ‖U (s, x)‖) (g := fun x => ‖parOp A U (s, x)‖)
      (continuous_slice_of_continuousOn_slab hU.continuousOn (hIcc hs)).norm
      (continuous_slice_of_continuousOn_slab hNc (hIcc hs)).norm
      (fun x => norm_nonneg _) (fun x => norm_nonneg _)
    have hs0 : 0 ≤ s ^ β := Real.rpow_nonneg (hpos s hs).le _
    have h3 : m s * ν s = s ^ β * (√(∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) *
        √(∫ x, χ x ^ 2 * ‖parOp A U (s, x)‖ ^ 2)) := by
      simp only [m, ν]
      rw [Real.sqrt_mul hs0, Real.sqrt_mul hs0]
      linear_combination (√(∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) *
        √(∫ x, χ x ^ 2 * ‖parOp A U (s, x)‖ ^ 2)) * Real.mul_self_sqrt hs0
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left (sub_le_sub_right
      (mul_le_mul_of_nonneg_left h2 zero_le_two) _) _)) hs0
    rw [h3]
    simp only [hW', q, D]
    linarith
  refine absorb_source hab hm hν hq (fun t _ => Real.sqrt_nonneg _)
    (fun t _ => Real.sqrt_nonneg _) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · have h1 := Real.rpow_nonneg (hpos t ht).le β
    have h2 := Real.rpow_nonneg (hpos t ht).le (β - 1)
    have h3 := nE t
    have h4 := nK t
    simp only [q]
    positivity
  · exact mul_nonneg (Real.rpow_nonneg (hpos t ht).le _) (nD t)
  · have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → IntervalIntegrable f volume a t :=
      fun hf => (hf.mono ((uIcc_of_le ht.1).trans_subset hsub)).intervalIntegrable
    have h1 : ∫ s in a..t, W' s = m t ^ 2 - m a ^ 2 := by
      rw [msq t ht, msq a (left_mem_Icc.2 hab)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hder s (hsub ?_))
        (hint hW'c)
      rwa [uIcc_of_le ht.1] at hs
    have h2 : ∫ s in a..t, W' s ≤ ∫ s in a..t, (q s - D s + 2 * (m s * ν s)) :=
      intervalIntegral.integral_mono_on ht.1 (hint hW'c)
        (hint ((hq.sub hD).add (continuousOn_const.mul (hm.mul hν))))
        fun s hs => hW'le s (hsub hs)
    have h3 : ∫ s in a..t, (q s - D s + 2 * (m s * ν s)) =
        (∫ s in a..t, q s) - (∫ s in a..t, D s) + 2 * ∫ s in a..t, m s * ν s := by
      have hmν : IntervalIntegrable (fun s => 2 * (m s * ν s)) volume a t :=
        (hint (hm.mul hν)).const_mul 2
      rw [intervalIntegral.integral_add ((hint hq).sub (hint hD)) hmν, intervalIntegral.integral_sub (hint hq) (hint hD),
        intervalIntegral.integral_const_mul]
    linarith

end Magnetic
