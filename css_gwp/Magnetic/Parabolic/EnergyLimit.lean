module

public import css_gwp.Magnetic.Parabolic.EnergyIntegrated
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Limiting arguments for the parabolic energy estimates

The localised energy inequality `cutoff_energy_real` rewritten with `ℝ≥0∞`-valued norms
(`cutoff_energy_norm`), and the tools used to remove the spatial cutoff and to let the initial
time tend to zero.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-! ### Translation into norms -/

/-- `‖χ g‖₂² = ∫ χ² |g|²` for `χ`, `g` continuous and `χ` compactly supported. -/
theorem eLpNorm_cutoff_sq {χ : Plane → ℝ} {g : Plane → ℂ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hg : Continuous g) :
    eLpNorm (fun x => χ x • g x) 2 volume ^ 2 =
      ENNReal.ofReal (∫ x, χ x ^ 2 * ‖g x‖ ^ 2) := by
  have h : ∀ x, ‖χ x • g x‖ ^ 2 = χ x ^ 2 * ‖g x‖ ^ 2 := fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hi : Integrable (fun x => χ x ^ 2 * ‖g x‖ ^ 2) volume := by
    refine ((hχ.pow 2).mul (hg.norm.pow 2)).integrable_of_hasCompactSupport ?_
    have : HasCompactSupport (fun x => χ x ^ 2) := by
      simp only [pow_two]
      exact hc.mul_right (f' := χ)
    exact this.mul_right
  rw [eLpNorm_two_sq (f := fun x => χ x • g x) (hχ.smul hg).aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [← h x, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `√(s^{2γ} ∫ χ²|g|²)` is `s^γ ‖χ g‖₂`. -/
theorem ofReal_sqrt_cutoff {χ : Plane → ℝ} {g : Plane → ℂ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hg : Continuous g) {s γ : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (√(s ^ (2 * γ) * ∫ x, χ x ^ 2 * ‖g x‖ ^ 2)) =
      ENNReal.ofReal (s ^ γ) * eLpNorm (fun x => χ x • g x) 2 volume := by
  have h0 : 0 ≤ ∫ x, χ x ^ 2 * ‖g x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hw : s ^ (2 * γ) = (s ^ γ) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hs.le, Real.rpow_two]
  have hsq := eLpNorm_cutoff_sq hχ hc hg
  have h1 : eLpNorm (fun x => χ x • g x) 2 volume =
      ENNReal.ofReal (√(∫ x, χ x ^ 2 * ‖g x‖ ^ 2)) := by
    have h2 : eLpNorm (fun x => χ x • g x) 2 volume ^ 2 =
        ENNReal.ofReal (√(∫ x, χ x ^ 2 * ‖g x‖ ^ 2)) ^ 2 := by
      rw [hsq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0]
    refine le_antisymm ?_ ?_
    · exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2.le
    · exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2.ge
  rw [h1, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), hw, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.rpow_nonneg hs.le _)]

/-- The integral over `[a, b]` of a continuous nonnegative function as a lower integral. -/
theorem ofReal_intervalIntegral_eq_lintegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ s ∈ Icc a b, 0 ≤ f s) :
    ENNReal.ofReal (∫ s in a..b, f s) = ∫⁻ s in Ioo a b, ENNReal.ofReal (f s) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc h0),
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- `ofReal √r = (ofReal r)^{1/2}`. -/
theorem ofReal_sqrt_eq_rpow {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (√r) = ENNReal.ofReal r ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hr (by norm_num)]

/-! ### The localised estimate in norm form -/

/-- **Localised weighted energy estimate**, in norm form. -/
theorem cutoff_energy_norm {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ} {χ : Plane → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    {e₀ : ℝ} (hD : ∀ j x, |fderiv ℝ χ x (e j)| ≤ e₀)
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S)) {γ a b : ℝ} (hγ : 0 ≤ γ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < S) :
    let X : ℝ≥0∞ :=
      (ENNReal.ofReal (2 * γ) * (∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ - 1)) *
          eLpNorm (fun x => U (s, x)) 2 volume ^ 2) +
        ENNReal.ofReal (8 * e₀ ^ 2) * ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
          eLpNorm (fun x => U (s, x)) 2 volume ^ 2) ^ (1 / 2 : ℝ) +
      2 * ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ γ) *
          eLpNorm (fun x => parOp A U (s, x)) 2 volume
    let B : ℝ≥0∞ := ENNReal.ofReal (a ^ γ) * eLpNorm (fun x => χ x • U (a, x)) 2 volume + X
    (∀ t ∈ Icc a b,
      ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => χ x • U (t, x)) 2 volume ≤ B) ∧
    ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
      ∑ l, eLpNorm (fun x => χ x • covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ B ^ 2 := by
  intro X B
  have key := cutoff_energy_real hχ hc hA hU (β := 2 * γ) (by positivity) ha hab hb
  dsimp only at key
  obtain ⟨km, kD⟩ := key
  have hopen := isOpen_slab S
  have hIcc : Icc a b ⊆ Ioo 0 S := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs => ha.trans_le hs.1
  have hUc : ContinuousOn U (slab S) := hU.continuousOn
  have hNc : ContinuousOn (parOp A U) (slab S) := (contDiffOn_parOp hopen hA hU).continuousOn
  have hDc : ∀ l, ContinuousOn (covD A (ex l) U) (slab S) := fun l =>
    (contDiffOn_covD hopen hA hU (ex l)).continuousOn
  have hχc := hχ.continuous
  have hsl : ∀ {f : HPlane → ℂ}, ContinuousOn f (slab S) → ∀ s ∈ Icc a b,
      Continuous fun x => f (s, x) := fun hf s hs =>
    continuous_slice_of_continuousOn_slab hf (hIcc hs)
  -- continuity in `s`
  have hχ2 : Continuous fun x => χ x ^ 2 := hχc.pow 2
  have hc2 : HasCompactSupport (fun x => χ x ^ 2) := by
    simp only [pow_two]
    exact hc.mul_right (f' := χ)
  have hd2 : ∀ l, Continuous fun x => fderiv ℝ χ x (e l) ^ 2 := fun l =>
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hcd2 : ∀ l, HasCompactSupport fun x => fderiv ℝ χ x (e l) ^ 2 := fun l => by
    simp only [pow_two]
    exact (hc.fderiv_apply ℝ (e l)).mul_right (f' := fun x => fderiv ℝ χ x (e l))
  have cpow : ∀ β : ℝ, ContinuousOn (fun s : ℝ => s ^ β) (Icc a b) := fun β s hs =>
    (Real.continuousAt_rpow_const s β (Or.inl (hpos s hs).ne')).continuousWithinAt
  have cE : ContinuousOn (fun s => ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) (Icc a b) :=
    (continuousOn_integral_cutoff (f := fun z => ‖U z‖ ^ 2) hχ2 hc2 (hUc.norm.pow 2)).mono hIcc
  have cN : ContinuousOn (fun s => ∫ x, χ x ^ 2 * ‖parOp A U (s, x)‖ ^ 2) (Icc a b) :=
    (continuousOn_integral_cutoff (f := fun z => ‖parOp A U z‖ ^ 2) hχ2 hc2
      (hNc.norm.pow 2)).mono hIcc
  have cK : ContinuousOn (fun s => ∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2)
      (Icc a b) := continuousOn_finsetSum _ fun l _ =>
    (continuousOn_integral_cutoff (f := fun z => ‖U z‖ ^ 2) (hd2 l) (hcd2 l)
      (hUc.norm.pow 2)).mono hIcc
  have cD : ContinuousOn (fun s => ∑ l, ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2)
      (Icc a b) := continuousOn_finsetSum _ fun l _ =>
    (continuousOn_integral_cutoff (f := fun z => ‖covD A (ex l) U z‖ ^ 2) hχ2 hc2
      ((hDc l).norm.pow 2)).mono hIcc
  have nE : ∀ s, 0 ≤ ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2 := fun s =>
    integral_nonneg fun x => by positivity
  have nK : ∀ s, 0 ≤ ∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2 := fun s =>
    Finset.sum_nonneg fun l _ => integral_nonneg fun x => by positivity
  -- the error term is controlled by `‖U(s)‖₂²`
  have hK : ∀ s ∈ Icc a b, ENNReal.ofReal (∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2)
      ≤ ENNReal.ofReal (2 * e₀ ^ 2) * eLpNorm (fun x => U (s, x)) 2 volume ^ 2 := by
    intro s hs
    have hl : ∀ l, ENNReal.ofReal (∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2)
        ≤ ENNReal.ofReal (e₀ ^ 2) * eLpNorm (fun x => U (s, x)) 2 volume ^ 2 := by
      intro l
      have hcd : HasCompactSupport fun x => fderiv ℝ χ x (e l) := hc.fderiv_apply ℝ (e l)
      have hdc : Continuous fun x => fderiv ℝ χ x (e l) :=
        (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
      rw [← eLpNorm_cutoff_sq hdc hcd (hsl hUc s hs),
        eLpNorm_two_sq (f := fun x => fderiv ℝ χ x (e l) • U (s, x))
          (hdc.smul (hsl hUc s hs)).aestronglyMeasurable,
        eLpNorm_two_sq (hsl hUc s hs).aestronglyMeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs]
      gcongr ENNReal.ofReal ?_ * _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD l x) 2
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => integral_nonneg fun x => by positivity,
      Fin.sum_univ_two]
    refine (add_le_add (hl 0) (hl 1)).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    ring
  have hE : ∀ s ∈ Icc a b, ENNReal.ofReal (∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) ≤
      eLpNorm (fun x => U (s, x)) 2 volume ^ 2 := by
    intro s hs
    rw [← eLpNorm_cutoff_sq hχc hc (hsl hUc s hs)]
    gcongr
    refine eLpNorm_mono_ae (hχc.smul (hsl hUc s hs)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (h0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  -- the right-hand side
  set m : ℝ → ℝ := fun s => √(s ^ (2 * γ) * ∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) with hm
  set ν : ℝ → ℝ := fun s => √(s ^ (2 * γ) * ∫ x, χ x ^ 2 * ‖parOp A U (s, x)‖ ^ 2) with hν
  set q : ℝ → ℝ := fun s => 2 * γ * s ^ (2 * γ - 1) * (∫ x, χ x ^ 2 * ‖U (s, x)‖ ^ 2) +
    4 * (s ^ (2 * γ) * ∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2) with hq
  have cq : ContinuousOn q (Icc a b) :=
    ((continuousOn_const.mul (cpow _)).mul cE).add (continuousOn_const.mul ((cpow _).mul cK))
  have cν : ContinuousOn ν (Icc a b) := ((cpow _).mul cN).sqrt
  have hq0 : ∀ s ∈ Icc a b, 0 ≤ q s := fun s hs => by
    have := hpos s hs
    have := nE s
    have := nK s
    simp only [hq]
    positivity
  have hν0 : ∀ s ∈ Icc a b, 0 ≤ ν s := fun s _ => Real.sqrt_nonneg _
  have hQ0 : 0 ≤ ∫ s in a..b, q s := intervalIntegral.integral_nonneg hab hq0
  have hI0 : 0 ≤ ∫ s in a..b, ν s := intervalIntegral.integral_nonneg hab hν0
  have hmeas : AEMeasurable (fun s => ENNReal.ofReal (2 * γ) * (ENNReal.ofReal (s ^ (2 * γ - 1)) *
      eLpNorm (fun x => U (s, x)) 2 volume ^ 2)) (volume.restrict (Ioo a b)) := by
    have hsub : Ioo a b ⊆ Ioo 0 S := Ioo_subset_Icc_self.trans hIcc
    refine AEMeasurable.const_mul (AEMeasurable.mul ?_ ?_) _
    · exact (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    · exact ((aemeasurable_sliceNorm hUc 2).mono_set hsub).pow_const 2
  have hQ : ENNReal.ofReal (∫ s in a..b, q s) ≤
      ENNReal.ofReal (2 * γ) * (∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ - 1)) *
          eLpNorm (fun x => U (s, x)) 2 volume ^ 2) +
        ENNReal.ofReal (8 * e₀ ^ 2) * ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
          eLpNorm (fun x => U (s, x)) 2 volume ^ 2 := by
    rw [ofReal_intervalIntegral_eq_lintegral hab cq hq0,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hmeas]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
    have hs' := Ioo_subset_Icc_self hs
    have hs0 := hpos s hs'
    have e8 : ENNReal.ofReal (8 * e₀ ^ 2) = 4 * ENNReal.ofReal (2 * e₀ ^ 2) := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have n1 : 0 ≤ 2 * γ * s ^ (2 * γ - 1) := by positivity
    have n2 : 0 ≤ s ^ (2 * γ) := by positivity
    simp only [hq]
    rw [ENNReal.ofReal_add (mul_nonneg n1 (nE s))
        (mul_nonneg (by norm_num) (mul_nonneg n2 (nK s))),
      ENNReal.ofReal_mul n1, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * γ),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_mul n2,
      ENNReal.ofReal_ofNat, e8]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      gcongr
      exact hE s hs'
    · refine (mul_le_mul_right (mul_le_mul_right (hK s hs') _) _).trans_eq ?_
      ring
  have hI : ENNReal.ofReal (∫ s in a..b, ν s) ≤ ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ γ) *
      eLpNorm (fun x => parOp A U (s, x)) 2 volume := by
    rw [ofReal_intervalIntegral_eq_lintegral hab cν hν0]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
    have hs' := Ioo_subset_Icc_self hs
    simp only [hν]
    rw [ofReal_sqrt_cutoff hχc hc (hsl hNc s hs') (hpos s hs')]
    gcongr
    refine eLpNorm_mono_ae (hχc.smul (hsl hNc s hs')).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (h0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  have hRHS : ENNReal.ofReal (m a + √(∫ s in a..b, q s) + 2 * ∫ s in a..b, ν s) ≤ B := by
    have haa : a ∈ Icc a b := left_mem_Icc.2 hab
    have hma : 0 ≤ m a := Real.sqrt_nonneg _
    rw [ENNReal.ofReal_add (add_nonneg hma (Real.sqrt_nonneg _)) (mul_nonneg zero_le_two hI0),
      ENNReal.ofReal_add hma (Real.sqrt_nonneg _), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ofReal_sqrt_eq_rpow hQ0]
    simp only [B, X, hm, ← add_assoc]
    rw [ofReal_sqrt_cutoff hχc hc (hsl hUc a haa) (hpos a haa)]
    gcongr
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [← ofReal_sqrt_cutoff hχc hc (hsl hUc t ht) (hpos t ht)]
    exact (ENNReal.ofReal_le_ofReal (km t ht)).trans hRHS
  · set D : ℝ → ℝ := fun s => s ^ (2 * γ) * ∑ l, ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2
      with hDdef
    have cDD : ContinuousOn D (Icc a b) := (cpow _).mul cD
    have hD0 : ∀ s ∈ Icc a b, 0 ≤ D s := fun s hs => by
      have := hpos s hs
      have : 0 ≤ ∑ l, ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2 :=
        Finset.sum_nonneg fun l _ => integral_nonneg fun x => by positivity
      simp only [hDdef]
      positivity
    have e1 : ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
        ∑ l, eLpNorm (fun x => χ x • covD A (ex l) U (s, x)) 2 volume ^ 2 =
        ENNReal.ofReal (∫ s in a..b, D s) := by
      rw [ofReal_intervalIntegral_eq_lintegral hab cDD hD0]
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
      have hs' := Ioo_subset_Icc_self hs
      have hs0 := hpos s hs'
      simp only [hDdef]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s ^ (2 * γ)),
        ENNReal.ofReal_sum_of_nonneg fun l _ => integral_nonneg fun x => by positivity]
      congr 1
      exact Finset.sum_congr rfl fun l _ => eLpNorm_cutoff_sq hχc hc (hsl (hDc l) s hs')
    have hQD : 0 ≤ ∫ s in a..b, D s := intervalIntegral.integral_nonneg hab hD0
    have h2 : ENNReal.ofReal (∫ s in a..b, D s) = ENNReal.ofReal (√(∫ s in a..b, D s)) ^ 2 := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hQD]
    rw [e1, h2]
    gcongr
    exact (ENNReal.ofReal_le_ofReal kD).trans hRHS

/-! ### Removing the spatial cutoff -/

/-- Fatou: `‖g‖₂ ≤ liminf ‖χ_n g‖₂` if `χ_n → 1` pointwise. -/
theorem eLpNorm_le_liminf_cutoff {χ : ℕ → Plane → ℝ} (hχ : ∀ n, Continuous (χ n))
    (h1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) {g : Plane → ℂ} (hg : Continuous g) :
    eLpNorm g 2 volume ≤ liminf (fun n => eLpNorm (fun x => χ n x • g x) 2 volume) atTop := by
  refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => ((hχ n).smul hg).aestronglyMeasurable) g
    hg.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa using (h1 x).smul_const (g x)

/-- Fatou for the sum of the squares of two `L²` norms. -/
theorem sum_eLpNorm_sq_le_liminf_cutoff {χ : ℕ → Plane → ℝ} (hχ : ∀ n, Continuous (χ n))
    (h1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) {g : Fin 2 → Plane → ℂ}
    (hg : ∀ l, Continuous (g l)) :
    ∑ l, eLpNorm (g l) 2 volume ^ 2 ≤
      liminf (fun n => ∑ l, eLpNorm (fun x => χ n x • g l x) 2 volume ^ 2) atTop := by
  have hm : ∀ (f : Fin 2 → Plane → ℂ), (∀ l, Continuous (f l)) →
      ∑ l, eLpNorm (f l) 2 volume ^ 2 = ∫⁻ x, ∑ l, ‖f l x‖ₑ ^ 2 := fun f hf => by
    rw [lintegral_finsetSum' _ fun l _ => ((hf l).eNorm.measurable.pow_const 2).aemeasurable]
    exact Finset.sum_congr rfl fun l _ => eLpNorm_two_sq (hf l).aestronglyMeasurable
  have hn : ∀ n l, Continuous fun x => χ n x • g l x := fun n l => (hχ n).smul (hg l)
  rw [hm g hg]
  simp only [hm _ (hn _)]
  refine le_trans (lintegral_mono fun x => ?_)
    (lintegral_liminf_le fun n => Finset.measurable_fun_sum _ fun l _ =>
      ((hn n l).eNorm.measurable.pow_const 2))
  refine le_of_eq (Tendsto.liminf_eq ?_).symm
  refine tendsto_finsetSum _ fun l _ => ?_
  have h : Tendsto (fun n => χ n x • g l x) atTop (𝓝 (g l x)) := by
    simpa using (h1 x).smul_const (g l x)
  exact ((ENNReal.continuous_pow 2).tendsto _).comp h.eNorm

/-- Remove the cutoff from a bound on a single time slice. -/
theorem weight_eLpNorm_le_of_cutoff {χ : ℕ → Plane → ℝ} (hχ : ∀ n, Continuous (χ n))
    (h1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) {g : Plane → ℂ} (hg : Continuous g)
    {w B : ℝ≥0∞} (hw : w ≠ ⊤) {Bn : ℕ → ℝ≥0∞} (hB : Tendsto Bn atTop (𝓝 B))
    (h : ∀ n, w * eLpNorm (fun x => χ n x • g x) 2 volume ≤ Bn n) :
    w * eLpNorm g 2 volume ≤ B := by
  refine (mul_le_mul_right (eLpNorm_le_liminf_cutoff hχ h1 hg) w).trans ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top hw, ← hB.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall h)

/-- Remove the cutoff from a bound on the dissipation. -/
theorem lintegral_dissipation_le_of_cutoff {χ : ℕ → Plane → ℝ} (hχ : ∀ n, Continuous (χ n))
    (h1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) {S : ℝ} {g : Fin 2 → HPlane → ℂ}
    (hg : ∀ l, ContinuousOn (g l) (slab S)) {I : Set ℝ} (hI : MeasurableSet I) (hIS : I ⊆ Ioo 0 S)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hwtop : ∀ s, w s ≠ ⊤) {B : ℝ≥0∞} {Bn : ℕ → ℝ≥0∞}
    (hB : Tendsto Bn atTop (𝓝 B))
    (h : ∀ n, ∫⁻ s in I, w s * ∑ l, eLpNorm (fun x => χ n x • g l (s, x)) 2 volume ^ 2 ≤ Bn n) :
    ∫⁻ s in I, w s * ∑ l, eLpNorm (fun x => g l (s, x)) 2 volume ^ 2 ≤ B := by
  set F : ℕ → ℝ → ℝ≥0∞ := fun n s =>
    w s * ∑ l, eLpNorm (fun x => χ n x • g l (s, x)) 2 volume ^ 2 with hF
  have hFm : ∀ n, AEMeasurable (F n) (volume.restrict I) := by
    intro n
    refine hw.aemeasurable.mul (Finset.aemeasurable_fun_sum _ fun l _ => ?_)
    have hc : ContinuousOn (fun z : HPlane => χ n z.2 • g l z) (slab S) :=
      ((hχ n).comp continuous_snd).continuousOn.smul (hg l)
    exact ((aemeasurable_sliceNorm hc 2).mono_set hIS).pow_const 2
  have hle : ∀ s ∈ I, w s * ∑ l, eLpNorm (fun x => g l (s, x)) 2 volume ^ 2 ≤
      liminf (fun n => F n s) atTop := by
    intro s hs
    simp only [hF]
    rw [ENNReal.liminf_const_mul_of_ne_top (hwtop s)]
    refine mul_le_mul_right ?_ _
    exact sum_eLpNorm_sq_le_liminf_cutoff hχ h1 fun l =>
      continuous_slice_of_continuousOn_slab (hg l) (hIS hs)
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem hI hle)).trans ?_
  refine (lintegral_liminf_le' hFm).trans ?_
  rw [← hB.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall h)

/-! ### Exhausting the time interval and choosing good initial times -/

/-- A bound on all compact subintervals gives a bound on `(0, S)`. -/
theorem lintegral_Ioo_le_of_forall {S : ℝ} {g : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ a b, 0 < a → a ≤ b → b < S → ∫⁻ s in Ioo a b, g s ≤ B) :
    ∫⁻ s in Ioo 0 S, g s ≤ B := by
  rcases le_or_gt S 0 with hS | hS
  · simp [Ioo_eq_empty (not_lt.2 hS)]
  set u : ℕ → ℝ := fun k => S / (k + 3) with hu
  have hu0 : ∀ k, 0 < u k := fun k => div_pos hS (by positivity)
  have hanti : Antitone u := fun i j hij => by
    simp only [hu]
    gcongr
  have hlim : Tendsto u atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
    exact this.const_div_atTop S
  have hmono : Monotone fun k => Ioo (u k) (S - u k) := fun i j hij =>
    Ioo_subset_Ioo (hanti hij) (by linarith [hanti hij])
  have hU : ⋃ k, Ioo (u k) (S - u k) = Ioo 0 S := by
    refine Subset.antisymm (iUnion_subset fun k => ?_) fun s hs => ?_
    · exact Ioo_subset_Ioo (hu0 k).le (by linarith [hu0 k])
    · have h1 := hlim.eventually_lt_const (lt_min hs.1 (sub_pos.2 hs.2))
      obtain ⟨k, hk⟩ := h1.exists
      rw [lt_min_iff] at hk
      exact mem_iUnion.2 ⟨k, hk.1, by linarith [hk.2]⟩
  rw [← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun k => h _ _ (hu0 k) ?_ (by linarith [hu0 k])
  have : u k ≤ S / 3 := by
    simp only [hu]
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  linarith

/-- If `∫₀^S s^{2γ-1} f(s)² ds < ∞` then `s^γ f(s)` is arbitrarily small at some times
arbitrarily close to `0`. -/
theorem exists_time_weight_lt {S γ : ℝ} {f : ℝ → ℝ≥0∞}
    (hfin : ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (2 * γ - 1)) * f s ^ 2 ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) (hδS : δ ≤ S) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ a ∈ Ioo 0 δ, ENNReal.ofReal (a ^ γ) * f a < ε := by
  by_contra! hc
  apply hfin
  have hinv : ∫⁻ s in Ioo 0 δ, ENNReal.ofReal s⁻¹ = ⊤ := by
    by_contra hne
    have hi : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo 0 δ) := by
      refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => Real.rpow_nonneg hs.1.le _)]
      simp only [Real.rpow_neg_one]
      exact Ne.lt_top hne
    exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).1 hi) (lt_irrefl _)
  have hle : ε ^ 2 * ∫⁻ s in Ioo 0 δ, ENNReal.ofReal s⁻¹ ≤
      ∫⁻ s in Ioo 0 δ, ENNReal.ofReal (s ^ (2 * γ - 1)) * f s ^ 2 := by
    refine (lintegral_const_mul_le _ _).trans
      (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_))
    have hs0 : 0 < s := hs.1
    have e : ENNReal.ofReal (s ^ (2 * γ - 1)) =
        ENNReal.ofReal (s ^ γ) ^ 2 * ENNReal.ofReal s⁻¹ := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs0.le _),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_two, ← Real.rpow_mul hs0.le,
        ← Real.rpow_neg_one, ← Real.rpow_add hs0]
      ring_nf
    calc ε ^ 2 * ENNReal.ofReal s⁻¹
        ≤ (ENNReal.ofReal (s ^ γ) * f s) ^ 2 * ENNReal.ofReal s⁻¹ := by
          gcongr
          exact hc s hs
      _ = ENNReal.ofReal (s ^ (2 * γ - 1)) * f s ^ 2 := by rw [e]; ring
  rw [hinv, ENNReal.mul_top (pow_ne_zero _ hε), top_le_iff] at hle
  exact eq_top_iff.2 (hle ▸ lintegral_mono_set (Ioo_subset_Ioo le_rfl hδS))

end Magnetic
