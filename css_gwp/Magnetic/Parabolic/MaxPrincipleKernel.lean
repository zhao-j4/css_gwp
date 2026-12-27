module

public import css_gwp.Magnetic.Heat.HeatKernel
import css_gwp.Magnetic.ParabolicBochner
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary facts for the parabolic maximum principle

* `exists_heatKernel_le_exp`: Gaussian bounds by any exponential `e^{-c|y|}`, uniformly for times
  in a compact subset of `(0, ∞)`;
* `exists_spaceCutoff`: smooth spatial cutoffs with derivatives of size `O(1/n)`;
* `le_add_of_forall_testFn`: a continuous function `f` with `f' ≤ K`, tested against smooth
  functions with values in `[0, 1]`, satisfies `f b ≤ f a + K`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace Magnetic

open Heat

/-! ### Gaussian bounds by exponentials -/

private lemma heatKernel_sub_le_exp {α β c t : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (h1 : α ≤ t)
    (h2 : t ≤ β) (x y : Plane) :
    heatKernel t (x - y) ≤ α⁻¹ * Real.exp (c * ‖x‖ + c ^ 2 * β) * Real.exp (-c * ‖y‖) := by
  have ht : 0 < t := hα.trans_le h1
  have hz : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hexp : -(‖x - y‖ ^ 2) / (4 * t) ≤ c * ‖x‖ + c ^ 2 * β + -c * ‖y‖ := by
    have h3 : c * ‖x - y‖ ≤ ‖x - y‖ ^ 2 / (4 * t) + c ^ 2 * t := by
      have : ‖x - y‖ ^ 2 / (4 * t) + c ^ 2 * t - c * ‖x - y‖ =
          (‖x - y‖ - 2 * c * t) ^ 2 / (4 * t) := by field_simp; ring
      have h4 : 0 ≤ (‖x - y‖ - 2 * c * t) ^ 2 / (4 * t) := by positivity
      linarith
    have h5 : c ^ 2 * t ≤ c ^ 2 * β := by gcongr
    have h6 : c * ‖y‖ ≤ c * (‖x‖ + ‖x - y‖) := by gcongr
    rw [neg_div]
    linarith
  have hπ : (4 * Real.pi * t)⁻¹ ≤ α⁻¹ := by
    refine inv_anti₀ hα (h1.trans ?_)
    nlinarith [Real.two_le_pi]
  rw [heatKernel, mul_assoc α⁻¹, ← Real.exp_add]
  exact mul_le_mul hπ (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (inv_nonneg.2 hα.le)

/-- `G_t(x - y)` and `∂_j G_t(x - y)` are bounded by `C e^{-c|y|}`, for any `c`, uniformly for `t`
in a compact subset of `(0, ∞)`. -/
theorem exists_heatKernel_le_exp {α β c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (x : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc α β, ∀ y,
      heatKernel t (x - y) ≤ C * Real.exp (-c * ‖y‖) ∧
      ∀ j, |dHeatKernel j t (x - y)| ≤ C * Real.exp (-c * ‖y‖) := by
  set C₁ := α⁻¹ * Real.exp (c * ‖x‖ + c ^ 2 * β)
  set C₂ := α⁻¹ * Real.exp (c * ‖x‖ + c ^ 2 * (2 * β))
  refine ⟨max C₁ (2 * (√α)⁻¹ * C₂), le_max_of_le_left (by positivity), fun t ht y => ⟨?_, fun j => ?_⟩⟩
  · refine (heatKernel_sub_le_exp hα hc ht.1 ht.2 x y).trans ?_
    gcongr
    exact le_max_left _ _
  · have h0 : 0 < t := hα.trans_le ht.1
    calc |dHeatKernel j t (x - y)| ≤ 2 * (√t)⁻¹ * heatKernel (2 * t) (x - y) :=
          abs_dHeatKernel_le h0 j _
      _ ≤ 2 * (√α)⁻¹ * (C₂ * Real.exp (-c * ‖y‖)) := by
          gcongr
          · exact heatKernel_nonneg (by positivity) _
          · exact ht.1
          · exact heatKernel_sub_le_exp hα hc (by linarith [ht.1]) (by linarith [ht.2]) x y
      _ = 2 * (√α)⁻¹ * C₂ * Real.exp (-c * ‖y‖) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- `G_{t}(z) ≤ (s/t) G_s(z)` for `0 < t ≤ s`. -/
theorem heatKernel_le_mul {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (z : Plane) :
    heatKernel t z ≤ s / t * heatKernel s z := by
  have hs : 0 < s := ht.trans_le hts
  have h1 : s / t * heatKernel s z = (4 * Real.pi * t)⁻¹ * Real.exp (-(‖z‖ ^ 2) / (4 * s)) := by
    rw [heatKernel]; field_simp
  rw [h1, heatKernel]
  gcongr (4 * Real.pi * t)⁻¹ * ?_
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

/-! ### Spatial cutoffs -/

/-- Smooth cutoffs `χ_n` with `χ_n = 1` on `|x| ≤ n + 1` and derivatives of size `O(1/n)`. -/
theorem exists_spaceCutoff : ∃ (χ : ℕ → Plane → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ n,
    ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ (∀ x, 0 ≤ χ n x) ∧ (∀ x, χ n x ≤ 1) ∧
    (∀ x, ‖x‖ ≤ (n : ℝ) + 1 → χ n x = 1) ∧
    (∀ j x, |fderiv ℝ (χ n) x (e j)| ≤ C / ((n : ℝ) + 1)) ∧
    ∀ j x, |fderiv ℝ (fun y => fderiv ℝ (χ n) y (e j)) x (e j)| ≤ C / ((n : ℝ) + 1) := by
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hb2 : ContDiff ℝ 2 b := by exact_mod_cast contDiff_infty.1 hb 2
  have hb' : ∀ j, ContDiff ℝ 1 fun y => fderiv ℝ b y (e j) := fun j =>
    (hb2.fderiv_right one_add_one_eq_two.le).clm_apply contDiff_const
  have hcb : HasCompactSupport b := b.hasCompactSupport
  have h1 : ∀ j, ∃ C, ∀ y, ‖fderiv ℝ b y (e j)‖ ≤ C := fun j =>
    (hb' j).continuous.bounded_above_of_compact_support (hcb.fderiv_apply ℝ (e j))
  have h2 : ∀ j, ∃ C, ∀ y, ‖fderiv ℝ (fun y => fderiv ℝ b y (e j)) y (e j)‖ ≤ C := fun j =>
    (((hb' j).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).bounded_above_of_compact_support
        ((hcb.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e j))
  choose C₁ hC₁ using h1
  choose C₂ hC₂ using h2
  set C := ∑ j, |C₁ j| + ∑ j, |C₂ j| with hC
  have hC1 : ∀ j, C₁ j ≤ C := fun j => (le_abs_self _).trans <|
    (Finset.single_le_sum (f := fun j => |C₁ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _))
  have hC2 : ∀ j, C₂ j ≤ C := fun j => (le_abs_self _).trans <|
    (Finset.single_le_sum (f := fun j => |C₂ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg _))
  have hC0 : 0 ≤ C := by positivity
  refine ⟨fun n x => b (((n : ℝ) + 1)⁻¹ • x), C, hC0, fun n => ?_⟩
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set r := ((n : ℝ) + 1)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 h0
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hscale : ∀ f : Plane → ℝ, ContDiff ℝ 1 f → ∀ j x,
      fderiv ℝ (fun y => f (r • y)) x (e j) = r * fderiv ℝ f (r • x) (e j) := by
    intro f hf j x
    have hin : HasFDerivAt (fun y : Plane => r • y) (r • ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r
    have := ((hf.differentiable one_ne_zero) (r • x)).hasFDerivAt.comp x hin
    rw [show (fun y => f (r • y)) = f ∘ fun y => r • y from rfl, this.fderiv]
    simp
  have hd1 : ∀ j x, fderiv ℝ (fun y => b (r • y)) x (e j) = r * fderiv ℝ b (r • x) (e j) :=
    hscale b (hb.of_le (by exact_mod_cast le_top))
  refine ⟨hb.comp (contDiff_id.const_smul r), ?_, fun x => b.nonneg, fun x => b.le_one,
    fun x hx => ?_, fun j x => ?_, fun j x => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 * ((n : ℝ) + 1))) ?_
    intro x hx
    apply b.zero_of_le_dist
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    simp only [b, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
    rw [le_inv_mul_iff₀ h0]
    linarith
  · apply b.one_of_mem_closedBall
    simp only [b, mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg h0.le]
    rw [inv_mul_le_iff₀ h0]
    linarith
  · rw [hd1, abs_mul, abs_of_pos hr0, div_eq_inv_mul]
    gcongr
    exact (hC₁ j _).trans (hC1 j)
  · rw [funext (hd1 j), show (fun y => r * fderiv ℝ b (r • y) (e j)) =
      fun y => r • (fun w => fderiv ℝ b w (e j)) (r • y) from rfl, fderiv_fun_const_smul]
    · rw [smul_apply, hscale _ (hb' j), smul_eq_mul, abs_mul, abs_mul, abs_of_pos hr0,
        div_eq_inv_mul]
      gcongr
      calc r * |fderiv ℝ (fun y => fderiv ℝ b y (e j)) (r • x) (e j)| ≤ 1 * C := by
            gcongr
            exact (hC₂ j _).trans (hC2 j)
        _ = C := one_mul C
    · exact (((hb' j).comp (contDiff_id.const_smul r)).differentiable one_ne_zero) x

/-! ### Localisation in time -/

/-- The smooth step of width `ε` at `c`. -/
private noncomputable def step (ε c t : ℝ) : ℝ := Real.smoothTransition ((t - c) / ε)

private lemma step_contDiff (ε c : ℝ) : ContDiff ℝ ∞ (step ε c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)

private lemma step_of_le {ε c t : ℝ} (hε : 0 < ε) (ht : t ≤ c) : step ε c t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

private lemma step_of_ge {ε c t : ℝ} (hε : 0 < ε) (ht : c + ε ≤ t) : step ε c t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))

private lemma step_monotone {ε : ℝ} (hε : 0 < ε) (c : ℝ) : Monotone (step ε c) := fun s t h =>
  Real.smoothTransition.monotone (by gcongr)

private lemma continuous_deriv_step (ε c : ℝ) : Continuous (deriv (step ε c)) :=
  (step_contDiff ε c).continuous_deriv (by simp)

private lemma tsupport_deriv_step {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    tsupport (deriv (step ε c)) ⊆ Icc c (c + ε) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra h
  apply ht
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have : step ε c =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with r hr using step_of_le hε (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]
  · have : step ε c =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with r hr using step_of_ge hε (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]

private lemma integral_deriv_step {ε : ℝ} (hε : 0 < ε) (c : ℝ) : ∫ t, deriv (step ε c) t = 1 := by
  have h1 : ∫ t in c..c + ε, deriv (step ε c) t = step ε c (c + ε) - step ε c c :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => ((step_contDiff ε c).differentiable (by simp)) t)
      ((continuous_deriv_step ε c).intervalIntegrable _ _)
  rw [step_of_ge hε le_rfl, step_of_le hε le_rfl, sub_zero,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at h1
  rw [← h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (tsupport_deriv_step hε c h)

/-- If `f` is continuous on `(0, T)` and `∫ -θ' f ≤ K` for all smooth `θ` with compact support in
`(0, T)` and values in `[0, 1]`, then `f b ≤ f a + K` for `0 < a < b < T`. -/
theorem le_add_of_forall_testFn {f : ℝ → ℝ} {T K : ℝ} (hf : ContinuousOn f (Ioo 0 T))
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      (∀ t, 0 ≤ θ t) → (∀ t, θ t ≤ 1) → ∫ t, -deriv θ t * f t ≤ K)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) : f b ≤ f a + K := by
  by_contra! hcon
  set γ := (f b - f a - K) / 3 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hfa : ∀ᶠ t in 𝓝 a, f t < f a + γ :=
    (hf.continuousAt (Ioo_mem_nhds ha (hab.trans hb))).eventually_lt_const (by linarith)
  have hfb : ∀ᶠ t in 𝓝 b, f b - γ < f t :=
    (hf.continuousAt (Ioo_mem_nhds (ha.trans hab) hb)).eventually_const_lt (by linarith)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 hfa
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 hfb
  obtain ⟨ε, hε, hε1⟩ : ∃ ε, 0 < ε ∧ ε < min (min δ₁ δ₂) (T - b) :=
    exists_between (lt_min (lt_min hδ₁ hδ₂) (by linarith))
  have hεδ₁ : ε < δ₁ := hε1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεδ₂ : ε < δ₂ := hε1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεT : ε < T - b := hε1.trans_le (min_le_right _ _)
  have hsubset : ∀ c, 0 < c → c ≤ b → tsupport (deriv (step ε c)) ⊆ Ioo 0 T := fun c h0 h3 t ht => by
    have := tsupport_deriv_step hε c ht
    exact ⟨h0.trans_le this.1, by linarith [this.2]⟩
  have hcs : ∀ c, HasCompactSupport (deriv (step ε c)) := fun c =>
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_deriv_step hε c)
  have hint : ∀ c, 0 < c → c ≤ b → Integrable fun t => f t * deriv (step ε c) t := fun c h0 h3 =>
    integrable_mul_of_tsupport_subset isOpen_Ioo hf (continuous_deriv_step ε c) (hcs c)
      (hsubset c h0 h3)
  have hint' : ∀ c, Integrable (deriv (step ε c)) := fun c =>
    (continuous_deriv_step ε c).integrable_of_hasCompactSupport (hcs c)
  have hnn : ∀ c t, 0 ≤ deriv (step ε c) t := fun c t => (step_monotone hε c).deriv_nonneg
  have hzero : ∀ c t, t ∉ Icc c (c + ε) → deriv (step ε c) t = 0 := fun c t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (tsupport_deriv_step hε c h)
  set θ : ℝ → ℝ := fun t => step ε a t - step ε b t with hθ
  have hθs : tsupport θ ⊆ Icc a (b + ε) := by
    refine closure_minimal (fun t ht => ?_) isClosed_Icc
    by_contra h
    apply ht
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · simp [hθ, step_of_le hε h.le, step_of_le hε (h.le.trans hab.le)]
    · simp [hθ, step_of_ge hε h.le, step_of_ge hε (show a + ε ≤ t by linarith)]
  have hle : ∀ t, step ε b t ≤ step ε a t := fun t =>
    Real.smoothTransition.monotone (by gcongr)
  have hK := h θ ((step_contDiff ε a).sub (step_contDiff ε b))
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hθs)
    (hθs.trans fun t ht => ⟨ha.trans_le ht.1, by linarith [ht.2]⟩)
    (fun t => sub_nonneg.2 (hle t))
    (fun t => (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
      (Real.smoothTransition.le_one _))
  have hderiv : ∀ t, deriv θ t = deriv (step ε a) t - deriv (step ε b) t := fun t =>
    deriv_fun_sub (((step_contDiff ε a).differentiable (by simp)) t)
      (((step_contDiff ε b).differentiable (by simp)) t)
  have heq : ∫ t, -deriv θ t * f t =
      (∫ t, f t * deriv (step ε b) t) - ∫ t, f t * deriv (step ε a) t := by
    rw [← integral_sub (hint b (ha.trans hab) le_rfl) (hint a ha hab.le)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hderiv]; ring
  have hA : ∫ t, f t * deriv (step ε a) t ≤ f a + γ := by
    calc _ ≤ ∫ t, (f a + γ) * deriv (step ε a) t := by
          refine integral_mono (hint a ha hab.le) ((hint' a).const_mul _) fun t => ?_
          by_cases ht : t ∈ Icc a (a + ε)
          · refine mul_le_mul_of_nonneg_right (h1 ?_).le (hnn a t)
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
          · simp [hzero a t ht]
      _ = _ := by rw [integral_const_mul, integral_deriv_step hε, mul_one]
  have hB : f b - γ ≤ ∫ t, f t * deriv (step ε b) t := by
    calc f b - γ = ∫ t, (f b - γ) * deriv (step ε b) t := by
          rw [integral_const_mul, integral_deriv_step hε, mul_one]
      _ ≤ _ := by
          refine integral_mono ((hint' b).const_mul _) (hint b (ha.trans hab) le_rfl) fun t => ?_
          by_cases ht : t ∈ Icc b (b + ε)
          · refine mul_le_mul_of_nonneg_right (h2 ?_).le (hnn b t)
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
          · simp [hzero b t ht]
  rw [heq] at hK
  linarith

end Magnetic
