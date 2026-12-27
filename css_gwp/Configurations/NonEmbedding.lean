module

public import css_gwp.Configurations.Examples
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Appendix B.1: non-embedding of the finite-energy scalar fields (Proposition B.3)

The set of scalar fields of finite-energy configurations is contained in no affine space `φ₀ + L^p`,
not in `Ḣ¹`, and in no magnetic space `Ḣ¹_{A₀}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Non-integrability of `r⁻²` at infinity: an `L²` function `g` cannot satisfy
`c ≤ r (g(x) + g(σx))` almost everywhere for large `r`, if `c > 0` and `σ` preserves the radius and
Lebesgue measure. -/
theorem not_memLp_two_of_inv_le {g : Plane → ℝ} (hg : MemLp g 2 volume) {σ : Plane → Plane}
    (hσ : MeasurePreserving σ volume volume) {R c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ x : Plane, R < ‖x‖ → c ≤ ‖x‖ * (g x + g (σ x))) : False := by
  have hs : MemLp (fun x => g x + g (σ x)) 2 volume := hg.add (hg.comp_measurePreserving hσ)
  set f : ℝ → ℝ := (Ioi (max R 1)).indicator fun r => (r⁻¹) ^ 2 with hf
  have hfm : Measurable f := (measurable_inv.pow_const 2).indicator measurableSet_Ioi
  have hfx : Integrable (fun x : Plane => f ‖x‖) volume := by
    have hi := (hs.integrable_sq).const_mul (c⁻¹ ^ 2)
    refine hi.mono' (hfm.comp measurable_norm).aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [hf]
    by_cases hr : ‖x‖ ∈ Ioi (max R 1)
    · have h1 : 1 < ‖x‖ := (le_max_right _ _).trans_lt hr
      have h0 : 0 < ‖x‖ := by linarith
      have h2 := hx ((le_max_left _ _).trans_lt hr)
      have h3 : ‖x‖⁻¹ ≤ c⁻¹ * (g x + g (σ x)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hc, inv_mul_eq_div, div_le_iff₀ h0, mul_comm]
        exact h2
      rw [indicator_of_mem hr, Real.norm_of_nonneg (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 h0.le) h3 2
    · rw [indicator_of_notMem hr, norm_zero]
      positivity
  have h1 := (integrable_fun_norm_addHaar volume (f := f)).1 hfx
  rw [finrank_euclideanSpace_fin] at h1
  have h2 : IntegrableOn (fun r : ℝ => r⁻¹) (Ioi (max R 1)) := by
    refine (h1.mono_set (Ioi_subset_Ioi (by positivity))).congr_fun (fun r hr => ?_)
      measurableSet_Ioi
    have h0 : r ≠ 0 := by
      have : 1 < r := (le_max_right _ _).trans_lt hr
      positivity
    simp only [hf, indicator_of_mem hr, smul_eq_mul]
    field_simp
    ring
  exact not_integrableOn_Ioi_inv h2

/-- The radius is unchanged by swapping the coordinates. -/
theorem exists_swap : ∃ σ : Plane → Plane, MeasurePreserving σ volume volume ∧
    (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ x, σ x 0 = x 1 := by
  set σ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1) with hσ
  refine ⟨σ, σ.measurePreserving, σ.norm_map, fun x => ?_⟩
  simp [hσ, Equiv.piCongrLeft']

/-- `|x₁|/r + |x₂|/r ≥ 1`. -/
theorem one_le_abs_add_abs {x : Plane} : ‖x‖ ≤ |x 0| + |x 1| := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [plane_norm_sq, add_sq, sq_abs, sq_abs]
  have : 0 ≤ 2 * |x 0| * |x 1| := by positivity
  linarith

/-- Proposition B.3 (1). -/
theorem example_sub_not_memLp {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α : ℝ) {γ γ' : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hγ0' : 0 ≤ γ') (hγ' : γ' < 1 / 2) (hne : γ ≠ γ') {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ¬ MemLp (fun x => exScalar ρ n α γ x - exScalar ρ n α γ' x) p volume := by
  intro hmem
  obtain ⟨R₀, hR₀⟩ := hρ.eq_zero
  set θ : ℝ → ℝ := fun r => Real.log (2 + r) ^ γ - Real.log (2 + r) ^ γ' with hθ
  -- the phase difference is unbounded
  have hlog : Tendsto (fun r : ℝ => Real.log (2 + r)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
  have key : ∀ a b : ℝ, 0 ≤ b → b < a →
      Tendsto (fun r : ℝ => Real.log (2 + r) ^ a - Real.log (2 + r) ^ b) atTop atTop := by
    intro a b hb hab
    have h1 : Tendsto (fun t : ℝ => t ^ (a - b) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_rpow_atTop (by linarith))
    have h2 : Tendsto (fun t : ℝ => t ^ (a - b) - 1) atTop atTop := h1
    refine tendsto_atTop_mono' atTop ?_ (h2.comp hlog)
    filter_upwards [eventually_ge_atTop (1 : ℝ), (h2.comp hlog).eventually_ge_atTop 0]
      with r hr h0
    have hL := one_le_log_two_add hr
    have hb1 := Real.one_le_rpow hL hb
    have : Real.log (2 + r) ^ a = Real.log (2 + r) ^ b * Real.log (2 + r) ^ (a - b) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    simp only [Function.comp] at h0 ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hb1 h0]
  have hθu : Tendsto (fun r => |θ r|) atTop atTop := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine tendsto_atTop_mono (fun r => ?_) (key γ' γ hγ0 h)
      rw [hθ, abs_sub_comm]
      exact le_abs_self _
    · exact tendsto_atTop_mono (fun r => le_abs_self _) (key γ γ' hγ0' h)
  -- and its derivative is at most one
  have hstep : ∀ r : ℝ, 1 ≤ r → ∀ t ∈ Icc r (r + 1), |θ t - θ r| ≤ 1 := by
    intro r hr t ht
    have hd : ∀ s ∈ Ici (1 : ℝ), HasDerivWithinAt θ
        (γ * (Real.log (2 + s) ^ (γ - 1) * (2 + s)⁻¹) -
          γ' * (Real.log (2 + s) ^ (γ' - 1) * (2 + s)⁻¹)) (Ici 1) s := fun s hs => by
      have h0 : (0 : ℝ) ≤ s := zero_le_one.trans hs
      exact ((hasDerivAt_logPow γ h0).sub (hasDerivAt_logPow γ' h0)).hasDerivWithinAt
    have hb : ∀ a : ℝ, 0 ≤ a → a < 1 / 2 → ∀ s ∈ Ici (1 : ℝ),
        0 ≤ a * (Real.log (2 + s) ^ (a - 1) * (2 + s)⁻¹) ∧
          a * (Real.log (2 + s) ^ (a - 1) * (2 + s)⁻¹) ≤ 1 := by
      intro a ha ha' s hs
      have hs1 : (1 : ℝ) ≤ s := hs
      have hL := one_le_log_two_add hs1
      have h1 : Real.log (2 + s) ^ (a - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
      have h2 : (2 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h3 : 0 ≤ Real.log (2 + s) ^ (a - 1) := Real.rpow_nonneg (by linarith) _
      have h4 : 0 ≤ (2 + s)⁻¹ := inv_nonneg.2 (by linarith)
      refine ⟨mul_nonneg ha (mul_nonneg h3 h4), ?_⟩
      have h5 := (mul_le_mul h1 h2 h4 zero_le_one).trans (one_mul 1).le
      exact (mul_le_mul (show a ≤ 1 by linarith) h5 (mul_nonneg h3 h4) zero_le_one).trans
        (one_mul 1).le
    have := (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) hd
      (fun s hs => by
        obtain ⟨a0, a1⟩ := hb γ hγ0 hγ s hs
        obtain ⟨b0, b1⟩ := hb γ' hγ0' hγ' s hs
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith) (show r ∈ Ici (1 : ℝ) from hr)
      (show t ∈ Ici (1 : ℝ) from hr.trans ht.1)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have hθc : ContinuousOn θ (Ici 0) := fun s hs =>
    (((hasDerivAt_logPow γ hs).sub
      (hasDerivAt_logPow γ' hs)).continuousAt).continuousWithinAt
  -- hence there are annuli arbitrarily far out on which the difference is at least one
  have hann : ∀ N : ℝ, 1 ≤ N → R₀ ≤ N → ∃ r, N ≤ r ∧ ∀ x : Plane, r < ‖x‖ → ‖x‖ ≤ r + 1 →
      1 ≤ ‖exScalar ρ n α γ x - exScalar ρ n α γ' x‖ := by
    intro N hN hNR
    obtain ⟨M, hM, hNM⟩ : ∃ M, |θ N| + 2 * (2 * Real.pi) ≤ |θ M| ∧ N ≤ M :=
      ((hθu.eventually_ge_atTop _).and (eventually_ge_atTop N)).exists
    have hsub : uIcc (θ N) (θ M) ⊆ θ '' Icc N M := by
      have := intermediate_value_uIcc (f := θ) (a := N) (b := M)
        (hθc.mono (by
          rw [uIcc_of_le hNM]
          exact fun s hs => (zero_le_one.trans hN).trans hs.1))
      rwa [uIcc_of_le hNM] at this
    obtain ⟨k, hk⟩ : ∃ k : ℤ, Real.pi + k * (2 * Real.pi) ∈ uIcc (θ N) (θ M) := by
      have hpi := Real.pi_pos
      have hgap : 2 * Real.pi ≤ max (θ N) (θ M) - min (θ N) (θ M) := by
        rw [max_sub_min_eq_abs]
        have := abs_sub_abs_le_abs_sub (θ M) (θ N)
        linarith
      set k := ⌈(min (θ N) (θ M) - Real.pi) / (2 * Real.pi)⌉ with hk
      have h1 := Int.le_ceil ((min (θ N) (θ M) - Real.pi) / (2 * Real.pi))
      have h2 := Int.ceil_lt_add_one ((min (θ N) (θ M) - Real.pi) / (2 * Real.pi))
      rw [← hk, div_le_iff₀ (by positivity)] at h1
      rw [← hk, ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h2
      refine ⟨k, ?_, ?_⟩
      · linarith
      · linarith
    obtain ⟨r, hr, hrθ⟩ := hsub hk
    refine ⟨r, hr.1, fun x hx1 hx2 => ?_⟩
    have hr1 : 1 ≤ r := hN.trans hr.1
    have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
    have hρ0 : ρ ‖x‖ = 0 := hR₀ _ (by linarith [hr.1])
    have hclose := hstep r hr1 ‖x‖ ⟨hx1.le, hx2⟩
    set t := θ ‖x‖ with ht
    have hcos : Real.cos t ≤ 0 := by
      have h1 : Real.cos t = -Real.cos (t - θ r) := by
        have : t = (t - θ r) + Real.pi + k * (2 * Real.pi) := by rw [hrθ]; ring
        conv_lhs => rw [this]
        rw [Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
      have h2 := abs_le.1 hclose
      have hpi := Real.one_le_pi_div_two
      rw [h1, neg_nonpos]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have hdiff : exScalar ρ n α γ x - exScalar ρ n α γ' x =
        (Complex.exp (Complex.I * (t : ℂ)) - 1) * exPhase n α γ' x := by
      have he : exPhase n α γ x = Complex.exp (Complex.I * (t : ℂ)) * exPhase n α γ' x := by
        have : Complex.exp (Complex.I * ((Real.log (2 + ‖x‖) ^ γ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ)) *
              Complex.exp (Complex.I * ((Real.log (2 + ‖x‖) ^ γ' : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [ht, hθ]
          push_cast
          ring
        rw [exPhase, exPhase, this]
        ring
      rw [exScalar_eq, exScalar_eq, hρ0, he, sub_zero, Complex.ofReal_one]
      ring
    rw [hdiff, norm_mul, norm_exPhase n α γ' hx0, mul_one]
    have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
      rw [mul_comm, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have h3 := Complex.abs_re_le_norm (Complex.exp (Complex.I * (t : ℂ)) - 1)
    rw [hre, abs_of_nonpos (by linarith)] at h3
    linarith
  -- so the set where the difference is at least one has infinite measure
  set f := fun x => exScalar ρ n α γ x - exScalar ρ n α γ' x with hf
  have hfin : volume {x | (1 : ℝ≥0∞) ≤ ‖f x‖ₑ} < ⊤ := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    refine lt_of_le_of_lt (meas_ge_le_mul_pow_eLpNorm_eNorm volume hp0 hp one_ne_zero
      (by simp)) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      hmem.eLpNorm_ne_top)
  set V := volume (Metric.ball (0 : Plane) 1) with hV
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hbig : ∀ N : ℕ, 1 ≤ N → R₀ ≤ N → (N : ℝ≥0∞) * V ≤ volume {x | (1 : ℝ≥0∞) ≤ ‖f x‖ₑ} := by
    intro N hN hNR
    obtain ⟨r, hr, h⟩ := hann N (by exact_mod_cast hN) hNR
    have hr0 : 0 ≤ r := (Nat.cast_nonneg N).trans hr
    have hsub : Metric.closedBall (0 : Plane) (r + 1) \ Metric.closedBall 0 r ⊆
        {x | (1 : ℝ≥0∞) ≤ ‖f x‖ₑ} := fun x hx => by
      simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [mem_ofPred_eq, ← ofReal_norm, ENNReal.one_le_ofReal]
      exact h x hx.2 hx.1
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      Measure.addHaar_closedBall volume _ (by linarith),
      Measure.addHaar_closedBall volume _ hr0, finrank_euclideanSpace_fin, ← hV,
      ← ENNReal.sub_mul (fun _ _ => hVt), ← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_natCast]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hV0 hfin.ne
  have h1 := hbig (max N (max 1 ⌈R₀⌉₊)) (le_trans (le_max_left _ _) (le_max_right _ _))
    ((Nat.le_ceil R₀).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)))
  exact absurd (hN.trans_le ((mul_le_mul_left (by exact_mod_cast le_max_left _ _) _).trans h1))
    (lt_irrefl _)

/-- Proposition B.3 (1), consequence: `𝔈_φ` is not contained in `φ₀ + L^p`. -/
theorem scalar_not_affine_Lp (φ₀ : Plane → ℂ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ X : FEConfig, IsSmoothConfig X ∧ ¬ MemLp (fun x => X.φ x - φ₀ x) p volume := by
  obtain ⟨ρ, hρ⟩ := exists_isCutoff
  obtain ⟨X, -, hX, hXs, -⟩ := example_smooth hρ 0 0 (γ := 0) le_rfl (by norm_num)
  obtain ⟨Y, -, hY, hYs, -⟩ := example_smooth hρ 0 0 (γ := 1 / 4) (by norm_num) (by norm_num)
  by_contra h
  push Not at h
  refine example_sub_not_memLp hρ 0 0 (γ := 0) (γ' := 1 / 4) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp1 hp ?_
  refine ((h X hXs).sub (h Y hYs)).ae_eq (Eventually.of_forall fun x => ?_)
  simp [hX, hY]

/-- A cutoff which vanishes on `[R₀, ∞)` has vanishing derivative beyond `R₀`. -/
private theorem cutoff_vanishes {ρ : ℝ → ℝ} {R₀ r : ℝ} (hR₀ : ∀ s, R₀ ≤ s → ρ s = 0)
    (hr : R₀ < r) : ρ r = 0 ∧ deriv ρ r = 0 := by
  have : ρ =ᶠ[𝓝 r] fun _ => 0 := (eventually_gt_nhds hr).mono fun s hs => hR₀ s hs.le
  exact ⟨hR₀ _ hr.le, by rw [this.deriv_eq, deriv_const]⟩

/-- The position vector and the angular frame have determinant `1`. -/
private theorem exTau_det {y : Plane} (hy : y ≠ 0) :
    (y 0 : ℂ) * (exTau 1 y : ℂ) - (y 1 : ℂ) * (exTau 0 y : ℂ) = 1 := by
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hτ : y 0 * exTau 1 y - y 1 * exTau 0 y = 1 := by
    simp only [exTau, one_ne_zero, ite_true, ite_false]
    field_simp
    linear_combination -plane_norm_sq y
  exact_mod_cast hτ

/-- Proposition B.3 (2). The restrictions on `α` and `γ` of the paper are not needed. -/
theorem example_grad_not_memLp {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) {n : ℤ} (hn : n ≠ 0) (α γ : ℝ) :
    ¬ ∀ j, MemLp (fun x => fderiv ℝ (exScalar ρ n α γ) x (e j)) 2 volume := by
  intro h
  obtain ⟨R₀, hR₀⟩ := hρ.eq_zero
  set g : Plane → ℝ := fun x => ‖fderiv ℝ (exScalar ρ n α γ) x (e 0)‖ +
    ‖fderiv ℝ (exScalar ρ n α γ) x (e 1)‖ with hg
  have hgm : MemLp g 2 volume := (h 0).norm.add (h 1).norm
  refine not_memLp_two_of_inv_le hgm (Measure.measurePreserving_neg volume) (R := max R₀ 0)
    (c := 2) two_pos (Eventually.of_forall fun x hx => ?_)
  have hRx : R₀ < ‖x‖ := (le_max_left _ _).trans_lt hx
  have h0 : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
  -- the angular derivative
  have hang : ∀ y : Plane, ‖y‖ = ‖x‖ → |n + α * (y 0 / ‖x‖)| ≤ ‖x‖ * g y := by
    intro y hy
    have hy0 : y ≠ 0 := norm_pos_iff.1 (by rw [hy]; exact h0)
    obtain ⟨hρ0, hd⟩ := cutoff_vanishes hR₀ (show R₀ < ‖y‖ by rw [hy]; exact hRx)
    have hτC := exTau_det hy0
    have e1 : (y 0 : ℂ) * fderiv ℝ (exScalar ρ n α γ) y (e 1) -
        (y 1 : ℂ) * fderiv ℝ (exScalar ρ n α γ) y (e 0) =
        Complex.I * ((n + α * (y 0 / ‖y‖) : ℝ) : ℂ) * exPhase n α γ y := by
      rw [(hasGrad_exScalar hρ.smooth n α γ hy0).fderiv_e,
        (hasGrad_exScalar hρ.smooth n α γ hy0).fderiv_e, hd, hρ0]
      push_cast
      linear_combination (Complex.I * ((n : ℂ) + (α : ℂ) * ((y 0 : ℂ) / (‖y‖ : ℂ))) *
        exPhase n α γ y) * hτC
    have e2 := congrArg norm e1
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_exPhase n α γ hy0, mul_one,
      Complex.norm_real, Real.norm_eq_abs, hy] at e2
    rw [← e2, hg, mul_add, add_comm (‖x‖ * _)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, ← hy]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y 0) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, ← hy]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y 1) (norm_nonneg _)
  have h1 := hang x rfl
  have h2 := hang (-x) (norm_neg x)
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h3 : (-x) 0 = -(x 0) := rfl
  rw [h3, neg_div, mul_neg] at h2
  have h4 := abs_add_le (n + α * (x 0 / ‖x‖)) (n + -(α * (x 0 / ‖x‖)))
  rw [show n + α * (x 0 / ‖x‖) + (n + -(α * (x 0 / ‖x‖))) = 2 * (n : ℝ) by ring,
    abs_mul, abs_two] at h4
  rw [mul_add]
  linarith

/-- Proposition B.3 (2), consequence: `𝔈_φ` is not contained in `Ḣ¹`. -/
theorem scalar_not_H1dot : ∃ X : FEConfig, IsSmoothConfig X ∧
    ¬ ∀ j, ∃ Ψ, HasWeakDeriv univ (e j) X.φ Ψ ∧ MemLp Ψ 2 volume := by
  obtain ⟨ρ, hρ⟩ := exists_isCutoff
  obtain ⟨X, -, hX, hXs, -, hφ, -⟩ := example_smooth hρ 1 0 (γ := 0) le_rfl (by norm_num)
  refine ⟨X, hXs, fun h => example_grad_not_memLp hρ one_ne_zero 0 0 fun j => ?_⟩
  obtain ⟨Ψ, hΨ, hm⟩ := h j
  have hc : HasWeakDeriv univ (e j) X.φ (fun x => fderiv ℝ X.φ x (e j)) :=
    hasWeakDeriv_of_contDiffOn isOpen_univ (hφ.of_le (by exact_mod_cast le_top)).contDiffOn _
  have := hΨ.ae_unique isOpen_univ hc
  rw [Measure.restrict_univ] at this
  rw [← hX]
  exact hm.ae_eq this

/-- Proposition B.3 (3). The restrictions on `α, α', γ` of the paper are not needed. -/
theorem example_covD_not_memLp {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) {α α' : ℝ} (hne : α ≠ α')
    (γ : ℝ) :
    ¬ ∀ j, MemLp (covD (conn (exConn ρ n α)) (e j) (exScalar ρ n α' γ)) 2 volume := by
  intro h
  obtain ⟨R₀, hR₀⟩ := hρ.eq_zero
  obtain ⟨σ, hσ, hσn, hσ0⟩ := exists_swap
  set D : Fin 2 → Plane → ℂ := fun j => covD (conn (exConn ρ n α)) (e j) (exScalar ρ n α' γ)
    with hD
  set g : Plane → ℝ := fun x => ‖D 0 x‖ + ‖D 1 x‖ with hg
  have hgm : MemLp g 2 volume := (h 0).norm.add (h 1).norm
  refine not_memLp_two_of_inv_le hgm hσ (R := max R₀ 0) (c := |α' - α|)
    (abs_pos.2 (sub_ne_zero.2 hne.symm)) (Eventually.of_forall fun x hx => ?_)
  have hRx : R₀ < ‖x‖ := (le_max_left _ _).trans_lt hx
  have h0 : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hang : ∀ y : Plane, ‖y‖ = ‖x‖ → |α' - α| * (|y 0| / ‖x‖) ≤ ‖x‖ * g y := by
    intro y hy
    have hy0 : y ≠ 0 := norm_pos_iff.1 (by rw [hy]; exact h0)
    obtain ⟨hρ0, hd⟩ := cutoff_vanishes hR₀ (show R₀ < ‖y‖ by rw [hy]; exact hRx)
    have hτC := exTau_det hy0
    have hcov : ∀ k : Fin 2, D k y = Complex.I *
        ((γ * (Real.log (2 + ‖y‖) ^ (γ - 1) * (2 + ‖y‖)⁻¹) * (y k / ‖y‖) +
          (α' - α) * (y 0 / ‖y‖) * exTau k y : ℝ) : ℂ) * exPhase n α' γ y := by
      intro k
      have hc : conn (exConn ρ n α) y (e k) = exConn ρ n α k y := by
        fin_cases k <;> simp [conn, e, Fin.sum_univ_two]
      simp only [hD, covD]
      rw [(hasGrad_exScalar hρ.smooth n α' γ hy0).fderiv_e, hc, exScalar_eq, exConn_eq, hd, hρ0]
      push_cast
      ring
    have e1 : (y 0 : ℂ) * D 1 y - (y 1 : ℂ) * D 0 y =
        Complex.I * (((α' - α) * (y 0 / ‖y‖) : ℝ) : ℂ) * exPhase n α' γ y := by
      rw [hcov, hcov]
      push_cast
      linear_combination (Complex.I * ((α' : ℂ) - (α : ℂ)) * ((y 0 : ℂ) / (‖y‖ : ℂ)) *
        exPhase n α' γ y) * hτC
    have e2 := congrArg norm e1
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_exPhase n α' γ hy0, mul_one,
      Complex.norm_real, Real.norm_eq_abs, hy, abs_mul, abs_div, abs_norm] at e2
    rw [← e2, hg, mul_add, add_comm (‖x‖ * _)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, ← hy]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y 0) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, ← hy]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y 1) (norm_nonneg _)
  have h1 := hang x rfl
  have h2 := hang (σ x) (hσn x)
  rw [hσ0] at h2
  have h3 : (1 : ℝ) ≤ |x 0| / ‖x‖ + |x 1| / ‖x‖ := by
    rw [← add_div, le_div_iff₀ h0, one_mul]
    exact one_le_abs_add_abs
  calc |α' - α| = |α' - α| * 1 := (mul_one _).symm
    _ ≤ |α' - α| * (|x 0| / ‖x‖ + |x 1| / ‖x‖) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ ≤ ‖x‖ * (g x + g (σ x)) := by rw [mul_add, mul_add]; exact add_le_add h1 h2

/-- Proposition B.3 (3), consequence: `𝔈_φ` is not contained in the magnetic Sobolev space `Ḣ¹_{A₀}`
of any connection `A₀`. -/
theorem scalar_not_magnetic_H1dot (a₀ : Fin 2 → Plane → ℝ) : ∃ X : FEConfig, IsSmoothConfig X ∧
    ¬ ∀ j, ∃ Ψ, HasWeakCovD univ (conn a₀) (e j) X.φ Ψ ∧ MemLp Ψ 2 volume := by
  obtain ⟨ρ, hρ⟩ := exists_isCutoff
  obtain ⟨X, -, hX, hXs, -, hXφ, -⟩ := example_smooth hρ 0 0 (γ := 0) le_rfl (by norm_num)
  obtain ⟨Y, -, hY, hYs, -, hYφ, -⟩ := example_smooth hρ 0 1 (γ := 0) le_rfl (by norm_num)
  by_contra hcon
  have hall : ∀ Z : FEConfig, IsSmoothConfig Z →
      ∀ j, ∃ Ψ, HasWeakCovD univ (conn a₀) (e j) Z.φ Ψ ∧ MemLp Ψ 2 volume :=
    fun Z hZ => by_contra fun h => hcon ⟨Z, hZ, h⟩
  choose Ψ hΨ hΨm using hall X hXs
  choose Ψ' hΨ' hΨm' using hall Y hYs
  -- the weak covariant derivatives are the classical derivatives minus `i a₀ φ`
  have hae : ∀ {Z : FEConfig}, ContDiff ℝ ∞ Z.φ → ∀ (j : Fin 2) (Φ : Plane → ℂ),
      HasWeakCovD univ (conn a₀) (e j) Z.φ Φ → ∀ᵐ x : Plane,
        Φ x + Complex.I * (conn a₀ x (e j) : ℂ) * Z.φ x = fderiv ℝ Z.φ x (e j) := by
    intro Z hZ j Φ hΦ
    have hc : HasWeakDeriv univ (e j) Z.φ (fun x => fderiv ℝ Z.φ x (e j)) :=
      hasWeakDeriv_of_contDiffOn isOpen_univ (hZ.of_le (by exact_mod_cast le_top)).contDiffOn _
    have := hΦ.2.ae_unique isOpen_univ hc
    rwa [Measure.restrict_univ] at this
  obtain ⟨σ, hσ, hσn, hσ0⟩ := exists_swap
  obtain ⟨R₀, hR₀⟩ := hρ.eq_zero
  set g : Plane → ℝ := fun x => (‖Ψ 0 x‖ + ‖Ψ' 0 x‖) + (‖Ψ 1 x‖ + ‖Ψ' 1 x‖) with hg
  have hgm : MemLp g 2 volume :=
    ((hΨm 0).norm.add (hΨm' 0).norm).add ((hΨm 1).norm.add (hΨm' 1).norm)
  set s : Plane → ℂ := fun x => Complex.exp (Complex.I * ((x 1 / ‖x‖ : ℝ) : ℂ)) with hs
  have hmul : ∀ x : Plane, Y.φ x = s x * X.φ x := fun x => by
    rw [hX, hY]
    simp only [exScalar, hs, zero_mul, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have key : ∀ᵐ x : Plane, max R₀ 0 < ‖x‖ → |x 0| / ‖x‖ ≤ ‖x‖ * g x := by
    filter_upwards [hae hXφ 0 _ (hΨ 0), hae hXφ 1 _ (hΨ 1), hae hYφ 0 _ (hΨ' 0),
      hae hYφ 1 _ (hΨ' 1)] with x h0 h1 h0' h1' hx
    have hRx : R₀ < ‖x‖ := (le_max_left _ _).trans_lt hx
    have hr0 : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 hr0
    have hτC := exTau_det hx0
    have hexp : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := fun t => by
      have := (((hasDerivAt_id t).ofReal_comp).const_mul Complex.I).cexp
      simpa using this
    have hsg := (hasGrad_unit 1 hx0).comp_real (hexp _)
    have hXg := (hXφ.differentiable (by simp) x).hasGrad
    have hYd : ∀ k, fderiv ℝ Y.φ x (e k) =
        ((((if k = 1 then 1 else 0) - x 1 / ‖x‖ * (x k / ‖x‖)) / ‖x‖ : ℝ) : ℂ) *
          (s x * Complex.I) * X.φ x + s x * fderiv ℝ X.φ x (e k) := by
      intro k
      have := ((hsg.mul hXg).congr_fun (Eventually.of_forall hmul)).fderiv_e k
      rw [this, Complex.real_smul]
    have hsC : ∀ k : Fin 2, ((((if k = 1 then 1 else 0) - x 1 / ‖x‖ * (x k / ‖x‖)) / ‖x‖ : ℝ) : ℂ) =
        ((x 0 / ‖x‖ : ℝ) : ℂ) * (exTau k x : ℂ) := by
      intro k
      rw [← Complex.ofReal_mul]
      congr 1
      have hsq := plane_norm_sq x
      fin_cases k
      · simp [exTau]; ring
      · simp [exTau]; field_simp; linear_combination hsq
    have hdiff : ∀ k : Fin 2, fderiv ℝ Y.φ x (e k) = Ψ' k x +
          Complex.I * (conn a₀ x (e k) : ℂ) * Y.φ x →
        fderiv ℝ X.φ x (e k) = Ψ k x + Complex.I * (conn a₀ x (e k) : ℂ) * X.φ x →
        Ψ' k x - s x * Ψ k x =
          Complex.I * ((x 0 / ‖x‖ : ℝ) : ℂ) * (exTau k x : ℂ) * Y.φ x := by
      intro k a b
      rw [hYd k, hsC k, b, hmul x] at a
      rw [hmul x]
      linear_combination -a
    have d0 := hdiff 0 h0'.symm h0.symm
    have d1 := hdiff 1 h1'.symm h1.symm
    have e1 : (x 0 : ℂ) * (Ψ' 1 x - s x * Ψ 1 x) - (x 1 : ℂ) * (Ψ' 0 x - s x * Ψ 0 x) =
        Complex.I * ((x 0 / ‖x‖ : ℝ) : ℂ) * Y.φ x := by
      rw [d0, d1]
      linear_combination (Complex.I * ((x 0 / ‖x‖ : ℝ) : ℂ) * Y.φ x) * hτC
    have hY1 : ‖Y.φ x‖ = 1 := by
      rw [hY, exScalar_eq, hR₀ _ hRx.le, sub_zero, Complex.ofReal_one, one_mul,
        norm_exPhase _ _ _ hx0]
    have hs1 : ‖s x‖ = 1 := by rw [hs]; exact Complex.norm_exp_I_mul_ofReal _
    have e2 := congrArg norm e1
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hY1, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_norm] at e2
    have hb : ∀ k : Fin 2, ‖(x k : ℂ)‖ ≤ ‖x‖ := fun k => by
      rw [Complex.norm_real]; exact PiLp.norm_apply_le x k
    have hb' : ∀ k : Fin 2, ‖Ψ' k x - s x * Ψ k x‖ ≤ ‖Ψ k x‖ + ‖Ψ' k x‖ := fun k => by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, hs1, one_mul, add_comm]
    rw [← e2, hg, mul_add, add_comm (‖x‖ * _)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hb 0) (hb' 1) (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (hb 1) (hb' 0) (norm_nonneg _) (norm_nonneg _)
  refine not_memLp_two_of_inv_le hgm hσ (R := max R₀ 0) (c := 1) one_pos ?_
  filter_upwards [key, hσ.quasiMeasurePreserving.ae key] with x h1 h2 hx
  have h0 : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have h3 : (1 : ℝ) ≤ |x 0| / ‖x‖ + |x 1| / ‖x‖ := by
    rw [← add_div, le_div_iff₀ h0, one_mul]
    exact one_le_abs_add_abs
  rw [hσn, hσ0] at h2
  rw [mul_add]
  exact h3.trans (add_le_add (h1 hx) (h2 hx))

end Magnetic
