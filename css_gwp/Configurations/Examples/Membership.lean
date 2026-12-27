module

public import css_gwp.Configurations.Examples.Polar
public import css_gwp.Configurations.Examples.Calculus
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The examples of Appendix B: smoothness and integrability

The fields of the examples vanish near the origin, so they are smooth. The radial weights
`(1+r)^{-1}`, `(1+r)^{-2}` and `log^{γ-1}(2+r)/(2+r)` belong to `L⁴`, `L²` and, for `γ < 1/2`, `L²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- There is a radial cutoff. -/
theorem exists_isCutoff : ∃ ρ : ℝ → ℝ, IsCutoff ρ := by
  refine ⟨fun r => Real.smoothTransition ((4 - r ^ 2) / 3), ?_, fun r hr => ?_, 2,
    fun r hr => ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)
  · have : r ^ 2 ≤ 1 := by
      have := abs_le.1 hr
      nlinarith
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- A function of `x` which vanishes on the unit ball and is smooth away from the origin is
smooth. -/
theorem contDiff_of_eq_zero_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (h0 : ∀ x : Plane, ‖x‖ < 1 → f x = 0)
    (h : ∀ x : Plane, x ≠ 0 → ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    exact ((isOpen_lt continuous_norm continuous_const).eventually_mem
      (show ‖x‖ < 1 by simp [hx])).mono h0
  · exact h x hx

/-- The potential of the example is smooth. -/
theorem contDiff_exConn {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α : ℝ) (k : Fin 2) :
    ContDiff ℝ ∞ (exConn ρ n α k) := by
  refine contDiff_of_eq_zero_near (fun x hx => ?_) fun x hx => ?_
  · simp [exConn, hρ.eq_one ‖x‖ (by rw [abs_norm]; exact hx.le)]
  have hr : ContDiffAt ℝ ∞ (fun y : Plane => ‖y‖) x := contDiffAt_norm ℝ hx
  have hr0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun y : Plane => y j) x := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hk : ContDiffAt ℝ ∞ (fun y : Plane => if k = 0 then -y 1 else y 0) x := by
    split_ifs
    exacts [(hc 1).neg, hc 0]
  exact ((contDiffAt_const.sub (hρ.smooth.contDiffAt.comp x hr)).mul
    (contDiffAt_const.add (contDiffAt_const.mul ((hc 0).div hr hr0)))).mul
    (hk.div (hr.pow 2) (pow_ne_zero 2 hr0))

/-- The scalar field of the example is smooth. -/
theorem contDiff_exScalar {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α γ : ℝ) :
    ContDiff ℝ ∞ (exScalar ρ n α γ) := by
  refine contDiff_of_eq_zero_near (fun x hx => ?_) fun x hx => ?_
  · simp [exScalar, hρ.eq_one ‖x‖ (by rw [abs_norm]; exact hx.le)]
  have hr : ContDiffAt ℝ ∞ (fun y : Plane => ‖y‖) x := contDiffAt_norm ℝ hx
  have hr0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun y : Plane => y j) x := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hof : ∀ {f : Plane → ℝ}, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) x :=
    fun hf => Complex.ofRealCLM.contDiff.contDiffAt.comp x hf
  have hexp : ∀ {f : Plane → ℝ}, ContDiffAt ℝ ∞ f x →
      ContDiffAt ℝ ∞ (fun y => Complex.exp (Complex.I * (f y : ℂ))) x :=
    fun hf => (contDiffAt_const.mul (hof hf)).cexp
  have hlog : ContDiffAt ℝ ∞ (fun y : Plane => Real.log (2 + ‖y‖) ^ γ) x :=
    ((contDiffAt_const.add hr).log (by positivity)).rpow_const_of_ne
      (log_two_add_pos (norm_nonneg x)).ne'
  set u : Plane → ℂ := fun y => ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / (‖y‖ : ℂ) with hu_def
  have hu : ContDiffAt ℝ ∞ u x := by
    have : u = fun y => ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) * ((‖y‖⁻¹ : ℝ) : ℂ) := by
      funext y
      simp only [hu_def, div_eq_mul_inv, Complex.ofReal_inv]
    rw [this]
    exact ((hof (hc 0)).add (contDiffAt_const.mul (hof (hc 1)))).mul (hof (hr.inv hr0))
  have hu0 : u x ≠ 0 := norm_ne_zero_iff.1 (by
    simp only [hu_def]; rw [norm_exUnit hx]; exact one_ne_zero)
  have hz : ContDiffAt ℝ ∞ (fun y => u y ^ n) x := by
    cases n with
    | ofNat m => simpa using hu.pow m
    | negSucc m =>
      simp only [zpow_negSucc]
      exact (hu.pow (m + 1)).inv (pow_ne_zero _ hu0)
  have h1 := hof (contDiffAt_const (c := (1 : ℝ)).sub (hρ.smooth.contDiffAt.comp x hr))
  exact ((h1.mul (hexp hlog)).mul hz).mul
    (hexp (contDiffAt_const.mul ((hc 1).div hr hr0)))

/-- A continuous function bounded by a multiple of a positive continuous `L^p` weight near
infinity is in `L^p`. -/
theorem memLp_of_le_weight {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {f : Plane → F}
    {g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ x, 0 < g x)
    (hgp : MemLp g p volume) {R C : ℝ} (h : ∀ x : Plane, R < ‖x‖ → ‖f x‖ ≤ C * g x) :
    MemLp f p volume := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn
    (f := fun x => ‖f x‖ / g x) (hf.norm.div hg fun x => (hg0 x).ne').continuousOn
  refine hgp.of_le_mul (c := max C B) hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hg0 x).le]
  by_cases hx : R < ‖x‖
  · exact (h x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg0 x).le)
  · have := hB x (by simpa using not_lt.1 hx)
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hg0 x).le),
      div_le_iff₀ (hg0 x)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg0 x).le)

/-- `(1 + r)^{-1} ∈ L⁴(ℝ²)`. -/
theorem memLp_four_inv_one_add :
    MemLp (fun x : Plane => (1 + ‖x‖)⁻¹) 4 volume := by
  have hm : AEStronglyMeasurable (fun x : Plane => (1 + ‖x‖)⁻¹) volume :=
    (Measurable.aestronglyMeasurable (by fun_prop))
  refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1 ?_
  refine (integrable_one_add_norm (E := Plane) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).congr (Eventually.of_forall fun x => ?_)
  have h1 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  simp only [ENNReal.toReal_ofNat]
  rw [Real.rpow_neg h1, Real.norm_of_nonneg (inv_nonneg.2 h1), Real.inv_rpow h1]

/-- `(1 + r)^{-2} ∈ L²(ℝ²)`. -/
theorem memLp_two_inv_one_add_sq :
    MemLp (fun x : Plane => (1 + ‖x‖)⁻¹ * (1 + ‖x‖)⁻¹) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Plane => (1 + ‖x‖)⁻¹ * (1 + ‖x‖)⁻¹) volume :=
    (Measurable.aestronglyMeasurable (by fun_prop))
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine (integrable_one_add_norm (E := Plane) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).congr (Eventually.of_forall fun x => ?_)
  have h1 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  dsimp only
  rw [Real.rpow_neg h1, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow]
  ring

/-- `log^{γ-1}(2+r)/(2+r) ∈ L²(ℝ²)` for `γ < 1/2`. -/
theorem memLp_two_exW {γ : ℝ} (hγ : γ < 1 / 2) :
    MemLp (fun x : Plane => exW γ ‖x‖) 2 volume := by
  have hm : Measurable fun x : Plane => exW γ ‖x‖ := by unfold exW; fun_prop
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine (integrable_fun_norm_addHaar volume (f := fun r => exW γ r ^ 2)).2 ?_
  rw [finrank_euclideanSpace_fin]
  set β : ℝ := 2 * γ - 1 with hβ
  have hβ0 : β < 0 := by linarith
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun t => Real.log (2 + t) ^ β / β)
      (Real.log (2 + r) ^ (β - 1) * (2 + r)⁻¹) r := fun r hr => by
    refine ((hasDerivAt_logPow β hr).div_const β).congr_deriv ?_
    have := hβ0.ne
    field_simp
  have hlim : Tendsto (fun t => Real.log (2 + t) ^ β / β) atTop (𝓝 (0 / β)) := by
    refine Tendsto.div_const ?_ β
    have h := (tendsto_rpow_neg_atTop (show 0 < -β by linarith)).comp
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id))
    rw [neg_neg] at h
    exact h
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun r hr => by
    have h0 : (0 : ℝ) ≤ r := (mem_Ioi.1 hr).le
    have := log_two_add_pos h0
    positivity) hlim
  refine hint.mono' ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by unfold exW; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h0 : (0 : ℝ) < r := hr
  have hL := log_two_add_pos h0.le
  have h2 : (0 : ℝ) < 2 + r := by linarith
  have e1 : Real.log (2 + r) ^ (β - 1) =
      Real.log (2 + r) ^ (γ - 1) * Real.log (2 + r) ^ (γ - 1) := by
    rw [← Real.rpow_add hL]; congr 1; rw [hβ]; ring
  have h3 : r * (2 + r)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h2]; linarith
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), show 2 - 1 = 1 from rfl, pow_one, e1,
    exW]
  set a := Real.log (2 + r) ^ (γ - 1)
  calc r * (a * (2 + r)⁻¹) ^ 2 = (r * (2 + r)⁻¹) * (a * a * (2 + r)⁻¹) := by ring
    _ ≤ 1 * (a * a * (2 + r)⁻¹) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = a * a * (2 + r)⁻¹ := one_mul _

end Magnetic
