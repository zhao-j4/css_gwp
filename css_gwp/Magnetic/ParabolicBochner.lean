module

public import css_gwp.Magnetic.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# The parabolic Bochner inequality

`(∂_s - Δ)|Φ| ≤ |(𝐃_s - 𝐃^ℓ𝐃_ℓ)Φ|` in the sense of distributions on an open subset of
heat-time × space, for every (classical) connection.

Route: the regularised modulus `u_ε = √(|Φ|² + ε²)` is `C²` and satisfies the inequality pointwise
(`fderiv_sub_lap_regNorm_le`); test it against `η ≥ 0`, integrate by parts and let `ε → 0`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

namespace Magnetic

/-! ### Products with compactly supported factors -/

section Products

variable {X : Type*} [TopologicalSpace X] {Ω : Set X} {f κ : X → ℝ}

/-- If `f` is continuous on the open set `Ω` and the continuous function `κ` is supported in `Ω`,
then `f κ` is continuous everywhere. -/
theorem continuous_mul_of_tsupport_subset (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hκ : Continuous κ) (hs : tsupport κ ⊆ Ω) : Continuous fun x => f x * κ x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport κ
  · exact (hf.continuousAt (hΩ.mem_nhds (hs hx))).mul hκ.continuousAt
  · have h0 : (fun x => f x * κ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    exact continuousAt_const.congr h0.symm

/-- If `f` is continuous on the open set `Ω` and `κ` is continuous with compact support in `Ω`,
then `f κ` is integrable. -/
theorem integrable_mul_of_tsupport_subset [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hκ : Continuous κ) (hc : HasCompactSupport κ) (hs : tsupport κ ⊆ Ω) :
    Integrable (fun x => f x * κ x) μ :=
  (continuous_mul_of_tsupport_subset hΩ hf hκ hs).integrable_of_hasCompactSupport hc.mul_left

end Products

/-! ### Integration by parts -/

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {u η : E → ℝ}

private lemma contDiffOn_fderiv_apply {n : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (n + 1) f Ω) (v : E) :
    ContDiffOn ℝ n (fun x => fderiv ℝ f x v) Ω :=
  (hf.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const

private lemma tsupport_fderiv_apply_subset' (η : E → ℝ) (v : E) :
    tsupport (fun x => fderiv ℝ η x v) ⊆ tsupport η :=
  tsupport_fderiv_apply_subset ℝ v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- `∫ u ∂_v η = -∫ (∂_v u) η` for `u ∈ C¹(Ω)`, `η ∈ C¹_c(Ω)`. -/
theorem integral_mul_fderiv_of_tsupport_subset (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) (v : E) :
    ∫ x, u x * fderiv ℝ η x v ∂μ = -∫ x, fderiv ℝ u x v * η x ∂μ := by
  have h1 : ContinuousOn (fun x => fderiv ℝ u x v) Ω :=
    (contDiffOn_fderiv_apply (n := 0) hΩ (by simpa using hu) v).continuousOn
  have h2 : Continuous fun x => fderiv ℝ η x v :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_tsupport_subset hΩ h1 hη.continuous hc hs)
    (integrable_mul_of_tsupport_subset hΩ hu.continuousOn h2 (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset' η v).trans hs))
    (integrable_mul_of_tsupport_subset hΩ hu.continuousOn hη.continuous hc hs)
    (fun x hx => (hu.contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt one_ne_zero)
    fun x _ => hη.differentiable one_ne_zero x

/-- `∫ u ∂_v∂_v η = ∫ (∂_v∂_v u) η` for `u ∈ C²(Ω)`, `η ∈ C²_c(Ω)`. -/
theorem integral_mul_fderiv_fderiv_of_tsupport_subset (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) (v : E) :
    ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ η y v) x v ∂μ =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ u y v) x v * η x ∂μ := by
  have h1 : ContDiffOn ℝ 1 (fun x => fderiv ℝ u x v) Ω :=
    contDiffOn_fderiv_apply hΩ (by rwa [one_add_one_eq_two]) v
  have h2 : ContDiff ℝ 1 fun x => fderiv ℝ η x v :=
    (hη.fderiv_right (by rw [one_add_one_eq_two])).clm_apply contDiff_const
  rw [integral_mul_fderiv_of_tsupport_subset hΩ (hu.of_le one_le_two) h2 (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset' η v).trans hs) v,
    integral_mul_fderiv_of_tsupport_subset hΩ h1 (hη.of_le one_le_two) hc hs v, neg_neg]

end Parts

/-! ### The regularised modulus -/

section RegNorm

variable {X : Type*}

/-- The regularised modulus `u_ε = √(|Φ|² + ε²)`. -/
@[expose] noncomputable def regNorm (ε : ℝ) (Φ : X → ℂ) (x : X) : ℝ :=
  √((conj (Φ x) * Φ x).re + ε ^ 2)

private lemma re_conj_mul_self (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem regNorm_pos {ε : ℝ} (hε : 0 < ε) (Φ : X → ℂ) (x : X) : 0 < regNorm ε Φ x := by
  rw [regNorm, re_conj_mul_self]; positivity

theorem norm_le_regNorm (ε : ℝ) (Φ : X → ℂ) (x : X) : ‖Φ x‖ ≤ regNorm ε Φ x := by
  rw [regNorm, re_conj_mul_self]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

theorem regNorm_le {ε : ℝ} (hε : 0 ≤ ε) (Φ : X → ℂ) (x : X) : regNorm ε Φ x ≤ ‖Φ x‖ + ε := by
  rw [regNorm, re_conj_mul_self]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg (Φ x)) hε]⟩

end RegNorm

/-! ### Its derivatives -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → E →L[ℝ] ℝ} {Φ Ψ : E → ℂ}
  {x : E} {Ω : Set E}

/-- `∂_v Re(Φ̄ Ψ) = Re(conj(𝐃_v Φ) Ψ + Φ̄ 𝐃_v Ψ)`. -/
theorem fderiv_re_conj_mul (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) (v : E) :
    fderiv ℝ (fun y => (conj (Φ y) * Ψ y).re) x v =
      (conj (covD A v Φ x) * Ψ x + conj (Φ x) * covD A v Ψ x).re := by
  have h1 : HasFDerivAt (fun y => conj (Φ y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ Φ x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hΦ.hasFDerivAt
  have h2 := Complex.reCLM.hasFDerivAt.comp x (h1.mul hΨ.hasFDerivAt)
  rw [show (fun y => (conj (Φ y) * Ψ y).re) =
    Complex.reCLM ∘ ((fun y => conj (Φ y)) * Ψ) from rfl, h2.fderiv]
  simp [covD]
  ring

theorem contDiffOn_regNorm {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε) (hΦ : ContDiffOn ℝ n Φ Ω) :
    ContDiffOn ℝ n (regNorm ε Φ) Ω := by
  have h1 : ContDiffOn ℝ n (fun x => (conj (Φ x) * Φ x).re + ε ^ 2) Ω :=
    (Complex.reCLM.contDiff.comp_contDiffOn
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hΦ).mul hΦ)).add contDiffOn_const
  refine h1.sqrt fun x _ => ?_
  rw [re_conj_mul_self]; positivity

/-- `u_ε ∂_v u_ε = Re(Φ̄ 𝐃_v Φ)`. -/
theorem regNorm_mul_fderiv {ε : ℝ} (hε : 0 < ε) (hΦ : DifferentiableAt ℝ Φ x) (v : E) :
    regNorm ε Φ x * fderiv ℝ (regNorm ε Φ) x v = (conj (Φ x) * covD A v Φ x).re := by
  have hd : DifferentiableAt ℝ (regNorm ε Φ) x := by
    have := (contDiffOn_regNorm (n := 1) (Ω := univ) (Φ := fun y : ℂ => y) hε
      contDiffOn_id).contDiffAt (x := Φ x) univ_mem
    exact (this.differentiableAt one_ne_zero).comp x hΦ
  have h1 : fderiv ℝ (fun y => regNorm ε Φ y * regNorm ε Φ y) x v =
      fderiv ℝ (fun y => (conj (Φ y) * Φ y).re + ε ^ 2) x v := by
    congr 2; ext y
    rw [← sq, regNorm, Real.sq_sqrt (by rw [re_conj_mul_self]; positivity)]
  rw [fderiv_fun_mul hd hd, fderiv_add_const, fderiv_re_conj_mul (A := A) hΦ hΦ] at h1
  have h2 : (conj (covD A v Φ x) * Φ x).re = (conj (Φ x) * covD A v Φ x).re := by
    simp; ring
  rw [Complex.add_re, h2] at h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h1
  linarith

private lemma contDiffOn_covD_aux {n : WithTop ℕ∞} (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ n A Ω)
    (hΦ : ContDiffOn ℝ (n + 1) Φ Ω) (v : E) : ContDiffOn ℝ n (covD A v Φ) Ω := by
  have h1 := contDiffOn_fderiv_apply hΩ hΦ v
  have h2 : ContDiffOn ℝ n (fun x => (A x v : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  exact h1.sub ((contDiffOn_const.mul h2).mul (hΦ.of_le le_self_add))

/-- `|𝐃_v Φ|² + Re(Φ̄ 𝐃_v𝐃_v Φ) = (∂_v u_ε)² + u_ε ∂_v∂_v u_ε`, hence
`u_ε ∂_v∂_v u_ε ≥ Re(Φ̄ 𝐃_v𝐃_v Φ)`. -/
theorem le_regNorm_mul_fderiv_fderiv {ε : ℝ} (hε : 0 < ε) (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ 1 A Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) (hx : x ∈ Ω) (v : E) :
    (conj (Φ x) * covD A v (covD A v Φ) x).re ≤
      regNorm ε Φ x * fderiv ℝ (fun y => fderiv ℝ (regNorm ε Φ) y v) x v := by
  have hd : ∀ y ∈ Ω, DifferentiableAt ℝ Φ y := fun y hy =>
    (hΦ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero
  have hu : ContDiffOn ℝ 2 (regNorm ε Φ) Ω := contDiffOn_regNorm hε hΦ
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have hud := (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt two_ne_zero
  have hud' := ((contDiffOn_fderiv_apply hΩ (h2 ▸ hu) v).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hcd := ((contDiffOn_covD_aux hΩ hA (h2 ▸ hΦ) v).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun y => regNorm ε Φ y * fderiv ℝ (regNorm ε Φ) y v) x v =
      fderiv ℝ (fun y => (conj (Φ y) * covD A v Φ y).re) x v := by
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hΩ.mem_nhds hx] with y hy using regNorm_mul_fderiv hε (hd y hy) v
  rw [fderiv_fun_mul hud hud', fderiv_re_conj_mul (A := A) (hd x hx) hcd, Complex.add_re,
    re_conj_mul_self] at h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h1
  have h3 := regNorm_mul_fderiv (A := A) hε (hd x hx) v
  have h4 : |(conj (Φ x) * covD A v Φ x).re| ≤ ‖Φ x‖ * ‖covD A v Φ x‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have hpos := regNorm_pos hε Φ x
  have h5 : |fderiv ℝ (regNorm ε Φ) x v| ≤ ‖covD A v Φ x‖ := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc regNorm ε Φ x * |fderiv ℝ (regNorm ε Φ) x v|
        = |(conj (Φ x) * covD A v Φ x).re| := by rw [← h3, abs_mul, abs_of_pos hpos]
      _ ≤ ‖Φ x‖ * ‖covD A v Φ x‖ := h4
      _ ≤ _ := by gcongr; exact norm_le_regNorm ε Φ x
  have h6 : fderiv ℝ (regNorm ε Φ) x v * fderiv ℝ (regNorm ε Φ) x v ≤ ‖covD A v Φ x‖ ^ 2 := by
    rw [← sq, ← sq_abs]; gcongr
  linarith

end Pointwise

/-! ### The inequality -/

/-- The pointwise inequality `(∂_s - Δ) u_ε ≤ |(𝐃_s - 𝐃^ℓ𝐃_ℓ)Φ|` on `Ω`. -/
theorem fderiv_sub_lap_regNorm_le {Ω : Set HPlane} (hΩ : IsOpen Ω) {A : HPlane → HPlane →L[ℝ] ℝ}
    {Φ : HPlane → ℂ} (hA : ContDiffOn ℝ 1 A Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) {ε : ℝ} (hε : 0 < ε)
    {z : HPlane} (hz : z ∈ Ω) :
    fderiv ℝ (regNorm ε Φ) z es - lap ex (regNorm ε Φ) z ≤ ‖parOp A Φ z‖ := by
  have hpos := regNorm_pos hε Φ z
  refine le_of_mul_le_mul_left ?_ hpos
  have h1 := regNorm_mul_fderiv (A := A) hε
    ((hΦ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero) es
  calc regNorm ε Φ z * (fderiv ℝ (regNorm ε Φ) z es - lap ex (regNorm ε Φ) z)
      ≤ (conj (Φ z) * covD A es Φ z).re -
        ∑ j, (conj (Φ z) * covD A (ex j) (covD A (ex j) Φ) z).re := by
        rw [mul_sub, h1, lap, Finset.mul_sum]
        gcongr with j
        exact le_regNorm_mul_fderiv_fderiv hε hΩ hA hΦ hz (ex j)
    _ = (conj (Φ z) * parOp A Φ z).re := by
        rw [parOp, covLap, mul_sub, Finset.mul_sum, Complex.sub_re, Complex.re_sum]
    _ ≤ ‖conj (Φ z) * parOp A Φ z‖ := Complex.re_le_norm _
    _ = ‖Φ z‖ * ‖parOp A Φ z‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ _ := by gcongr; exact norm_le_regNorm ε Φ z

/-- `(𝐃_s - 𝐃^ℓ𝐃_ℓ)Φ` is continuous when `A ∈ C¹` and `Φ ∈ C²`. -/
theorem continuousOn_parOp {Ω : Set HPlane} (hΩ : IsOpen Ω) {A : HPlane → HPlane →L[ℝ] ℝ}
    {Φ : HPlane → ℂ} (hA : ContDiffOn ℝ 1 A Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) :
    ContinuousOn (parOp A Φ) Ω := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have h1 : ∀ v, ContDiffOn ℝ 1 (covD A v Φ) Ω := contDiffOn_covD_aux hΩ hA (h2 ▸ hΦ)
  refine (h1 es).continuousOn.sub (continuousOn_finsetSum _ fun j _ => ?_)
  exact (contDiffOn_covD_aux (n := 0) hΩ (hA.of_le zero_le_one) (by simpa using h1 (ex j))
    (ex j)).continuousOn

/-- `∫ u (-∂_s - Δ)η = ∫ ((∂_s - Δ)u) η` for `u ∈ C²(Ω)`, `η ∈ C_c^∞(Ω)`. -/
theorem integral_mul_backwardHeat {Ω : Set HPlane} (hΩ : IsOpen Ω) {u η : HPlane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) :
    ∫ z, u z * (-fderiv ℝ η z es - lap ex η z) =
      ∫ z, (fderiv ℝ u z es - lap ex u z) * η z := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  have hη2 : ContDiff ℝ 2 η := by exact_mod_cast contDiff_infty.1 hη 2
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have hd1 : ∀ v, ContDiffOn ℝ 1 (fun z => fderiv ℝ u z v) Ω :=
    contDiffOn_fderiv_apply hΩ (h2 ▸ hu)
  have hd2 : ∀ v, ContinuousOn (fun z => fderiv ℝ (fun y => fderiv ℝ u y v) z v) Ω := fun v =>
    (contDiffOn_fderiv_apply (n := 0) hΩ (by simpa using hd1 v) v).continuousOn
  have hη' : ∀ v, ContDiff ℝ 1 fun z => fderiv ℝ η z v := fun v =>
    (hη2.fderiv_right h2.ge).clm_apply contDiff_const
  have hs1 : ∀ v, tsupport (fun z => fderiv ℝ η z v) ⊆ Ω := fun v =>
    (tsupport_fderiv_apply_subset' η v).trans hηΩ
  have hi1 : Integrable fun z => u z * fderiv ℝ η z es :=
    integrable_mul_of_tsupport_subset hΩ hu.continuousOn (hη' es).continuous
      (hηc.fderiv_apply ℝ es) (hs1 es)
  have hi2 : ∀ j, Integrable fun z => u z * fderiv ℝ (fun y => fderiv ℝ η y (ex j)) z (ex j) :=
    fun j => integrable_mul_of_tsupport_subset hΩ hu.continuousOn
      (((hη' (ex j)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hηc.fderiv_apply ℝ (ex j)).fderiv_apply ℝ (ex j))
      ((tsupport_fderiv_apply_subset' _ _).trans (hs1 (ex j)))
  have hi3 : Integrable fun z => fderiv ℝ u z es * η z :=
    integrable_mul_of_tsupport_subset hΩ (hd1 es).continuousOn hη.continuous hηc hηΩ
  have hi4 : ∀ j, Integrable fun z => fderiv ℝ (fun y => fderiv ℝ u y (ex j)) z (ex j) * η z :=
    fun j => integrable_mul_of_tsupport_subset hΩ (hd2 (ex j)) hη.continuous hηc hηΩ
  calc ∫ z, u z * (-fderiv ℝ η z es - lap ex η z)
      = ∫ z, (-(u z * fderiv ℝ η z es) -
          ∑ j, u z * fderiv ℝ (fun y => fderiv ℝ η y (ex j)) z (ex j)) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [lap, Finset.mul_sum, mul_sub, mul_neg]
    _ = -(∫ z, u z * fderiv ℝ η z es) -
          ∑ j, ∫ z, u z * fderiv ℝ (fun y => fderiv ℝ η y (ex j)) z (ex j) := by
        rw [integral_sub (f := fun z => -(u z * fderiv ℝ η z es)) hi1.neg
          (integrable_finsetSum _ fun j _ => hi2 j), integral_neg,
          integral_finsetSum _ fun j _ => hi2 j]
    _ = (∫ z, fderiv ℝ u z es * η z) -
          ∑ j, ∫ z, fderiv ℝ (fun y => fderiv ℝ u y (ex j)) z (ex j) * η z := by
        rw [integral_mul_fderiv_of_tsupport_subset hΩ (hu.of_le one_le_two) hη1 hηc hηΩ, neg_neg]
        congr 1
        exact Finset.sum_congr rfl fun j _ =>
          integral_mul_fderiv_fderiv_of_tsupport_subset hΩ hu hη2 hηc hηΩ (ex j)
    _ = ∫ z, (fderiv ℝ u z es * η z -
          ∑ j, fderiv ℝ (fun y => fderiv ℝ u y (ex j)) z (ex j) * η z) := by
        rw [integral_sub hi3 (integrable_finsetSum _ fun j _ => hi4 j),
          integral_finsetSum _ fun j _ => hi4 j]
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [lap, Finset.sum_mul, sub_mul]

/-- The function `(∂_s - Δ)u` is continuous on `Ω` for `u ∈ C²(Ω)`. -/
theorem continuousOn_forwardHeat {Ω : Set HPlane} (hΩ : IsOpen Ω) {u : HPlane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) : ContinuousOn (fun z => fderiv ℝ u z es - lap ex u z) Ω := by
  have hd1 : ∀ v, ContDiffOn ℝ 1 (fun z => fderiv ℝ u z v) Ω :=
    contDiffOn_fderiv_apply hΩ (by rwa [one_add_one_eq_two])
  exact (hd1 es).continuousOn.sub (continuousOn_finsetSum _ fun j _ =>
    (contDiffOn_fderiv_apply (n := 0) hΩ (by simpa using hd1 (ex j)) (ex j)).continuousOn)

/-- The function `(-∂_s - Δ)η` is continuous for `η` smooth. -/
theorem continuous_backwardHeat {η : HPlane → ℝ} (hη : ContDiff ℝ ∞ η) :
    Continuous fun z => -fderiv ℝ η z es - lap ex η z := by
  have hη2 : ContDiff ℝ 2 η := by exact_mod_cast contDiff_infty.1 hη 2
  have hη' : ∀ v, ContDiff ℝ 1 fun z => fderiv ℝ η z v := fun v =>
    (hη2.fderiv_right one_add_one_eq_two.le).clm_apply contDiff_const
  exact (hη' es).continuous.neg.sub (continuous_finsetSum _ fun j _ =>
    ((hη' (ex j)).continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- `(-∂_s - Δ)η` is supported in the support of `η`. -/
theorem tsupport_backwardHeat_subset (η : HPlane → ℝ) :
    tsupport (fun z => -fderiv ℝ η z es - lap ex η z) ⊆ tsupport η := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport η)
  by_contra hzη
  apply hz
  have h1 : ∀ v, z ∉ tsupport (fun y => fderiv ℝ η y v) := fun v h =>
    hzη (tsupport_fderiv_apply_subset' η v h)
  have h2 : ∀ v, fderiv ℝ (fun y => fderiv ℝ η y v) z v = 0 := fun v =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ (fun y => fderiv ℝ η y v) x v)
      fun h => h1 v (tsupport_fderiv_apply_subset' _ v h)
  simp only [lap, h2, Finset.sum_const_zero, sub_zero, neg_eq_zero]
  exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ η y es) (h1 es)

/-- **Parabolic Bochner inequality** (diamagnetic lemma of the paper, `eq:bochner-heat`):
`(∂_s - Δ)|Φ| ≤ |(𝐃_s - 𝐃^ℓ𝐃_ℓ)Φ|`, in distribution on an open `Ω ⊆ ℝ × ℝ²`. -/
theorem parabolic_bochner {Ω : Set HPlane} (hΩ : IsOpen Ω) {A : HPlane → HPlane →L[ℝ] ℝ}
    {Φ : HPlane → ℂ} (hA : ContDiffOn ℝ 1 A Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) {η : HPlane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (hη0 : ∀ z, 0 ≤ η z) :
    ∫ z, ‖Φ z‖ * (-fderiv ℝ η z es - lap ex η z) ≤ ∫ z, ‖parOp A Φ z‖ * η z := by
  set κ : HPlane → ℝ := fun z => -fderiv ℝ η z es - lap ex η z with hκ
  have hκc : Continuous κ := continuous_backwardHeat hη
  have hκs : tsupport κ ⊆ Ω := (tsupport_backwardHeat_subset η).trans hηΩ
  have hκk : HasCompactSupport κ := hηc.of_isClosed_subset (isClosed_tsupport κ)
    (tsupport_backwardHeat_subset η)
  have hκi : Integrable κ := hκc.integrable_of_hasCompactSupport hκk
  have hi0 : Integrable fun z => ‖Φ z‖ * κ z :=
    integrable_mul_of_tsupport_subset hΩ hΦ.continuousOn.norm hκc hκk hκs
  have hiP : Integrable fun z => ‖parOp A Φ z‖ * η z :=
    integrable_mul_of_tsupport_subset hΩ (continuousOn_parOp hΩ hA hΦ).norm hη.continuous hηc hηΩ
  have key : ∀ ε : ℝ, 0 < ε →
      ∫ z, ‖Φ z‖ * κ z ≤ (∫ z, ‖parOp A Φ z‖ * η z) + ε * ∫ z, |κ z| := by
    intro ε hε
    have hu : ContDiffOn ℝ 2 (regNorm ε Φ) Ω := contDiffOn_regNorm hε hΦ
    have hi1 : Integrable fun z => regNorm ε Φ z * κ z :=
      integrable_mul_of_tsupport_subset hΩ hu.continuousOn hκc hκk hκs
    have h1 : ∫ z, regNorm ε Φ z * κ z ≤ ∫ z, ‖parOp A Φ z‖ * η z := by
      rw [integral_mul_backwardHeat hΩ hu hη hηc hηΩ]
      refine integral_mono (integrable_mul_of_tsupport_subset hΩ
        (continuousOn_forwardHeat hΩ hu) hη.continuous hηc hηΩ) hiP fun z => ?_
      by_cases hz : z ∈ Ω
      · exact mul_le_mul_of_nonneg_right (fderiv_sub_lap_regNorm_le hΩ hA hΦ hε hz) (hη0 z)
      · have : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hηΩ h)
        simp [this]
    have h2 : ∫ z, ‖Φ z‖ * κ z ≤ ∫ z, (regNorm ε Φ z * κ z + ε * |κ z|) := by
      refine integral_mono hi0 (hi1.add (hκi.abs.const_mul ε)) fun z => ?_
      have h3 : |(regNorm ε Φ z - ‖Φ z‖) * κ z| ≤ ε * |κ z| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (norm_le_regNorm ε Φ z))]
        gcongr
        linarith [regNorm_le hε.le Φ z]
      have h4 := (abs_le.1 h3).1
      change ‖Φ z‖ * κ z ≤ regNorm ε Φ z * κ z + ε * |κ z|
      linarith [sub_mul (regNorm ε Φ z) ‖Φ z‖ (κ z)]
    rw [integral_add hi1 (hκi.abs.const_mul ε), integral_const_mul] at h2
    linarith
  have hlim : Tendsto (fun ε : ℝ => (∫ z, ‖parOp A Φ z‖ * η z) + ε * ∫ z, |κ z|) (𝓝[>] 0)
      (𝓝 (∫ z, ‖parOp A Φ z‖ * η z)) := by
    have : Tendsto (fun ε : ℝ => (∫ z, ‖parOp A Φ z‖ * η z) + ε * ∫ z, |κ z|) (𝓝 0)
        (𝓝 ((∫ z, ‖parOp A Φ z‖ * η z) + 0 * ∫ z, |κ z|)) :=
      tendsto_const_nhds.add (tendsto_id.mul_const _)
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

end Magnetic
