module

public import css_gwp.Configurations.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The examples of Appendix B: gradients in Cartesian coordinates

`HasGrad f v x` says that `f` is differentiable at `x` with partial derivatives `v k`. We compute
the gradients of the potential `exConn` and of the scalar field `exScalar` away from the origin.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

section Grad

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` is differentiable at `x` and `∂_k f(x) = v k`. -/
def HasGrad (f : Plane → F) (v : Fin 2 → F) (x : Plane) : Prop :=
  ∃ L : Plane →L[ℝ] F, HasFDerivAt f L x ∧ ∀ k, L (e k) = v k

/-- The partial derivatives of a function with a gradient. -/
theorem HasGrad.fderiv_e {f : Plane → F} {v : Fin 2 → F} {x : Plane} (h : HasGrad f v x)
    (k : Fin 2) : fderiv ℝ f x (e k) = v k := by
  obtain ⟨L, hL, h⟩ := h
  rw [hL.fderiv, h]

/-- A function with a gradient is differentiable. -/
theorem HasGrad.differentiableAt {f : Plane → F} {v : Fin 2 → F} {x : Plane}
    (h : HasGrad f v x) : DifferentiableAt ℝ f x := by
  obtain ⟨L, hL, -⟩ := h
  exact hL.differentiableAt

/-- A differentiable function has the gradient given by its derivative. -/
theorem _root_.DifferentiableAt.hasGrad {f : Plane → F} {x : Plane}
    (h : DifferentiableAt ℝ f x) : HasGrad f (fun k => _root_.fderiv ℝ f x (e k)) x :=
  ⟨_, h.hasFDerivAt, fun _ => rfl⟩

/-- Change the values of the partial derivatives. -/
theorem HasGrad.congr_val {f : Plane → F} {v w : Fin 2 → F} {x : Plane} (h : HasGrad f v x)
    (hw : ∀ k, v k = w k) : HasGrad f w x := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, fun k => (h k).trans (hw k)⟩

/-- The gradient only depends on the germ. -/
theorem HasGrad.congr_fun {f g : Plane → F} {v : Fin 2 → F} {x : Plane} (h : HasGrad f v x)
    (hg : g =ᶠ[𝓝 x] f) : HasGrad g v x := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL.congr_of_eventuallyEq hg, h⟩

/-- Gradient of a constant. -/
theorem hasGrad_const (c : F) (x : Plane) : HasGrad (fun _ => c) (fun _ => 0) x :=
  ⟨0, hasFDerivAt_const c x, fun _ => rfl⟩

/-- Gradient of a sum. -/
theorem HasGrad.add {f g : Plane → F} {v w : Fin 2 → F} {x : Plane} (hf : HasGrad f v x)
    (hg : HasGrad g w x) : HasGrad (fun y => f y + g y) (fun k => v k + w k) x := by
  obtain ⟨L, hL, h⟩ := hf
  obtain ⟨M, hM, h'⟩ := hg
  exact ⟨L + M, hL.add hM, fun k => by simp [h, h']⟩

/-- Chain rule with a function of one real variable. -/
theorem HasGrad.comp_real {h : Plane → ℝ} {v : Fin 2 → ℝ} {x : Plane} {g : ℝ → F} {g' : F}
    (hg : HasDerivAt g g' (h x)) (hh : HasGrad h v x) :
    HasGrad (fun y => g (h y)) (fun k => v k • g') x := by
  obtain ⟨L, hL, h1⟩ := hh
  exact ⟨_, hg.hasFDerivAt.comp x hL, fun k => by simp [h1]⟩

end Grad

/-- Product rule. -/
theorem HasGrad.mul {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : Plane → 𝔸}
    {v w : Fin 2 → 𝔸} {x : Plane} (hf : HasGrad f v x) (hg : HasGrad g w x) :
    HasGrad (fun y => f y * g y) (fun k => v k * g x + f x * w k) x := by
  obtain ⟨L, hL, h⟩ := hf
  obtain ⟨M, hM, h'⟩ := hg
  exact ⟨_, hL.mul hM, fun k => by simp [h, h']; ring⟩

/-- Gradient of a real function viewed as a complex function. -/
theorem HasGrad.ofReal {f : Plane → ℝ} {v : Fin 2 → ℝ} {x : Plane} (h : HasGrad f v x) :
    HasGrad (fun y => (f y : ℂ)) (fun k => (v k : ℂ)) x :=
  (h.comp_real (g := fun t : ℝ => (t : ℂ)) (hasDerivAt_id (f x)).ofReal_comp).congr_val
    fun k => by simp

/-- Gradient of a coordinate function. -/
theorem hasGrad_coord (j : Fin 2) (x : Plane) :
    HasGrad (fun y : Plane => y j) (fun k => if k = j then 1 else 0) x :=
  ⟨EuclideanSpace.proj j, (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt, fun k => by
    simp [e, eq_comm]⟩

/-- Gradient of the radius. -/
theorem hasGrad_norm {x : Plane} (hx : x ≠ 0) :
    HasGrad (fun y : Plane => ‖y‖) (fun k => x k / ‖x‖) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  have h' : HasFDerivAt (fun y : Plane => ‖y‖)
      ((1 / (2 * √(‖x‖ ^ 2))) • 2 • (innerSL ℝ x)) x := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp
  refine ⟨_, h', fun k => ?_⟩
  have : inner ℝ x (e k) = x k := by
    simp [e, EuclideanSpace.inner_single_right]
  simp [this]
  field_simp

/-- Gradient of a radial function. -/
theorem hasGrad_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {g' : F}
    {x : Plane} (hx : x ≠ 0) (hg : HasDerivAt g g' ‖x‖) :
    HasGrad (fun y : Plane => g ‖y‖) (fun k => (x k / ‖x‖) • g') x :=
  (hasGrad_norm hx).comp_real hg

/-- Gradient of the inverse radius. -/
theorem hasGrad_inv_norm {x : Plane} (hx : x ≠ 0) :
    HasGrad (fun y : Plane => ‖y‖⁻¹) (fun k => -(x k / ‖x‖) / ‖x‖ ^ 2) x :=
  (hasGrad_radial hx (hasDerivAt_inv (norm_ne_zero_iff.2 hx))).congr_val fun k => by
    simp only [smul_eq_mul]; ring

/-- Gradient of the direction cosine `x_j / r`. -/
theorem hasGrad_unit (j : Fin 2) {x : Plane} (hx : x ≠ 0) :
    HasGrad (fun y : Plane => y j / ‖y‖)
      (fun k => ((if k = j then 1 else 0) - x j / ‖x‖ * (x k / ‖x‖)) / ‖x‖) x := by
  have h := (hasGrad_coord j x).mul (hasGrad_inv_norm hx)
  refine (h.congr_fun (Eventually.of_forall fun y => div_eq_mul_inv _ _)).congr_val fun k => ?_
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp
  ring

/-- The angular field `∇θ`, so that `dθ = ∑_k τ_k dx_k`. -/
@[expose] noncomputable def exTau (k : Fin 2) (x : Plane) : ℝ :=
  (if k = 0 then -x 1 else x 0) / ‖x‖ ^ 2

/-- The squared radius in coordinates. -/
theorem plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Gradient of `τ_k`. -/
theorem hasGrad_exTau (k : Fin 2) {x : Plane} (hx : x ≠ 0) :
    HasGrad (exTau k)
      (fun j => (if k = 0 then -(if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)) / ‖x‖ ^ 2
        - 2 * exTau k x * (x j / ‖x‖) / ‖x‖) x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 := (hasGrad_inv_norm hx).mul (hasGrad_inv_norm hx)
  have hn : HasGrad (fun y : Plane => if k = 0 then -y 1 else y 0)
      (fun j => if k = 0 then -(if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)) x := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      exact ((hasGrad_coord 1 x).comp_real (g := fun t : ℝ => -t)
        (hasDerivAt_neg _)).congr_val fun j => by simp
    · simp only [hk, ite_false]
      exact hasGrad_coord 0 x
  refine ((hn.mul h2).congr_fun (Eventually.of_forall fun y => ?_)).congr_val fun j => ?_
  · simp only [exTau]; ring
  · simp only [exTau]; field_simp; ring

/-- The phase `e^{i log^γ(2+r)} e^{i(nθ + α sin θ)}` of the example. -/
@[expose] noncomputable def exPhase (n : ℤ) (α γ : ℝ) (x : Plane) : ℂ :=
  Complex.exp (Complex.I * ((Real.log (2 + ‖x‖) ^ γ : ℝ) : ℂ)) *
    (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)) ^ n *
      Complex.exp (Complex.I * ((α * (x 1 / ‖x‖) : ℝ) : ℂ))

/-- The scalar field is the cutoff times the phase. -/
theorem exScalar_eq (ρ : ℝ → ℝ) (n : ℤ) (α γ : ℝ) (x : Plane) :
    exScalar ρ n α γ x = ((1 - ρ ‖x‖ : ℝ) : ℂ) * exPhase n α γ x := by
  simp only [exScalar, exPhase]; ring

/-- The potential in terms of `τ`. -/
theorem exConn_eq (ρ : ℝ → ℝ) (n : ℤ) (α : ℝ) (k : Fin 2) (x : Plane) :
    exConn ρ n α k x = (1 - ρ ‖x‖) * (n + α * (x 0 / ‖x‖)) * exTau k x := rfl

/-- `(x₁ + i x₂)/r` has modulus one. -/
theorem norm_exUnit {x : Plane} (hx : x ≠ 0) :
    ‖((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)‖ = 1 := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ = ‖x‖ := by
    rw [mul_comm, Complex.norm_add_mul_I, ← plane_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_div, h, Complex.norm_real, norm_norm, div_self hr]

/-- The phase has modulus one away from the origin. -/
theorem norm_exPhase (n : ℤ) (α γ : ℝ) {x : Plane} (hx : x ≠ 0) : ‖exPhase n α γ x‖ = 1 := by
  rw [exPhase, norm_mul, norm_mul, norm_zpow, norm_exUnit hx, one_zpow,
    Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]
  simp

/-- `log(2 + r)` is positive for `r ≥ 0`. -/
theorem log_two_add_pos {r : ℝ} (hr : 0 ≤ r) : 0 < Real.log (2 + r) :=
  Real.log_pos (by linarith)

/-- The derivative of `log^γ(2 + r)`. -/
theorem hasDerivAt_logPow (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun t => Real.log (2 + t) ^ γ)
      (γ * (Real.log (2 + r) ^ (γ - 1) * (2 + r)⁻¹)) r := by
  have h2 : (2 + r) ≠ 0 := by positivity
  have h := (((hasDerivAt_id r).const_add 2).log h2).rpow_const (p := γ)
    (Or.inl (log_two_add_pos hr).ne')
  refine h.congr_deriv ?_
  simp only [id_eq, one_div]; ring

/-- Gradient of the phase. -/
theorem hasGrad_exPhase (n : ℤ) (α γ : ℝ) {x : Plane} (hx : x ≠ 0) :
    HasGrad (exPhase n α γ)
      (fun k => Complex.I *
        (((γ * (Real.log (2 + ‖x‖) ^ (γ - 1) * (2 + ‖x‖)⁻¹) * (x k / ‖x‖) +
          (n + α * (x 0 / ‖x‖)) * exTau k x : ℝ)) : ℂ) * exPhase n α γ x) x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hrC : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hr
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := fun t => by
    have := (((hasDerivAt_id t).ofReal_comp).const_mul Complex.I).cexp
    simpa using this
  have h1 := (hasGrad_radial hx (hasDerivAt_logPow γ (norm_nonneg x))).comp_real (hexp _)
  set u : Plane → ℂ := fun y => ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / (‖y‖ : ℂ) with hu_def
  have hu0 : u x ≠ 0 := by
    have := norm_exUnit hx
    exact norm_ne_zero_iff.1 (by simp only [hu_def]; rw [this]; exact one_ne_zero)
  have hu : HasGrad u (fun k => Complex.I * (exTau k x : ℂ) * u x) x := by
    have hnum := (hasGrad_coord 0 x).ofReal.add
      ((hasGrad_const Complex.I x).mul (hasGrad_coord 1 x).ofReal)
    refine ((hnum.mul (hasGrad_inv_norm hx).ofReal).congr_fun
      (Eventually.of_forall fun y => ?_)).congr_val fun k => ?_
    · simp only [hu_def, div_eq_mul_inv, Complex.ofReal_inv]
    · have hsq : (‖x‖ : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
        exact_mod_cast plane_norm_sq x
      fin_cases k <;> simp [exTau, hu_def] <;> field_simp <;> rw [hsq] <;> ring_nf <;>
        simp only [Complex.I_sq] <;> ring
  obtain ⟨L, hL, hLe⟩ := hu
  have h2 : HasGrad (fun y => u y ^ n)
      (fun k => Complex.I * (n : ℂ) * (exTau k x : ℂ) * u x ^ n) x := by
    refine ⟨_, (hasDerivAt_zpow n (u x) (Or.inl hu0)).comp_hasFDerivAt x hL, fun k => ?_⟩
    have : u x ^ n = u x ^ (n - 1) * u x := by
      rw [← zpow_add_one₀ hu0, sub_add_cancel]
    simp only [smul_apply, hLe, smul_eq_mul, this]; ring
  have h3 := ((hasGrad_const α x).mul (hasGrad_unit 1 hx)).comp_real (hexp _)
  refine ((h1.mul h2).mul h3).congr_val fun k => ?_
  have hτ : (if k = 1 then 1 else 0) - x 1 / ‖x‖ * (x k / ‖x‖) =
      x 0 * exTau k x := by
    have hsq := plane_norm_sq x
    fin_cases k
    · simp [exTau]; ring
    · simp [exTau]; field_simp; linear_combination hsq
  have hτ' : α * (((if k = 1 then 1 else 0) - x 1 / ‖x‖ * (x k / ‖x‖)) / ‖x‖) =
      α * (x 0 / ‖x‖) * exTau k x := by rw [hτ]; ring
  simp only [zero_mul, zero_add, hτ', exPhase, hu_def, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- Gradient of the potential away from the origin. -/
theorem hasGrad_exConn {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (n : ℤ) (α : ℝ) (k : Fin 2)
    {x : Plane} (hx : x ≠ 0) :
    HasGrad (exConn ρ n α k) (fun j =>
      (-(x j / ‖x‖ * deriv ρ ‖x‖) * (n + α * (x 0 / ‖x‖)) +
        (1 - ρ ‖x‖) * (α * (((if j = 0 then 1 else 0) - x 0 / ‖x‖ * (x j / ‖x‖)) / ‖x‖))) *
          exTau k x +
      (1 - ρ ‖x‖) * (n + α * (x 0 / ‖x‖)) *
        ((if k = 0 then -(if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)) / ‖x‖ ^ 2
          - 2 * exTau k x * (x j / ‖x‖) / ‖x‖)) x := by
  have h1 : HasDerivAt (fun t => 1 - ρ t) (-deriv ρ ‖x‖) ‖x‖ :=
    ((hρ.differentiable (by simp)) ‖x‖).hasDerivAt.const_sub 1
  have h2 := (hasGrad_const (n : ℝ) x).add ((hasGrad_const α x).mul (hasGrad_unit 0 hx))
  refine (((hasGrad_radial hx h1).mul h2).mul (hasGrad_exTau k hx)).congr_val fun j => ?_
  simp only [zero_mul, zero_add, smul_eq_mul]
  ring

/-- Gradient of the scalar field away from the origin. -/
theorem hasGrad_exScalar {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (n : ℤ) (α γ : ℝ)
    {x : Plane} (hx : x ≠ 0) :
    HasGrad (exScalar ρ n α γ) (fun k =>
      (-((x k / ‖x‖ * deriv ρ ‖x‖ : ℝ) : ℂ) + ((1 - ρ ‖x‖ : ℝ) : ℂ) * Complex.I *
        ((γ * (Real.log (2 + ‖x‖) ^ (γ - 1) * (2 + ‖x‖)⁻¹) * (x k / ‖x‖) +
          (n + α * (x 0 / ‖x‖)) * exTau k x : ℝ) : ℂ)) * exPhase n α γ x) x := by
  have h1 : HasDerivAt (fun t => 1 - ρ t) (-deriv ρ ‖x‖) ‖x‖ :=
    ((hρ.differentiable (by simp)) ‖x‖).hasDerivAt.const_sub 1
  have h := (hasGrad_radial hx h1).ofReal.mul (hasGrad_exPhase n α γ hx)
  refine (h.congr_fun (Eventually.of_forall fun y => exScalar_eq ρ n α γ y)).congr_val
    fun k => ?_
  simp only [smul_eq_mul]
  push_cast
  ring

/-- The covariant derivative of the scalar field of the example, away from the origin. -/
theorem covD_exScalar {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (n : ℤ) (α γ : ℝ)
    {x : Plane} (hx : x ≠ 0) (k : Fin 2) :
    covD (conn (exConn ρ n α)) (e k) (exScalar ρ n α γ) x =
      ((-((x k / ‖x‖ * deriv ρ ‖x‖ : ℝ) : ℂ) + ((1 - ρ ‖x‖ : ℝ) : ℂ) * Complex.I *
        ((γ * (Real.log (2 + ‖x‖) ^ (γ - 1) * (2 + ‖x‖)⁻¹) * (x k / ‖x‖) : ℝ) : ℂ)) +
        Complex.I * (((1 - ρ ‖x‖) * ρ ‖x‖ * (n + α * (x 0 / ‖x‖)) * exTau k x : ℝ) : ℂ)) *
          exPhase n α γ x := by
  have hc : conn (exConn ρ n α) x (e k) = exConn ρ n α k x := by
    fin_cases k <;> simp [conn, e, Fin.sum_univ_two]
  rw [covD, (hasGrad_exScalar hρ n α γ hx).fderiv_e, hc, exScalar_eq, exConn_eq]
  push_cast
  ring

end Magnetic
