module

public import css_gwp.Magnetic.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Calculus of covariant derivatives

Pointwise calculus of `covD`, `curv`, `covLap` and of the iterated derivatives `iterCovD`, `iterD`:
linearity, Leibniz rules, smoothness on open sets, dependence on the values on an open set only, and
restriction to a heat-time slice.

## Main statements

* `contDiffOn_covD`, `contDiffOn_iterCovD`, `contDiffOn_curv`, `contDiffOn_iterD`,
  `contDiffOn_parOp`: smoothness on an open set.
* `iterCovD_congr`, `iterD_congr`, `iterCovD_append`, `iterCovD_zero`, `iterD_ofReal`.
* `iterCovD_slice`, `iterD_slice`: spatial derivatives on `(0, S) × ℝ²` are derivatives on the
  slices `{s} × ℝ²`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : E → E →L[ℝ] ℝ} {Φ Ψ : E → ℂ} {x : E}

/-- Unfolding lemma: `𝐃_v Φ(x) = ∂_v Φ(x) - i A_v(x) Φ(x)`. -/
theorem covD_apply (A : E → E →L[ℝ] ℝ) (v : E) (Φ : E → ℂ) (x : E) :
    covD A v Φ x = fderiv ℝ Φ x v - Complex.I * (A x v : ℂ) * Φ x := rfl

/-- Unfolding lemma: `F_{vw}(x) = ∂_v A_w(x) - ∂_w A_v(x)`. -/
theorem curv_apply (A : E → E →L[ℝ] ℝ) (v w x : E) :
    curv A v w x = fderiv ℝ (fun y => A y w) x v - fderiv ℝ (fun y => A y v) x w := rfl

/-- `F_{vw} = -F_{wv}`. -/
theorem curv_antisymm (A : E → E →L[ℝ] ℝ) (v w : E) :
    curv A v w = fun x => -curv A w v x := by
  funext x
  simp only [curv_apply]
  ring

/-- `F_{vv} = 0`. -/
@[simp] theorem curv_self (A : E → E →L[ℝ] ℝ) (v : E) : curv A v v = 0 := by
  funext x
  simp [curv_apply]

/-! ### Differentiability of components -/

/-- The components of a connection differentiable at `x` are differentiable at `x`. -/
theorem differentiableAt_apply_conn (hA : DifferentiableAt ℝ A x) (w : E) :
    DifferentiableAt ℝ (fun y => A y w) x :=
  hA.clm_apply (differentiableAt_const w)

/-- The components of a connection which is `Cⁿ` at `x` are `Cⁿ` at `x`. -/
theorem contDiffAt_apply_conn {n : WithTop ℕ∞} (hA : ContDiffAt ℝ n A x) (w : E) :
    ContDiffAt ℝ n (fun y => A y w) x :=
  hA.clm_apply contDiffAt_const

/-- The derivative of a real function regarded as complex valued. -/
theorem fderiv_ofReal {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y => (f y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [h.fderiv]
  simp

/-- A differentiable real function is differentiable as a complex valued function. -/
theorem differentiableAt_ofReal {f : E → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x hf

/-- A `Cⁿ` real function is `Cⁿ` as a complex valued function. -/
theorem contDiffAt_ofReal {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => (f y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

/-- `∂_v f` is `Cⁿ` at `x` if `f` is `Cⁿ⁺¹` at `x`. -/
theorem contDiffAt_fderiv_apply {n m : WithTop ℕ∞} {f : E → F} (hf : ContDiffAt ℝ m f x)
    (hnm : n + 1 ≤ m) (v : E) : ContDiffAt ℝ n (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right hnm).clm_apply contDiffAt_const

/-- `∂_t ∂_u f = D²f (t, u)`. -/
theorem fderiv_fderiv_apply {f : E → F} (hf : ContDiffAt ℝ 2 f x) (t u : E) :
    fderiv ℝ (fun y => fderiv ℝ f y u) x t = fderiv ℝ (fderiv ℝ f) x t u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp

/-- `∂_v ∂_w f = ∂_w ∂_v f` at a point where `f` is `C²`. -/
theorem fderiv_apply_comm {f : E → F} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  rw [fderiv_fderiv_apply hf, fderiv_fderiv_apply hf]
  exact (hf.isSymmSndFDerivAt (by simp)) v w

/-! ### Regularity at a point -/

/-- `𝐃_v Φ` is `Cⁿ` at `x` if `A` is `Cⁿ` and `Φ` is `Cⁿ⁺¹` at `x`. -/
theorem contDiffAt_covD {n m : WithTop ℕ∞} (hA : ContDiffAt ℝ n A x) (hΦ : ContDiffAt ℝ m Φ x)
    (hnm : n + 1 ≤ m) (v : E) : ContDiffAt ℝ n (covD A v Φ) x :=
  (contDiffAt_fderiv_apply hΦ hnm v).sub
    ((contDiffAt_const.mul (contDiffAt_ofReal (contDiffAt_apply_conn hA v))).mul
      (hΦ.of_le (le_self_add.trans hnm)))

/-- `F_{vw}` is `Cⁿ` at `x` if `A` is `Cⁿ⁺¹` at `x`. -/
theorem contDiffAt_curv {n m : WithTop ℕ∞} (hA : ContDiffAt ℝ m A x) (hnm : n + 1 ≤ m) (v w : E) :
    ContDiffAt ℝ n (curv A v w) x :=
  (contDiffAt_fderiv_apply (contDiffAt_apply_conn hA w) hnm v).sub
    (contDiffAt_fderiv_apply (contDiffAt_apply_conn hA v) hnm w)

/-- `𝐃^j 𝐃_j Φ` is `Cⁿ` at `x` if `A` is `Cⁿ⁺¹` and `Φ` is `Cⁿ⁺²` at `x`. -/
theorem contDiffAt_covLap {ι : Type*} [Fintype ι] {n m : WithTop ℕ∞} (hA : ContDiffAt ℝ (n + 1) A x)
    (hΦ : ContDiffAt ℝ m Φ x) (hnm : n + 1 + 1 ≤ m) (d : ι → E) :
    ContDiffAt ℝ n (covLap A d Φ) x :=
  ContDiffAt.sum fun j _ => contDiffAt_covD (hA.of_le le_self_add)
    (contDiffAt_covD hA hΦ hnm (d j)) le_rfl (d j)

/-! ### Linearity and Leibniz rules -/

/-- `𝐃_v Φ(x)` depends on the germ of `Φ` at `x` only. -/
theorem covD_congr_of_eventuallyEq (h : Φ =ᶠ[𝓝 x] Ψ) (A : E → E →L[ℝ] ℝ) (v : E) :
    covD A v Φ x = covD A v Ψ x := by
  rw [covD_apply, covD_apply, h.fderiv_eq, h.eq_of_nhds]

/-- If `Φ = Ψ` near `x`, then `𝐃_v Φ = 𝐃_v Ψ` near `x`. -/
theorem covD_eventuallyEq (h : Φ =ᶠ[𝓝 x] Ψ) (A : E → E →L[ℝ] ℝ) (v : E) :
    covD A v Φ =ᶠ[𝓝 x] covD A v Ψ :=
  h.eventuallyEq_nhds.mono fun _ hy => covD_congr_of_eventuallyEq hy A v

/-- `𝐃^j 𝐃_j Φ(x)` depends on the germ of `Φ` at `x` only. -/
theorem covLap_congr_of_eventuallyEq {ι : Type*} [Fintype ι] (h : Φ =ᶠ[𝓝 x] Ψ)
    (A : E → E →L[ℝ] ℝ) (d : ι → E) : covLap A d Φ x = covLap A d Ψ x :=
  Finset.sum_congr rfl fun j _ =>
    covD_congr_of_eventuallyEq (covD_eventuallyEq h A (d j)) A (d j)

/-- `𝐃_v (Φ + Ψ) = 𝐃_v Φ + 𝐃_v Ψ`. -/
theorem covD_add (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) (v : E) :
    covD A v (fun y => Φ y + Ψ y) x = covD A v Φ x + covD A v Ψ x := by
  simp only [covD_apply]
  rw [fderiv_fun_add hΦ hΨ, add_apply]
  ring

/-- `𝐃_v (Φ - Ψ) = 𝐃_v Φ - 𝐃_v Ψ`. -/
theorem covD_sub (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) (v : E) :
    covD A v (fun y => Φ y - Ψ y) x = covD A v Φ x - covD A v Ψ x := by
  simp only [covD_apply]
  rw [fderiv_fun_sub hΦ hΨ, sub_apply]
  ring

/-- Leibniz rule `𝐃_v (c Φ) = (∂_v c) Φ + c 𝐃_v Φ` for a scalar factor. -/
theorem covD_mul {c : E → ℂ} (hc : DifferentiableAt ℝ c x) (hΦ : DifferentiableAt ℝ Φ x) (v : E) :
    covD A v (fun y => c y * Φ y) x = fderiv ℝ c x v * Φ x + c x * covD A v Φ x := by
  simp only [covD_apply]
  rw [fderiv_fun_mul hc hΦ]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Leibniz rule for a real factor. -/
theorem covD_ofReal_mul {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (hΦ : DifferentiableAt ℝ Φ x)
    (v : E) : covD A v (fun y => (f y : ℂ) * Φ y) x =
      ((fderiv ℝ f x v : ℝ) : ℂ) * Φ x + (f x : ℂ) * covD A v Φ x := by
  rw [covD_mul (differentiableAt_ofReal hf) hΦ, fderiv_ofReal hf]

/-- `𝐃_v (c Φ) = c 𝐃_v Φ` for a constant `c`. -/
theorem covD_const_mul (c : ℂ) (hΦ : DifferentiableAt ℝ Φ x) (v : E) :
    covD A v (fun y => c * Φ y) x = c * covD A v Φ x := by
  rw [covD_mul (differentiableAt_const c) hΦ]
  simp

/-- `𝐃_v` commutes with finite sums. -/
theorem covD_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : E) :
    covD A v (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, covD A v (f i) x := by
  simp only [covD_apply]
  rw [fderiv_fun_sum hf]
  simp [Finset.sum_sub_distrib, Finset.mul_sum]

/-- `𝐃_w Φ` is differentiable at `x` if `A` is differentiable and `Φ` is `C²` at `x`. -/
theorem differentiableAt_covD (hA : DifferentiableAt ℝ A x) (hΦ : ContDiffAt ℝ 2 Φ x) (w : E) :
    DifferentiableAt ℝ (covD A w Φ) x :=
  ((contDiffAt_fderiv_apply (n := 1) hΦ (by norm_num) w).differentiableAt (by norm_num)).sub
    (((differentiableAt_ofReal (differentiableAt_apply_conn hA w)).const_mul Complex.I).mul
      (hΦ.differentiableAt (by norm_num)))

/-- The second covariant derivative in terms of partial derivatives. -/
theorem covD_covD (hA : DifferentiableAt ℝ A x) (hΦ : ContDiffAt ℝ 2 Φ x) (v w : E) :
    covD A v (covD A w Φ) x =
      fderiv ℝ (fun y => fderiv ℝ Φ y w) x v
        - Complex.I * (((fderiv ℝ (fun y => A y w) x v : ℝ) : ℂ) * Φ x
            + (A x w : ℂ) * fderiv ℝ Φ x v)
        - Complex.I * (A x v : ℂ) * (fderiv ℝ Φ x w - Complex.I * (A x w : ℂ) * Φ x) := by
  have hAw := differentiableAt_apply_conn hA w
  have hΦ1 : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ Φ y w) x :=
    (contDiffAt_fderiv_apply (n := 1) hΦ (by norm_num) w).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun y => Complex.I * (A y w : ℂ)) x :=
    (differentiableAt_ofReal hAw).const_mul Complex.I
  have h3 : fderiv ℝ (covD A w Φ) x v = fderiv ℝ (fun y => fderiv ℝ Φ y w) x v
      - Complex.I * (((fderiv ℝ (fun y => A y w) x v : ℝ) : ℂ) * Φ x
        + (A x w : ℂ) * fderiv ℝ Φ x v) := by
    change fderiv ℝ (fun y => fderiv ℝ Φ y w - Complex.I * (A y w : ℂ) * Φ y) x v = _
    rw [fderiv_fun_sub h1 (h2.fun_mul hΦ1), fderiv_fun_mul h2 hΦ1,
      fderiv_const_mul (differentiableAt_ofReal hAw)]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, fderiv_ofReal hAw]
    ring
  rw [covD_apply A v, h3, covD_apply]

/-- `𝐃^j 𝐃_j (Φ - Ψ) = 𝐃^j 𝐃_j Φ - 𝐃^j 𝐃_j Ψ`. -/
theorem covLap_sub {ι : Type*} [Fintype ι] (hA : DifferentiableAt ℝ A x) (hΦ : ContDiffAt ℝ 2 Φ x)
    (hΨ : ContDiffAt ℝ 2 Ψ x) (d : ι → E) :
    covLap A d (fun y => Φ y - Ψ y) x = covLap A d Φ x - covLap A d Ψ x := by
  have h : ∀ v, covD A v (fun y => Φ y - Ψ y) =ᶠ[𝓝 x] fun y => covD A v Φ y - covD A v Ψ y := by
    intro v
    filter_upwards [hΦ.eventually (by simp), hΨ.eventually (by simp)] with y h1 h2
    exact covD_sub (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) v
  unfold covLap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covD_congr_of_eventuallyEq (h (d j)),
    covD_sub (differentiableAt_covD hA hΦ _) (differentiableAt_covD hA hΨ _)]

end Pointwise

/-! ### Iterated derivatives on open sets -/

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
  {Ω : Set E} {A : E → E →L[ℝ] ℝ} {Φ Ψ : E → ℂ}

/-- `∂_v f` is smooth on `Ω` if `f` is. -/
theorem contDiffOn_fderiv_apply {f : E → F} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (v : E) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) Ω := fun _ hx =>
  (contDiffAt_fderiv_apply (hf.contDiffAt (hΩ.mem_nhds hx)) le_rfl v).contDiffWithinAt

/-- `𝐃_v Φ` is smooth on `Ω` if `A` and `Φ` are. -/
theorem contDiffOn_covD (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (v : E) : ContDiffOn ℝ ∞ (covD A v Φ) Ω := fun _ hx =>
  (contDiffAt_covD (hA.contDiffAt (hΩ.mem_nhds hx)) (hΦ.contDiffAt (hΩ.mem_nhds hx)) le_rfl
    v).contDiffWithinAt

/-- `F_{vw}` is smooth on `Ω` if `A` is. -/
theorem contDiffOn_curv (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (v w : E) :
    ContDiffOn ℝ ∞ (curv A v w) Ω := fun _ hx =>
  (contDiffAt_curv (hA.contDiffAt (hΩ.mem_nhds hx)) le_rfl v w).contDiffWithinAt

/-- `𝐃^j 𝐃_j Φ` is smooth on `Ω` if `A` and `Φ` are. -/
theorem contDiffOn_covLap [Fintype ι] (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (d : ι → E) : ContDiffOn ℝ ∞ (covLap A d Φ) Ω :=
  ContDiffOn.sum fun j _ => contDiffOn_covD hΩ hA (contDiffOn_covD hΩ hA hΦ (d j)) (d j)

/-- `𝐃_J Φ` is smooth on `Ω` for every word `J` if `A` and `Φ` are. -/
theorem contDiffOn_iterCovD (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (d : ι → E) (J : List ι) : ContDiffOn ℝ ∞ (iterCovD A d J Φ) Ω := by
  induction J with
  | nil => exact hΦ
  | cons j J ih => exact contDiffOn_covD hΩ hA ih (d j)

/-- `∂_J f` is smooth on `Ω` for every word `J` if `f` is. -/
theorem contDiffOn_iterD {f : E → F} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (d : ι → E)
    (J : List ι) : ContDiffOn ℝ ∞ (iterD d J f) Ω := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact contDiffOn_fderiv_apply hΩ ih (d j)

/-- `𝐃_v Φ` on an open set depends on the values of `Φ` on this set only. -/
theorem covD_congr (hΩ : IsOpen Ω) (h : EqOn Φ Ψ Ω) (v : E) :
    EqOn (covD A v Φ) (covD A v Ψ) Ω := fun _ hx =>
  covD_congr_of_eventuallyEq (h.eventuallyEq_of_mem (hΩ.mem_nhds hx)) A v

/-- `𝐃_J Φ` on an open set depends on the values of `Φ` on this set only. -/
theorem iterCovD_congr (hΩ : IsOpen Ω) {d : ι → E} (h : EqOn Φ Ψ Ω) (J : List ι) :
    EqOn (iterCovD A d J Φ) (iterCovD A d J Ψ) Ω := by
  induction J with
  | nil => exact h
  | cons j J ih => exact covD_congr hΩ ih (d j)

/-- `∂_J f` on an open set depends on the values of `f` on this set only. -/
theorem iterD_congr (hΩ : IsOpen Ω) {d : ι → E} {f g : E → F} (h : EqOn f g Ω) (J : List ι) :
    EqOn (iterD d J f) (iterD d J g) Ω := by
  induction J with
  | nil => exact h
  | cons j J ih =>
    intro x hx
    change fderiv ℝ (iterD d J f) x (d j) = fderiv ℝ (iterD d J g) x (d j)
    rw [(ih.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq]

/-- `𝐃_J Φ = Φ` for the empty word `J`. -/
@[simp] theorem iterCovD_nil (A : E → E →L[ℝ] ℝ) (d : ι → E) (Φ : E → ℂ) :
    iterCovD A d [] Φ = Φ := rfl

/-- `𝐃_{jJ} Φ = 𝐃_j 𝐃_J Φ`. -/
theorem iterCovD_cons (A : E → E →L[ℝ] ℝ) (d : ι → E) (j : ι) (J : List ι) (Φ : E → ℂ) :
    iterCovD A d (j :: J) Φ = covD A (d j) (iterCovD A d J Φ) := rfl

/-- `∂_J f = f` for the empty word `J`. -/
@[simp] theorem iterD_nil (d : ι → E) (f : E → F) : iterD d [] f = f := rfl

/-- `∂_{jJ} f = ∂_j ∂_J f`. -/
theorem iterD_cons (d : ι → E) (j : ι) (J : List ι) (f : E → F) :
    iterD d (j :: J) f = fun x => fderiv ℝ (iterD d J f) x (d j) := rfl

/-- `𝐃_{JJ'} = 𝐃_J 𝐃_{J'}`. -/
theorem iterCovD_append (A : E → E →L[ℝ] ℝ) (d : ι → E) (J J' : List ι) (Φ : E → ℂ) :
    iterCovD A d (J ++ J') Φ = iterCovD A d J (iterCovD A d J' Φ) := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [List.cons_append, iterCovD_cons, iterCovD_cons, ih]

/-- `∂_{JJ'} = ∂_J ∂_{J'}`. -/
theorem iterD_append (d : ι → E) (J J' : List ι) (f : E → F) :
    iterD d (J ++ J') f = iterD d J (iterD d J' f) := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [List.cons_append, iterD_cons, iterD_cons, ih]

/-- For `A = 0` the covariant derivatives are the partial derivatives. -/
theorem iterCovD_zero (d : ι → E) (J : List ι) (Φ : E → ℂ) :
    iterCovD (0 : E → E →L[ℝ] ℝ) d J Φ = iterD d J Φ := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterCovD_cons, iterD_cons, ih, covD_apply]
    simp

/-- The derivatives of a real function, regarded as complex valued. -/
theorem iterD_ofReal (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (d : ι → E)
    (J : List ι) :
    EqOn (iterD d J (fun z => (f z : ℂ))) (fun z => ((iterD d J f z : ℝ) : ℂ)) Ω := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro x hx
    simp only [iterD_cons]
    rw [(ih.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq]
    exact fderiv_ofReal (((contDiffOn_iterD hΩ hf d J).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
      (by simp)) (d j)

end Open

/-! ### Heat-time × space -/

section Parabolic

variable {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U V : HPlane → ℂ} {Ω : Set HPlane}

/-- Unfolding lemma for `𝐃_s - 𝐃^ℓ𝐃_ℓ`. -/
theorem parOp_apply (A : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ) (z : HPlane) :
    parOp A U z = covD A es U z - covLap A ex U z := rfl

/-- `(𝐃_s - 𝐃^ℓ𝐃_ℓ) U` is smooth on `Ω` if `A` and `U` are. -/
theorem contDiffOn_parOp (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hU : ContDiffOn ℝ ∞ U Ω) :
    ContDiffOn ℝ ∞ (parOp A U) Ω :=
  (contDiffOn_covD hΩ hA hU es).sub (contDiffOn_covLap hΩ hA hU ex)

/-- The magnetic field `F₁₂` is smooth on `Ω` if `A` is. -/
theorem contDiffOn_magField (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) :
    ContDiffOn ℝ ∞ (magField A) Ω :=
  contDiffOn_curv hΩ hA (ex 0) (ex 1)

/-- The spatial part `A_x(s)` of a connection on heat-time × space, at the heat-time `s`. -/
@[expose] noncomputable def sliceA (A : HPlane → HPlane →L[ℝ] ℝ) (s : ℝ) (x : Plane) :
    Plane →L[ℝ] ℝ :=
  (A (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- The components of the slice `A_x(s)`. -/
theorem sliceA_apply (A : HPlane → HPlane →L[ℝ] ℝ) (s : ℝ) (x v : Plane) :
    sliceA A s x v = A (s, x) (0, v) := by
  simp [sliceA]

/-- The slices of the zero connection vanish. -/
theorem sliceA_zero (s : ℝ) : sliceA (0 : HPlane → HPlane →L[ℝ] ℝ) s = 0 := by
  funext x
  simp [sliceA]

private theorem isOpen_slab' (S : ℝ) : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ

private theorem mk_mem_slab (hs : s ∈ Ioo 0 S) (x : Plane) : ((s, x) : HPlane) ∈ slab S :=
  ⟨hs, mem_univ x⟩

/-- The slices of a smooth function on `(0, S) × ℝ²` are smooth. -/
theorem contDiff_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (slab S)) (hs : s ∈ Ioo 0 S) :
    ContDiff ℝ ∞ (fun y : Plane => f (s, y)) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  exact (hf.contDiffAt ((isOpen_slab' S).mem_nhds (mk_mem_slab hs y))).comp y
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The slices of a smooth connection on `(0, S) × ℝ²` are smooth. -/
theorem contDiff_sliceA (hA : ContDiffOn ℝ ∞ A (slab S)) (hs : s ∈ Ioo 0 S) :
    ContDiff ℝ ∞ (sliceA A s) :=
  (contDiff_slice hA hs).clm_comp contDiff_const

/-- The derivative of a slice in the direction `v` is the derivative in the direction `(0, v)`. -/
theorem fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F}
    {x : Plane} (hf : DifferentiableAt ℝ f (s, x)) (v : Plane) :
    fderiv ℝ (fun y : Plane => f (s, y)) x v = fderiv ℝ f (s, x) (0, v) := by
  have h : HasFDerivAt (fun y : Plane => ((s, y) : HPlane)) (ContinuousLinearMap.inr ℝ ℝ Plane) x :=
    hasFDerivAt_prodMk_right s x
  have h' : HasFDerivAt (fun y : Plane => f (s, y)) _ x := hf.hasFDerivAt.comp x h
  rw [h'.fderiv]
  simp

/-- On a slice, `𝐃_{(0,v)} U` is the covariant derivative of `U(s)` for `A_x(s)`. -/
theorem covD_slice {x : Plane} (hU : DifferentiableAt ℝ U (s, x)) (v : Plane) :
    covD A (0, v) U (s, x) = covD (sliceA A s) v (fun y => U (s, y)) x := by
  rw [covD_apply, covD_apply, fderiv_slice hU, sliceA_apply]

/-- Spatial covariant derivatives commute with the restriction to a heat-time slice. -/
theorem iterCovD_slice (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S))
    (hs : s ∈ Ioo 0 S) (J : List (Fin 2)) (x : Plane) :
    iterCovD A ex J U (s, x) = iterCovD (sliceA A s) e J (fun y => U (s, y)) x := by
  induction J generalizing x with
  | nil => rfl
  | cons j J ih =>
    rw [iterCovD_cons, iterCovD_cons, ← funext ih]
    exact covD_slice (((contDiffOn_iterCovD (isOpen_slab' S) hA hU ex J).contDiffAt
      ((isOpen_slab' S).mem_nhds (mk_mem_slab hs x))).differentiableAt (by simp)) (e j)

/-- Spatial derivatives commute with the restriction to a heat-time slice. -/
theorem iterD_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (slab S)) (hs : s ∈ Ioo 0 S) (J : List (Fin 2)) (x : Plane) :
    iterD ex J f (s, x) = iterD e J (fun y => f (s, y)) x := by
  induction J generalizing x with
  | nil => rfl
  | cons j J ih =>
    rw [iterD_cons, iterD_cons, ← funext ih]
    exact (fderiv_slice (((contDiffOn_iterD (isOpen_slab' S) hf ex J).contDiffAt
      ((isOpen_slab' S).mem_nhds (mk_mem_slab hs x))).differentiableAt (by simp)) (e j)).symm

end Parabolic

end Magnetic
