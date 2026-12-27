module

public import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The algebra of iterated partial derivatives

For a word `J = j₁ ⋯ jₙ` and directions `d`, `iterD d J f = ∂_{j₁} ⋯ ∂_{jₙ} f`. This file has the
rules for sums, differences, multiples and the order of the letters. They hold for functions between
arbitrary normed spaces, so the same lemmas serve real and complex functions, on the plane and on
the space-time slab.
-/

open scoped ContDiff

public section

namespace Magnetic

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {d : ι → E} {f g : E → F}

/-- The iterated derivatives of a smooth function are smooth. -/
theorem contDiff_iterD (hf : ContDiff ℝ ∞ f) (J : List ι) : ContDiff ℝ ∞ (iterD d J f) :=
  contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn d J)

private theorem differentiable_iterD (hf : ContDiff ℝ ∞ f) (J : List ι) :
    Differentiable ℝ (iterD d J f) :=
  (contDiff_iterD hf J).differentiable (by simp)

/-- `∂_J (f + g) = ∂_J f + ∂_J g`. -/
theorem iterD_fun_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (J : List ι) :
    iterD d J (fun x => f x + g x) = fun x => iterD d J f x + iterD d J g x := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    simp only [iterD_cons, ih]
    rw [fderiv_fun_add (differentiable_iterD hf J x) (differentiable_iterD hg J x)]
    rfl

/-- `∂_J (f - g) = ∂_J f - ∂_J g`. -/
theorem iterD_fun_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (J : List ι) :
    iterD d J (fun x => f x - g x) = fun x => iterD d J f x - iterD d J g x := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    simp only [iterD_cons, ih]
    rw [fderiv_fun_sub (differentiable_iterD hf J x) (differentiable_iterD hg J x)]
    rfl

/-- `∂_J (-f) = -∂_J f`. -/
theorem iterD_fun_neg (J : List ι) (f : E → F) :
    iterD d J (fun x => -f x) = fun x => -iterD d J f x := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    simp only [iterD_cons, ih, fderiv_fun_neg, neg_apply]

/-- `∂_J 0 = 0`. -/
theorem iterD_fun_zero (J : List ι) : iterD d J (fun _ : E => (0 : F)) = fun _ => 0 := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterD_cons, ih]
    simp

/-- `∂_J (c f) = c ∂_J f` for a complex constant `c`. -/
theorem iterD_fun_const_mul (c : ℂ) (f : E → ℂ) (J : List ι) :
    iterD d J (fun x => c * f x) = fun x => c * iterD d J f x := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have h : (fun x => c * iterD d J f x) = c • iterD d J f := rfl
    rw [iterD_cons, ih, h, fderiv_const_smul_field]
    rfl

/-- The partial derivatives of a smooth function commute: `∂_J ∂_j f = ∂_j ∂_J f`. -/
theorem iterD_snoc_eq_cons (hf : ContDiff ℝ ∞ f) (j : ι) (J : List ι) :
    iterD d (J ++ [j]) f = iterD d (j :: J) f := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    funext x
    rw [List.cons_append, iterD_cons, ih, iterD_cons d j (i :: J)]
    exact fderiv_apply_comm ((contDiff_iterD hf J).contDiffAt.of_le (by norm_cast))
      (d i) (d j)

end Magnetic
