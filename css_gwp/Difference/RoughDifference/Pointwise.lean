module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# The pointwise inequality of the localised energy estimate

The integrand of `d/dt ∫ η² (|w|² + |B|²)` for two solutions of (CSS-DT) with the same Gauss tension
field, after one integration by parts, is bounded by the right side of `cutSq_deriv`, with the
dissipation `η² |∇B|²` left over.
-/

open scoped ComplexConjugate

public noncomputable section

namespace Magnetic

/-- The integrand `-∂_j(η ū) f_j + η ū g` of the weak energy identity, at a point; `η` is the value
of the weight and `dη` its gradient. -/
@[expose] def rdQ (η : ℝ) (dη : Fin 2 → ℝ) (u : ℂ) (du f : Fin 2 → ℂ) (g : ℂ) : ℂ :=
  -(∑ j, ((dη j : ℂ) * conj u + (η : ℂ) * conj (du j)) * f j) + (η : ℂ) * conj u * g

/-- The zero order part of the Schrodinger equation at a point; `N` stands for `|φ|²`. -/
@[expose] def rdG (lam N : ℝ) (a : Fin 2 → ℝ) (φ : ℂ) (D : Fin 2 → ℂ)
    (da : Fin 2 → Fin 2 → ℝ) : ℂ :=
  (∑ j, (a j : ℂ) * D j) +
    Complex.I * ((da 0 0 + da 1 1 + lam / 2 * (1 - N) : ℝ) : ℂ) * φ

/-- The sum `Re c + Im c`. -/
@[expose] def rdL (c : ℂ) : ℝ := c.re + c.im

private theorem abs_rdL_le (c : ℂ) : |rdL c| ≤ 2 * ‖c‖ := by
  have h1 := Complex.abs_re_le_norm c
  have h2 := Complex.abs_im_le_norm c
  exact (abs_add_le _ _).trans (by linarith)

private theorem abs_re_le' {c : ℂ} {M : ℝ} (h : ‖c‖ ≤ M) : |c.re| ≤ M :=
  (Complex.abs_re_le_norm c).trans h

private theorem abs_rdL_le' {c : ℂ} {M : ℝ} (h : ‖c‖ ≤ M) : |rdL c| ≤ 2 * M :=
  (abs_rdL_le c).trans (by linarith)

private theorem mul_le_of_abs_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : x * y ≤ X * Y :=
  (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

/-- The algebraic identity behind the energy estimate. The potential `A` itself cancels, and the
bad terms `B_j φ̄' (𝐃_k φ - 𝐃'_k φ')` combine to `B_1 ∂_0 z - B_0 ∂_1 z` with `z = φ̄' w`. -/
private theorem rd_identity (lam N N' η : ℝ) (dη : Fin 2 → ℝ) (a a' : Fin 2 → ℝ) (φ φ' : ℂ)
    (D D' : Fin 2 → ℂ) (da da' : Fin 2 → Fin 2 → ℝ) (dG S S' : Fin 2 → ℝ)
    (hS : ∀ j, S j = (conj φ * D j).re + dG j -
      ∑ k, (if j = k then 0 else if j = 0 then (1 : ℝ) else -1) *
        ((conj φ * D k).im + (conj φ * D k).re + dG k))
    (hS' : ∀ j, S' j = (conj φ' * D' j).re + dG j -
      ∑ k, (if j = k then 0 else if j = 0 then (1 : ℝ) else -1) *
        ((conj φ' * D' k).im + (conj φ' * D' k).re + dG k)) :
    2 * (rdQ (η ^ 2) (fun j => 2 * η * dη j) (φ - φ')
          (fun j => (D j + Complex.I * ((a j : ℂ) * φ)) -
            (D' j + Complex.I * ((a' j : ℂ) * φ')))
          (fun j => Complex.I * (D j - D' j))
          (rdG lam N a φ D da - rdG lam N' a' φ' D' da')).re +
      ∑ j, 2 * (rdQ (η ^ 2) (fun l => 2 * η * dη l) ((a j - a' j : ℝ) : ℂ)
          (fun l => ((da l j - da' l j : ℝ) : ℂ)) (fun l => ((da l j - da' l j : ℝ) : ℂ))
          ((S j - S' j : ℝ) : ℂ)).re -
      2 * rdL (((η ^ 2 : ℝ) : ℂ) *
        (((a 1 - a' 1 : ℝ) : ℂ) *
            (conj (D' 0 + Complex.I * ((a' 0 : ℂ) * φ')) * (φ - φ') +
              conj φ' * ((D 0 + Complex.I * ((a 0 : ℂ) * φ)) -
                (D' 0 + Complex.I * ((a' 0 : ℂ) * φ')))) -
          ((a 0 - a' 0 : ℝ) : ℂ) *
            (conj (D' 1 + Complex.I * ((a' 1 : ℂ) * φ')) * (φ - φ') +
              conj φ' * ((D 1 + Complex.I * ((a 1 : ℂ) * φ)) -
                (D' 1 + Complex.I * ((a' 1 : ℂ) * φ')))))) -
      2 * rdL (((2 * η * dη 0 * (a 1 - a' 1) - 2 * η * dη 1 * (a 0 - a' 0) : ℝ) : ℂ) *
          (conj φ' * (φ - φ')) +
        ((η ^ 2 * ((da 0 1 - da' 0 1) - (da 1 0 - da' 1 0)) : ℝ) : ℂ) * (conj φ' * (φ - φ'))) =
    η ^ 2 * (2 * ((a 0 - a' 0) * (conj (φ - φ') * D' 0).re +
          (a 1 - a' 1) * (conj (φ - φ') * D' 1).re +
          (a 0 - a' 0) * ((conj (φ - φ') * D 0).re - rdL (conj (φ - φ') * D 1)) +
          (a 1 - a' 1) * ((conj (φ - φ') * D 1).re + rdL (conj (φ - φ') * D 0)) -
          rdL ((φ - φ') * (((a 1 - a' 1 : ℝ) : ℂ) * conj (D' 0) -
            ((a 0 - a' 0 : ℝ) : ℂ) * conj (D' 1)))) +
        2 * ((da 0 0 - da' 0 0) + (da 1 1 - da' 1 1)) *
          (Complex.I * conj (φ - φ') * φ').re +
        lam * (N' - N) * (Complex.I * conj (φ - φ') * φ').re -
        2 * ((da 0 1 - da' 0 1) - (da 1 0 - da' 1 0)) * rdL (conj φ' * (φ - φ')) -
        2 * ((da 0 0 - da' 0 0) ^ 2 + (da 1 0 - da' 1 0) ^ 2 + (da 0 1 - da' 0 1) ^ 2 +
          (da 1 1 - da' 1 1) ^ 2)) +
      (4 * η * (-(dη 0 * (conj (φ - φ') * (Complex.I * (D 0 - D' 0))).re) -
          dη 1 * (conj (φ - φ') * (Complex.I * (D 1 - D' 1))).re) -
        4 * η * ((a 0 - a' 0) * (dη 0 * (da 0 0 - da' 0 0) + dη 1 * (da 1 0 - da' 1 0)) +
          (a 1 - a' 1) * (dη 0 * (da 0 1 - da' 0 1) + dη 1 * (da 1 1 - da' 1 1))) -
        4 * η * (dη 0 * (a 1 - a' 1) - dη 1 * (a 0 - a' 0)) * rdL (conj φ' * (φ - φ'))) := by
  simp only [rdQ, rdG, rdL, hS, hS', Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
    zero_ne_one, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The pointwise inequality of `cutSq_deriv`: the integrand after integration by parts, plus
`η² |∇B|²`, is bounded by `(12 + |lam|)` times the integrand of the right side. -/
theorem rd_pointwise (lam η g : ℝ) (dη : Fin 2 → ℝ) (a a' : Fin 2 → ℝ) (φ φ' : ℂ)
    (D D' : Fin 2 → ℂ) (da da' : Fin 2 → Fin 2 → ℝ) (dG S S' : Fin 2 → ℝ)
    (hη : 0 ≤ η) (hg : ∀ j, |dη j| ≤ g)
    (hF : (da 0 1 - da' 0 1) - (da 1 0 - da' 1 0) = (‖φ'‖ ^ 2 - ‖φ‖ ^ 2) / 2)
    (hS : ∀ j, S j = (conj φ * D j).re + dG j -
      ∑ k, (if j = k then 0 else if j = 0 then (1 : ℝ) else -1) *
        ((conj φ * D k).im + (conj φ * D k).re + dG k))
    (hS' : ∀ j, S' j = (conj φ' * D' j).re + dG j -
      ∑ k, (if j = k then 0 else if j = 0 then (1 : ℝ) else -1) *
        ((conj φ' * D' k).im + (conj φ' * D' k).re + dG k)) :
    2 * (rdQ (η ^ 2) (fun j => 2 * η * dη j) (φ - φ')
          (fun j => (D j + Complex.I * ((a j : ℂ) * φ)) -
            (D' j + Complex.I * ((a' j : ℂ) * φ')))
          (fun j => Complex.I * (D j - D' j))
          (rdG lam (‖φ‖ ^ 2) a φ D da - rdG lam (‖φ'‖ ^ 2) a' φ' D' da')).re +
      ∑ j, 2 * (rdQ (η ^ 2) (fun l => 2 * η * dη l) ((a j - a' j : ℝ) : ℂ)
          (fun l => ((da l j - da' l j : ℝ) : ℂ)) (fun l => ((da l j - da' l j : ℝ) : ℂ))
          ((S j - S' j : ℝ) : ℂ)).re -
      2 * rdL (((η ^ 2 : ℝ) : ℂ) *
        (((a 1 - a' 1 : ℝ) : ℂ) *
            (conj (D' 0 + Complex.I * ((a' 0 : ℂ) * φ')) * (φ - φ') +
              conj φ' * ((D 0 + Complex.I * ((a 0 : ℂ) * φ)) -
                (D' 0 + Complex.I * ((a' 0 : ℂ) * φ')))) -
          ((a 0 - a' 0 : ℝ) : ℂ) *
            (conj (D' 1 + Complex.I * ((a' 1 : ℂ) * φ')) * (φ - φ') +
              conj φ' * ((D 1 + Complex.I * ((a 1 : ℂ) * φ)) -
                (D' 1 + Complex.I * ((a' 1 : ℂ) * φ')))))) -
      2 * rdL (((2 * η * dη 0 * (a 1 - a' 1) - 2 * η * dη 1 * (a 0 - a' 0) : ℝ) : ℂ) *
          (conj φ' * (φ - φ')) +
        ((η ^ 2 * ((da 0 1 - da' 0 1) - (da 1 0 - da' 1 0)) : ℝ) : ℂ) * (conj φ' * (φ - φ'))) +
      η ^ 2 * ∑ j, ∑ k, (da j k - da' j k) ^ 2 ≤
    (12 + |lam|) * (η ^ 2 * (‖φ - φ'‖ * (∑ k, |a k - a' k|) * (∑ j, (‖D j‖ + ‖D' j‖)) +
          ‖φ - φ'‖ * (∑ k, |a k - a' k|) ^ 2 * (1 + ‖φ‖ + ‖φ'‖) +
          (‖φ - φ'‖ + ∑ k, |a k - a' k|) ^ 2 * (1 + ‖φ‖ + ‖φ'‖) ^ 2) +
        η * g * (‖φ - φ'‖ * (∑ j, ‖D j - D' j‖) +
          ‖φ - φ'‖ * (∑ k, |a k - a' k|) * (1 + ‖φ‖ + ‖φ'‖) +
          (∑ k, |a k - a' k|) * ∑ j, ∑ k, |da j k - da' j k|)) := by
  rw [rd_identity lam (‖φ‖ ^ 2) (‖φ'‖ ^ 2) η dη a a' φ φ' D D' da da' dG S S' hS hS']
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg 0)
  simp only [Fin.sum_univ_two]
  set n : ℝ := ‖φ - φ'‖ with hn
  set ρ : ℝ := 1 + ‖φ‖ + ‖φ'‖ with hρ
  have hn0 : 0 ≤ n := norm_nonneg _
  have hρ1 : 1 ≤ ρ := by
    have := norm_nonneg φ
    have := norm_nonneg φ'
    linarith
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ1
  have hφ' : ‖φ'‖ ≤ ρ := by
    have := norm_nonneg φ
    linarith
  -- norms of the products
  have hr : ∀ c : ℂ, ‖conj (φ - φ') * c‖ = n * ‖c‖ := fun c => by
    rw [norm_mul, Complex.norm_conj]
  have hz : ‖conj φ' * (φ - φ')‖ ≤ ρ * n := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hφ' hn0
  have hIw : |(Complex.I * conj (φ - φ') * φ').re| ≤ n * ρ := by
    refine abs_re_le' ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hφ' hn0
  have hN : |‖φ'‖ ^ 2 - ‖φ‖ ^ 2| ≤ n * ρ := by
    have e : ‖φ'‖ ^ 2 - ‖φ‖ ^ 2 = (‖φ'‖ - ‖φ‖) * (‖φ'‖ + ‖φ‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg φ') (norm_nonneg φ))]
    refine mul_le_mul ?_ (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hn0
    rw [hn, norm_sub_rev]
    exact abs_norm_sub_norm_le _ _
  set b0 : ℝ := |a 0 - a' 0| with hb0
  set b1 : ℝ := |a 1 - a' 1| with hb1
  have hb00 : 0 ≤ b0 := abs_nonneg _
  have hb10 : 0 ≤ b1 := abs_nonneg _
  -- the terms `B · w · 𝐃φ`
  have t1 : (a 0 - a' 0) * (conj (φ - φ') * D' 0).re ≤ b0 * (n * ‖D' 0‖) :=
    mul_le_of_abs_le le_rfl (abs_re_le' (hr _).le)
  have t2 : (a 1 - a' 1) * (conj (φ - φ') * D' 1).re ≤ b1 * (n * ‖D' 1‖) :=
    mul_le_of_abs_le le_rfl (abs_re_le' (hr _).le)
  have t3 : (a 0 - a' 0) * ((conj (φ - φ') * D 0).re - rdL (conj (φ - φ') * D 1)) ≤
      b0 * (n * ‖D 0‖ + 2 * (n * ‖D 1‖)) :=
    mul_le_of_abs_le le_rfl ((abs_sub _ _).trans
      (add_le_add (abs_re_le' (hr _).le) (abs_rdL_le' (hr _).le)))
  have t4 : (a 1 - a' 1) * ((conj (φ - φ') * D 1).re + rdL (conj (φ - φ') * D 0)) ≤
      b1 * (n * ‖D 1‖ + 2 * (n * ‖D 0‖)) :=
    mul_le_of_abs_le le_rfl ((abs_add_le _ _).trans
      (add_le_add (abs_re_le' (hr _).le) (abs_rdL_le' (hr _).le)))
  have t5 : -rdL ((φ - φ') * (((a 1 - a' 1 : ℝ) : ℂ) * conj (D' 0) -
      ((a 0 - a' 0 : ℝ) : ℂ) * conj (D' 1))) ≤ 2 * (n * (b1 * ‖D' 0‖ + b0 * ‖D' 1‖)) := by
    refine (neg_le_abs _).trans (abs_rdL_le' ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) hn0
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, hb0, hb1]
  -- the term `div B · w · φ'`
  have t6 : 2 * ((da 0 0 - da' 0 0) + (da 1 1 - da' 1 1)) *
      (Complex.I * conj (φ - φ') * φ').re ≤
      (da 0 0 - da' 0 0) ^ 2 + (da 1 1 - da' 1 1) ^ 2 + 2 * (n * ρ) ^ 2 := by
    have h1 := abs_le.1 hIw
    have h2 : (Complex.I * conj (φ - φ') * φ').re ^ 2 ≤ (n * ρ) ^ 2 := sq_le_sq' h1.1 h1.2
    nlinarith only [h2,
      sq_nonneg ((da 0 0 - da' 0 0) - (Complex.I * conj (φ - φ') * φ').re),
      sq_nonneg ((da 1 1 - da' 1 1) - (Complex.I * conj (φ - φ') * φ').re)]
  have t7 : lam * (‖φ'‖ ^ 2 - ‖φ‖ ^ 2) * (Complex.I * conj (φ - φ') * φ').re ≤
      |lam| * (n * ρ) * (n * ρ) :=
    mul_le_of_abs_le (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)) hIw
  have t8 : -(2 * ((da 0 1 - da' 0 1) - (da 1 0 - da' 1 0)) * rdL (conj φ' * (φ - φ'))) ≤
      (n * ρ) * (2 * (ρ * n)) := by
    rw [hF, ← neg_mul]
    refine mul_le_of_abs_le ?_ (abs_rdL_le' hz)
    rw [abs_neg, mul_div_cancel₀ _ two_ne_zero]
    exact hN
  -- the cut-off terms
  have hI : ∀ j, |(conj (φ - φ') * (Complex.I * (D j - D' j))).re| ≤ n * ‖D j - D' j‖ := by
    intro j
    refine abs_re_le' ?_
    rw [hr, norm_mul, Complex.norm_I, one_mul]
  have c1 : ∀ j, -(dη j * (conj (φ - φ') * (Complex.I * (D j - D' j))).re) ≤
      g * (n * ‖D j - D' j‖) := by
    intro j
    rw [← neg_mul]
    exact mul_le_of_abs_le (by rw [abs_neg]; exact hg j) (hI j)
  have c2 : ∀ k, -((a k - a' k) * (dη 0 * (da 0 k - da' 0 k) + dη 1 * (da 1 k - da' 1 k))) ≤
      |a k - a' k| * (g * |da 0 k - da' 0 k| + g * |da 1 k - da' 1 k|) := by
    intro k
    rw [← neg_mul]
    refine mul_le_of_abs_le (by rw [abs_neg]) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg 0) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg 1) (abs_nonneg _)
  have c3 : -((dη 0 * (a 1 - a' 1) - dη 1 * (a 0 - a' 0)) * rdL (conj φ' * (φ - φ'))) ≤
      (g * b1 + g * b0) * (2 * (ρ * n)) := by
    rw [← neg_mul]
    refine mul_le_of_abs_le ?_ (abs_rdL_le' hz)
    rw [abs_neg]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg 0) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg 1) (abs_nonneg _)
  set d00 := da 0 0 - da' 0 0
  set d01 := da 0 1 - da' 0 1
  set d10 := da 1 0 - da' 1 0
  set d11 := da 1 1 - da' 1 1
  have hbulk : η ^ 2 * (2 * ((a 0 - a' 0) * (conj (φ - φ') * D' 0).re +
          (a 1 - a' 1) * (conj (φ - φ') * D' 1).re +
          (a 0 - a' 0) * ((conj (φ - φ') * D 0).re - rdL (conj (φ - φ') * D 1)) +
          (a 1 - a' 1) * ((conj (φ - φ') * D 1).re + rdL (conj (φ - φ') * D 0)) -
          rdL ((φ - φ') * (((a 1 - a' 1 : ℝ) : ℂ) * conj (D' 0) -
            ((a 0 - a' 0 : ℝ) : ℂ) * conj (D' 1)))) +
        2 * (d00 + d11) * (Complex.I * conj (φ - φ') * φ').re +
        lam * (‖φ'‖ ^ 2 - ‖φ‖ ^ 2) * (Complex.I * conj (φ - φ') * φ').re -
        2 * (d01 - d10) * rdL (conj φ' * (φ - φ')) -
        2 * (d00 ^ 2 + d10 ^ 2 + d01 ^ 2 + d11 ^ 2)) +
      η ^ 2 * (d00 ^ 2 + d01 ^ 2 + (d10 ^ 2 + d11 ^ 2)) ≤
      η ^ 2 * (8 * (n * (b0 + b1) * (‖D 0‖ + ‖D' 0‖ + (‖D 1‖ + ‖D' 1‖))) +
        (4 + |lam|) * (n * ρ) ^ 2) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
    have p : 0 ≤ n * b0 := mul_nonneg hn0 hb00
    have q : 0 ≤ n * b1 := mul_nonneg hn0 hb10
    nlinarith only [t1, t2, t3, t4, t5, t6, t7, t8, sq_nonneg d10, sq_nonneg d01,
      mul_nonneg p (norm_nonneg (D 0)), mul_nonneg p (norm_nonneg (D 1)),
      mul_nonneg p (norm_nonneg (D' 0)), mul_nonneg p (norm_nonneg (D' 1)),
      mul_nonneg q (norm_nonneg (D 0)), mul_nonneg q (norm_nonneg (D 1)),
      mul_nonneg q (norm_nonneg (D' 0)), mul_nonneg q (norm_nonneg (D' 1))]
  have hcut : 4 * η * (-(dη 0 * (conj (φ - φ') * (Complex.I * (D 0 - D' 0))).re) -
          dη 1 * (conj (φ - φ') * (Complex.I * (D 1 - D' 1))).re) -
        4 * η * ((a 0 - a' 0) * (dη 0 * d00 + dη 1 * d10) +
          (a 1 - a' 1) * (dη 0 * d01 + dη 1 * d11)) -
        4 * η * (dη 0 * (a 1 - a' 1) - dη 1 * (a 0 - a' 0)) * rdL (conj φ' * (φ - φ')) ≤
      8 * (η * g * (n * (‖D 0 - D' 0‖ + ‖D 1 - D' 1‖) + n * (b0 + b1) * ρ +
        (b0 + b1) * (|d00| + |d01| + (|d10| + |d11|)))) := by
    have key : -(dη 0 * (conj (φ - φ') * (Complex.I * (D 0 - D' 0))).re) -
          dη 1 * (conj (φ - φ') * (Complex.I * (D 1 - D' 1))).re -
        ((a 0 - a' 0) * (dη 0 * d00 + dη 1 * d10) +
          (a 1 - a' 1) * (dη 0 * d01 + dη 1 * d11)) -
        (dη 0 * (a 1 - a' 1) - dη 1 * (a 0 - a' 0)) * rdL (conj φ' * (φ - φ')) ≤
        2 * (g * (n * (‖D 0 - D' 0‖ + ‖D 1 - D' 1‖) + n * (b0 + b1) * ρ +
          (b0 + b1) * (|d00| + |d01| + (|d10| + |d11|)))) := by
      have p0 : 0 ≤ g * (n * ‖D 0 - D' 0‖) := mul_nonneg hg0 (mul_nonneg hn0 (norm_nonneg _))
      have p1 : 0 ≤ g * (n * ‖D 1 - D' 1‖) := mul_nonneg hg0 (mul_nonneg hn0 (norm_nonneg _))
      have q0 : 0 ≤ g * b0 := mul_nonneg hg0 hb00
      have q1 : 0 ≤ g * b1 := mul_nonneg hg0 hb10
      nlinarith only [c1 0, c1 1, c2 0, c2 1, c3, p0, p1,
        mul_nonneg q0 (abs_nonneg d00), mul_nonneg q0 (abs_nonneg d01),
        mul_nonneg q0 (abs_nonneg d10), mul_nonneg q0 (abs_nonneg d11),
        mul_nonneg q1 (abs_nonneg d00), mul_nonneg q1 (abs_nonneg d01),
        mul_nonneg q1 (abs_nonneg d10), mul_nonneg q1 (abs_nonneg d11)]
    have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 4 * η by positivity)
    linear_combination this
  have hl := abs_nonneg lam
  set X1 : ℝ := n * (b0 + b1) * (‖D 0‖ + ‖D' 0‖ + (‖D 1‖ + ‖D' 1‖)) with hX1
  set X2 : ℝ := n * (b0 + b1) ^ 2 * ρ with hX2
  set X3 : ℝ := (n + (b0 + b1)) ^ 2 * ρ ^ 2 with hX3
  set Y : ℝ := n * (‖D 0 - D' 0‖ + ‖D 1 - D' 1‖) + n * (b0 + b1) * ρ +
    (b0 + b1) * (|d00| + |d01| + (|d10| + |d11|)) with hY
  have hX10 : 0 ≤ X1 := by positivity
  have hX20 : 0 ≤ X2 := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hX30 : (n * ρ) ^ 2 ≤ X3 := by
    rw [hX3, ← mul_pow]
    gcongr
    linarith
  have hfin : η ^ 2 * (8 * X1 + (4 + |lam|) * (n * ρ) ^ 2) + 8 * (η * g * Y) ≤
      (12 + |lam|) * (η ^ 2 * (X1 + X2 + X3) + η * g * Y) := by
    have h1 : 8 * X1 + (4 + |lam|) * (n * ρ) ^ 2 ≤ (12 + |lam|) * (X1 + X2 + X3) := by
      have e1 : (4 + |lam|) * (n * ρ) ^ 2 ≤ (12 + |lam|) * X3 :=
        mul_le_mul (by linarith) hX30 (sq_nonneg _) (by linarith)
      have e2 : 8 * X1 ≤ (12 + |lam|) * X1 := mul_le_mul_of_nonneg_right (by linarith) hX10
      have e3 : 0 ≤ (12 + |lam|) * X2 := mul_nonneg (by linarith) hX20
      linear_combination e1 + e2 + e3
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
    have h3 : 8 * (η * g * Y) ≤ (12 + |lam|) * (η * g * Y) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hη hg0) hY0)
    linear_combination h2 + h3
  linear_combination hbulk + hcut + hfin

end Magnetic
