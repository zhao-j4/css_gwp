module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Bellman function of the bilinear embedding

For `p ≥ 2 ≥ q`, `1/p + 1/q = 1`, `d > 0` and `s = 1 - 2/p`, the function
`Q(a, b) = K (U + V) + a² (U + V)^s` with `U = (a² + d²)^{p/2}`, `V = (b² + d²)^{q/2}` satisfies
`0 ≤ Q ≤ (K + 1)(U + V)` and, for `K = K(p)` large, the convexity bound
`Q'' [x, y] ≥ (U + V)^s x² + (U + V)^{-s} y²`.
-/

public section

namespace Magnetic

/-- `(a² + d²)^{p/2}`. -/
@[expose] noncomputable def bU (p d a : ℝ) : ℝ := (a ^ 2 + d ^ 2) ^ (p / 2)

/-- The first derivative of `bU` in `a`. -/
@[expose] noncomputable def bU' (p d a : ℝ) : ℝ := p * a * (a ^ 2 + d ^ 2) ^ (p / 2 - 1)

/-- The second derivative of `bU` in `a`. -/
@[expose] noncomputable def bU'' (p d a : ℝ) : ℝ :=
  p * (a ^ 2 + d ^ 2) ^ (p / 2 - 1) + p * (p - 2) * a ^ 2 * (a ^ 2 + d ^ 2) ^ (p / 2 - 2)

/-- `M = U + V`. -/
@[expose] noncomputable def bM (p q d a b : ℝ) : ℝ := bU p d a + bU q d b

/-- The Bellman function `Q = K M + a² M^{1-2/p}`. -/
@[expose] noncomputable def bQ (p q d K a b : ℝ) : ℝ :=
  K * bM p q d a b + a ^ 2 * bM p q d a b ^ (1 - 2 / p)

/-- `∂_a Q`. -/
@[expose] noncomputable def bQa (p q d K a b : ℝ) : ℝ :=
  K * bU' p d a + 2 * a * bM p q d a b ^ (1 - 2 / p)
    + a ^ 2 * (1 - 2 / p) * bM p q d a b ^ (1 - 2 / p - 1) * bU' p d a

/-- `∂_b Q`. -/
@[expose] noncomputable def bQb (p q d K a b : ℝ) : ℝ :=
  K * bU' q d b + a ^ 2 * (1 - 2 / p) * bM p q d a b ^ (1 - 2 / p - 1) * bU' q d b

/-- `∂_a² Q`. -/
@[expose] noncomputable def bQaa (p q d K a b : ℝ) : ℝ :=
  K * bU'' p d a + 2 * bM p q d a b ^ (1 - 2 / p)
    + 4 * a * (1 - 2 / p) * bM p q d a b ^ (1 - 2 / p - 1) * bU' p d a
    + a ^ 2 * (1 - 2 / p) * (1 - 2 / p - 1) * bM p q d a b ^ (1 - 2 / p - 2) * bU' p d a ^ 2
    + a ^ 2 * (1 - 2 / p) * bM p q d a b ^ (1 - 2 / p - 1) * bU'' p d a

/-- `∂_a ∂_b Q`. -/
@[expose] noncomputable def bQab (p q d a b : ℝ) : ℝ :=
  2 * a * (1 - 2 / p) * bM p q d a b ^ (1 - 2 / p - 1) * bU' q d b
    + a ^ 2 * (1 - 2 / p) * (1 - 2 / p - 1) * bM p q d a b ^ (1 - 2 / p - 2)
      * bU' p d a * bU' q d b

/-- `∂_b² Q`. -/
@[expose] noncomputable def bQbb (p q d K a b : ℝ) : ℝ :=
  K * bU'' q d b
    + a ^ 2 * (1 - 2 / p) * (1 - 2 / p - 1) * bM p q d a b ^ (1 - 2 / p - 2) * bU' q d b ^ 2
    + a ^ 2 * (1 - 2 / p) * bM p q d a b ^ (1 - 2 / p - 1) * bU'' q d b

/-- The constant `K(p)` of the Bellman function. -/
@[expose] noncomputable def bellmanK (p q : ℝ) : ℝ :=
  (4 * (1 - 2 / p) ^ 2 * q ^ 2 + (1 - 2 / p) * (1 - (1 - 2 / p)) * q ^ 2 + 1) / (q * (q - 1))

variable {p q d K a b : ℝ}

lemma bU_base_pos (hd : 0 < d) (a : ℝ) : 0 < a ^ 2 + d ^ 2 := by positivity

lemma bU_pos (hd : 0 < d) (p a : ℝ) : 0 < bU p d a :=
  Real.rpow_pos_of_pos (bU_base_pos hd a) _

lemma bM_pos (hd : 0 < d) (p q a b : ℝ) : 0 < bM p q d a b :=
  add_pos (bU_pos hd p a) (bU_pos hd q b)

/-! ### Chain rule -/

section Chain

variable {f g : ℝ → ℝ} {f' g' τ : ℝ}

lemma hasDerivAt_bU (hd : 0 < d) (p : ℝ) (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun τ => bU p d (f τ)) (bU' p d (f τ) * f') τ := by
  have h := ((hf.pow 2).add_const (d ^ 2)).rpow_const (p := p / 2)
    (Or.inl (bU_base_pos hd (f τ)).ne')
  refine h.congr_deriv ?_
  simp only [bU', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  ring

lemma hasDerivAt_bU' (hd : 0 < d) (p : ℝ) (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun τ => bU' p d (f τ)) (bU'' p d (f τ) * f') τ := by
  have h := ((hf.pow 2).add_const (d ^ 2)).rpow_const (p := p / 2 - 1)
    (Or.inl (bU_base_pos hd (f τ)).ne')
  refine ((hf.const_mul p).mul h).congr_deriv ?_
  simp only [bU'', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  rw [show p / 2 - 1 - 1 = p / 2 - 2 by ring]
  ring

lemma hasDerivAt_bM_rpow (hd : 0 < d) (p q r : ℝ) (hf : HasDerivAt f f' τ)
    (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun τ => bM p q d (f τ) (g τ) ^ r)
      (r * bM p q d (f τ) (g τ) ^ (r - 1) * (bU' p d (f τ) * f' + bU' q d (g τ) * g')) τ := by
  have h := ((hasDerivAt_bU hd p hf).add (hasDerivAt_bU hd q hg)).rpow_const (p := r)
    (Or.inl (bM_pos hd p q (f τ) (g τ)).ne')
  refine h.congr_deriv ?_
  simp only [bM, Pi.add_apply]
  ring

lemma hasDerivAt_bQ (hd : 0 < d) (p q K : ℝ) (hf : HasDerivAt f f' τ) (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun τ => bQ p q d K (f τ) (g τ))
      (bQa p q d K (f τ) (g τ) * f' + bQb p q d K (f τ) (g τ) * g') τ := by
  have hM : HasDerivAt (fun τ => bM p q d (f τ) (g τ))
      (bU' p d (f τ) * f' + bU' q d (g τ) * g') τ :=
    (hasDerivAt_bU hd p hf).add (hasDerivAt_bU hd q hg)
  have h := (hM.const_mul K).add ((hf.pow 2).mul (hasDerivAt_bM_rpow hd p q (1 - 2 / p) hf hg))
  refine h.congr_deriv ?_
  simp only [bQa, bQb, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  ring

lemma hasDerivAt_bQa (hd : 0 < d) (p q K : ℝ) (hf : HasDerivAt f f' τ) (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun τ => bQa p q d K (f τ) (g τ))
      (bQaa p q d K (f τ) (g τ) * f' + bQab p q d (f τ) (g τ) * g') τ := by
  have h1 := (hasDerivAt_bU' hd p hf).const_mul K
  have h2 := (hf.const_mul 2).mul (hasDerivAt_bM_rpow hd p q (1 - 2 / p) hf hg)
  have h3 := (((hf.pow 2).mul_const (1 - 2 / p)).mul
    (hasDerivAt_bM_rpow hd p q (1 - 2 / p - 1) hf hg)).mul (hasDerivAt_bU' hd p hf)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [bQaa, bQab, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, Pi.mul_apply]
  rw [show 1 - 2 / p - 1 - 1 = 1 - 2 / p - 2 by ring]
  ring

lemma hasDerivAt_bQb (hd : 0 < d) (p q K : ℝ) (hf : HasDerivAt f f' τ) (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun τ => bQb p q d K (f τ) (g τ))
      (bQab p q d (f τ) (g τ) * f' + bQbb p q d K (f τ) (g τ) * g') τ := by
  have h1 := (hasDerivAt_bU' hd q hg).const_mul K
  have h3 := (((hf.pow 2).mul_const (1 - 2 / p)).mul
    (hasDerivAt_bM_rpow hd p q (1 - 2 / p - 1) hf hg)).mul (hasDerivAt_bU' hd q hg)
  refine (h1.add h3).congr_deriv ?_
  simp only [bQbb, bQab, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, Pi.mul_apply]
  rw [show 1 - 2 / p - 1 - 1 = 1 - 2 / p - 2 by ring]
  ring

end Chain

/-! ### Size and convexity -/

lemma abs_le_bM_rpow (hd : 0 < d) (hp : 0 < p) (q a b : ℝ) : |a| ≤ bM p q d a b ^ (1 / p) := by
  have h1 : (bU p d a) ^ (1 / p) ≤ bM p q d a b ^ (1 / p) :=
    Real.rpow_le_rpow (bU_pos hd p a).le (le_add_of_nonneg_right (bU_pos hd q b).le)
      (by positivity)
  refine le_trans ?_ h1
  rw [bU, ← Real.rpow_mul (bU_base_pos hd a).le, show p / 2 * (1 / p) = 1 / 2 by field_simp,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d))

lemma bellmanK_nonneg (hp : 2 ≤ p) (hq : 1 < q) : 0 ≤ bellmanK p q := by
  have h1 : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have h2 : 0 ≤ 1 - (1 - 2 / p) := by
    have : 0 ≤ 2 / p := div_nonneg zero_le_two (by linarith)
    linarith
  refine div_nonneg ?_ (mul_nonneg (by linarith) (by linarith))
  have := mul_nonneg (mul_nonneg h1 h2) (sq_nonneg q)
  positivity

lemma bQ_nonneg (hd : 0 < d) (hK : 0 ≤ K) (p q a b : ℝ) : 0 ≤ bQ p q d K a b :=
  add_nonneg (mul_nonneg hK (bM_pos hd p q a b).le)
    (mul_nonneg (sq_nonneg a) (Real.rpow_nonneg (bM_pos hd p q a b).le _))

/-- `Q ≤ (K + 1) M`. -/
lemma bQ_le (hd : 0 < d) (hp : 0 < p) (q K a b : ℝ) :
    bQ p q d K a b ≤ (K + 1) * bM p q d a b := by
  have hM := bM_pos hd p q a b
  have ha : a ^ 2 ≤ (bM p q d a b ^ (1 / p)) ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) (abs_le_bM_rpow hd hp q a b) 2
  have h : a ^ 2 * bM p q d a b ^ (1 - 2 / p) ≤ bM p q d a b := by
    refine (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hM.le _)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hM.le, ← Real.rpow_add hM,
      show 1 / p * ((2 : ℕ) : ℝ) + (1 - 2 / p) = 1 by push_cast; ring, Real.rpow_one]
  rw [bQ, add_mul, one_mul]
  exact add_le_add le_rfl h

/-- The algebraic core of the convexity bound. -/
private lemma form_bound {m A B C s q x y : ℝ} (hm : 0 < m) (hA : 2 * m ≤ A)
    (hB : |B| ≤ 2 * s * q) (hC : (4 * s ^ 2 * q ^ 2 + 1) / m ≤ C) :
    m * x ^ 2 + m⁻¹ * y ^ 2 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
  have h1 : -(2 * s * q * (|x| * |y|)) ≤ B * x * y := by
    have h : |B * x * y| ≤ 2 * s * q * (|x| * |y|) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    exact neg_le_of_abs_le h
  have h2 : 0 ≤ m * |x| ^ 2 - 4 * s * q * (|x| * |y|) + 4 * s ^ 2 * q ^ 2 * m⁻¹ * |y| ^ 2 := by
    have : m * |x| ^ 2 - 4 * s * q * (|x| * |y|) + 4 * s ^ 2 * q ^ 2 * m⁻¹ * |y| ^ 2
        = (m * |x| - 2 * s * q * |y|) ^ 2 * m⁻¹ := by
      field_simp
      ring
    rw [this]
    positivity
  rw [sq_abs, sq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_right hA (sq_nonneg x)
  have h4 := mul_le_mul_of_nonneg_right hC (sq_nonneg y)
  rw [div_eq_mul_inv] at h4
  linear_combination h2 + h3 + h4 + 2 * h1

/-- The convexity bound `Q'' [x, y] ≥ M^s x² + M^{-s} y²`. -/
lemma bellman_convex (hd : 0 < d) (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (a b x y : ℝ) :
    bM p q d a b ^ (1 - 2 / p) * x ^ 2 + (bM p q d a b ^ (1 - 2 / p))⁻¹ * y ^ 2 ≤
      bQaa p q d (bellmanK p q) a b * x ^ 2 + 2 * bQab p q d a b * x * y
        + bQbb p q d (bellmanK p q) a b * y ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hq1 : 1 < q := hpq.symm.lt
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hq2 : q ≤ 2 := by
    have h1 : p⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hp
    have h2 : (2 : ℝ)⁻¹ ≤ q⁻¹ := by
      have : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
      linarith
    exact (inv_le_inv₀ two_pos (by linarith)).1 h2
  have hs0 : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  have hs1 : 0 ≤ 1 - (1 - 2 / p) := by
    have : 0 ≤ 2 / p := by positivity
    linarith
  set s := 1 - 2 / p with hs
  have hpinv : 1 / p = 1 - q⁻¹ := by rw [one_div]; linarith
  have hsq : q / 2 * (-s) = q / 2 - 1 := by
    have : s = 2 * q⁻¹ - 1 := by
      have : 2 / p = 2 * (1 / p) := by ring
      rw [hs, this, hpinv]; ring
    rw [this]; field_simp; ring
  have hM := bM_pos hd p q a b
  set M := bM p q d a b with hMdef
  have hX := bU_base_pos hd a
  have hY := bU_base_pos hd b
  set m := M ^ s with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hM _
  have e1 : M ^ (s - 1) = m / M := by rw [Real.rpow_sub hM, Real.rpow_one]
  have e2 : M ^ (s - 2) = m / M ^ 2 := by rw [Real.rpow_sub hM, Real.rpow_two]
  -- `0 ≤ a U' ≤ p U`
  have hau0 : 0 ≤ a * bU' p d a := by
    have : a * bU' p d a = p * a ^ 2 * (a ^ 2 + d ^ 2) ^ (p / 2 - 1) := by rw [bU']; ring
    rw [this]; positivity
  have haup : a * bU' p d a ≤ p * M := by
    have h1 : a * bU' p d a ≤ p * bU p d a := by
      have : a * bU' p d a = p * (a ^ 2 * (a ^ 2 + d ^ 2) ^ (p / 2 - 1)) := by rw [bU']; ring
      rw [this, bU]
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg d))
        (Real.rpow_nonneg hX.le _)).trans_eq ?_
      rw [mul_comm, ← Real.rpow_add_one hX.ne', sub_add_cancel]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (bU_pos hd q b).le) hp0.le)
  -- `|a| ≤ M^{1/p}` and `|V'| ≤ q M^{1/p}`
  set c := M ^ (1 / p) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hM _
  have hac : |a| ≤ c := abs_le_bM_rpow hd hp0 q a b
  have hv : |bU' q d b| ≤ q * c := by
    have h1 : |b| ≤ (b ^ 2 + d ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d))
    have h2 : (b ^ 2 + d ^ 2) ^ (1 / 2 : ℝ) * (b ^ 2 + d ^ 2) ^ (q / 2 - 1)
        = bU q d b ^ (1 / p) := by
      rw [bU, ← Real.rpow_add hY, ← Real.rpow_mul hY.le, hpinv]
      congr 1
      field_simp
      ring
    have h3 : bU q d b ^ (1 / p) ≤ c :=
      Real.rpow_le_rpow (bU_pos hd q b).le (le_add_of_nonneg_left (bU_pos hd p a).le)
        (by positivity)
    rw [bU', abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q),
      abs_of_nonneg (Real.rpow_nonneg hY.le _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact ((mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hY.le _)).trans_eq h2).trans h3
  have hmc : m * c ^ 2 = M := by
    rw [hm, hc, ← Real.rpow_mul_natCast hM.le, ← Real.rpow_add hM,
      show s + 1 / p * ((2 : ℕ) : ℝ) = 1 by rw [hs]; push_cast; ring, Real.rpow_one]
  -- the second derivatives of `U` and `V`
  have hU2 : 0 ≤ bU'' p d a := by
    unfold bU''
    have h1 : 0 ≤ p - 2 := by linarith
    positivity
  have hV2 : q * (q - 1) / m ≤ bU'' q d b := by
    have h1 : (b ^ 2 + d ^ 2) ^ (q / 2 - 1)
        = (b ^ 2 + d ^ 2) ^ (q / 2 - 2) * (b ^ 2 + d ^ 2) := by
      rw [← Real.rpow_add_one hY.ne']; congr 1; ring
    have h2 : q * (q - 1) * (b ^ 2 + d ^ 2) ^ (q / 2 - 1) ≤ bU'' q d b := by
      have : bU'' q d b - q * (q - 1) * (b ^ 2 + d ^ 2) ^ (q / 2 - 1)
          = q * (2 - q) * d ^ 2 * (b ^ 2 + d ^ 2) ^ (q / 2 - 2) := by
        rw [bU'', h1]; ring
      have h3 : 0 ≤ q * (2 - q) * d ^ 2 * (b ^ 2 + d ^ 2) ^ (q / 2 - 2) := by
        have : 0 ≤ 2 - q := by linarith
        have : 0 ≤ q := by linarith
        positivity
      linarith
    have h4 : m⁻¹ ≤ (b ^ 2 + d ^ 2) ^ (q / 2 - 1) := by
      rw [← hsq, Real.rpow_mul hY.le, hm, ← Real.rpow_neg hM.le]
      exact Real.rpow_le_rpow_of_nonpos (bU_pos hd q b)
        (le_add_of_nonneg_left (bU_pos hd p a).le) (by linarith)
    refine le_trans ?_ h2
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith) (by linarith))
  have hK : 0 ≤ bellmanK p q := bellmanK_nonneg hp hq1
  -- `r = a U' / M ∈ [0, p]`
  set r := a * bU' p d a / M with hr
  have hr0 : 0 ≤ r := div_nonneg hau0 hM.le
  have hsr : (1 - s) * r ≤ 2 := by
    have h1 : r ≤ p := (div_le_iff₀ hM).2 haup
    refine (mul_le_mul_of_nonneg_left h1 hs1).trans_eq ?_
    rw [hs]; field_simp; ring
  have hsr0 : 0 ≤ (1 - s) * r := mul_nonneg hs1 hr0
  refine form_bound (s := s) (q := q) hm0 ?_ ?_ ?_
  · have hA : bQaa p q d (bellmanK p q) a b = bellmanK p q * bU'' p d a
        + a ^ 2 * s * (m / M) * bU'' p d a + 2 * m + m * (s * r * (4 - (1 - s) * r)) := by
      simp only [bQaa, ← hs, ← hMdef, e1, e2, ← hm, hr]
      field_simp
      ring
    have h1 : 0 ≤ m * (s * r * (4 - (1 - s) * r)) :=
      mul_nonneg hm0.le (mul_nonneg (mul_nonneg hs0 hr0) (by linarith))
    have h2 : 0 ≤ a ^ 2 * s * (m / M) * bU'' p d a := by positivity
    have h3 := mul_nonneg hK hU2
    linarith
  · have hB : bQab p q d a b = s * (m / M) * (a * bU' q d b) * (2 - (1 - s) * r) := by
      simp only [bQab, ← hs, ← hMdef, e1, e2, hr]
      field_simp
      ring
    have h1 : |a * bU' q d b| ≤ q * c ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hac hv (abs_nonneg _) hc0.le).trans_eq (by ring)
    have h2 : |2 - (1 - s) * r| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : 0 ≤ s * (m / M) := by positivity
    rw [hB, abs_mul, abs_mul, abs_of_nonneg h3]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (abs_nonneg _)
      (mul_nonneg h3 (mul_nonneg (by linarith) (sq_nonneg _)))).trans_eq ?_
    have : s * (m / M) * (q * c ^ 2) * 2 = 2 * s * q * ((m * c ^ 2) / M) := by ring
    rw [this, hmc, div_self hM.ne', mul_one]
  · have hC : bQbb p q d (bellmanK p q) a b = bellmanK p q * bU'' q d b
        + a ^ 2 * s * (m / M) * bU'' q d b
        - s * (1 - s) * (m / M ^ 2) * (a * bU' q d b) ^ 2 := by
      simp only [bQbb, ← hs, ← hMdef, e1, e2]
      ring
    have h1 : (a * bU' q d b) ^ 2 ≤ (q * c ^ 2) ^ 2 := by
      rw [← sq_abs, abs_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact (mul_le_mul hac hv (abs_nonneg _) hc0.le).trans_eq (by ring)
    have h2 : s * (1 - s) * (m / M ^ 2) * (a * bU' q d b) ^ 2 ≤ s * (1 - s) * q ^ 2 / m := by
      refine (mul_le_mul_of_nonneg_left h1
        (mul_nonneg (mul_nonneg hs0 hs1) (by positivity))).trans_eq ?_
      rw [← hmc]
      field_simp
    have h3 : bellmanK p q * (q * (q - 1) / m)
        = (4 * s ^ 2 * q ^ 2 + 1) / m + s * (1 - s) * q ^ 2 / m := by
      have hq0 : q ≠ 0 := by linarith
      have hq10 : q - 1 ≠ 0 := by linarith
      rw [bellmanK, ← hs]
      field_simp
      ring
    have h4 := mul_le_mul_of_nonneg_left hV2 hK
    have hV20 : 0 ≤ bU'' q d b :=
      le_trans (div_nonneg (mul_nonneg (by linarith) (by linarith)) hm0.le) hV2
    have h5 : 0 ≤ a ^ 2 * s * (m / M) * bU'' q d b := by positivity
    rw [hC]
    linarith

end Magnetic
