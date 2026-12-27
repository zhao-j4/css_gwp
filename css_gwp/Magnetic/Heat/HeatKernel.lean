module

public import css_gwp.Magnetic.Heat.HeatKernelBasic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Smoothness of the heat kernel

All derivatives of `G_t(x)` in `(t, x)` are polynomial multiples `kern P` of the kernel. This gives
joint smoothness on `t > 0`, the heat equation `∂_t G = Δ G`, and a uniform domination by the
weight `wt 1`, which is what allows differentiating `e^{tΔ} f` under the integral.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic.Heat

/-! ### Polynomial multiples of the kernel: all derivatives of `G_t`

Every derivative in `(t, x)` of the heat kernel is `P(1/t, x₀, x₁) G_t(x)` for a polynomial `P`. -/

/-- `P(1/t, z₀, z₁) G_t(z)`. -/
@[expose] noncomputable def kern (P : MvPolynomial (Fin 3) ℝ) (t : ℝ) (z : Plane) : ℝ :=
  MvPolynomial.eval ![t⁻¹, z 0, z 1] P * heatKernel t z

/-- The polynomial representing `∂_j`. -/
@[expose] noncomputable def kernDx (j : Fin 2) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.pderiv j.succ P
    - MvPolynomial.C (1 / 2) * MvPolynomial.X 0 * MvPolynomial.X j.succ * P

/-- The polynomial representing `∂_t`. -/
@[expose] noncomputable def kernDt (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  -(MvPolynomial.X 0 ^ 2 * MvPolynomial.pderiv 0 P)
    + P * (-MvPolynomial.X 0 + MvPolynomial.C (1 / 4) * MvPolynomial.X 0 ^ 2 *
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2))

theorem kern_one (t : ℝ) (z : Plane) : kern 1 t z = heatKernel t z := by simp [kern]

theorem kern_kernDx_one (j : Fin 2) (t : ℝ) (z : Plane) :
    kern (kernDx j 1) t z = dHeatKernel j t z := by
  have h : ![t⁻¹, z 0, z 1] j.succ = z j := by fin_cases j <;> rfl
  unfold kern kernDx dHeatKernel
  simp [h]
  ring

/-- `∂_t = Δ` on the level of the representing polynomials. -/
theorem kernDt_one : kernDt 1 = ∑ j : Fin 2, kernDx j (kernDx j 1) := by
  have h : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 3) ℝ) * 2 = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
  have h4 : (MvPolynomial.C (1 / 4 : ℝ) : MvPolynomial (Fin 3) ℝ)
      = MvPolynomial.C (1 / 2) ^ 2 := by
    rw [← map_pow]; norm_num
  have e1 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have e2 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
  simp only [Fin.sum_univ_two, kernDt, kernDx, e1, e2, MvPolynomial.pderiv_one, zero_sub,
    mul_one, map_neg, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    MvPolynomial.pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide), h4]
  linear_combination (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) * h

theorem continuous_kern (P : MvPolynomial (Fin 3) ℝ) (t : ℝ) : Continuous (kern P t) := by
  have h : Continuous fun z : Plane => ![t⁻¹, z 0, z 1] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((MvPolynomial.continuous_eval P).comp h).mul (continuous_heatKernel t)

private lemma exists_abs_eval_le (P : MvPolynomial (Fin 3) ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ s, |s| ≤ S → ∀ z : Plane,
      |MvPolynomial.eval ![s, z 0, z 1] P| ≤ C * (1 + ‖z‖) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, abs_nonneg _, 0, fun s _ z => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, hC, d, h⟩ := hp
    obtain ⟨C', hC', d', h'⟩ := hq
    refine ⟨C + C', add_nonneg hC hC', max d d', fun s hs z => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    rw [map_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((h s hs z).trans ?_) ((h' s hs z).trans ?_))
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  | mul_X p i hp =>
    obtain ⟨C, hC, d, h⟩ := hp
    refine ⟨C * (S + 1), by positivity, d + 1, fun s hs z => ?_⟩
    have hz := norm_nonneg z
    have hcoord : ∀ k : Fin 2, |z k| ≤ ‖z‖ := fun k => by simpa using PiLp.norm_apply_le z k
    have hi : |![s, z 0, z 1] i| ≤ (S + 1) * (1 + ‖z‖) := by
      have hb : ‖z‖ ≤ (S + 1) * (1 + ‖z‖) := by nlinarith
      fin_cases i
      · exact hs.trans (by nlinarith)
      · exact (hcoord 0).trans hb
      · exact (hcoord 1).trans hb
    rw [map_mul, MvPolynomial.eval_X, abs_mul]
    refine (mul_le_mul (h s hs z) hi (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring

/-- Uniform domination of all derivatives of `G_t(x - y)` by the exponential weight in `y`. -/
theorem exists_abs_kern_le_wt (P : MvPolynomial (Fin 3) ℝ) {a b R : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x y : Plane, ‖x‖ ≤ R →
      |kern P t (x - y)| ≤ C * wt 1 y := by
  obtain ⟨C, hC, d, h⟩ := exists_abs_eval_le P (S := a⁻¹) (by positivity)
  set C' : ℝ := C * a⁻¹ * Real.exp (2 * b * (d : ℝ) ^ 2) * Real.exp (2 * b + R + 1) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C', hC'0, fun t ht x y hx => ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hb0 : 0 < b := ht0.trans_le ht.2
  set z := x - y with hz
  have hr := norm_nonneg z
  have hs : |t⁻¹| ≤ a⁻¹ := by
    rw [abs_of_pos (inv_pos.2 ht0)]; exact inv_anti₀ ha ht.1
  have h1 : |kern P t z| ≤ C * (1 + ‖z‖) ^ d * (a⁻¹ * Real.exp (-(‖z‖ ^ 2) / (4 * b))) := by
    have hG : heatKernel t z ≤ a⁻¹ * Real.exp (-(‖z‖ ^ 2) / (4 * b)) := by
      unfold heatKernel
      have hpi := Real.two_le_pi
      gcongr ?_ * Real.exp ?_
      · exact inv_anti₀ ha (by nlinarith [ht.1])
      · rw [neg_div, neg_div, neg_le_neg_iff]
        gcongr
        exact ht.2
    unfold kern
    rw [abs_mul, abs_of_nonneg (heatKernel_nonneg ht0.le z)]
    exact mul_le_mul (h _ hs z) hG (heatKernel_nonneg ht0.le z) (by positivity)
  have h2 : (1 + ‖z‖) ^ d * Real.exp (-(‖z‖ ^ 2) / (4 * b))
      ≤ Real.exp (2 * b * (d : ℝ) ^ 2) * Real.exp (-(‖z‖ ^ 2) / (8 * b)) := by
    have h3 : (1 + ‖z‖) ^ d ≤ Real.exp (d * ‖z‖) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖z‖]) d
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have key : (d : ℝ) * ‖z‖ ≤ 2 * b * (d : ℝ) ^ 2 + ‖z‖ ^ 2 / (8 * b) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖z‖ - 4 * b * d)]
    have e : -(‖z‖ ^ 2) / (4 * b) = -(‖z‖ ^ 2) / (8 * b) - ‖z‖ ^ 2 / (8 * b) := by ring
    linarith
  have h4 : Real.exp (-(‖z‖ ^ 2) / (8 * b)) ≤ Real.exp (2 * b + R + 1) * wt 1 y := by
    unfold wt
    rw [← Real.exp_add, Real.exp_le_exp]
    have h5 : ‖z‖ - 2 * b ≤ ‖z‖ ^ 2 / (8 * b) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖z‖ - 4 * b)]
    have h6 : ‖y‖ ≤ ‖x‖ + ‖z‖ := norm_le_norm_add_norm_sub x y
    have h7 := sqrt_one_add_sq_le (norm_nonneg y)
    rw [neg_div]
    linarith
  calc |kern P t z| ≤ C * (1 + ‖z‖) ^ d * (a⁻¹ * Real.exp (-(‖z‖ ^ 2) / (4 * b))) := h1
    _ = C * a⁻¹ * ((1 + ‖z‖) ^ d * Real.exp (-(‖z‖ ^ 2) / (4 * b))) := by ring
    _ ≤ C * a⁻¹ * (Real.exp (2 * b * (d : ℝ) ^ 2) *
          (Real.exp (2 * b + R + 1) * wt 1 y)) := by
        exact mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)) (by positivity)
    _ = C' * wt 1 y := by rw [hC']; ring

/-- The derivative of `(t, z) ↦ kern P t z`. -/
theorem hasFDerivAt_kern (P : MvPolynomial (Fin 3) ℝ) {q : ℝ × Plane} (hq : 0 < q.1) :
    HasFDerivAt (fun q : ℝ × Plane => kern P q.1 q.2)
      (kern (kernDt P) q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ Plane
        + ∑ j : Fin 2, kern (kernDx j P) q.1 q.2 •
          (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) q := by
  have ht : q.1 ≠ 0 := hq.ne'
  set V : ℝ × Plane → Fin 3 → ℝ := fun p => ![p.1⁻¹, p.2 0, p.2 1] with hV
  have hinv : HasFDerivAt (fun p : ℝ × Plane => p.1⁻¹)
      ((-(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ Plane) q :=
    (hasDerivAt_inv ht).comp_hasFDerivAt q hasFDerivAt_fst
  have hz : ∀ j : Fin 2, HasFDerivAt (fun p : ℝ × Plane => p.2 j)
      ((EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) q := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := q.2)).comp q
      (hasFDerivAt_snd (p := q))
  set V' : Fin 3 → ℝ × Plane →L[ℝ] ℝ := ![(-(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ Plane,
    (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Plane),
    (EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ Plane)] with hV'
  have hVd : ∀ i, HasFDerivAt (fun p => V p i) (V' i) q := by
    intro i
    fin_cases i
    · exact hinv
    · exact hz 0
    · exact hz 1
  have heval : ∀ Q : MvPolynomial (Fin 3) ℝ, HasFDerivAt (fun p => MvPolynomial.eval (V p) Q)
      (∑ i, MvPolynomial.eval (V q) (MvPolynomial.pderiv i Q) • V' i) q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using hasFDerivAt_const a q
    | add p r hp hr =>
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      exact hp.add hr
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul (hVd i)).congr_fderiv ?_
      have hX : ∀ k, MvPolynomial.eval (V q) (MvPolynomial.pderiv k
          (p * MvPolynomial.X i)) = MvPolynomial.eval (V q) (MvPolynomial.pderiv k p) * V q i
          + MvPolynomial.eval (V q) p * (if k = i then 1 else 0) := by
        intro k
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X,
          MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases h : k = i
        · simp [h]
        · simp [h, Ne.symm h]
      simp only [hX, add_smul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum, smul_smul]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  have hG : HasFDerivAt (fun p : ℝ × Plane => heatKernel p.1 p.2)
      (heatKernel q.1 q.2 •
        ((-q.1⁻¹ + (q.1⁻¹) ^ 2 * (q.2 0 ^ 2 + q.2 1 ^ 2) / 4) •
            ContinuousLinearMap.fst ℝ ℝ Plane
          + ∑ j : Fin 2, (-(q.2 j) * q.1⁻¹ / 2) •
            (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ Plane))) q := by
    have hform : (fun p : ℝ × Plane => heatKernel p.1 p.2) = fun p =>
        (4 * Real.pi)⁻¹ * p.1⁻¹ * Real.exp (-(p.2 0 ^ 2 + p.2 1 ^ 2) * p.1⁻¹ / 4) := by
      funext p
      unfold heatKernel
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1
      · rw [mul_inv]
      · congr 1; ring
    rw [hform]
    have hex : HasFDerivAt (fun p : ℝ × Plane => -(p.2 0 ^ 2 + p.2 1 ^ 2) * p.1⁻¹ / 4)
        ((-(q.2 0 ^ 2 + q.2 1 ^ 2) / 4 * -(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ Plane
          + (-(q.2 0) * q.1⁻¹ / 2) •
              (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
          + (-(q.2 1) * q.1⁻¹ / 2) •
              (EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) q := by
      have h := ((((hz 0).pow 2).add ((hz 1).pow 2)).neg.mul hinv).mul_const (4 : ℝ)⁻¹
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [Pi.add_apply, Pi.neg_apply]
      ring
    have h1 := (hinv.const_mul (4 * Real.pi)⁻¹).mul hex.exp
    refine h1.congr_fderiv ?_
    have e : heatKernel q.1 q.2
        = (4 * Real.pi)⁻¹ * q.1⁻¹ * Real.exp (-(q.2 0 ^ 2 + q.2 1 ^ 2) * q.1⁻¹ / 4) :=
      congrFun hform q
    rw [e]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [Fin.sum_univ_two]
    ring
  refine ((heval P).mul hG).congr_fderiv ?_
  have e1 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have e2 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
  have v0 : V q 0 = q.1⁻¹ := rfl
  have v1 : V q 1 = q.2 0 := rfl
  have v2 : V q 2 = q.2 1 := rfl
  have w0 : V' 0 = (-(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ Plane := rfl
  have w1 : V' 1 = (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Plane) := rfl
  have w2 : V' 2 = (EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ Plane) := rfl
  have hk : ∀ Q, kern Q q.1 q.2 = MvPolynomial.eval (V q) Q * heatKernel q.1 q.2 := fun Q => rfl
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [hk, kernDt, kernDx, e1, e2, Fin.sum_univ_two, Fin.sum_univ_three, v0, v1, v2, w0, w1,
    w2, map_add, map_sub, map_neg, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  ring

/-- `(t, x) ↦ G_t(x)` is `C^∞` on `t > 0`. -/
theorem contDiffOn_kern (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Plane => kern P q.1 q.2) (Ioi 0 ×ˢ univ) := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)) := isOpen_Ioi.prod isOpen_univ
  rw [contDiffOn_infty]
  intro n
  induction n generalizing P with
  | zero =>
    exact contDiffOn_zero.2 fun q hq =>
      (hasFDerivAt_kern P hq.1).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun q hq => (hasFDerivAt_kern P hq.1).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun q hq => (hasFDerivAt_kern P hq.1).fderiv
    exact ((ih _).smul contDiffOn_const).add
      (ContDiffOn.sum fun j _ => (ih _).smul contDiffOn_const)

theorem contDiffOn_heatKernel :
    ContDiffOn ℝ ∞ (fun q : ℝ × Plane => heatKernel q.1 q.2) (Ioi 0 ×ˢ univ) :=
  (contDiffOn_kern 1).congr fun _ _ => (kern_one _ _).symm

/-- `heatKernel t` is `C^∞` (for every `t`; for `t = 0` it vanishes identically). -/
theorem contDiff_heatKernel (t : ℝ) : ContDiff ℝ ∞ (heatKernel t) := by
  unfold heatKernel
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const _))

theorem hasFDerivAt_kern_space (P : MvPolynomial (Fin 3) ℝ) {t : ℝ} (ht : 0 < t) (z : Plane) :
    HasFDerivAt (kern P t)
      (∑ j : Fin 2, kern (kernDx j P) t z • EuclideanSpace.proj (𝕜 := ℝ) j) z := by
  have h := (hasFDerivAt_kern P (q := (t, z)) ht).comp z (hasFDerivAt_prodMk_right t z)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Fin.sum_univ_two]

/-- `∇G_t`: `∂_j G_t = dHeatKernel j t`. -/
theorem fderiv_heatKernel {t : ℝ} (ht : 0 < t) (z : Plane) (j : Fin 2) :
    fderiv ℝ (heatKernel t) z (e j) = dHeatKernel j t z := by
  have h : heatKernel t = kern 1 t := funext fun w => (kern_one _ _).symm
  rw [h, (hasFDerivAt_kern_space 1 ht z).fderiv, ← kern_kernDx_one]
  fin_cases j <;> simp [e, Fin.sum_univ_two]

theorem hasDerivAt_kern_time (P : MvPolynomial (Fin 3) ℝ) {t : ℝ} (ht : 0 < t) (z : Plane) :
    HasDerivAt (fun s => kern P s z) (kern (kernDt P) t z) t := by
  have h := (HasFDerivAt.comp (g := fun q : ℝ × Plane => kern P q.1 q.2)
    (f := fun s : ℝ => (s, z)) t
    (hasFDerivAt_kern P (q := (t, z)) ht) (hasFDerivAt_prodMk_left t z)).hasDerivAt
  refine h.congr_deriv ?_
  simp [Fin.sum_univ_two]

/-- The kernel solves the heat equation: `∂_t G = Δ G`. -/
theorem deriv_heatKernel {t : ℝ} (ht : 0 < t) (z : Plane) :
    deriv (fun s => heatKernel s z) t
      = ∑ j, fderiv ℝ (fun w => fderiv ℝ (heatKernel t) w (e j)) z (e j) := by
  have h : (fun s => heatKernel s z) = fun s => kern 1 s z :=
    funext fun s => (kern_one _ _).symm
  rw [h, (hasDerivAt_kern_time 1 ht z).deriv, kernDt_one]
  have hj : ∀ j : Fin 2, (fun w => fderiv ℝ (heatKernel t) w (e j)) = kern (kernDx j 1) t :=
    fun j => funext fun w => by rw [fderiv_heatKernel ht, kern_kernDx_one]
  have hsum : ∀ (P : Fin 2 → MvPolynomial (Fin 3) ℝ),
      kern (∑ j, P j) t z = ∑ j, kern (P j) t z := fun P => by
    simp only [kern, map_sum, Finset.sum_mul]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hj, (hasFDerivAt_kern_space _ ht z).fderiv]
  fin_cases j <;> simp [e, Fin.sum_univ_two]

end Magnetic.Heat
