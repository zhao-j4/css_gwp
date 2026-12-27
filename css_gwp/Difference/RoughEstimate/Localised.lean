module

public import css_gwp.Difference.Defs
public import css_gwp.Difference.RoughEstimate.Bounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The localised differences in the estimate of the source (Section 10)

Bounds in `L²` and `L⁴` for `η |φ - φ'|` and `η |A - A'|`, where `η` is a cut-off with
`|∇η| ≤ δ ≤ 1` supported in the ball of radius `4/δ` and `cutSq η ≤ Y`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace Magnetic.RoughC

/-! ### The cut-off -/

/-- A cut-off `0 ≤ η ≤ 1` with `|∇η| ≤ δ ≤ 1`, supported in the ball of radius `4/δ`. -/
structure CutoffData (η : Plane → ℝ) (δ : ℝ) : Prop where
  /-- `η` is smooth. -/
  smooth : ContDiff ℝ ∞ η
  /-- `0 ≤ η ≤ 1`. -/
  mem : ∀ x, 0 ≤ η x ∧ η x ≤ 1
  /-- `δ` is positive. -/
  pos : 0 < δ
  /-- `δ ≤ 1`. -/
  le_one : δ ≤ 1
  /-- `|∇η| ≤ δ`. -/
  grad : ∀ x, ‖fderiv ℝ η x‖ ≤ δ
  /-- `η` vanishes outside the ball of radius `4/δ`. -/
  supp : ∀ x, 4 / δ ≤ ‖x‖ → η x = 0

/-- The indicator of the ball of radius `4/δ`. -/
def ballInd (δ : ℝ) : Plane → ℝ := (closedBall (0 : Plane) (4 / δ)).indicator fun _ => 1

/-- The indicator is nonnegative. -/
lemma ballInd_nonneg (δ : ℝ) (x : Plane) : 0 ≤ ballInd δ x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

/-- The indicator is measurable. -/
lemma aesm_ballInd (δ : ℝ) : AEStronglyMeasurable (ballInd δ) volume :=
  (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable

section Cutoff

variable {η : Plane → ℝ} {δ : ℝ} (hη : CutoffData η δ)
include hη

/-- `η` vanishes outside the closed ball. -/
lemma CutoffData.eq_zero {x : Plane} (hx : x ∉ closedBall (0 : Plane) (4 / δ)) : η x = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact hη.supp x hx.le

/-- `∇η` vanishes outside the closed ball. -/
lemma CutoffData.fderiv_eq_zero {x : Plane} (hx : x ∉ closedBall (0 : Plane) (4 / δ)) :
    fderiv ℝ η x = 0 := by
  have h1 : η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
    exact hη.eq_zero hz
  rw [h1.fderiv_eq, fderiv_fun_const]
  rfl

/-- `η` is dominated by the indicator of the ball. -/
lemma CutoffData.le_ballInd (x : Plane) : η x ≤ ballInd δ x := by
  by_cases hx : x ∈ closedBall (0 : Plane) (4 / δ)
  · rw [ballInd, indicator_of_mem hx]
    exact (hη.mem x).2
  · rw [hη.eq_zero hx]
    exact ballInd_nonneg δ x

/-- The indicator is `1` where `∇η ≠ 0`. -/
lemma CutoffData.ballInd_eq_one {x : Plane} (hx : ‖fderiv ℝ η x‖ ≠ 0) : ballInd δ x = 1 := by
  refine indicator_of_mem (by_contra fun h => hx ?_) _
  rw [hη.fderiv_eq_zero h, norm_zero]

/-- `|∂_j η| ≤ δ 1_B`. -/
lemma CutoffData.abs_deriv_le (j : Fin 2) (x : Plane) :
    |fderiv ℝ η x (e j)| ≤ δ * ballInd δ x := by
  by_cases hx : x ∈ closedBall (0 : Plane) (4 / δ)
  · rw [ballInd, indicator_of_mem hx, mul_one, ← Real.norm_eq_abs]
    refine ((fderiv ℝ η x).le_opNorm _).trans ?_
    have he : ‖e j‖ = 1 := by simp [e]
    rw [he, mul_one]
    exact hη.grad x
  · rw [hη.fderiv_eq_zero hx]
    simpa using mul_nonneg hη.pos.le (ballInd_nonneg δ x)

/-- `∂_j η` is continuous. -/
lemma CutoffData.continuous_deriv (j : Fin 2) : Continuous fun x => fderiv ℝ η x (e j) :=
  (hη.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Passing from `1_B f` to `η f`. -/
lemma CutoffData.nb_mul {f : Plane → ℝ} {a : ℝ} (h : NB (fun x => ballInd δ x * f x) a)
    (hf : AEStronglyMeasurable f volume) (h0 : ∀ x, 0 ≤ f x) : NB (fun x => η x * f x) a :=
  h.mono (hη.smooth.continuous.aestronglyMeasurable.mul hf)
    (fun x => mul_nonneg (hη.mem x).1 (h0 x))
    (fun x => mul_le_mul_of_nonneg_right (hη.le_ballInd x) (h0 x)) le_rfl

end Cutoff

/-! ### The differences on the ball -/

variable {X X' : FEConfig} {M δ : ℝ}

/-- `A_k - A'_k` is measurable. -/
lemma aesm_diff_a (X X' : FEConfig) (k : Fin 2) :
    AEStronglyMeasurable (fun x => X.a k x - X'.a k x) volume :=
  (X.memLp_a k).aestronglyMeasurable.sub (X'.memLp_a k).aestronglyMeasurable

/-- `|φ - φ'|` is measurable. -/
lemma aesm_diff_phi (X X' : FEConfig) :
    AEStronglyMeasurable (fun x => ‖X.φ x - X'.φ x‖) volume :=
  ((aesm_phi X).sub (aesm_phi X')).norm

/-- `‖A_k - A'_k‖₄ ≤ 2M`. -/
lemma eLpNorm_diff_a_four (bX : Bounds X M) (bX' : Bounds X' M) (hM : 0 ≤ M) (k : Fin 2) :
    eLpNorm (fun x => |X.a k x - X'.a k x|) 4 volume ≤ ENNReal.ofReal (2 * M) := by
  have e : (fun x => |X.a k x - X'.a k x|) = fun x => ‖X.a k x - X'.a k x‖ := rfl
  rw [e, eLpNorm_norm _ (aesm_diff_a X X' k), two_mul, ENNReal.ofReal_add hM hM]
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add (bX.a k) (bX'.a k))

/-- `‖1_B |A_k - A'_k|‖₂ ≤ 8M/√δ`, by Hölder. -/
lemma nb_ball_diff_a (bX : Bounds X M) (bX' : Bounds X' M) (hM : 0 ≤ M) (hδ : 0 < δ)
    (k : Fin 2) :
    NB (fun x => ballInd δ x * |X.a k x - X'.a k x|) (4 / √δ * (2 * M)) :=
  nb_mul_of_L4 (aesm_ballInd δ) (aesm_diff_a X X' k).norm (ballInd_nonneg δ)
    (fun _ => abs_nonneg _) (by positivity) (by positivity) (eLpNorm_ball_four hδ)
    (eLpNorm_diff_a_four bX bX' hM k)

/-- `‖1_B |φ - φ'|‖₂ ≤ 32/δ + 2M`, since `|φ| ≤ height + 2`. -/
lemma nb_ball_diff_phi (bX : Bounds X M) (bX' : Bounds X' M) (hM : 0 ≤ M) (hδ : 0 < δ) :
    NB (fun x => ballInd δ x * ‖X.φ x - X'.φ x‖) (4 * (8 / δ) + M + M) := by
  have h1 : NB (ballInd δ) (8 / δ) :=
    NB.intro (aesm_ballInd δ) (ballInd_nonneg δ) (by positivity) (eLpNorm_ball_two hδ)
  refine (((h1.const_mul (by norm_num : (0 : ℝ) ≤ 4)).add (nb_height bX hM)).add
    (nb_height bX' hM)).mono ((aesm_ballInd δ).mul (aesm_diff_phi X X'))
    (fun x => mul_nonneg (ballInd_nonneg δ x) (norm_nonneg _)) (fun x => ?_) le_rfl
  by_cases hx : x ∈ closedBall (0 : Plane) (4 / δ)
  · rw [ballInd, indicator_of_mem hx, one_mul, mul_one]
    have hup : ‖X.φ x - X'.φ x‖ ≤ ‖X.φ x‖ + ‖X'.φ x‖ := norm_sub_le _ _
    linarith [norm_phi_le X x, norm_phi_le X' x]
  · rw [ballInd, indicator_of_notMem hx, zero_mul, mul_zero, zero_add]
    exact add_nonneg (height_nonneg X x) (height_nonneg X' x)

/-! ### The localised differences are bounded by `√Y` -/

/-- A nonnegative function with `f² ≤ η² (|φ - φ'|² + |A - A'|²)` has `‖f‖₂ ≤ √Y` when
`cutSq η ≤ Y`. The assumed `L²` bounds give the integrability of the majorant. -/
lemma nb_of_sq_le_cutSq {η : Plane → ℝ} {Y a b : ℝ} {f : Plane → ℝ}
    (hphi : NB (fun x => η x * ‖X.φ x - X'.φ x‖) a)
    (ha : ∀ k, NB (fun x => η x * |X.a k x - X'.a k x|) b) (hY0 : 0 ≤ Y)
    (hY : cutSq η X X' ≤ Y) (hfm : AEStronglyMeasurable f volume) (hf0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ^ 2 ≤
      η x ^ 2 * (‖X.φ x - X'.φ x‖ ^ 2 + ∑ k, (X.a k x - X'.a k x) ^ 2)) :
    NB f (√Y) := by
  have hint : Integrable fun x =>
      η x ^ 2 * (‖X.φ x - X'.φ x‖ ^ 2 + ∑ k, (X.a k x - X'.a k x) ^ 2) := by
    have h1 := (MemLp.integrable_sq hphi.memLp).add
      ((MemLp.integrable_sq (ha 0).memLp).add (MemLp.integrable_sq (ha 1).memLp))
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Fin.sum_univ_two, mul_pow, sq_abs]
    ring
  refine NB.intro hfm hf0 (Real.sqrt_nonneg _) ?_
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_two_sq hfm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hY0]
  calc ∫⁻ x, ‖f x‖ₑ ^ 2
      ≤ ∫⁻ x, ENNReal.ofReal
          (η x ^ 2 * (‖X.φ x - X'.φ x‖ ^ 2 + ∑ k, (X.a k x - X'.a k x) ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [Real.eNorm_eq_ofReal (hf0 x), ← ENNReal.ofReal_pow (hf0 x)]
        exact ENNReal.ofReal_le_ofReal (hle x)
    _ = ENNReal.ofReal (cutSq η X X') := by
        refine (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => ?_)).symm
        have : 0 ≤ ∑ k, (X.a k x - X'.a k x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        simp only [Pi.zero_apply]
        positivity
    _ ≤ ENNReal.ofReal Y := ENNReal.ofReal_le_ofReal hY

/-- `‖η |φ - φ'|‖₂ ≤ √Y` and `‖η |A_k - A'_k|‖₂ ≤ √Y`. -/
lemma nb_cut_diff {η : Plane → ℝ} {Y : ℝ} (hη : CutoffData η δ) (bX : Bounds X M)
    (bX' : Bounds X' M) (hM : 0 ≤ M) (hY0 : 0 ≤ Y) (hY : cutSq η X X' ≤ Y) :
    NB (fun x => η x * ‖X.φ x - X'.φ x‖) (√Y) ∧
      ∀ k, NB (fun x => η x * |X.a k x - X'.a k x|) (√Y) := by
  -- first some finite bounds, then the sharp ones
  have hphi := hη.nb_mul (nb_ball_diff_phi bX bX' hM hη.pos) (aesm_diff_phi X X')
    (fun _ => norm_nonneg _)
  have ha : ∀ k, NB (fun x => η x * |X.a k x - X'.a k x|) (4 / √δ * (2 * M)) := fun k =>
    hη.nb_mul (nb_ball_diff_a bX bX' hM hη.pos k) (aesm_diff_a X X' k).norm
      (fun _ => abs_nonneg _)
  refine ⟨nb_of_sq_le_cutSq hphi ha hY0 hY hphi.aesm hphi.nonneg fun x => ?_,
    fun k => nb_of_sq_le_cutSq hphi ha hY0 hY (ha k).aesm (ha k).nonneg fun x => ?_⟩
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  · rw [mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (Finset.single_le_sum (f := fun k => (X.a k x - X'.a k x) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans (le_add_of_nonneg_left (sq_nonneg _))

/-! ### `L⁴` bounds -/

/-- The statement of Ladyzhenskaya's inequality with constant `Cl`, as given by `exists_L4`. -/
@[expose] def L4Bound (Cl : ℝ) : Prop :=
  ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℂ) (a b : ℝ),
    MemLp u 2 volume → (∀ j, MemLp (g j) 2 volume) →
    (∀ j, HasWeakPartial j (fun x => (u x : ℂ)) (g j)) → 0 ≤ a → 0 ≤ b →
    eLpNorm u 2 volume ≤ ENNReal.ofReal a →
    (∀ j, eLpNorm (g j) 2 volume ≤ ENNReal.ofReal b) →
    eLpNorm u 4 volume ≤ ENNReal.ofReal (Cl * √a * √b)

/-- A function with `‖f‖₂ ≤ √Y` and `‖∇f‖₂ ≤ N` has `‖f‖₄ ≤ Cl √N Y^{1/4}`. -/
lemma L4Bound.apply_real {Cl Y N : ℝ} (hCl : L4Bound Cl) (hN : 0 ≤ N) {f : Plane → ℝ}
    {g : Fin 2 → Plane → ℝ} (hf : MemLp f 2 volume)
    (hfle : eLpNorm f 2 volume ≤ ENNReal.ofReal (√Y)) (hg : ∀ j, MemLp (g j) 2 volume)
    (hw : ∀ j, HasWeakPartial j (fun x => (f x : ℂ)) (fun x => (g j x : ℂ)))
    (hgle : ∀ j, eLpNorm (g j) 2 volume ≤ ENNReal.ofReal N) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal (Cl * √N * √(√Y)) := by
  refine (hCl f (fun j x => (g j x : ℂ)) (√Y) N hf
    (fun j => SobolevScalar.memLp_complex_ofReal (hg j)) hw (Real.sqrt_nonneg _) hN hfle
    (fun j => ?_)).trans_eq (by rw [mul_right_comm])
  rw [SobolevScalar.eLpNorm_complex_ofReal (hg j).aestronglyMeasurable]
  exact hgle j

/-- `‖height‖₄ ≤ Cl M`. -/
lemma eLpNorm_height_four {Cl : ℝ} (hCl : L4Bound Cl) {Z : FEConfig} (bZ : Bounds Z M)
    (hM : 0 ≤ M) : eLpNorm (height Z) 4 volume ≤ ENNReal.ofReal (Cl * M) := by
  obtain ⟨G, hG2, hGw, hGle⟩ := height_partials bZ
  refine (hCl _ G M M (memLp_height Z) hG2 hGw hM hM (nb_height bZ hM).le hGle).trans_eq ?_
  rw [mul_assoc, Real.mul_self_sqrt hM]

/-- `‖|A_k - A'_k| height‖₂ ≤ 2 M · Cl M`, by Hölder. -/
lemma nb_diff_a_height {Cl : ℝ} (hCl : L4Bound Cl) (hCl0 : 0 ≤ Cl) (bX : Bounds X M)
    (bX' : Bounds X' M) (hM : 0 ≤ M) {Z : FEConfig} (bZ : Bounds Z M) (k : Fin 2) :
    NB (fun x => |X.a k x - X'.a k x| * height Z x) (2 * M * (Cl * M)) :=
  nb_mul_of_L4 (aesm_diff_a X X' k).norm (aesm_height Z) (fun _ => abs_nonneg _)
    (height_nonneg Z) (by positivity) (mul_nonneg hCl0 hM) (eLpNorm_diff_a_four bX bX' hM k)
    (eLpNorm_height_four hCl bZ hM)

/-! ### Gradients of the localised differences -/

/-- The diamagnetic bound `η |d| ≤ |𝐃φ| + |𝐃'φ'| + 2 η |A - A'| + |A - A'| height'` for the
derivative `d` of `|φ - φ'|`. -/
lemma abs_cut_mul_le {η : Plane → ℝ} {δ : ℝ} (hη : CutoffData η δ) (X X' : FEConfig)
    (j : Fin 2) {x : Plane} {d : ℝ} (hd : |d| ≤ ‖covW X X' j x‖) :
    |η x * d| ≤ ‖X.Dφ j x‖ + ‖X'.Dφ j x‖ + 2 * (η x * |X.a j x - X'.a j x|) +
      |X.a j x - X'.a j x| * height X' x := by
  set B := X.a j x - X'.a j x with hB
  have h01 := hη.mem x
  have hc : ‖covW X X' j x‖ ≤ ‖X.Dφ j x‖ + ‖X'.Dφ j x‖ + |B| * ‖X'.φ x‖ := by
    refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (le_of_eq ?_))
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg h01.1]
  refine (mul_le_mul_of_nonneg_left (hd.trans hc) h01.1).trans ?_
  have h2 : η x * (|B| * ‖X'.φ x‖) ≤ 2 * (η x * |B|) + |B| * height X' x := by
    have h3 : η x * (|B| * ‖X'.φ x‖) ≤ η x * (|B| * (height X' x + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_phi_le X' x) (abs_nonneg _))
        h01.1
    have h4 : η x * (|B| * height X' x) ≤ |B| * height X' x :=
      mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (height_nonneg X' x)) h01.2
    linarith
  have h5 : η x * (‖X.Dφ j x‖ + ‖X'.Dφ j x‖) ≤ ‖X.Dφ j x‖ + ‖X'.Dφ j x‖ :=
    mul_le_of_le_one_left (by positivity) h01.2
  rw [mul_add]
  linarith

/-- `η |φ - φ'|` has weak derivatives bounded in `L²` independently of `δ`. -/
lemma exists_grad_cut_phi {η : Plane → ℝ} {Cl Y : ℝ} (hη : CutoffData η δ) (hCl : L4Bound Cl)
    (hCl0 : 0 ≤ Cl) (bX : Bounds X M) (bX' : Bounds X' M) (hM : 0 ≤ M) (hY : √Y ≤ 2)
    (hFk : ∀ k, NB (fun x => η x * |X.a k x - X'.a k x|) (√Y)) :
    ∃ g : Fin 2 → Plane → ℝ, (∀ j, MemLp (g j) 2 volume) ∧
      (∀ j, HasWeakPartial j (fun x => ((η x * ‖X.φ x - X'.φ x‖ : ℝ) : ℂ))
        (fun x => (g j x : ℂ))) ∧
      ∀ j, eLpNorm (g j) 2 volume ≤
        ENNReal.ofReal ((32 + 2 * M + 2 * M + 4 + 2 * M * (Cl * M)) + 10 * M) := by
  choose d hd hdm hdle using exists_deriv_modulus X X'
  set g : Fin 2 → Plane → ℝ := fun j x =>
    fderiv ℝ η x (e j) * ‖X.φ x - X'.φ x‖ + η x * d j x with hg
  have hgm : ∀ j, AEStronglyMeasurable (g j) volume := fun j =>
    ((hη.continuous_deriv j).aestronglyMeasurable.mul (aesm_diff_phi X X')).add
      (hη.smooth.continuous.aestronglyMeasurable.mul (hdm j))
  have hgle : ∀ j, NB (fun x => |g j x|)
      ((32 + 2 * M + 2 * M + 4 + 2 * M * (Cl * M)) + 10 * M) := by
    intro j
    have h1 := ((((((nb_ball_diff_phi bX bX' hM hη.pos).const_mul hη.pos.le).add
      (nb_Dφ bX hM j)).add (nb_Dφ bX' hM j)).add ((hFk j).const_mul zero_le_two)).add
      (nb_diff_a_height hCl hCl0 bX bX' hM bX' j))
    refine h1.mono (hgm j).norm (fun _ => abs_nonneg _) (fun x => ?_) ?_
    · have e1 : |fderiv ℝ η x (e j) * ‖X.φ x - X'.φ x‖| ≤
          δ * (ballInd δ x * ‖X.φ x - X'.φ x‖) := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _ : 0 ≤ ‖X.φ x - X'.φ x‖), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hη.abs_deriv_le j x) (norm_nonneg _)
      have e2 := abs_cut_mul_le hη X X' j (hdle j x)
      refine (abs_add_le _ _).trans ?_
      linarith
    · have h2 : δ * (4 * (8 / δ) + M + M) ≤ 32 + 2 * M := by
        have hδ0 : δ ≠ 0 := hη.pos.ne'
        have e : δ * (4 * (8 / δ) + M + M) = 32 + δ * (2 * M) := by
          field_simp
          ring
        rw [e]
        linarith [mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 * M) hη.le_one]
      linarith
  refine ⟨g, fun j => (memLp_norm_iff (hgm j)).1 (hgle j).memLp,
    fun j => hasWeakPartial_cutoff hη.smooth (hd j), fun j => ?_⟩
  rw [← eLpNorm_norm _ (hgm j)]
  exact (hgle j).le

/-- `η (A_k - A'_k)` has weak derivatives `∂_j η (A_k - A'_k) + η ∂_j (A_k - A'_k)`, bounded in
`L²` by `8 M √δ` plus the dissipation `‖η ∂_j (A_k - A'_k)‖₂`. -/
lemma exists_grad_cut_a {η : Plane → ℝ} (hη : CutoffData η δ) (bX : Bounds X M)
    (bX' : Bounds X' M) (hM : 0 ≤ M) (k : Fin 2) {a : Fin 2 → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (ha : ∀ j, eLpNorm (fun x => η x * (X.da j k x - X'.da j k x)) 2 volume =
      ENNReal.ofReal (a j)) :
    ∃ g : Fin 2 → Plane → ℝ, (∀ j, MemLp (g j) 2 volume) ∧
      (∀ j, HasWeakPartial j (fun x => ((η x * (X.a k x - X'.a k x) : ℝ) : ℂ))
        (fun x => (g j x : ℂ))) ∧
      ∀ j, eLpNorm (g j) 2 volume ≤ ENNReal.ofReal (8 * M * √δ + a j) := by
  have hδ := hη.pos
  set g : Fin 2 → Plane → ℝ := fun j x =>
    fderiv ℝ η x (e j) * (X.a k x - X'.a k x) + η x * (X.da j k x - X'.da j k x) with hg
  have hgle : ∀ j, eLpNorm (g j) 2 volume ≤ ENNReal.ofReal (8 * M * √δ + a j) := by
    intro j
    have hm := (hη.continuous_deriv j).aestronglyMeasurable (μ := volume)
    have h1 : NB (fun x => |fderiv ℝ η x (e j) * (X.a k x - X'.a k x)|) (8 * M * √δ) := by
      refine ((nb_ball_diff_a bX bX' hM hδ k).const_mul hδ.le).mono
        (hm.mul (aesm_diff_a X X' k)).norm (fun _ => abs_nonneg _) (fun x => ?_) (le_of_eq ?_)
      · rw [abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hη.abs_deriv_le j x) (abs_nonneg _)
      · have hs0 : √δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
        field_simp
        rw [Real.sq_sqrt hδ.le]
        ring
    have h2 : eLpNorm (fun x => fderiv ℝ η x (e j) * (X.a k x - X'.a k x)) 2 volume ≤
        ENNReal.ofReal (8 * M * √δ) := by
      rw [← eLpNorm_norm _ (hm.fun_mul (aesm_diff_a X X' k))]
      exact h1.le
    rw [ENNReal.ofReal_add (by positivity) (ha0 j), ← ha j]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add_left h2 _)
  exact ⟨g, fun j => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((hgle j).trans_lt ENNReal.ofReal_lt_top),
    fun j => hasWeakPartial_cutoff hη.smooth ((X.weak_da j k).sub (X'.weak_da j k)), hgle⟩

end Magnetic.RoughC
