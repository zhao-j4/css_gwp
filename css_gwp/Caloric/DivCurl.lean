module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The div-curl estimate in `L²(ℝ²)`

For `a ∈ L⁴` with weak derivatives, `‖∇a‖_{L²} ≤ C (‖curl a‖_{L²} + ‖div a‖_{L²})`.
The proof integrates by parts against cutoffs for smooth fields, and mollifies.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- The classical derivative of a mollification is the mollification of the weak derivative. -/
private lemma fderiv_moll_weak {v : Plane} {f g : Plane → ℝ} (h : HasWeakDeriv univ v f g)
    (n : ℕ) (x : Plane) : fderiv ℝ (moll n f) x v = moll n g x := by
  set S : Set Plane := closedBall x 2 with hS
  have hSc : IsCompact S := isCompact_closedBall x 2
  have hr : (mollifierBump Plane n).rOut ≤ 1 / 2 := by
    simp only [mollifierBump]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsub : ∀ y ∈ ball x 1, ball y (mollifierBump Plane n).rOut ⊆ S := by
    intro y hy z hz
    rw [mem_ball] at hy hz
    rw [hS, mem_closedBall]
    linarith [dist_triangle z y x]
  have hev : ∀ w : Plane → ℝ, moll n (S.indicator w) =ᶠ[𝓝 x] moll n w := by
    intro w
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    rw [moll_indicator_eq (hsub y hy), ← moll_apply]
  rw [← (hev f).fderiv_eq, h.fderiv_moll_indicator hSc (subset_univ _)]
  · exact (hev g).self_of_nhds
  · intro z hz
    rw [mem_closedBall] at hz
    rw [hS, mem_closedBall]
    linarith

/-- Integration of the Jacobian determinant against a squared cutoff. -/
private lemma integral_cutoff_det {b0 b1 χ : Plane → ℝ} (h0 : ContDiff ℝ ∞ b0)
    (h1 : ContDiff ℝ ∞ b1) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∫ x, χ x ^ 2 * (fderiv ℝ b0 x (e 0) * fderiv ℝ b1 x (e 1) -
        fderiv ℝ b0 x (e 1) * fderiv ℝ b1 x (e 0)) =
      -∫ x, b0 x * (2 * χ x) * (fderiv ℝ χ x (e 0) * fderiv ℝ b1 x (e 1) -
        fderiv ℝ χ x (e 1) * fderiv ℝ b1 x (e 0)) := by
  set u : Plane → ℝ := fun x => χ x ^ 2 * b0 x with hu
  have hus : ContDiff ℝ ∞ u := (hχ.pow 2).mul h0
  have huc : HasCompactSupport u := by
    have : u = fun x => χ x * (χ x * b0 x) := by funext x; simp only [hu]; ring
    rw [this]; exact hc.mul_right
  have hw : ∀ v : Plane, ContDiff ℝ ∞ (fun x => fderiv ℝ b1 x v) := fun v =>
    (h1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hdu : ∀ v x, fderiv ℝ u x v =
      χ x ^ 2 * fderiv ℝ b0 x v + b0 x * (2 * χ x * fderiv ℝ χ x v) := by
    intro v x
    have hχd : HasFDerivAt χ (fderiv ℝ χ x) x := (hχ.differentiable (by simp) x).hasFDerivAt
    have h0d : HasFDerivAt b0 (fderiv ℝ b0 x) x := (h0.differentiable (by simp) x).hasFDerivAt
    have h2 := (hχd.pow 2).mul h0d
    have h3 : u = (fun x => χ x ^ 2) * b0 := rfl
    rw [h3, h2.fderiv]
    simp
  have ibp : ∀ (v w : Plane), ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ b1 y w) x v =
      -∫ x, fderiv ℝ u x v * fderiv ℝ b1 x w := by
    intro v w
    have hdcu : Continuous fun x => fderiv ℝ u x v :=
      (hus.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdcw : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ b1 y w) x v :=
      ((hw w).continuous_fderiv (by simp)).clm_apply continuous_const
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := u) (g := fun y => fderiv ℝ b1 y w) (v := v) ?_ ?_ ?_
      (fun x _ => hus.differentiable (by simp) x) (fun x _ => (hw w).differentiable (by simp) x)
    · exact (hdcu.mul (hw w).continuous).integrable_of_hasCompactSupport
        (huc.fderiv_apply ℝ v).mul_right
    · exact (hus.continuous.mul hdcw).integrable_of_hasCompactSupport huc.mul_right
    · exact (hus.continuous.mul (hw w).continuous).integrable_of_hasCompactSupport huc.mul_right
  have hsymm : ∀ x, fderiv ℝ (fun y => fderiv ℝ b1 y (e 1)) x (e 0) =
      fderiv ℝ (fun y => fderiv ℝ b1 y (e 0)) x (e 1) := by
    intro x
    have hd : DifferentiableAt ℝ (fderiv ℝ b1) x :=
      (h1.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
    have hs : IsSymmSndFDerivAt ℝ b1 x :=
      h1.contDiffAt.isSymmSndFDerivAt (by simp)
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using hs.eq (e 0) (e 1)
  have key : ∫ x, fderiv ℝ u x (e 0) * fderiv ℝ b1 x (e 1) =
      ∫ x, fderiv ℝ u x (e 1) * fderiv ℝ b1 x (e 0) := by
    have hA := ibp (e 0) (e 1)
    have hB := ibp (e 1) (e 0)
    simp only [hsymm] at hA
    linarith
  have hcont : ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ v, Continuous fun x => fderiv ℝ f x v :=
    fun f hf v => (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcχ : Continuous χ := hχ.continuous
  have hcb : Continuous b0 := h0.continuous
  have hcsq : HasCompactSupport fun x => χ x ^ 2 := by
    simpa only [pow_two, Pi.mul_def] using hc.mul_right (f' := χ)
  have i1 : Integrable fun x => χ x ^ 2 * (fderiv ℝ b0 x (e 0) * fderiv ℝ b1 x (e 1) -
      fderiv ℝ b0 x (e 1) * fderiv ℝ b1 x (e 0)) := by
    have := hcont b0 h0 (e 0); have := hcont b0 h0 (e 1)
    have := hcont b1 h1 (e 0); have := hcont b1 h1 (e 1)
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hcsq.mul_right
  have i2 : Integrable fun x => b0 x * (2 * χ x) *
      (fderiv ℝ χ x (e 0) * fderiv ℝ b1 x (e 1) - fderiv ℝ χ x (e 1) * fderiv ℝ b1 x (e 0)) := by
    have := hcont χ hχ (e 0); have := hcont χ hχ (e 1)
    have := hcont b1 h1 (e 0); have := hcont b1 h1 (e 1)
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hc.mul_left (f := fun _ => (2 : ℝ))).mul_left (f := b0)).mul_right
  have hint : ∀ v w, Integrable fun x => fderiv ℝ u x v * fderiv ℝ b1 x w := fun v w =>
    ((hcont u hus v).mul (hw w).continuous).integrable_of_hasCompactSupport
      (huc.fderiv_apply ℝ v).mul_right
  have hsum : ∫ x, (χ x ^ 2 * (fderiv ℝ b0 x (e 0) * fderiv ℝ b1 x (e 1) -
        fderiv ℝ b0 x (e 1) * fderiv ℝ b1 x (e 0)) +
      b0 x * (2 * χ x) * (fderiv ℝ χ x (e 0) * fderiv ℝ b1 x (e 1) -
        fderiv ℝ χ x (e 1) * fderiv ℝ b1 x (e 0))) = 0 := by
    have h2 : ∫ x, (fderiv ℝ u x (e 0) * fderiv ℝ b1 x (e 1) -
        fderiv ℝ u x (e 1) * fderiv ℝ b1 x (e 0)) = 0 := by
      rw [integral_sub (hint _ _) (hint _ _), key, sub_self]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h2
    simp only [hdu]
    ring
  rw [integral_add i1 i2] at hsum
  linarith

/-- A cutoff equal to `1` on the ball of radius `n + 1`, supported in the ball of radius
`2 (n + 1)`, with gradient `O(1/n)`. -/
private lemma exists_cutoffs : ∃ (K : ℝ) (χ : ℕ → Plane → ℝ), 0 ≤ K ∧
    ∀ n : ℕ, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ (∀ x, 0 ≤ χ n x) ∧
      (∀ x, χ n x ≤ 1) ∧ (∀ x, ‖x‖ ≤ (n : ℝ) + 1 → χ n x = 1) ∧
      (∀ x, ‖fderiv ℝ (χ n) x‖ ≤ K / ((n : ℝ) + 1)) ∧
      ∀ x, 2 * ((n : ℝ) + 1) < ‖x‖ → fderiv ℝ (χ n) x = 0 := by
  let β : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ (β : Plane → ℝ) := β.contDiff
  obtain ⟨K, hK⟩ := (hβ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv ℝ)
  refine ⟨K, fun n x => β (((n : ℝ) + 1)⁻¹ • x), (norm_nonneg _).trans (hK 0), fun n => ?_⟩
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm : ∀ x : Plane, dist (((n : ℝ) + 1)⁻¹ • x) 0 = ‖x‖ / ((n : ℝ) + 1) := by
    intro x
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div]
  have hz : ∀ x : Plane, 2 * ((n : ℝ) + 1) ≤ ‖x‖ → β (((n : ℝ) + 1)⁻¹ • x) = 0 := by
    intro x hx
    refine β.zero_of_le_dist ?_
    rw [hnorm, le_div_iff₀ h0]
    exact hx
  refine ⟨hβ.comp (contDiff_id.const_smul _), ?_, fun x => β.nonneg, fun x => β.le_one,
    fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 * ((n : ℝ) + 1)))
      fun x hx => hz x ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  · refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall, hnorm, div_le_iff₀ h0, one_mul]
    exact hx
  · rw [fderiv_comp_smul, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hK _) h0.le
  · have h : (fun y => β (((n : ℝ) + 1)⁻¹ • y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hz y (le_of_lt hy)
    rw [h.fderiv_eq]
    simp

/-- The localised estimate for smooth fields. -/
private lemma cutoff_estimate {b0 b1 χ : Plane → ℝ} (h0 : ContDiff ℝ ∞ b0)
    (h1 : ContDiff ℝ ∞ b1) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hcurl : MemLp (fun x => fderiv ℝ b1 x (e 0) - fderiv ℝ b0 x (e 1)) 2 volume)
    (hdiv : MemLp (fun x => fderiv ℝ b0 x (e 0) + fderiv ℝ b1 x (e 1)) 2 volume)
    (h4 : MemLp b0 4 volume) {t : ℝ} (ht : 0 < t) :
    ∫ x, χ x ^ 2 * ((fderiv ℝ b0 x (e 0)) ^ 2 + (fderiv ℝ b0 x (e 1)) ^ 2 +
        (fderiv ℝ b1 x (e 0)) ^ 2 + (fderiv ℝ b1 x (e 1)) ^ 2) ≤
      2 * (∫ x, ((fderiv ℝ b1 x (e 0) - fderiv ℝ b0 x (e 1)) ^ 2 +
        (fderiv ℝ b0 x (e 0) + fderiv ℝ b1 x (e 1)) ^ 2)) +
      8 * (t * (∫ x, b0 x ^ 4) +
        (∫ x, ((fderiv ℝ χ x (e 0)) ^ 2 + (fderiv ℝ χ x (e 1)) ^ 2) ^ 2) / t) := by
  set p := fun x => fderiv ℝ b0 x (e 0) with hp
  set q := fun x => fderiv ℝ b0 x (e 1) with hq
  set r := fun x => fderiv ℝ b1 x (e 0) with hr
  set s := fun x => fderiv ℝ b1 x (e 1) with hs
  set a := fun x => fderiv ℝ χ x (e 0) with ha
  set b := fun x => fderiv ℝ χ x (e 1) with hb
  have hcont : ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ v, Continuous fun x => fderiv ℝ f x v :=
    fun f hf v => (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have cp : Continuous p := hcont b0 h0 _
  have cq : Continuous q := hcont b0 h0 _
  have cr : Continuous r := hcont b1 h1 _
  have cs : Continuous s := hcont b1 h1 _
  have ca : Continuous a := hcont χ hχ _
  have cb : Continuous b := hcont χ hχ _
  have cχ : Continuous χ := hχ.continuous
  have c0 : Continuous b0 := h0.continuous
  have hcsq : HasCompactSupport fun x => χ x ^ 2 := by
    simpa only [pow_two, Pi.mul_def] using hc.mul_right (f' := χ)
  have hac : HasCompactSupport a := hc.fderiv_apply ℝ _
  have hbc : HasCompactSupport b := hc.fderiv_apply ℝ _
  have hW : HasCompactSupport fun x => a x ^ 2 + b x ^ 2 := by
    have h2 : HasCompactSupport fun x => a x * a x + b x * b x :=
      (hac.mul_right (f' := a)).add (hbc.mul_right (f' := b))
    simpa only [pow_two] using h2
  have iX : Integrable fun x => χ x ^ 2 * (p x ^ 2 + q x ^ 2 + r x ^ 2 + s x ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hcsq.mul_right
  have iM : Integrable fun x => (r x - q x) ^ 2 + (p x + s x) ^ 2 :=
    (MemLp.integrable_sq hcurl).add (MemLp.integrable_sq hdiv)
  have iJ : Integrable fun x => χ x ^ 2 * (p x * s x - q x * r x) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hcsq.mul_right
  have iK : Integrable fun x => b0 x * (2 * χ x) * (a x * s x - b x * r x) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hc.mul_left (f := fun _ => (2 : ℝ))).mul_left (f := b0)).mul_right
  have iB : Integrable fun x => b0 x ^ 2 * (a x ^ 2 + b x ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hW.mul_left
  have i4 : Integrable fun x => b0 x ^ 4 := by
    have h := h4.integrable_norm_pow (p := 4) (by norm_num)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    exact Even.pow_abs ⟨2, rfl⟩ _
  have iW2 : Integrable fun x => (a x ^ 2 + b x ^ 2) ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    have h2 := hW.mul_right (f' := fun x => a x ^ 2 + b x ^ 2)
    simpa only [pow_two, Pi.mul_def] using h2
  have hdet := integral_cutoff_det h0 h1 hχ hc
  change ∫ x, χ x ^ 2 * (p x * s x - q x * r x) =
    -∫ x, b0 x * (2 * χ x) * (a x * s x - b x * r x) at hdet
  set X := ∫ x, χ x ^ 2 * (p x ^ 2 + q x ^ 2 + r x ^ 2 + s x ^ 2) with hX
  set M := ∫ x, ((r x - q x) ^ 2 + (p x + s x) ^ 2) with hM
  have hXeq : X ≤ M - 2 * ∫ x, χ x ^ 2 * (p x * s x - q x * r x) := by
    rw [← integral_const_mul, ← integral_sub iM (iJ.const_mul 2), hX]
    refine integral_mono iX (iM.sub (iJ.const_mul 2)) fun x => ?_
    have h1' : χ x ^ 2 ≤ 1 := pow_le_one₀ (hχ0 x) (hχ1 x)
    have h2' : 0 ≤ (r x - q x) ^ 2 + (p x + s x) ^ 2 := by positivity
    have h3 := mul_le_of_le_one_left h2' h1'
    dsimp only [Pi.sub_apply]
    nlinarith only [h3]
  have hK : 2 * ∫ x, b0 x * (2 * χ x) * (a x * s x - b x * r x) ≤
      X / 2 + 8 * ∫ x, b0 x ^ 2 * (a x ^ 2 + b x ^ 2) := by
    rw [hX, ← integral_const_mul, ← integral_const_mul, ← integral_div,
      ← integral_add (iX.div_const 2) (iB.const_mul 8)]
    refine integral_mono (iK.const_mul 2) ((iX.div_const 2).add (iB.const_mul 8)) fun x => ?_
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (χ x * s x - 4 * (b0 x * a x)),
      sq_nonneg (χ x * r x + 4 * (b0 x * b x)), sq_nonneg (χ x * p x), sq_nonneg (χ x * q x)]
  have hB : ∫ x, b0 x ^ 2 * (a x ^ 2 + b x ^ 2) ≤
      (t * (∫ x, b0 x ^ 4) + (∫ x, (a x ^ 2 + b x ^ 2) ^ 2) / t) / 2 := by
    rw [← integral_const_mul, ← integral_div, ← integral_add (i4.const_mul t) (iW2.div_const t),
      ← integral_div]
    refine integral_mono iB (((i4.const_mul t).add (iW2.div_const t)).div_const 2) fun x => ?_
    dsimp only [Pi.add_apply]
    have key : 0 ≤ (t * b0 x ^ 2 - (a x ^ 2 + b x ^ 2)) ^ 2 / t := by positivity
    have : (t * b0 x ^ 2 - (a x ^ 2 + b x ^ 2)) ^ 2 / t =
        t * b0 x ^ 4 + (a x ^ 2 + b x ^ 2) ^ 2 / t - 2 * (b0 x ^ 2 * (a x ^ 2 + b x ^ 2)) := by
      field_simp
      ring_nf
    rw [this] at key
    linarith only [key]
  have hK' : -2 * ∫ x, χ x ^ 2 * (p x * s x - q x * r x) =
      2 * ∫ x, b0 x * (2 * χ x) * (a x * s x - b x * r x) := by rw [hdet]; ring
  linarith only [hXeq, hK, hB, hK']

/-- The estimate for smooth fields. -/
private lemma smooth_estimate {b0 b1 : Plane → ℝ} (h0 : ContDiff ℝ ∞ b0)
    (h1 : ContDiff ℝ ∞ b1)
    (hcurl : MemLp (fun x => fderiv ℝ b1 x (e 0) - fderiv ℝ b0 x (e 1)) 2 volume)
    (hdiv : MemLp (fun x => fderiv ℝ b0 x (e 0) + fderiv ℝ b1 x (e 1)) 2 volume)
    (h4 : MemLp b0 4 volume) :
    ∫⁻ x, ENNReal.ofReal ((fderiv ℝ b0 x (e 0)) ^ 2 + (fderiv ℝ b0 x (e 1)) ^ 2 +
        (fderiv ℝ b1 x (e 0)) ^ 2 + (fderiv ℝ b1 x (e 1)) ^ 2) ≤
      ENNReal.ofReal (2 * ∫ x, ((fderiv ℝ b1 x (e 0) - fderiv ℝ b0 x (e 1)) ^ 2 +
        (fderiv ℝ b0 x (e 0) + fderiv ℝ b1 x (e 1)) ^ 2)) := by
  set S := fun x => (fderiv ℝ b0 x (e 0)) ^ 2 + (fderiv ℝ b0 x (e 1)) ^ 2 +
        (fderiv ℝ b1 x (e 0)) ^ 2 + (fderiv ℝ b1 x (e 1)) ^ 2 with hS
  set M := 2 * ∫ x, ((fderiv ℝ b1 x (e 0) - fderiv ℝ b0 x (e 1)) ^ 2 +
        (fderiv ℝ b0 x (e 0) + fderiv ℝ b1 x (e 1)) ^ 2) with hM
  obtain ⟨K, χ, hK0, hχn⟩ := exists_cutoffs
  set I4 := ∫ x, b0 x ^ 4 with hI4
  set V := volume.real (closedBall (0 : Plane) 1) with hV
  set c : ℝ := 8 * (I4 + 16 * K ^ 4 * V) with hc
  have hcont : ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ v, Continuous fun x => fderiv ℝ f x v :=
    fun f hf v => (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have cS : Continuous S := by
    have := hcont b0 h0 (e 0); have := hcont b0 h0 (e 1)
    have := hcont b1 h1 (e 0); have := hcont b1 h1 (e 1)
    simp only [hS]; fun_prop
  have hbound : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (χ n x ^ 2 * S x) ≤
      ENNReal.ofReal (M + c * (1 / ((n : ℝ) + 1))) := by
    intro n
    set R : ℝ := (n : ℝ) + 1 with hR
    have hR0 : 0 < R := by positivity
    obtain ⟨hχ, hχc, hχ0, hχ1, -, hK, hfar⟩ := hχn n
    have iX : Integrable fun x => χ n x ^ 2 * S x := by
      refine Continuous.integrable_of_hasCompactSupport (by have := hχ.continuous; fun_prop) ?_
      have h2 := (hχc.mul_right (f' := χ n)).mul_right (f' := S)
      simpa only [pow_two, Pi.mul_def] using h2
    rw [← ofReal_integral_eq_lintegral_ofReal iX
      (Eventually.of_forall fun x => by simp only [hS, Pi.zero_apply]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := cutoff_estimate h0 h1 hχ hχc hχ0 hχ1 hcurl hdiv h4
      (t := 1 / R) (by positivity)
    refine h.trans ?_
    have hW2 : ∫ x, ((fderiv ℝ (χ n) x (e 0)) ^ 2 +
        (fderiv ℝ (χ n) x (e 1)) ^ 2) ^ 2 ≤ 16 * K ^ 4 * V / R ^ 2 := by
      have hsupp : ∀ x ∉ closedBall (0 : Plane) (2 * R), ((fderiv ℝ (χ n) x (e 0)) ^ 2 +
          (fderiv ℝ (χ n) x (e 1)) ^ 2) ^ 2 = 0 := by
        intro x hx
        rw [mem_closedBall, dist_zero_right, not_le] at hx
        simp [hfar x hx]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have hb : ∀ x ∈ closedBall (0 : Plane) (2 * R), ‖((fderiv ℝ (χ n) x (e 0)) ^ 2 +
          (fderiv ℝ (χ n) x (e 1)) ^ 2) ^ 2‖ ≤ 4 * K ^ 4 / R ^ 4 := by
        intro x _
        have hd : ∀ j, (fderiv ℝ (χ n) x (e j)) ^ 2 ≤ (K / R) ^ 2 := by
          intro j
          have he : ‖e j‖ = 1 := by simp [e]
          have h2 := (fderiv ℝ (χ n) x).le_opNorm (e j)
          rw [he, mul_one, Real.norm_eq_abs] at h2
          exact sq_le_sq' (abs_le.1 (h2.trans (hK x))).1 (abs_le.1 (h2.trans (hK x))).2
        rw [Real.norm_of_nonneg (by positivity)]
        calc _ ≤ ((K / R) ^ 2 + (K / R) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (add_le_add (hd 0) (hd 1)) 2
          _ = 4 * K ^ 4 / R ^ 4 := by ring_nf
      refine (Real.le_norm_self _).trans
        ((norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hb).trans_eq ?_)
      have hvol : volume.real (closedBall (0 : Plane) (2 * R)) = (2 * R) ^ 2 * V := by
        have h2 := MeasureTheory.Measure.addHaar_real_closedBall (volume : Measure Plane)
          (0 : Plane) (r := 2 * R) (by positivity)
        rw [h2, finrank_euclideanSpace_fin, hV]
        congr 1
        have h3 := MeasureTheory.Measure.addHaar_real_closedBall (volume : Measure Plane)
          (0 : Plane) (r := 1) zero_le_one
        rw [h3, one_pow, one_mul]
      rw [hvol]
      field_simp
      ring_nf
    have h2 : (∫ x, ((fderiv ℝ (χ n) x (e 0)) ^ 2 +
        (fderiv ℝ (χ n) x (e 1)) ^ 2) ^ 2) / (1 / R) ≤ 16 * K ^ 4 * V * (1 / R) := by
      rw [div_le_iff₀ (by positivity)]
      refine hW2.trans_eq ?_
      field_simp
    have h3 : 8 * (1 / R * I4 + (∫ x, ((fderiv ℝ (χ n) x (e 0)) ^ 2 +
        (fderiv ℝ (χ n) x (e 1)) ^ 2) ^ 2) / (1 / R)) ≤ c * (1 / R) := by
      rw [hc]; linarith only [h2]
    exact add_le_add le_rfl h3
  have hlim : ∀ x, Tendsto (fun n : ℕ => ENNReal.ofReal (χ n x ^ 2 * S x)) atTop
      (𝓝 (ENNReal.ofReal (S x))) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have : ‖x‖ ≤ (n : ℝ) + 1 := hN.trans (by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    rw [(hχn n).2.2.2.2.1 x this, one_pow, one_mul]
  have hR : Tendsto (fun n : ℕ => ENNReal.ofReal (M + c * (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal M)) := by
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    simpa using this.const_add M
  calc ∫⁻ x, ENNReal.ofReal (S x)
      = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal (χ n x ^ 2 * S x)) atTop :=
        lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (χ n x ^ 2 * S x)) atTop := by
        refine lintegral_liminf_le fun n => ?_
        have := (hχn n).1.continuous
        exact Measurable.ennreal_ofReal (by fun_prop : Continuous _).measurable
    _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (M + c * (1 / ((n : ℝ) + 1)))) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = ENNReal.ofReal M := hR.liminf_eq

private lemma lintegral_ofReal_sq {f : Plane → ℝ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) = eLpNorm f 2 volume ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := f) (p := 2) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h
  simp only [ENNReal.rpow_natCast] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

public section

/-- The div-curl estimate in `L²(ℝ²)` for `a ∈ L⁴`. That `∇a ∈ L²` is part of the conclusion. -/
theorem eLpNorm_grad_le_div_curl : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ)
    (da : Fin 2 → Fin 2 → Plane → ℝ), (∀ k, MemLp (a k) 4 volume) →
    (∀ j k, HasWeakDeriv univ (e j) (a k) (da j k)) →
    ∑ j, ∑ k, eLpNorm (da j k) 2 volume ≤
      C * (eLpNorm (fun x => da 0 1 x - da 1 0 x) 2 volume +
        eLpNorm (fun x => da 0 0 x + da 1 1 x) 2 volume) := by
  refine ⟨8, fun a da ha hw => ?_⟩
  set curl := fun x => da 0 1 x - da 1 0 x with hcurl
  set dv := fun x => da 0 0 x + da 1 1 x with hdv
  by_cases htop : eLpNorm curl 2 volume + eLpNorm dv 2 volume = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  have hda : ∀ j k, LocallyIntegrable (da j k) := fun j k =>
    locallyIntegrableOn_univ.1 (hw j k).2.1
  have hcm : MemLp curl 2 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    exact lt_of_le_of_lt le_self_add (lt_top_iff_ne_top.2 htop)
  have hdm : MemLp dv 2 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    exact lt_of_le_of_lt le_add_self (lt_top_iff_ne_top.2 htop)
  set A := eLpNorm curl 2 volume with hA
  set B := eLpNorm dv 2 volume with hB
  have ha1 : ∀ k, LocallyIntegrable (a k) := fun k => (ha k).locallyIntegrable (by norm_num)
  have hD : ∀ n j k x, fderiv ℝ (moll n (a k)) x (e j) = moll n (da j k) x := fun n j k x =>
    fderiv_moll_weak (hw j k) n x
  -- linearity of the mollification
  have hint : ∀ n (f : Plane → ℝ), LocallyIntegrable f → ∀ x,
      Integrable (fun y => mollifier n (x - y) • f y) := by
    intro n f hf x
    exact hf.integrable_smul_left_of_hasCompactSupport
      ((contDiff_mollifier n).continuous.comp (continuous_const.sub continuous_id))
      ((hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x))
  have hcurl_moll : ∀ n, (fun x => fderiv ℝ (moll n (a 1)) x (e 0) -
      fderiv ℝ (moll n (a 0)) x (e 1)) = moll n curl := by
    intro n
    have : curl = da 0 1 - da 1 0 := rfl
    rw [this, moll_sub n (hda 0 1) (hda 1 0)]
    funext x
    simp only [hD, Pi.sub_apply]
  have hdiv_moll : ∀ n, (fun x => fderiv ℝ (moll n (a 0)) x (e 0) +
      fderiv ℝ (moll n (a 1)) x (e 1)) = moll n dv := by
    intro n
    funext x
    simp only [hD, moll_apply, hdv, smul_add]
    rw [integral_add (hint n _ (hda 0 0) x) (hint n _ (hda 1 1) x)]
  have hsmooth : ∀ n, ∫⁻ x, ENNReal.ofReal ((moll n (da 0 0) x) ^ 2 + (moll n (da 1 0) x) ^ 2 +
      (moll n (da 0 1) x) ^ 2 + (moll n (da 1 1) x) ^ 2) ≤ 2 * (A ^ 2 + B ^ 2) := by
    intro n
    have hcn : MemLp (moll n curl) 2 volume := memLp_moll one_le_two ENNReal.ofNat_ne_top n hcm
    have hdn : MemLp (moll n dv) 2 volume := memLp_moll one_le_two ENNReal.ofNat_ne_top n hdm
    have h := smooth_estimate (contDiff_moll n (ha1 0)) (contDiff_moll n (ha1 1))
      (by rw [hcurl_moll]; exact hcn) (by rw [hdiv_moll]; exact hdn)
      (memLp_moll (by norm_num) ENNReal.ofNat_ne_top n (ha 0))
    have e1 : (fun x => (fderiv ℝ (moll n (a 1)) x (e 0) - fderiv ℝ (moll n (a 0)) x (e 1)) ^ 2 +
        (fderiv ℝ (moll n (a 0)) x (e 0) + fderiv ℝ (moll n (a 1)) x (e 1)) ^ 2) =
        fun x => (moll n curl x) ^ 2 + (moll n dv x) ^ 2 := by
      funext x
      rw [congrFun (hcurl_moll n) x, congrFun (hdiv_moll n) x]
    rw [e1] at h
    simp only [hD] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
    rw [ofReal_integral_eq_lintegral_ofReal
        (by exact (MemLp.integrable_sq hcn).add (MemLp.integrable_sq hdn))
        (Eventually.of_forall fun x => by positivity)]
    rw [lintegral_congr fun x => ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      lintegral_add_left' (hcn.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal,
      lintegral_ofReal_sq hcn.aestronglyMeasurable, lintegral_ofReal_sq hdn.aestronglyMeasurable]
    gcongr
    · exact eLpNorm_moll_le one_le_two ENNReal.ofNat_ne_top n hcm
    · exact eLpNorm_moll_le one_le_two ENNReal.ofNat_ne_top n hdm
  have hlim : ∫⁻ x, ENNReal.ofReal ((da 0 0 x) ^ 2 + (da 1 0 x) ^ 2 +
      (da 0 1 x) ^ 2 + (da 1 1 x) ^ 2) ≤ 2 * (A ^ 2 + B ^ 2) := by
    have hae : ∀ᵐ x, Tendsto (fun n => ENNReal.ofReal ((moll n (da 0 0) x) ^ 2 +
        (moll n (da 1 0) x) ^ 2 + (moll n (da 0 1) x) ^ 2 + (moll n (da 1 1) x) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((da 0 0 x) ^ 2 + (da 1 0 x) ^ 2 +
          (da 0 1 x) ^ 2 + (da 1 1 x) ^ 2))) := by
      filter_upwards [ae_tendsto_moll (hda 0 0), ae_tendsto_moll (hda 1 0),
        ae_tendsto_moll (hda 0 1), ae_tendsto_moll (hda 1 1)] with x h1 h2 h3 h4
      exact ENNReal.tendsto_ofReal ((((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).add (h4.pow 2))
    calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((moll n (da 0 0) x) ^ 2 +
          (moll n (da 1 0) x) ^ 2 + (moll n (da 0 1) x) ^ 2 + (moll n (da 1 1) x) ^ 2)) atTop :=
          lintegral_congr_ae (hae.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((moll n (da 0 0) x) ^ 2 +
          (moll n (da 1 0) x) ^ 2 + (moll n (da 0 1) x) ^ 2 + (moll n (da 1 1) x) ^ 2)) atTop := by
          refine lintegral_liminf_le fun n => Measurable.ennreal_ofReal ?_
          have := fun j k => (contDiff_moll n (hda j k)).continuous.measurable
          exact ((((this 0 0).pow_const 2).add ((this 1 0).pow_const 2)).add
            ((this 0 1).pow_const 2)).add ((this 1 1).pow_const 2)
      _ ≤ 2 * (A ^ 2 + B ^ 2) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hsmooth)
  have hone : ∀ j k, eLpNorm (da j k) 2 volume ≤ 2 * (A + B) := by
    intro j k
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [← lintegral_ofReal_sq (hda j k).aestronglyMeasurable]
    have hle : ∫⁻ x, ENNReal.ofReal (da j k x ^ 2) ≤ 2 * (A ^ 2 + B ^ 2) := by
      refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hlim
      have := sq_nonneg (da 0 0 x); have := sq_nonneg (da 1 0 x)
      have := sq_nonneg (da 0 1 x); have := sq_nonneg (da 1 1 x)
      fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    refine hle.trans ?_
    have h2 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by
      rw [add_sq]
      gcongr
      exact le_self_add
    calc 2 * (A ^ 2 + B ^ 2) ≤ 2 ^ 2 * (A + B) ^ 2 := by
          gcongr
          norm_num
      _ = (2 * (A + B)) ^ 2 := (mul_pow _ _ _).symm
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hone j k).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_two, ENNReal.coe_ofNat]
  ring

end

end Magnetic
