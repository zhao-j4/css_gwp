module

public import css_gwp.Conservation.Transport
import css_gwp.Magnetic.Analysis.SobolevScalar
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import css_gwp.Magnetic.Diamagnetic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A uniform bound for the scalar field

A smooth scalar field on `ℝ²` with `1 - |Φ|² ∈ L²` and `𝐃_A Φ ∈ H¹_A` is bounded, by a constant
which depends only on these norms. The proof localises the Sobolev inequality `W^{1,4} ⊂ L^∞` of
`(1 + |Φ|²)^{1/2}` and uses the diamagnetic inequality for `‖𝐃Φ‖₄`.

## Main statement

* `exists_eLpNorm_top_le`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `‖𝐃_j Φ‖_{L⁴}` is controlled by the `L²` norms of `𝐃_j Φ` and `𝐃 𝐃_j Φ`. -/
private theorem exists_eLpNorm_four_le (N : ℝ≥0∞) (hN : N ≠ ⊤) :
    ∃ Q : ℝ≥0∞, Q ≠ ⊤ ∧ ∀ (A : Plane → Plane →L[ℝ] ℝ) (Ψ : Plane → ℂ), ContDiff ℝ ∞ A →
      ContDiff ℝ ∞ Ψ → eLpNorm Ψ 2 volume ≤ N →
      (∀ k, eLpNorm (covD A (e k) Ψ) 2 volume ≤ N) → eLpNorm Ψ 4 volume ≤ Q := by
  obtain ⟨C, hC⟩ := gn_scalar (p := 4) (by norm_num)
  refine ⟨C * N ^ (2 / 4 : ℝ) * (N + N) ^ (1 - 2 / 4 : ℝ), ?_, fun A Ψ hA hΨ h0 h1 => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hN))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨hN, hN⟩))
  have hcov : ∀ k, HasWeakCovD univ A (e k) Ψ (covD A (e k) Ψ) := by
    intro k
    have hAv : Continuous fun x => (A x (e k) : ℂ) :=
      Complex.continuous_ofReal.comp (hA.continuous.clm_apply continuous_const)
    refine ⟨(hAv.mul hΨ.continuous).locallyIntegrable.locallyIntegrableOn _, ?_⟩
    have h := hasWeakDeriv_of_contDiffOn isOpen_univ
      (contDiff_infty.1 hΨ 1).contDiffOn (e k)
    refine h.congr_right MeasurableSet.univ fun x _ => ?_
    rw [covD_apply]
    ring
  have hdia := fun k => diamagnetic isOpen_univ (hcov k)
  have hmeas : ∀ k, AEStronglyMeasurable
      (fun x => (conj (Ψ x) * covD A (e k) Ψ x).re / ‖Ψ x‖) volume := fun k => by
    have h := (hdia k).1.2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at h
  have hg : ∀ k, eLpNorm (fun x => (conj (Ψ x) * covD A (e k) Ψ x).re / ‖Ψ x‖) 2 volume ≤ N :=
    fun k => (eLpNorm_mono (hmeas k) fun x => by
      rw [Real.norm_eq_abs]
      exact (hdia k).2 x).trans (h1 k)
  have hu : eLpNorm (fun x => ‖Ψ x‖) 2 volume ≤ N := by
    rwa [eLpNorm_norm _ hΨ.continuous.aestronglyMeasurable]
  have h := hC (fun x => ‖Ψ x‖) (fun k x => (conj (Ψ x) * covD A (e k) Ψ x).re / ‖Ψ x‖)
    ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hu.trans_lt hN.lt_top)) (fun k => (hdia k).1)
    fun k => (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((hg k).trans_lt hN.lt_top)
  rw [ENNReal.ofReal_ofNat, eLpNorm_norm _ hΨ.continuous.aestronglyMeasurable] at h
  refine h.trans ?_
  rw [Fin.sum_univ_two]
  exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hu (by norm_num)))
    (ENNReal.rpow_le_rpow (add_le_add (hg 0) (hg 1)) (by norm_num))

/-- The bound for `‖Φ‖_∞` in terms of the covariant energy of order two. -/
theorem exists_eLpNorm_top_le (N : ℝ≥0∞) (hN : N ≠ ⊤) :
    ∃ P : ℝ≥0∞, P ≠ ⊤ ∧ ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ), ContDiff ℝ ∞ A →
      ContDiff ℝ ∞ Φ → eLpNorm (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume ≤ N →
      (∀ j, eLpNorm (covD A (e j) Φ) 2 volume ≤ N) →
      (∀ j k, eLpNorm (covD A (e k) (covD A (e j) Φ)) 2 volume ≤ N) →
      eLpNorm Φ ⊤ volume ≤ P := by
  obtain ⟨C, hC⟩ := sobolev_scalar_Linfty
  obtain ⟨Q, hQ, hQb⟩ := exists_eLpNorm_four_le N hN
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have h1 : ∀ j, ∃ K, ∀ y, ‖fderiv ℝ b y (e j)‖ ≤ K := fun j =>
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).bounded_above_of_compact_support
      (b.hasCompactSupport.fderiv_apply ℝ (e j))
  choose K hK using h1
  have hbm : MemLp (b : Plane → ℝ) 4 volume :=
    hb.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  have hdbm : ∀ j, MemLp (fun y => fderiv ℝ b y (e j)) 4 volume := fun j =>
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (b.hasCompactSupport.fderiv_apply ℝ (e j))
  set W : ℝ≥0∞ := N ^ (1 / 2 : ℝ) with hW
  have hWt : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hN
  set U : ℝ≥0∞ := ‖(2 : ℝ)‖ₑ * eLpNorm (b : Plane → ℝ) 4 volume + W with hU
  set G : Fin 2 → ℝ≥0∞ := fun j =>
    ‖(2 : ℝ)‖ₑ * eLpNorm (fun y => fderiv ℝ b y (e j)) 4 volume + ‖K j‖ₑ * W + Q with hG
  have hUt : U ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top eNorm_ne_top hbm.eLpNorm_lt_top.ne, hWt⟩
  have hGt : ∀ j, G j ≠ ⊤ := fun j => ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top eNorm_ne_top (hdbm j).eLpNorm_lt_top.ne,
      ENNReal.mul_ne_top eNorm_ne_top hWt⟩, hQ⟩
  set P : ℝ≥0∞ := C * U ^ (1 / 2 : ℝ) * (∑ j, G j) ^ (1 / 2 : ℝ) with hP
  have hPt : P ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hUt))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.2 fun j _ => hGt j))
  refine ⟨P, hPt, fun A Φ hA hΦ hc hD hDD => ?_⟩
  have hsmD : ∀ j, ContDiff ℝ ∞ (covD A (e j) Φ) := fun j =>
    contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ hA.contDiffOn hΦ.contDiffOn e [j])
  have hD4 : ∀ j, eLpNorm (covD A (e j) Φ) 4 volume ≤ Q := fun j =>
    hQb A _ hA (hsmD j) (hD j) (hDD j)
  set w : Plane → ℝ := fun x => Real.sqrt ‖1 - ‖Φ x‖ ^ 2‖ with hw
  have hwc : Continuous w := (continuous_const.sub (hΦ.continuous.norm.pow 2)).norm.sqrt
  have hwn : eLpNorm w 4 volume ≤ W := by
    have heq : w = fun x => ‖1 - ‖Φ x‖ ^ 2‖ ^ (1 / 2 : ℝ) := by
      funext x
      simp only [hw]
      exact Real.sqrt_eq_rpow _
    have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 2 := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hf : AEStronglyMeasurable (fun x => 1 - ‖Φ x‖ ^ 2) volume :=
      (continuous_const.sub (hΦ.continuous.norm.pow 2)).aestronglyMeasurable
    rw [heq, eLpNorm_norm_rpow _ hf (by norm_num : (0 : ℝ) < 1 / 2), h4]
    exact ENNReal.rpow_le_rpow hc (by norm_num)
  set v : Plane → ℝ := fun x => Real.sqrt (2 - 2 * ((1 - ‖Φ x‖ ^ 2) / 2)) with hv
  have hv2 : ∀ x, v x = Real.sqrt (1 + ‖Φ x‖ ^ 2) := fun x => by
    rw [hv]
    exact congrArg Real.sqrt (by ring)
  have hΦv : ∀ x, ‖Φ x‖ ≤ v x := fun x => by
    rw [hv2]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hvw : ∀ x, v x ≤ 2 + w x := fun x => by
    rw [hv2, Real.sqrt_le_left (add_nonneg zero_le_two (Real.sqrt_nonneg _))]
    have h2 : w x ^ 2 = ‖1 - ‖Φ x‖ ^ 2‖ := Real.sq_sqrt (norm_nonneg _)
    have h3 : ‖Φ x‖ ^ 2 - 1 ≤ ‖1 - ‖Φ x‖ ^ 2‖ := by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_abs_self _
    nlinarith [Real.sqrt_nonneg ‖1 - ‖Φ x‖ ^ 2‖]
  have hv0 : ∀ x, 0 ≤ v x := fun x => Real.sqrt_nonneg _
  have hpt : ∀ x₀, ‖Φ x₀‖ ≤ P.toReal := by
    intro x₀
    set χ : Plane → ℝ := fun x => b (x - x₀) with hχ
    have hχs : ContDiff ℝ ∞ χ := hb.comp (contDiff_id.sub contDiff_const)
    set u : Plane → ℝ := fun x => χ x * v x with hu
    have hhalf : ∀ x, DifferentiableAt ℝ (fun y => (1 - ‖Φ y‖ ^ 2) / 2) x := fun x =>
      differentiableAt_half_one_sub_normSq ((hΦ.differentiable (by simp)) x)
    have hq0 : ∀ x, 2 - 2 * ((1 - ‖Φ x‖ ^ 2) / 2) ≠ 0 := fun x => by
      nlinarith [sq_nonneg ‖Φ x‖]
    have hvs : ContDiff ℝ 1 v := by
      have h2 : ContDiff ℝ 1 fun x => 2 - 2 * ((1 - ‖Φ x‖ ^ 2) / 2) :=
        contDiff_const.sub (contDiff_const.mul
          ((contDiff_const.sub ((contDiff_infty.1 hΦ 1).norm_sq ℝ)).div_const 2))
      exact h2.sqrt hq0
    have hus : ContDiff ℝ 1 u := (contDiff_infty.1 hχs 1).mul hvs
    have hdv : ∀ x j, ‖fderiv ℝ v x (e j)‖ ≤ ‖covD A (e j) Φ x‖ := by
      intro x j
      have h2 := (((hhalf x).hasFDerivAt.const_mul 2).const_sub 2).sqrt (hq0 x)
      have h3 : fderiv ℝ v x (e j) = (conj (Φ x) * covD A (e j) Φ x).re / v x := by
        rw [hv, h2.fderiv]
        simp only [smul_apply, neg_apply, smul_eq_mul,
          fderiv_half_one_sub_normSq A ((hΦ.differentiable (by simp)) x)]
        ring
      rw [h3, norm_div, Real.norm_of_nonneg (hv0 x)]
      refine div_le_of_le_mul₀ (hv0 x) (norm_nonneg _) ?_
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_left (hΦv x) (norm_nonneg _)
    have hdu : ∀ x j, fderiv ℝ u x (e j) =
        fderiv ℝ b (x - x₀) (e j) * v x + χ x * fderiv ℝ v x (e j) := by
      intro x j
      have h2 : DifferentiableAt ℝ χ x := (hχs.differentiable (by simp)) x
      have h3 : fderiv ℝ χ x = fderiv ℝ b (x - x₀) := fderiv_comp_sub x₀
      rw [hu, fderiv_fun_mul h2 ((hvs.differentiable one_ne_zero) x), h3]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hχ1 : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
      rw [Real.norm_of_nonneg b.nonneg]
      exact b.le_one
    have htr : MeasurePreserving (fun x : Plane => x - x₀) volume volume :=
      measurePreserving_sub_right volume x₀
    have hun : eLpNorm u 4 volume ≤ U := by
      set f : Plane → ℝ := fun x => (2 : ℝ) * χ x with hf
      have hfc : Continuous f := continuous_const.mul hχs.continuous
      have h2 : eLpNorm u 4 volume ≤ eLpNorm (f + w) 4 volume := by
        refine eLpNorm_mono hus.continuous.aestronglyMeasurable fun x => ?_
        have h3 : 0 ≤ χ x := b.nonneg
        have h4 : 0 ≤ w x := Real.sqrt_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg h3 (hv0 x)), Pi.add_apply,
          Real.norm_of_nonneg (add_nonneg (mul_nonneg zero_le_two h3) h4)]
        refine (mul_le_mul_of_nonneg_left (hvw x) h3).trans ?_
        have h5 : χ x * w x ≤ w x := mul_le_of_le_one_left h4 b.le_one
        linarith
      refine h2.trans ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ hwn))
      rw [show f = (2 : ℝ) • ((b : Plane → ℝ) ∘ fun x => x - x₀) from rfl, eLpNorm_const_smul,
        eLpNorm_comp_measurePreserving hbm.aestronglyMeasurable htr]
    have hgn : ∀ j, eLpNorm (fun x => fderiv ℝ u x (e j)) 4 volume ≤ G j := by
      intro j
      set d : Plane → ℝ := fun y => fderiv ℝ b y (e j) with hd
      set f₁ : Plane → ℝ := fun x => (2 : ℝ) * ‖d (x - x₀)‖ with hf₁
      set f₂ : Plane → ℝ := fun x => K j * w x with hf₂
      set f₃ : Plane → ℝ := fun x => ‖covD A (e j) Φ x‖ with hf₃
      have hdc : Continuous d := (hb.continuous_fderiv (by simp)).clm_apply continuous_const
      have hle : eLpNorm (fun x => fderiv ℝ u x (e j)) 4 volume ≤
          eLpNorm (f₁ + f₂ + f₃) 4 volume := by
        refine eLpNorm_mono ((hus.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable fun x => ?_
        have h4 : 0 ≤ w x := Real.sqrt_nonneg _
        have h5 : 0 ≤ K j := (norm_nonneg _).trans (hK j 0)
        have h6 : ‖d (x - x₀)‖ * v x ≤ f₁ x + f₂ x := by
          refine (mul_le_mul_of_nonneg_left (hvw x) (norm_nonneg _)).trans ?_
          have h7 : ‖d (x - x₀)‖ * w x ≤ K j * w x := mul_le_mul_of_nonneg_right (hK j _) h4
          simp only [hf₁, hf₂]
          linarith
        have h8 : ‖χ x * fderiv ℝ v x (e j)‖ ≤ f₃ x := by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)).trans (hdv x j)
        refine le_trans ?_ (Real.le_norm_self _)
        rw [hdu]
        refine (norm_add_le _ _).trans (add_le_add ?_ h8)
        rwa [norm_mul, Real.norm_of_nonneg (hv0 x)]
      refine hle.trans ((eLpNorm_add_le (by norm_num)).trans (add_le_add
        ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)) ?_))
      · have h9 : AEStronglyMeasurable (fun y => ‖d y‖) volume := hdc.norm.aestronglyMeasurable
        rw [show f₁ = (2 : ℝ) • ((fun y => ‖d y‖) ∘ fun x => x - x₀) from rfl, eLpNorm_const_smul,
          eLpNorm_comp_measurePreserving h9 htr, eLpNorm_norm _ hdc.aestronglyMeasurable]
      · rw [show f₂ = K j • w from rfl, eLpNorm_const_smul]
        exact mul_le_mul' le_rfl hwn
      · rw [hf₃, eLpNorm_norm _ (hsmD j).continuous.aestronglyMeasurable]
        exact hD4 j
    have hum : MemLp u 4 volume :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hun.trans_lt hUt.lt_top)
    have hweak : ∀ j, HasWeakDeriv univ (e j) u (fun x => fderiv ℝ u x (e j)) := fun j =>
      hasWeakDeriv_of_contDiffOn isOpen_univ hus.contDiffOn (e j)
    have hsob : eLpNorm u ⊤ volume ≤ P := by
      refine (hC u _ hum hweak
        fun j => (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
          ((hgn j).trans_lt (hGt j).lt_top)).trans ?_
      rw [hP]
      exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hun (by norm_num)))
        (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ => hgn j) (by norm_num))
    have hae : ∀ᵐ x, min (u x) P.toReal = u x := by
      rw [eLpNorm_exponent_top hus.continuous.aestronglyMeasurable] at hsob
      filter_upwards [eNorm_ae_le_eLpNormEssSup u volume] with x hx
      have h2 := ENNReal.toReal_mono hPt (hx.trans hsob)
      rw [toReal_eNorm] at h2
      exact min_eq_left ((Real.le_norm_self _).trans h2)
    have hall := (Continuous.ae_eq_iff_eq volume (hus.continuous.min continuous_const)
      hus.continuous).1 hae
    have h3 : u x₀ ≤ P.toReal := min_eq_left_iff.1 (congrFun hall x₀)
    have h4 : χ x₀ = 1 := by
      rw [hχ]
      exact b.one_of_mem_closedBall (by simp [b])
    refine (hΦv x₀).trans (le_trans (le_of_eq ?_) h3)
    rw [hu]
    simp only [h4, one_mul]
  rw [eLpNorm_exponent_top hΦ.continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (C := P.toReal) (Eventually.of_forall hpt) |>.trans ?_
  rw [ENNReal.ofReal_toReal hPt]

end Magnetic
