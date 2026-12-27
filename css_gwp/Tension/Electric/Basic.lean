module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
public import css_gwp.Tension.Ampere.Basic
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Caloric.DyadicSmoothing.Envelope
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.BilinearInterpolation

/-!
# Section 6: the electric field at a fixed time, auxiliary bounds

The `L²_x` bound for the derivative of `Amp_j - F_{tj}` in terms of the frequency envelope.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

variable {S : ℝ} {A : HConn} {φ : HPlane → ℂ}

/-- `∂_j Im(φ̄ 𝐃_k φ) = Im(conj(𝐃_jφ) 𝐃_kφ + φ̄ 𝐃_j𝐃_kφ)` on a heat-time slice. -/
theorem fderiv_current_slice (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) {v : ℝ} (hv : v ∈ Ioo 0 S) (j k : Fin 2) (x : Plane) :
    fderiv ℝ (fun y : Plane => current A φ (ex k) (v, y)) x (e j) =
      (conj (covD A (ex j) φ (v, x)) * covD A (ex k) φ (v, x) +
        conj (φ (v, x)) * covD A (ex j) (covD A (ex k) φ) (v, x)).im := by
  have hD := contDiffOn_covD (isOpen_slab S) hA hφ (ex k)
  have hf : ContDiff ℝ ∞ fun y : Plane => φ (v, y) := contDiff_slice hφ hv
  have hg : ContDiff ℝ ∞ fun y : Plane => covD A (ex k) φ (v, y) := contDiff_slice hD hv
  have h1 := ((hf.differentiable (by simp)) x).hasFDerivAt
  have h2 := ((hg.differentiable (by simp)) x).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Plane => conj (φ (v, y)))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (fun y => φ (v, y)) x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x h1
  have h4 := Complex.imCLM.hasFDerivAt.comp x (h3.mul h2)
  have h5 : fderiv ℝ (fun y : Plane => current A φ (ex k) (v, y)) x = _ := h4.fderiv
  have h6 : fderiv ℝ (fun y => φ (v, y)) x (e j) = fderiv ℝ φ (v, x) (ex j) := by
    rw [fderiv_slice ((hφ.contDiffAt ((isOpen_slab S).mem_nhds
      ⟨hv, mem_univ x⟩)).differentiableAt (by simp))]
    rfl
  have h7 : fderiv ℝ (fun y => covD A (ex k) φ (v, y)) x (e j) =
      fderiv ℝ (covD A (ex k) φ) (v, x) (ex j) := by
    rw [fderiv_slice (f := covD A (ex k) φ) ((hD.contDiffAt ((isOpen_slab S).mem_nhds
      ⟨hv, mem_univ x⟩)).differentiableAt (by simp))]
    rfl
  rw [h5]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
    Complex.imCLM_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, h6, h7]
  have h8 : covD A (ex j) (covD A (ex k) φ) (v, x) =
      fderiv ℝ (covD A (ex k) φ) (v, x) (ex j) -
        Complex.I * (A (v, x) (ex j) : ℂ) * covD A (ex k) φ (v, x) := rfl
  have h9 : covD A (ex j) φ (v, x) =
      fderiv ℝ φ (v, x) (ex j) - Complex.I * (A (v, x) (ex j) : ℂ) * φ (v, x) := rfl
  rw [h8, h9]
  congr 1
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- `s^{1/2} ‖∂_j (Amp - F_{t·})(s)‖₂ ≲ (1 + ‖φ(s)‖_∞ + ‖𝐃φ̄‖₂) c(s)`. -/
theorem eLpNorm_fderiv_ampRest_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (v : ℝ), 0 < lam → 0 < S → IsSmoothExt lam S X A φ →
    IsEnvelope S c (rootProfile X A φ) → v ∈ Ioo 0 S → ∀ i j,
    ENNReal.ofReal (v ^ (1 / 2 : ℝ)) *
        eLpNorm (fun x : Plane => fderiv ℝ (fun y : Plane => ampRest A φ i (v, y)) x (e j)) 2
          volume ≤
      C * (1 + eLpNorm (fun x : Plane => φ (v, x)) ⊤ volume + ∑ j, eLpNorm (X.Dφ j) 2 volume) *
        c v := by
  obtain ⟨CB, hCB⟩ := bilinear_interpolation
  obtain ⟨CD, hCD⟩ := covD_slice_le 2 le_rfl
  obtain ⟨CF, hCF⟩ := magField_envelope 0
  refine ⟨8 * CB * CD + 2 + 4 * CF, fun lam S X A φ c v hlam hS h hc hv i j => ?_⟩
  obtain ⟨-, -, hF, -, -⟩ := h.basic hlam
  have hf := h.toFlow
  have hA := hf.ym.smooth
  have hφ := hf.smooth
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set m := eLpNorm (fun x : Plane => φ (v, x)) ⊤ volume with hm
  set w := ENNReal.ofReal (v ^ (1 / 2 : ℝ)) with hw
  set H := ∑ J : Fin 2 → Fin 2,
    eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (v, x)) 2 volume with hH
  have hwH : w * H ≤ c v := by
    have h1 := (parNorm_two_le_rootProfile X A φ v).trans (hc.under v ⟨hv.1, hv.2.le⟩)
    rwa [parNorm, show -(1 / 2) + ((2 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num] at h1
  have hsl : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : HPlane → F},
      ContDiffOn ℝ ∞ U (slab S) → Continuous (fun x : Plane => U (v, x)) := fun hU =>
    continuous_slice_of_continuousOn_slab hU.continuousOn hv
  have h1c : ∀ a, ContDiffOn ℝ ∞ (covD A (ex a) φ) (slab S) := fun a =>
    contDiffOn_covD (isOpen_slab S) hA hφ (ex a)
  have h2c : ∀ a b, ContDiffOn ℝ ∞ (covD A (ex a) (covD A (ex b) φ)) (slab S) := fun a b =>
    contDiffOn_covD (isOpen_slab S) hA (h1c b) (ex a)
  have hDa : ∀ a, eLpNorm (fun x : Plane => covD A (ex a) φ (v, x)) 2 volume ≤ CD * D := by
    intro a
    have h3 := hCD S X A φ hS hf hF v hv a
    rwa [show (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = 0 by simp, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at h3
  have hD2 : ∀ a b,
      eLpNorm (fun x : Plane => covD A (ex a) (covD A (ex b) φ) (v, x)) 2 volume ≤ H := by
    intro a b
    have h2 := Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
      eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (v, x)) 2 volume)
      (a := ![a, b]) (fun _ _ => zero_le) (Finset.mem_univ ![a, b])
    refine le_trans (le_of_eq ?_) h2
    simp [iterCovD, List.ofFn_succ]
  have hHtop : w * H ≠ ⊤ := ne_top_of_le_ne_top (hc.finite v ⟨hv.1, hv.2.le⟩) hwH
  have hDtop : D ≠ ⊤ := X.dNorm_ne_top
  have hAs : ContDiff ℝ ∞ (sliceA A v) := contDiff_sliceA hA hv
  have hφc : Continuous fun x : Plane => φ (v, x) := hsl hφ
  have hmae : ∀ᵐ x : Plane, ‖φ (v, x)‖ₑ ≤ m := by
    rw [hm, eLpNorm_exponent_top hφc.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup _ _
  -- the product `𝐃φ · 𝐃φ`
  have hbil : ∀ a b : Fin 2, w * eLpNorm (fun x : Plane =>
      covD A (ex a) φ (v, x) * covD A (ex b) φ (v, x)) 2 volume ≤
      (4 * CB * CD : ℝ≥0) * D * c v := by
    intro a b
    have hw0 : (0 : ℝ) ≤ v ^ (1 / 2 : ℝ) := Real.rpow_nonneg hv.1.le _
    have hsm : ∀ f : Plane → ℂ,
        eLpNorm (fun x => ((v ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f x) 2 volume = w * eLpNorm f 2 volume := by
      intro f
      have h1 := eLpNorm_const_smul ((v ^ (1 / 2 : ℝ) : ℝ) : ℂ) f 2 (volume : Measure Plane)
      rw [show ‖((v ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ = w by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw0]] at h1
      exact h1
    have hmem : ∀ a, MemLp (fun x : Plane => covD A (ex a) φ (v, x)) 2 volume := fun a =>
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        ((hDa a).trans_lt (ENNReal.mul_ne_top ENNReal.coe_ne_top hDtop).lt_top)
    have hweak : ∀ (a l : Fin 2), HasWeakCovD univ (sliceA A v) (e l)
        (fun x : Plane => covD A (ex a) φ (v, x))
        (fun x : Plane => covD A (ex l) (covD A (ex a) φ) (v, x)) := by
      intro a l
      have h1 := (isCovJet_of_contDiff hAs (contDiff_slice (h1c a) hv) 1).2 l [] (by simp)
      have h2 : iterCovD (sliceA A v) e [l] (fun x : Plane => covD A (ex a) φ (v, x)) =
          fun x : Plane => covD A (ex l) (covD A (ex a) φ) (v, x) := by
        funext x
        exact (iterCovD_slice hA (h1c a) hv [l] x).symm
      rwa [h2] at h1
    have h1 := hCB v (sliceA A v) (sliceA A v) _ _ _ _ hv.1 (hmem a) (hmem b)
      (fun l => hweak a l) (fun l => hweak b l)
    simp only [hsm] at h1
    refine h1.trans ?_
    have h3 : ∀ a : Fin 2, ∑ l, w *
        eLpNorm (fun x : Plane => covD A (ex l) (covD A (ex a) φ) (v, x)) 2 volume ≤
        2 * c v := by
      intro a
      refine (Finset.sum_le_sum fun l _ => (mul_le_mul_right (hD2 l a) _).trans hwH).trans_eq ?_
      simp
    refine (mul_le_mul_right (add_le_add (mul_le_mul' (h3 a) (hDa b))
      (mul_le_mul' (hDa a) (h3 b))) _).trans_eq ?_
    push_cast
    ring
  -- the product `φ · 𝐃𝐃φ`
  have hsc : ∀ a b : Fin 2, w * eLpNorm (fun x : Plane =>
      conj (φ (v, x)) * covD A (ex a) (covD A (ex b) φ) (v, x)) 2 volume ≤ m * c v := by
    intro a b
    have h1 : eLpNorm (fun x : Plane =>
        conj (φ (v, x)) * covD A (ex a) (covD A (ex b) φ) (v, x)) 2 volume ≤
        m * eLpNorm (fun x : Plane => covD A (ex a) (covD A (ex b) φ) (v, x)) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
        ((Complex.continuous_conj.comp hφc).mul (hsl (h2c a b))).aestronglyMeasurable ?_
      filter_upwards [hmae] with x hx
      rw [eNorm_mul, RCLike.eNorm_conj]
      exact mul_le_mul_left hx _
    refine (mul_le_mul_right (h1.trans (mul_le_mul_right (hD2 a b) _)) _).trans ?_
    rw [← mul_assoc, mul_comm w, mul_assoc]
    exact mul_le_mul_right hwH _
  -- the current
  have hJ : ∀ k, w * eLpNorm (fun x : Plane =>
      fderiv ℝ (fun y : Plane => current A φ (ex k) (v, y)) x (e j)) 2 volume ≤
      (4 * CB * CD : ℝ≥0) * D * c v + m * c v := by
    intro k
    set f1 : Plane → ℂ := fun x => conj (covD A (ex j) φ (v, x)) * covD A (ex k) φ (v, x)
      with hf1
    set f2 : Plane → ℂ := fun x => conj (φ (v, x)) * covD A (ex j) (covD A (ex k) φ) (v, x)
      with hf2
    have hf1c : Continuous f1 := (Complex.continuous_conj.comp (hsl (h1c j))).mul (hsl (h1c k))
    have hf2c : Continuous f2 := (Complex.continuous_conj.comp hφc).mul (hsl (h2c j k))
    have hcur : ContDiff ℝ ∞ fun y : Plane => current A φ (ex k) (v, y) :=
      contDiff_slice (contDiffOn_current_slab hA hφ (ex k)) hv
    have h1 : eLpNorm (fun x : Plane =>
        fderiv ℝ (fun y : Plane => current A φ (ex k) (v, y)) x (e j)) 2 volume ≤
        eLpNorm f1 2 volume + eLpNorm f2 2 volume := by
      refine le_trans (eLpNorm_mono_ae
        ((hcur.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)) (eLpNorm_add_le (f := f1) (g := f2) one_le_two)
      rw [fderiv_current_slice hA hφ hv]
      exact Complex.abs_im_le_norm _
    have h2 : eLpNorm f1 2 volume = eLpNorm (fun x : Plane =>
        covD A (ex j) φ (v, x) * covD A (ex k) φ (v, x)) 2 volume := by
      refine eLpNorm_congr_norm_ae hf1c.aestronglyMeasurable
        ((hsl (h1c j)).mul (hsl (h1c k))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp [hf1]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [mul_add, h2]
    exact add_le_add (hbil j k) (hsc j k)
  -- the gradient of the magnetic field
  have hFs : ContDiff ℝ ∞ fun x : Plane => magField A (v, x) :=
    contDiff_slice (contDiffOn_magField (isOpen_slab S) hA) hv
  have hgrad : ∀ l, ContDiff ℝ ∞ fun x : Plane =>
      fderiv ℝ (fun y : Plane => magField A (v, y)) x (e l) := fun l =>
    (hFs.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const
  have hP : ∀ l, w * eLpNorm (fun x : Plane => fderiv ℝ (fun z : Plane =>
      fderiv ℝ (fun y : Plane => magField A (v, y)) z (e l)) x (e j)) 2 volume ≤
      CF * (1 + m + D) * c v := by
    intro l
    have h1 := hCF lam S X A φ c v hlam h hc ⟨hv.1, hv.2.le⟩
    rw [parNorm_magField_eq_sum hA hv,
      show -(1 / 2) + ((0 + 2 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num] at h1
    refine le_trans (mul_le_mul_right ?_ _) h1
    have h2 := Finset.single_le_sum (f := fun J : Fin (0 + 2) → Fin 2 =>
      eLpNorm (iterD e (List.ofFn J) (fun x : Plane => (magField A (v, x) : ℂ))) 2 volume)
      (a := ![j, l]) (fun _ _ => zero_le) (Finset.mem_univ ![j, l])
    refine le_trans (le_of_eq ?_) h2
    have h3 : iterD e (List.ofFn (![j, l] : Fin (0 + 2) → Fin 2))
        (fun x : Plane => (magField A (v, x) : ℂ)) = fun x => ((fderiv ℝ (fun z : Plane =>
          fderiv ℝ (fun y : Plane => magField A (v, y)) z (e l)) x (e j) : ℝ) : ℂ) := by
      funext x
      have h4 := iterD_ofReal (isOpen_univ (X := Plane)) (hFs.contDiffOn) e [j, l] (mem_univ x)
      simpa [iterD, List.ofFn_succ] using h4
    rw [h3]
    have h5 : Continuous fun x : Plane => fderiv ℝ (fun z : Plane =>
        fderiv ℝ (fun y : Plane => magField A (v, y)) z (e l)) x (e j) :=
      ((hgrad l).continuous_fderiv (by simp)).clm_apply continuous_const
    exact eLpNorm_congr_norm_ae h5.aestronglyMeasurable
      (Complex.continuous_ofReal.comp h5).aestronglyMeasurable
      (Eventually.of_forall fun x => (Complex.norm_real _).symm)
  -- assembly
  set dJ : Fin 2 → Plane → ℝ := fun k x =>
    fderiv ℝ (fun y : Plane => current A φ (ex k) (v, y)) x (e j) with hdJ
  set dP : Fin 2 → Plane → ℝ := fun l x => fderiv ℝ (fun z : Plane =>
    fderiv ℝ (fun y : Plane => magField A (v, y)) z (e l)) x (e j) with hdP
  have hcur : ∀ k, ContDiff ℝ ∞ fun y : Plane => current A φ (ex k) (v, y) := fun k =>
    contDiff_slice (contDiffOn_current_slab hA hφ (ex k)) hv
  have hdJm : ∀ k, AEStronglyMeasurable (dJ k) volume := fun k =>
    (((hcur k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hdPm : ∀ l, AEStronglyMeasurable (dP l) volume := fun l =>
    (((hgrad l).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have e1 : (fun x : Plane => fderiv ℝ (fun y : Plane => ampRest A φ i (v, y)) x (e j)) =
      ∑ k : Fin 2, fun x => eps i k * (dJ k x + ∑ l, eps l k * dP l x) := by
    funext x
    have h1 : (fun y : Plane => ampRest A φ i (v, y)) = fun y => ∑ k, eps i k *
        (current A φ (ex k) (v, y) +
          ∑ l, eps l k * fderiv ℝ (fun y : Plane => magField A (v, y)) y (e l)) := by
      funext y
      simp only [ampRest, fderiv_curv_ex hA (z := (v, y)) ⟨hv, mem_univ y⟩]
    have h2 : ∀ k : Fin 2, HasFDerivAt (fun y : Plane => eps i k * (current A φ (ex k) (v, y) +
        ∑ l, eps l k * fderiv ℝ (fun y : Plane => magField A (v, y)) y (e l)))
        (eps i k • (fderiv ℝ (fun y : Plane => current A φ (ex k) (v, y)) x +
          ∑ l, eps l k • fderiv ℝ (fun z : Plane =>
            fderiv ℝ (fun y : Plane => magField A (v, y)) z (e l)) x)) x := by
      intro k
      refine (((hcur k).differentiable (by simp) x).hasFDerivAt.add
        (HasFDerivAt.fun_sum fun l _ => ?_)).const_mul (eps i k)
      exact (((hgrad l).differentiable (by simp)) x).hasFDerivAt.const_mul (eps l k)
    rw [h1, (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => h2 k).fderiv]
    simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_add, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, hdJ, hdP]
  have hsum : ∀ k : Fin 2, w * eLpNorm (fun x => eps i k * (dJ k x + ∑ l, eps l k * dP l x)) 2
      volume ≤ (4 * CB * CD : ℝ≥0) * D * c v + m * c v + 2 * (CF * (1 + m + D) * c v) := by
    intro k
    have hm2 : AEStronglyMeasurable (∑ l, dP l) volume :=
      Finset.aestronglyMeasurable_sum _ fun l _ => hdPm l
    have h1 : eLpNorm (fun x => eps i k * (dJ k x + ∑ l, eps l k * dP l x)) 2 volume ≤
        eLpNorm (dJ k) 2 volume + ∑ l, eLpNorm (dP l) 2 volume := by
      have h2 : eLpNorm (fun x => eps i k * (dJ k x + ∑ l, eps l k * dP l x)) 2 volume ≤
          eLpNorm ((fun x => ‖dJ k x‖) + ∑ l, fun x => ‖dP l x‖) 2 volume := by
        refine eLpNorm_mono_ae_real (aestronglyMeasurable_const.mul ((hdJm k).add
          (Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
            aestronglyMeasurable_const.mul (hdPm l)))) (Eventually.of_forall fun x => ?_)
        rw [Pi.add_apply, Finset.sum_apply, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le i k)).trans
          ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun l _ => ?_))))
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le l k)
      refine h2.trans ((eLpNorm_add_le one_le_two).trans ?_)
      rw [eLpNorm_norm _ (hdJm k)]
      refine add_le_add le_rfl ((eLpNorm_sum_le one_le_two).trans_eq ?_)
      exact Finset.sum_congr rfl fun l _ => eLpNorm_norm _ (hdPm l)
    refine (mul_le_mul_right h1 _).trans ?_
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (hJ k) ((Finset.sum_le_sum fun l _ => hP l).trans_eq ?_)
    simp
  rw [e1]
  have htri : eLpNorm (∑ k : Fin 2, fun x => eps i k * (dJ k x + ∑ l, eps l k * dP l x)) 2
      volume ≤ ∑ k : Fin 2, eLpNorm (fun x => eps i k * (dJ k x + ∑ l, eps l k * dP l x)) 2
        volume := eLpNorm_sum_le one_le_two
  refine (mul_le_mul_right htri _).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => hsum k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T := 1 + m + D with hT
  have hDT : D ≤ T := le_add_self
  have hmT : m ≤ T := le_add_self.trans le_self_add
  calc 2 * ((4 * CB * CD : ℝ≥0) * D * c v + m * c v + 2 * (CF * T * c v))
      ≤ 2 * ((4 * CB * CD : ℝ≥0) * T * c v + T * c v + 2 * (CF * T * c v)) := by gcongr
    _ = _ := by push_cast; ring

end Magnetic
