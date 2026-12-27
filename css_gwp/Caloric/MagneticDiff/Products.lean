module

public import css_gwp.Caloric.MagneticDiff.Energy
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GaussTension
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The products `φ̄ 𝐃φ` in the gradient of the magnetic field

`∂_j F₁₂ = -Re(φ̄ 𝐃_j φ) - ∂_j G`, and the bounds for the difference of the products at high and
low frequencies.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

public section

/-! ### The gradient of the difference -/

/-- `∂_j F₁₂ = -Re(φ̄ 𝐃_j φ) - ∂_j G`. -/
private lemma fderiv_magField {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) {z : HPlane} (hz : z ∈ slab T) (j : Fin 2) :
    fderiv ℝ (magField A) z (ex j) =
      -(conj (φ z) * covD A (ex j) φ z).re - fderiv ℝ (gaussField A φ) z (ex j) := by
  have hΩ := isOpen_slab T
  have hφ : HasFDerivAt φ (fderiv ℝ φ z) z :=
    ((h.smooth.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt (gaussField A φ) (fderiv ℝ (gaussField A φ) z) z :=
    (((contDiffOn_gaussField h).contDiffAt (hΩ.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hq := ((hasFDerivAt_const (1 : ℝ) z).sub hφ.norm_sq).mul_const (1 / 2 : ℝ)
  have he : magField A = fun w => (1 - ‖φ w‖ ^ 2) * (1 / 2 : ℝ) - gaussField A φ w := by
    funext w
    simp only [gaussField, gaussTension]
    ring
  have hm : HasFDerivAt (fun w => (1 - ‖φ w‖ ^ 2) * (1 / 2 : ℝ) - gaussField A φ w) _ z :=
    hq.sub hG
  rw [← he] at hm
  rw [hm.fderiv]
  simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, zero_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Complex.inner, covD]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- `r^{1/2} Σ_j ‖φ̄ 𝐃_j φ - φ̄' 𝐃'_j φ'‖₂`. -/
@[expose] noncomputable def prodDiff (A A' : HConn) (φ φ' : HPlane → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * ∑ j, eLpNorm (fun x : Plane =>
    conj (φ (r, x)) * covD A (ex j) φ (r, x) - conj (φ' (r, x)) * covD A' (ex j) φ' (r, x))
      2 volume

/-- The slices of `φ` and `𝐃_j φ` are continuous. -/
lemma continuous_slices {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    Continuous (fun x : Plane => φ (r, x)) ∧
      ∀ j, Continuous (fun x : Plane => covD A (ex j) φ (r, x)) :=
  ⟨continuous_slice_of_continuousOn_slab h.smooth.continuousOn hr, fun j =>
    continuous_slice_of_continuousOn_slab
      (contDiffOn_covD (isOpen_slab T) h.ym.smooth h.smooth (ex j)).continuousOn hr⟩

/-- The first derivatives of `G` in `parNorm`. -/
lemma parNorm_gauss {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    parNorm 0 0 1 2 (fun z => (gaussField A φ z : ℂ)) r =
      ENNReal.ofReal (r ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x : Plane => fderiv ℝ (gaussField A φ) (r, x) (ex j)) 2 volume := by
  have hΩ := isOpen_slab T
  have hG := contDiffOn_gaussField h
  rw [parNorm_one, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (fun x : Plane => covD 0 (ex j) (fun z => (gaussField A φ z : ℂ)) (r, x)) =
      fun x => ((fderiv ℝ (gaussField A φ) (r, x) (ex j) : ℝ) : ℂ) := by
    funext x
    have hz : ((r, x) : HPlane) ∈ slab T := mem_slab.2 hr
    rw [show covD 0 (ex j) (fun z => (gaussField A φ z : ℂ)) (r, x) =
      fderiv ℝ (fun z => (gaussField A φ z : ℂ)) (r, x) (ex j) by simp [covD]]
    exact fderiv_ofReal ((hG.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)) (ex j)
  rw [he, eLpNorm_ofReal_comp]
  exact (continuous_slice_of_continuousOn_slab
    (contDiffOn_fderiv_apply hΩ hG (ex j)).continuousOn hr).aestronglyMeasurable

/-- `f ≤ h + g`: the gradient of `δF₁₂` is the difference of the products plus the gradient of
`δG`. -/
lemma magDiffGrad_le {T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') {r : ℝ} (hr : r ∈ Ioo 0 T) :
    magDiffGrad A A' r ≤ prodDiff A A' φ φ' r +
      parNorm 0 0 1 2 (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) r := by
  have hΩ := isOpen_slab T
  have hdF : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab T) → ∀ z ∈ slab T,
      DifferentiableAt ℝ (magField B) z := fun B hB z hz =>
    ((contDiffOn_magField hΩ hB).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hdG : ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsCaloricFlow T Y B ψ →
      ∀ z ∈ slab T, DifferentiableAt ℝ (gaussField B ψ) z := fun Y B ψ hB z hz =>
    ((contDiffOn_gaussField hB).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨c0, c1⟩ := continuous_slices h hr
  obtain ⟨c0', c1'⟩ := continuous_slices h' hr
  unfold magDiffGrad prodDiff
  rw [parNorm_one, parNorm_one, zero_add, ← mul_add, ← Finset.sum_add_distrib]
  gcongr with j
  set u : Plane → ℂ := fun x =>
    conj (φ (r, x)) * covD A (ex j) φ (r, x) - conj (φ' (r, x)) * covD A' (ex j) φ' (r, x) with hu
  set v : Plane → ℂ := fun x => covD 0 (ex j)
    (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) (r, x) with hv
  have hve : v = fun x => ((fderiv ℝ (gaussField A φ) (r, x) (ex j) -
      fderiv ℝ (gaussField A' φ') (r, x) (ex j) : ℝ) : ℂ) := by
    funext x
    have hz : ((r, x) : HPlane) ∈ slab T := mem_slab.2 hr
    have h1 := hdG X A φ h _ hz
    have h2 := hdG X' A' φ' h' _ hz
    simp only [hv]
    rw [show ∀ f : HPlane → ℂ, covD 0 (ex j) f (r, x) = fderiv ℝ f (r, x) (ex j) from
      fun f => by simp [covD], fderiv_ofReal (h1.fun_sub h2), fderiv_fun_sub h1 h2, sub_apply]
  have hle : ∀ x : Plane, ‖covD 0 (ex j)
      (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (r, x)‖ ≤ ‖u x‖ + ‖v x‖ := by
    intro x
    have hz : ((r, x) : HPlane) ∈ slab T := mem_slab.2 hr
    have h1 := hdF A h.ym.smooth _ hz
    have h2 := hdF A' h'.ym.smooth _ hz
    rw [show ∀ f : HPlane → ℂ, covD 0 (ex j) f (r, x) = fderiv ℝ f (r, x) (ex j) from
      fun f => by simp [covD], fderiv_ofReal (h1.fun_sub h2), fderiv_fun_sub h1 h2, sub_apply,
      congrFun hve x, Complex.norm_real, Complex.norm_real, fderiv_magField h hz,
      fderiv_magField h' hz]
    have h3 : |(u x).re| ≤ ‖u x‖ := Complex.abs_re_le_norm _
    simp only [hu, Complex.sub_re] at h3 ⊢
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_le] at h3
    rw [abs_le]
    have h4 := le_abs_self (fderiv ℝ (gaussField A φ) (r, x) (ex j) -
      fderiv ℝ (gaussField A' φ') (r, x) (ex j))
    have h5 := neg_abs_le (fderiv ℝ (gaussField A φ) (r, x) (ex j) -
      fderiv ℝ (gaussField A' φ') (r, x) (ex j))
    constructor <;> linarith only [h3.1, h3.2, h4, h5]
  have huc : Continuous u :=
    ((Complex.continuous_conj.comp c0).mul (c1 j)).sub
      ((Complex.continuous_conj.comp c0').mul (c1' j))
  have hvc : Continuous v := by
    rw [hve]
    refine Complex.continuous_ofReal.comp ?_
    exact (continuous_slice_of_continuousOn_slab
      (contDiffOn_fderiv_apply hΩ (contDiffOn_gaussField h) (ex j)).continuousOn hr).sub
      (continuous_slice_of_continuousOn_slab
        (contDiffOn_fderiv_apply hΩ (contDiffOn_gaussField h') (ex j)).continuousOn hr)
  have hWm : AEStronglyMeasurable (fun x : Plane => covD 0 (ex j)
      (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (r, x)) volume := by
    refine (continuous_slice_of_continuousOn_slab
      (contDiffOn_covD hΩ contDiffOn_const ?_ (ex j)).continuousOn hr).aestronglyMeasurable
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_magField hΩ h.ym.smooth).sub (contDiffOn_magField hΩ h'.ym.smooth))
  refine le_trans (eLpNorm_mono_ae_real (g := fun x => ‖u x‖ + ‖v x‖) hWm
    (Eventually.of_forall hle)) ?_
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [eLpNorm_norm _ huc.aestronglyMeasurable, eLpNorm_norm _ hvc.aestronglyMeasurable]

/-! ### Bounds for one extension -/

/-- The bounds for one `𝔈`-caloric extension, with constants depending on `lam` and `S`. -/
lemma config_bounds {lam : ℝ} (hlam : 0 < lam) (S : ℝ) :
    ∃ κ μ ν : ℝ≥0, ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ), IsSmoothExt lam S X A φ →
      (∀ r ∈ Ioo 0 S, eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume ≤
        κ * ENNReal.ofReal (1 + Real.log (S / r) ^ (1 / 2 : ℝ))) ∧
      (∀ r ∈ Ioo 0 S, ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume ≤ μ) ∧
      (∀ r ∈ Ioo 0 S, ∀ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤ volume ≠ ⊤) ∧
      scaleNorm (Ioo 0 S) 2 (parNorm A 0 1 ⊤ φ) ≤ ν ∧
      (∀ r ∈ Ioo 0 S, parNorm 0 0 1 2 (fun z => (gaussField A φ z : ℂ)) r ≤
        ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * μ) := by
  obtain ⟨C1, h1⟩ := scalar_Linfty hlam
  obtain ⟨C2, h2⟩ := covD_smoothing 0
  obtain ⟨C3, h3⟩ := covD_strichartz (p := ⊤) ENNReal.ofNat_lt_top
  obtain ⟨C4, h4⟩ := gauss_smoothing 0
  set D : ℝ≥0 := (2 * S ^ (-(1 / 2) : ℝ)).toNNReal with hD
  refine ⟨C1 * (S ^ (-(1 / 2) : ℝ)).toNNReal, C2 * D + C4 * (D + D ^ 2), C3 * D,
    fun X A φ h => ?_⟩
  obtain ⟨hS, -, hF, hDφ, hdG⟩ := h.basic hlam
  have hf := h.toFlow
  have hDφ' : ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ D := hDφ
  have hdG' : ∑ j, eLpNorm (X.dG j) 2 volume ≤ D := hdG
  have s2 := h2 S X A φ 2 hS hf hF le_rfl
  have stop := h2 S X A φ ⊤ hS hf hF le_top
  have g2 := h4 S X A φ 2 hS hf hF le_rfl
  have e2 : (-((2 : ℝ≥0∞)⁻¹).toReal : ℝ) = -(1 / 2) := by simp
  have etop : (-((⊤ : ℝ≥0∞)⁻¹).toReal : ℝ) = 0 := by simp
  rw [e2] at s2 g2
  rw [etop] at stop
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr j => ?_, ?_, fun r hr => ?_⟩
  · refine (h1 (1 / 2) S X A φ r le_rfl hS h.mem hf hr).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, mul_assoc]
    rfl
  · have := (le_supNorm (g := parNorm A (-(1 / 2)) (0 + 1) 2 φ) hr).trans
      (le_self_add.trans s2)
    rw [zero_add, parNorm_one, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at this
    refine this.trans ((mul_le_mul' le_rfl hDφ').trans ?_)
    push_cast
    exact le_self_add
  · have := (le_supNorm (g := parNorm A 0 (0 + 1) ⊤ φ) hr).trans (le_self_add.trans stop)
    rw [zero_add, parNorm_one] at this
    intro htop
    have h5 : ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤ volume = ⊤ := by
      exact top_unique (htop.ge.trans (Finset.single_le_sum
        (f := fun j => eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤ volume)
        (fun _ _ => zero_le) (Finset.mem_univ j)))
    rw [h5, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr.1 _)).ne'] at this
    exact absurd (top_unique this)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hDφ'))
  · have := h3 S X A φ hS hf hF
    rw [etop] at this
    refine this.trans ((mul_le_mul' le_rfl hDφ').trans_eq ?_)
    push_cast
    rfl
  · have := (le_supNorm (g := parNorm 0 (-(1 / 2)) (0 + 1) 2 (fun z => (gaussField A φ z : ℂ)))
      hr).trans (le_self_add.trans g2)
    rw [zero_add, parNorm_one, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at this
    rw [parNorm_one, zero_add]
    refine mul_le_mul' le_rfl (this.trans ((mul_le_mul' le_rfl
      (add_le_add hdG' (pow_le_pow_left₀ zero_le hDφ' 2))).trans ?_))
    push_cast
    exact le_add_self

/-! ### The two bounds for the products -/

/-- High frequencies. -/
lemma prodDiff_le_high {T S r : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hST : S < T) (hr : r ∈ Ioo 0 S)
    {κ μ : ℝ≥0}
    (hφ : eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume ≤
      κ * ENNReal.ofReal (1 + Real.log (S / r) ^ (1 / 2 : ℝ)))
    (hφ' : eLpNorm (fun x : Plane => φ' (r, x)) ⊤ volume ≤
      κ * ENNReal.ofReal (1 + Real.log (S / r) ^ (1 / 2 : ℝ)))
    (hD : ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume ≤ μ)
    (hD' : ∑ j, eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 2 volume ≤ μ) :
    prodDiff A A' φ φ' r ≤ (2 * κ * μ : ℝ≥0) *
      ENNReal.ofReal (r ^ (1 / 2 : ℝ) * (1 + Real.log (S / r) ^ (1 / 2 : ℝ))) := by
  have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hST⟩
  obtain ⟨c0, c1⟩ := continuous_slices h hrT
  obtain ⟨c0', c1'⟩ := continuous_slices h' hrT
  have hlog : 0 ≤ Real.log (S / r) :=
    Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)
  set w := ENNReal.ofReal (1 + Real.log (S / r) ^ (1 / 2 : ℝ)) with hw
  have hmul : ∀ u v : Plane → ℂ, Continuous u → Continuous v →
      eLpNorm u ⊤ volume ≤ κ * w →
      eLpNorm (fun x => conj (u x) * v x) 2 volume ≤ κ * w * eLpNorm v 2 volume := by
    intro u v hu hv hb
    have hu' : Continuous fun x => conj (u x) := Complex.continuous_conj.comp hu
    have := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (μ := (volume : Measure Plane)) (f := v) 2
      (hu'.aestronglyMeasurable)
    refine this.trans (mul_le_mul' (le_trans (le_of_eq ?_) hb) le_rfl)
    exact eLpNorm_congr_norm_ae hu'.aestronglyMeasurable hu.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_conj _)
  have hj : ∀ j, eLpNorm (fun x : Plane => conj (φ (r, x)) * covD A (ex j) φ (r, x) -
      conj (φ' (r, x)) * covD A' (ex j) φ' (r, x)) 2 volume ≤
      κ * w * eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume +
        κ * w * eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 2 volume := fun j =>
    (eLpNorm_sub_le one_le_two).trans
      (add_le_add (hmul _ _ c0 (c1 j) hφ) (hmul _ _ c0' (c1' j) hφ'))
  unfold prodDiff
  refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hj j)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← hw]
  refine le_trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hD)
    (mul_le_mul' le_rfl hD'))) (le_of_eq ?_)
  push_cast
  ring

/-- Low frequencies. -/
lemma prodDiff_le_low {T S s₀ r : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hST : S < T) (hr : r ∈ Ioo 0 S)
    (hs₀ : 0 < s₀) (hsr : s₀ ≤ r) {κ μ : ℝ≥0} {d : ℝ≥0∞}
    (hφ' : eLpNorm (fun x : Plane => φ' (r, x)) ⊤ volume ≤
      κ * ENNReal.ofReal (1 + Real.log (S / r) ^ (1 / 2 : ℝ)))
    (hD : ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume ≤ μ)
    (hDtop : ∀ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤ volume ≠ ⊤)
    (hS0 : eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ d)
    (h22 : scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 2 2 φ φ') ≤ d) :
    prodDiff A A' φ φ' r ≤ ENNReal.ofReal (1 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
      (d * (parNorm A 0 1 ⊤ φ r + ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * μ) +
        κ * parNormDiff A A' 0 1 2 φ φ' r) := by
  have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hST⟩
  have hr0 := hr.1
  obtain ⟨c0, c1⟩ := continuous_slices h hrT
  obtain ⟨c0', c1'⟩ := continuous_slices h' hrT
  have hlog : 0 ≤ Real.log (S / r) := Real.log_nonneg ((one_le_div hr0).2 hr.2.le)
  have hS : 0 < S := hr0.trans hr.2
  have hmono : Real.log (S / r) ≤ Real.log (S / s₀) :=
    Real.log_le_log (div_pos hS hr0) (div_le_div_of_nonneg_left hS.le hs₀ hsr)
  set L := ENNReal.ofReal (1 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  have hwL : ENNReal.ofReal (1 + Real.log (S / r) ^ (1 / 2 : ℝ)) ≤ L :=
    ENNReal.ofReal_le_ofReal (add_le_add le_rfl (Real.rpow_le_rpow hlog hmono (by norm_num)))
  have hL1 : 1 ≤ L := by
    rw [hL, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (Real.rpow_nonneg (hlog.trans hmono) _))
  have hδ : normL2Linf (fun x : Plane => φ (r, x) - φ' (r, x)) ≤ L * d := by
    refine (phi_diff hST h h' ⟨hr0, hr.2.le⟩).trans ?_
    have h1 : scaleNorm (Ioo r S) 2 (parNormDiff A A' 0 2 2 φ φ') ≤ d :=
      (scaleNorm_mono_set (Ioo_subset_Ioo hr0.le le_rfl) _ _).trans h22
    have h2 : ENNReal.ofReal (Real.log (S / r) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlog hmono (by norm_num))
    refine (add_le_add hS0 (mul_le_mul' h2 h1)).trans (le_of_eq ?_)
    rw [hL, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hlog.trans hmono) _),
      ENNReal.ofReal_one, add_mul, one_mul]
  have hj : ∀ j, eLpNorm (fun x : Plane => conj (φ (r, x)) * covD A (ex j) φ (r, x) -
      conj (φ' (r, x)) * covD A' (ex j) φ' (r, x)) 2 volume ≤
      L * d * (eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤ volume +
          eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume) +
        κ * L * eLpNorm (fun x : Plane =>
          covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)) 2 volume := by
    intro j
    set u : Plane → ℂ := fun x => conj (φ (r, x) - φ' (r, x)) * covD A (ex j) φ (r, x) with hu
    set v : Plane → ℂ := fun x =>
      conj (φ' (r, x)) * (covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)) with hv
    have he : (fun x : Plane => conj (φ (r, x)) * covD A (ex j) φ (r, x) -
        conj (φ' (r, x)) * covD A' (ex j) φ' (r, x)) = u + v := by
      funext x
      simp only [hu, hv, Pi.add_apply, map_sub]
      ring
    rw [he]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · have h2 : eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top ((Finset.single_le_sum
          (f := fun j => eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ j)).trans hD)
      have h3 := eLpNorm_mul_le_normL2Linf (fun x => φ (r, x) - φ' (r, x))
        (fun x => conj (covD A (ex j) φ (r, x))) (Complex.continuous_conj.comp (c1 j))
      have h4 : ∀ p : ℝ≥0∞, eLpNorm (fun x => conj (covD A (ex j) φ (r, x))) p volume =
          eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) p volume := fun p =>
        eLpNorm_congr_norm_ae (Complex.continuous_conj.comp (c1 j)).aestronglyMeasurable
          (c1 j).aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_conj _)
      rw [h4, h4] at h3
      refine le_trans (le_of_eq ?_) ((h3 h2 (hDtop j)).trans (mul_le_mul' hδ le_rfl))
      have hum : Continuous u :=
        (Complex.continuous_conj.comp (c0.sub c0')).mul (c1 j)
      refine eLpNorm_congr_norm_ae hum.aestronglyMeasurable
        ((c0.sub c0').mul (Complex.continuous_conj.comp (c1 j))).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      simp only [hu, norm_mul, Complex.norm_conj]
    · have hu' : Continuous fun x : Plane => conj (φ' (r, x)) := Complex.continuous_conj.comp c0'
      have := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (μ := (volume : Measure Plane))
        (f := fun x : Plane => covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)) 2
        (hu'.aestronglyMeasurable)
      refine this.trans (mul_le_mul' ?_ le_rfl)
      refine le_trans (le_of_eq ?_) (hφ'.trans (mul_le_mul' le_rfl hwL))
      exact eLpNorm_congr_norm_ae hu'.aestronglyMeasurable c0'.aestronglyMeasurable
        (Eventually.of_forall fun x => Complex.norm_conj _)
  unfold prodDiff
  refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hj j)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [parNorm_one, zero_add, parNormDiff_one]
  set w := ENNReal.ofReal (r ^ (1 / 2 : ℝ)) with hw
  set a := ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤ volume
  set b := ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume
  set c := ∑ j, eLpNorm (fun x : Plane =>
    covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)) 2 volume
  calc w * (L * d * (a + b) + κ * L * c)
      ≤ w * (L * d * (a + μ) + κ * L * c) := by gcongr
    _ = L * (d * (w * a + w * μ) + κ * (w * c)) := by ring

end

end Magnetic
