module

public import css_gwp.Picard.LinearEvolution.Energy
public import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify
import css_gwp.Magnetic.Parabolic.Norms

/-!
# Convolution operators on `L²(ℝ²)` (auxiliary file for `LinearEvolution`)

For a smooth compactly supported real kernel `k`, the operator `g ↦ k ⋆ g` on `L²(ℝ²; ℂ)`:
boundedness, derivatives, evaluation at a point, symmetry for even kernels, commutation with
derivatives, and `‖ρ_n ⋆ w - w‖₂ ≤ (n+1)⁻¹ ∑_j ‖∂_j w‖₂` for the mollifiers `ρ_n`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate Convolution

public section

namespace Magnetic.LinEvo

open Magnetic.SobolevScalar

/-- `L²(ℝ²; ℂ)`. -/
noncomputable abbrev E2 := Lp ℂ 2 (volume : Measure Plane)

/-- Smooth compactly supported kernels. -/
structure Kernel (k : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k

/-- Weighted Cauchy–Schwarz inequality. -/
lemma sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {w h : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hh : AEMeasurable h μ) :
    (∫⁻ x, w x * h x ∂μ) ^ 2 ≤ (∫⁻ x, w x ∂μ) * ∫⁻ x, w x * h x ^ 2 ∂μ := by
  set s : α → ℝ≥0∞ := fun x => w x ^ (1 / 2 : ℝ) with hs
  have hsm : AEMeasurable s μ := hw.pow_const _
  have hss : ∀ x, s x * s x = w x := fun x => by
    rw [hs]
    simp only
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hc : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hsm (hsm.mul hh)
  have e1 : (fun x => (s * (s * h)) x) = fun x => w x * h x := by
    funext x
    simp only [Pi.mul_apply, ← mul_assoc, hss]
  have e2 : ∀ x, s x ^ (2 : ℝ) = w x := fun x => by
    rw [ENNReal.rpow_two, sq, hss]
  have e3 : ∀ x, (s * h) x ^ (2 : ℝ) = w x * h x ^ 2 := fun x => by
    rw [ENNReal.rpow_two, Pi.mul_apply, mul_pow, sq (s x), hss]
  rw [e1] at h1
  simp only [e2, e3] at h1
  have h2 := pow_le_pow_left' h1 2
  rw [mul_pow, ← ENNReal.rpow_two ((∫⁻ x, w x ∂μ) ^ (1 / 2 : ℝ)),
    ← ENNReal.rpow_two ((∫⁻ x, w x * h x ^ 2 ∂μ) ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at h2
  norm_num at h2
  exact h2

variable {k : Plane → ℝ}

/-- The convolution integrand is integrable. -/
lemma Kernel.integrable_mul (hk : Kernel k) {g : Plane → ℂ} (hg : LocallyIntegrable g volume)
    (x : Plane) : Integrable fun y => k (x - y) • g y := by
  refine hg.integrable_smul_left_of_hasCompactSupport
    (hk.smooth.continuous.comp (continuous_const.sub continuous_id)) ?_
  exact hk.compact.comp_homeomorph (Homeomorph.subLeft x)

/-- Elements of `L²` are locally integrable. -/
lemma e2_locallyIntegrable (g : E2) : LocallyIntegrable g volume :=
  (Lp.memLp g).locallyIntegrable (by norm_num)

/-- `k ⋆ g` is smooth. -/
lemma Kernel.contDiff (hk : Kernel k) (g : E2) : ContDiff ℝ ∞ (mollify k g) :=
  mollify_contDiff hk.smooth hk.compact (e2_locallyIntegrable g)

/-- `∫⁻ |k(x - y)| dy = ‖k‖₁`. -/
lemma lintegral_kernel_sub (x : Plane) :
    ∫⁻ y, ‖k (x - y)‖ₑ = ∫⁻ y, ‖k y‖ₑ :=
  lintegral_sub_left_eq_self (μ := volume) (fun y => ‖k y‖ₑ) x

/-- **Young**: `‖k ⋆ g‖₂ ≤ ‖k‖₁ ‖g‖₂`. -/
lemma eLpNorm_conv_le (hk : Kernel k) (g : E2) :
    eLpNorm (mollify k g) 2 volume ≤ (∫⁻ y, ‖k y‖ₑ) * eLpNorm g 2 volume := by
  have hgm := Lp.aestronglyMeasurable g
  have hm := (hk.contDiff g).continuous.aestronglyMeasurable (μ := volume)
  set I := ∫⁻ y, ‖k y‖ₑ with hI
  have hkm : Measurable k := hk.smooth.continuous.measurable
  have hpt : ∀ x, ‖mollify k g x‖ₑ ^ 2 ≤ I * ∫⁻ y, ‖k (x - y)‖ₑ * ‖g y‖ₑ ^ 2 := fun x => by
    have h1 : ‖mollify k g x‖ₑ ≤ ∫⁻ y, ‖k (x - y)‖ₑ * ‖g y‖ₑ :=
      (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => eNorm_smul _ _)
    refine (pow_le_pow_left' h1 2).trans ?_
    have h2 := sq_lintegral_mul_le (μ := volume) (w := fun y => ‖k (x - y)‖ₑ)
      (h := fun y => ‖g y‖ₑ)
      (hkm.comp (measurable_const.sub measurable_id)).eNorm.aemeasurable hgm.eNorm
    rwa [lintegral_kernel_sub] at h2
  have h3 : ∫⁻ x, ‖mollify k g x‖ₑ ^ 2 ≤ I ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 := by
    refine (lintegral_mono hpt).trans ?_
    have hjm : AEMeasurable (fun q : Plane × Plane => ‖k (q.1 - q.2)‖ₑ * ‖g q.2‖ₑ ^ 2)
        (volume.prod volume) :=
      (hkm.comp (measurable_fst.sub measurable_snd)).eNorm.aemeasurable.mul
        (hgm.eNorm.pow_const 2).comp_snd
    have hIt : I ≠ ⊤ := (hk.smooth.continuous.integrable_of_hasCompactSupport
      hk.compact).hasFiniteIntegral.ne
    rw [lintegral_const_mul' _ _ hIt, lintegral_lintegral_swap hjm, sq, mul_assoc]
    refine mul_le_mul_right (le_of_eq ?_) _
    rw [← lintegral_const_mul'' _ (hgm.eNorm.pow_const 2)]
    refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const _ (by fun_prop),
      lintegral_sub_right_eq_self (μ := volume) (fun x => ‖k x‖ₑ) y]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq hm,
    eLpNorm_two_sq hgm]
  exact h3

/-- `k ⋆ g ∈ L²`. -/
lemma memLp_conv (hk : Kernel k) (g : E2) : MemLp (mollify k g) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((eLpNorm_conv_le hk g).trans_lt ?_)
  exact ENNReal.mul_lt_top (hk.smooth.continuous.integrable_of_hasCompactSupport
    hk.compact).hasFiniteIntegral (Lp.memLp g).eLpNorm_lt_top

/-- `k ⋆ (f + g) = k ⋆ f + k ⋆ g` on `L²`. -/
lemma conv_add (hk : Kernel k) (f g : E2) (x : Plane) :
    mollify k (f + g : E2) x = mollify k f x + mollify k g x := by
  unfold mollify
  rw [← integral_add (hk.integrable_mul (e2_locallyIntegrable f) x)
    (hk.integrable_mul (e2_locallyIntegrable g) x)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, smul_add]

/-- Convolution is complex linear. -/
lemma conv_smul (a : ℂ) (g : E2) (x : Plane) :
    mollify k (a • g : E2) x = a * mollify k g x := by
  unfold mollify
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a g] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_smul_comm]

/-- The operator `g ↦ k ⋆ g` on `L²`. -/
@[expose] noncomputable def convOp (hk : Kernel k) : E2 →L[ℂ] E2 :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_conv hk g).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => conv_add hk f g x)
      map_smul' := fun a g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => conv_smul a g x) }
    (∫⁻ y, ‖k y‖ₑ).toReal fun g => by
      have hI : ∫⁻ y, ‖k y‖ₑ ≠ ⊤ := (hk.smooth.continuous.integrable_of_hasCompactSupport
        hk.compact).hasFiniteIntegral.ne
      change ‖(memLp_conv hk g).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hI (Lp.memLp g).eLpNorm_ne_top)
        (eLpNorm_conv_le hk g)

/-- The representative of `convOp`. -/
lemma coeFn_convOp (hk : Kernel k) (g : E2) : convOp hk g =ᵐ[volume] mollify k g :=
  (memLp_conv hk g).coeFn_toLp

/-- Evaluation of `k ⋆ g` at a point is continuous in `g ∈ L²`. -/
lemma exists_evalCLM (hk : Kernel k) (x : Plane) :
    ∃ L : E2 →L[ℝ] ℂ, ∀ g : E2, L g = mollify k g x := by
  have hm : MemLp (fun y => (k (x - y) : ℂ)) 2 volume := by
    have hc : Continuous fun y => k (x - y) :=
      hk.smooth.continuous.comp (continuous_const.sub continuous_id)
    have hs : HasCompactSupport fun y => k (x - y) :=
      hk.compact.comp_homeomorph (Homeomorph.subLeft x)
    exact (hc.memLp_of_hasCompactSupport (μ := volume) (p := 2) hs).ofReal
  refine ⟨(innerSL ℂ (hm.toLp _)).restrictScalars ℝ, fun g => ?_⟩
  change inner ℂ (hm.toLp _) g = _
  rw [L2.inner_def]
  unfold mollify
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

/-- The partial derivative of a kernel. -/
@[expose] noncomputable def dk (j : Fin 2) (k : Plane → ℝ) : Plane → ℝ :=
  fun x => fderiv ℝ k x (e j)

/-- Derivatives of kernels are kernels. -/
lemma Kernel.dk (hk : Kernel k) (j : Fin 2) : Kernel (dk j k) :=
  ⟨(hk.smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const,
    hk.compact.fderiv_apply ℝ (e j)⟩

/-- The kernel of `∂_J (k ⋆ ·)`. -/
@[expose] noncomputable def wk (k : Plane → ℝ) : List (Fin 2) → (Plane → ℝ)
  | [] => k
  | j :: J => dk j (wk k J)

/-- Iterated derivatives of kernels are kernels. -/
lemma Kernel.wk (hk : Kernel k) (J : List (Fin 2)) : Kernel (wk k J) := by
  induction J with
  | nil => exact hk
  | cons j J ih => exact ih.dk j

/-- `∂_j (k ⋆ g) = (∂_j k) ⋆ g`. -/
lemma pd_conv (hk : Kernel k) (g : E2) (j : Fin 2) :
    pd j (mollify k g) = mollify (dk j k) g := by
  funext x
  have hg := e2_locallyIntegrable g
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have he : ∀ ρ : Plane → ℝ, mollify ρ g = (ρ ⋆[L, volume] g : Plane → ℂ) := fun ρ => by
    funext y
    exact (convolution_lsmul_swap (μ := (volume : Measure Plane)) (x := y)).symm
  have h1 : HasFDerivAt (mollify k g) ((fderiv ℝ k ⋆[L.precompL Plane, volume] g) x) x := by
    rw [he]
    exact hk.compact.hasFDerivAt_convolution_left L (hk.smooth.of_le (by simp)) hg x
  have hex := (hk.compact.fderiv ℝ).convolutionExists_left (L.precompL Plane)
    (hk.smooth.continuous_fderiv (by simp)) hg x
  change fderiv ℝ (mollify k g) x (e j) = _
  rw [h1.fderiv, he, convolution_def, convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

/-- `∂_J (k ⋆ g) = (∂_J k) ⋆ g`. -/
lemma iterD_conv (hk : Kernel k) (g : E2) (J : List (Fin 2)) :
    iterD e J (mollify k g) = mollify (wk k J) g := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    change pd j (iterD e J (mollify k g)) = _
    rw [ih, pd_conv (hk.wk J)]
    rfl

/-- `k ⋆ g ∈ H^∞` for `g ∈ L²`. -/
lemma hinf_conv (hk : Kernel k) (g : E2) : Hinf (mollify k g) :=
  ⟨hk.contDiff g, fun J => by rw [iterD_conv hk]; exact memLp_conv (hk.wk J) g⟩

/-- Convolution commutes with derivatives of `H^∞` functions. -/
lemma iterD_conv_hinf (hk : Kernel k) {w : Plane → ℂ} (hw : Hinf w) (J : List (Fin 2)) :
    iterD e J (mollify k w) = mollify k (iterD e J w) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    change pd j (iterD e J (mollify k w)) = mollify k (pd j (iterD e J w))
    rw [ih]
    funext x
    have h := hinf_iterD hw J
    exact fderiv_mollify_apply_e hk.smooth hk.compact
      (hasWeakPartial_of_contDiff h.1 fun _ => rfl) x

/-- Convolution depends only on the class of the function. -/
lemma conv_congr {f g : Plane → ℂ} (h : f =ᵐ[volume] g) : mollify k f = mollify k g := by
  funext x
  exact integral_congr_ae (h.mono fun y hy => by simp [hy])

/-- Convolution with an even real kernel is symmetric. -/
lemma integral_conj_conv (hk : Kernel k) (heven : ∀ x, k (-x) = k x) {a b : Plane → ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    ∫ x, conj (a x) * mollify k b x = ∫ x, conj (mollify k a x) * b x := by
  have hkc := hk.smooth.continuous
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hk.compact
  have ham := ha.aestronglyMeasurable
  have hbm := hb.aestronglyMeasurable
  set F : Plane → Plane → ℂ := fun x y => conj (a x) * (k (x - y) • b y) with hF
  have hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    refine (Complex.continuous_conj.comp_aestronglyMeasurable ham.comp_fst).mul ?_
    exact (hkc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul hbm.comp_snd
  -- integrability of the two dominating functions
  have hsq : ∀ f : Plane → ℂ, MemLp f 2 volume → Integrable fun x => ‖f x‖ ^ 2 := fun f hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h1 : Integrable (fun q : Plane × Plane => ‖a q.1‖ ^ 2 * |k (q.1 - q.2)|)
      (volume.prod volume) := by
    have := (hsq a ha).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hki.norm
      (ν := volume)
    have h2 := this.swap
    refine h2.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp, Prod.swap, ContinuousLinearMap.mul_apply', Real.norm_eq_abs]
    rw [show q.1 - q.2 = -(q.2 - q.1) by abel, heven]
  have h2 : Integrable (fun q : Plane × Plane => ‖b q.2‖ ^ 2 * |k (q.1 - q.2)|)
      (volume.prod volume) := by
    have := (hsq b hb).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hki.norm
      (ν := volume)
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs]
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (h1.add h2).mono' hFm (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, hF, Pi.add_apply, norm_mul, norm_smul, RCLike.norm_conj,
      Real.norm_eq_abs]
    have h3 := two_mul_le_add_sq ‖a q.1‖ ‖b q.2‖
    have h4 : 0 ≤ ‖a q.1‖ * ‖b q.2‖ := by positivity
    have h5 : ‖a q.1‖ * ‖b q.2‖ ≤ ‖a q.1‖ ^ 2 + ‖b q.2‖ ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (k (q.1 - q.2)))
    linear_combination h6
  have l : ∀ x, conj (a x) * mollify k b x = ∫ y, F x y := fun x => by
    unfold mollify
    rw [← integral_const_mul]
  have r : ∀ y, conj (mollify k a y) * b y = ∫ x, F x y := fun y => by
    unfold mollify
    rw [← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [show y - x = -(x - y) by abel, heven]
    ring
  simp only [l, r]
  exact integral_integral_swap hFi

/-! ### The mollifiers -/

/-- The bump function with radii `1/(2(n+1)) < 1/(n+1)`. -/
@[expose] noncomputable def mbump (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]; nlinarith⟩

/-- The mollifier `ρ_n`. -/
@[expose] noncomputable def mrho (n : ℕ) : Plane → ℝ := (mbump n).normed volume

/-- `ρ_n` is a kernel. -/
lemma kernel_mrho (n : ℕ) : Kernel (mrho n) :=
  ⟨(mbump n).contDiff_normed, (mbump n).hasCompactSupport_normed⟩

/-- `ρ_n ≥ 0`. -/
lemma mrho_nonneg (n : ℕ) (x : Plane) : 0 ≤ mrho n x := (mbump n).nonneg_normed x

/-- `∫ ρ_n = 1`. -/
lemma integral_mrho (n : ℕ) : ∫ x, mrho n x = 1 := (mbump n).integral_normed

/-- `ρ_n` is even. -/
lemma mrho_even (n : ℕ) (x : Plane) : mrho n (-x) = mrho n x := (mbump n).normed_neg x

/-- `‖ρ_n‖₁ = 1`. -/
lemma lintegral_mrho (n : ℕ) : ∫⁻ y, ‖mrho n y‖ₑ = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal
    ((kernel_mrho n).smooth.continuous.integrable_of_hasCompactSupport
      (kernel_mrho n).compact (μ := volume)) (Eventually.of_forall (mrho_nonneg n))
  rw [integral_mrho, ENNReal.ofReal_one] at h
  rw [h]
  exact lintegral_congr fun y => Real.eNorm_of_nonneg (mrho_nonneg n y)

/-- `‖ρ_n ⋆ w‖₂ ≤ ‖w‖₂`. -/
lemma nrm_conv_le (n : ℕ) {w : Plane → ℂ} (hw : MemLp w 2 volume) :
    nrm (mollify (mrho n) w) ≤ nrm w :=
  ENNReal.toReal_mono hw.eLpNorm_ne_top
    (eLpNorm_two_mollify_le (kernel_mrho n).smooth (kernel_mrho n).compact (mrho_nonneg n)
      (integral_mrho n) hw)

/-- `ρ_n ⋆ w ∈ L²`. -/
lemma memLp_conv_mol (n : ℕ) {w : Plane → ℂ} (hw : MemLp w 2 volume) :
    MemLp (mollify (mrho n) w) 2 volume :=
  memLp_mollify (kernel_mrho n).smooth (kernel_mrho n).compact (mrho_nonneg n)
    (integral_mrho n) (by norm_num) (by norm_num) hw

/-- Mollification preserves `H^∞`. -/
lemma hinf_conv_mol (n : ℕ) {w : Plane → ℂ} (hw : Hinf w) : Hinf (mollify (mrho n) w) :=
  ⟨mollify_contDiff (kernel_mrho n).smooth (kernel_mrho n).compact
      ((hinf_memLp hw).locallyIntegrable (by norm_num)),
    fun J => by
      rw [iterD_conv_hinf (kernel_mrho n) hw]
      exact memLp_conv_mol n (hw.2 J)⟩

/-- Mollification does not increase the `H^m` norm. -/
lemma wsum_conv_le (n m : ℕ) {w : Plane → ℂ} (hw : Hinf w) :
    wsum m (mollify (mrho n) w) ≤ wsum m w :=
  Finset.sum_le_sum fun J _ => by
    rw [iterD_conv_hinf (kernel_mrho n) hw]
    exact nrm_conv_le n (hw.2 J)

/-! ### The rate of convergence -/

/-- The increment of a smooth function, controlled by the average of the gradient. -/
lemma eNorm_sq_increment_le {w : Plane → ℂ} (hw : ContDiff ℝ ∞ w) (x z : Plane) :
    ‖w (x - z) - w x‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 *
      ∫⁻ s in Ioc (0 : ℝ) 1, (‖pd 0 w (x - s • z)‖ₑ + ‖pd 1 w (x - s • z)‖ₑ) ^ 2 := by
  set G : Plane → ℝ≥0∞ := fun y => ‖pd 0 w y‖ₑ + ‖pd 1 w y‖ₑ with hG
  have hGc : Continuous G :=
    (contDiff_pd hw 0).continuous.eNorm.add (contDiff_pd hw 1).continuous.eNorm
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => w (x - r • z)) (fderiv ℝ w (x - s • z) (-z)) s :=
    fun s => by
      have h1 : HasDerivAt (fun r : ℝ => x - r • z) (-z) s := by
        simpa using ((hasDerivAt_id s).smul_const z).const_sub x
      exact (differentiable_of_smooth hw _).hasFDerivAt.comp_hasDerivAt s h1
  have hdc : Continuous fun s : ℝ => fderiv ℝ w (x - s • z) (-z) :=
    ((hw.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have hftc : ∫ s in (0 : ℝ)..1, fderiv ℝ w (x - s • z) (-z) = w (x - z) - w x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hdc.intervalIntegrable _ _)]
    simp
  have hb : ∀ y : Plane, ‖fderiv ℝ w y (-z)‖ₑ ≤ ‖z‖ₑ * G y := fun y => by
    have hz : -z = (-z 0) • e 0 + (-z 1) • e 1 := by
      ext i
      fin_cases i <;> simp [e]
    have hzi : ∀ i, ‖-z i‖ₑ ≤ ‖z‖ₑ := fun i => by
      rw [eNorm_neg, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le z i)
    rw [show fderiv ℝ w y (-z) = (-z 0) • pd 0 w y + (-z 1) • pd 1 w y by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]; rfl]
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_smul, eNorm_smul, hG, mul_add]
    exact add_le_add (mul_le_mul_left (hzi 0) _) (mul_le_mul_left (hzi 1) _)
  have h1 : ‖w (x - z) - w x‖ₑ ≤ ‖z‖ₑ * ∫⁻ s in Ioc (0 : ℝ) 1, G (x - s • z) := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
      ← lintegral_const_mul' _ _ (by simp)]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => hb _)
  have h2 : (∫⁻ s in Ioc (0 : ℝ) 1, G (x - s • z)) ^ 2 ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, G (x - s • z) ^ 2 := by
    have h := sq_lintegral_mul_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (w := fun _ => 1)
      (h := fun s => G (x - s • z)) aemeasurable_const
      (hGc.measurable.comp (by fun_prop)).aemeasurable
    simpa using h
  refine (pow_le_pow_left' h1 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_right h2 _

/-- `‖ρ_n ⋆ w - w‖₂ ≤ (n+1)⁻¹ (‖∂_1 w‖₂ + ‖∂_2 w‖₂)`. -/
lemma nrm_conv_sub_le (n : ℕ) {w : Plane → ℂ} (hw : Hinf w) :
    nrm (fun x => mollify (mrho n) w x - w x) ≤
      ((n : ℝ) + 1)⁻¹ * (nrm (pd 0 w) + nrm (pd 1 w)) := by
  set ρ := mrho n with hρ
  set ε : ℝ := ((n : ℝ) + 1)⁻¹ with hε
  have hρc : Continuous ρ := (kernel_mrho n).smooth.continuous
  have hwc := hw.1.continuous
  set Gr : Plane → ℝ := fun y => ‖pd 0 w y‖ + ‖pd 1 w y‖ with hGr
  have hGrc : Continuous Gr :=
    (contDiff_pd hw.1 0).continuous.norm.add (contDiff_pd hw.1 1).continuous.norm
  set G : Plane → ℝ≥0∞ := fun y => ‖Gr y‖ₑ with hG
  have hGm : Measurable G := hGrc.eNorm.measurable
  have hGsum : ∀ y, G y = ‖pd 0 w y‖ₑ + ‖pd 1 w y‖ₑ := fun y => by
    rw [hG]
    simp only [hGr]
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ofReal_norm, ofReal_norm]
  have hρ1 : ∫⁻ z, ENNReal.ofReal (ρ z) = 1 := by
    rw [← lintegral_mrho n]
    exact lintegral_congr fun y => (Real.eNorm_of_nonneg (mrho_nonneg n y)).symm
  have hsupp : ∀ z : Plane, ρ z ≠ 0 → ‖z‖ₑ ≤ ENNReal.ofReal ε := fun z hz => by
    have h1 : z ∈ Function.support ρ := hz
    rw [hρ, mrho, ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at h1
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (h1.le.trans (le_of_eq ?_))
    simp [mbump, hε]
  -- the pointwise estimate
  set H : Plane → Plane → ℝ≥0∞ := fun x z => ∫⁻ s in Ioc (0 : ℝ) 1, G (x - s • z) ^ 2 with hH
  have hHm : Measurable fun q : Plane × Plane => H q.1 q.2 := by
    refine Measurable.lintegral_prod_right'
      (f := fun p : (Plane × Plane) × ℝ => G (p.1.1 - p.2 • p.1.2) ^ 2) ?_
    exact (hGm.comp (by fun_prop)).pow_const 2
  have hpt : ∀ x, ‖mollify ρ w x - w x‖ₑ ^ 2 ≤
      ∫⁻ z, ENNReal.ofReal (ρ z) * (ENNReal.ofReal ε ^ 2 * H x z) := by
    intro x
    have hi : Integrable ρ := hρc.integrable_of_hasCompactSupport (kernel_mrho n).compact
    have hsub : mollify ρ w x - w x = mollify ρ (fun y => w y - w x) x := by
      have i1 := (kernel_mrho n).integrable_mul (hwc.locallyIntegrable (μ := volume)) x
      have i2 : Integrable fun y => ρ (x - y) • w x := (hi.comp_sub_left x).smul_const _
      unfold mollify
      simp only [smul_sub]
      rw [integral_sub i1 i2, integral_smul_const, integral_sub_left_eq_self ρ volume x, hρ,
        integral_mrho, one_smul]
    have h := enorm_mollify_rpow_le (ρ := ρ) hρc.measurable (mrho_nonneg n) hi
      (integral_mrho n) (f := fun y => w y - w x)
      (hwc.sub continuous_const).aestronglyMeasurable (p := 2) (by norm_num) x
    simp only [ENNReal.rpow_two] at h
    rw [hsub]
    refine h.trans ?_
    rw [← lintegral_sub_left_eq_self (μ := volume)
      (fun z => ENNReal.ofReal (ρ z) * (ENNReal.ofReal ε ^ 2 * H x z)) x]
    refine lintegral_mono fun y => ?_
    by_cases h0 : ρ (x - y) = 0
    · simp [h0]
    refine mul_le_mul_right ?_ _
    have h3 := eNorm_sq_increment_le hw.1 x (x - y)
    simp only [sub_sub_cancel, ← hGsum] at h3
    exact h3.trans (mul_le_mul_left (pow_le_pow_left' (hsupp _ h0) 2) _)
  -- integration in `x`
  have hHx : ∀ z, ∫⁻ x, H x z = ∫⁻ y, G y ^ 2 := fun z => by
    have hm : Measurable fun p : Plane × ℝ => G (p.1 - p.2 • z) ^ 2 :=
      (hGm.comp (by fun_prop)).pow_const 2
    simp only [hH]
    rw [lintegral_lintegral_swap (f := fun x s => G (x - s • z) ^ 2) hm.aemeasurable]
    have : ∀ s : ℝ, ∫⁻ x, G (x - s • z) ^ 2 = ∫⁻ y, G y ^ 2 := fun s =>
      lintegral_sub_right_eq_self (μ := volume) (fun y => G y ^ 2) (s • z)
    simp [this]
  have hint : ∫⁻ x, ‖mollify ρ w x - w x‖ₑ ^ 2 ≤ ENNReal.ofReal ε ^ 2 * ∫⁻ y, G y ^ 2 := by
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    have hjm : Measurable fun q : Plane × Plane =>
        ENNReal.ofReal (ρ q.2) * (ENNReal.ofReal ε ^ 2 * H q.1 q.2) :=
      (hρc.measurable.comp measurable_snd).ennreal_ofReal.mul (hHm.const_mul _)
    rw [lintegral_lintegral_swap hjm.aemeasurable]
    have : ∀ z, ∫⁻ x, ENNReal.ofReal (ρ z) * (ENNReal.ofReal ε ^ 2 * H x z)
        = ENNReal.ofReal (ρ z) * (ENNReal.ofReal ε ^ 2 * ∫⁻ y, G y ^ 2) := fun z => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), hHx]
    simp only [this]
    rw [lintegral_mul_const _ hρc.measurable.ennreal_ofReal, hρ1, one_mul]
  have hmc : Continuous fun x => mollify ρ w x - w x :=
    (hinf_conv_mol n hw).1.continuous.sub hwc
  have hfin : eLpNorm (fun x => mollify ρ w x - w x) 2 volume ≤
      ENNReal.ofReal ε * eLpNorm Gr 2 volume := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
      eLpNorm_two_sq hmc.aestronglyMeasurable, eLpNorm_two_sq hGrc.aestronglyMeasurable]
    exact hint
  have m0 := hinf_memLp (hinf_pd hw 0)
  have m1 := hinf_memLp (hinf_pd hw 1)
  have hGle : eLpNorm Gr 2 volume ≤
      eLpNorm (pd 0 w) 2 volume + eLpNorm (pd 1 w) 2 volume := by
    refine (eLpNorm_add_le (by norm_num)).trans (le_of_eq ?_)
    exact congrArg₂ (· + ·) (eLpNorm_norm _ m0.aestronglyMeasurable)
      (eLpNorm_norm _ m1.aestronglyMeasurable)
  have h0 := m0.eLpNorm_ne_top
  have h1 := m1.eLpNorm_ne_top
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨h0, h1⟩)) (hfin.trans (mul_le_mul_right hGle _))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add h0 h1] at this

end Magnetic.LinEvo
