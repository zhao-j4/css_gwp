module

public import css_gwp.Caloric.MetricDefs
public import css_gwp.Magnetic.GaugeCovariance
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauge transformation of an `𝔈`-caloric extension by a smooth gauge function

If `θ` is a smooth function of `x` with `∇θ ∈ L⁴ ∩ Ḣ¹` and `(B, ψ)` is the `𝔈`-caloric extension of
`Y`, then `(B + dθ, e^{iθ} ψ)` is the `𝔈`-caloric extension of `(A_Y + ∇θ, e^{iθ} φ_Y)`
(`isSmoothExt_gauge`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- A smooth gauge function with `∇θ ∈ L⁴ ∩ Ḣ¹`. -/
structure IsSmoothGauge (θ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  memLp_d : ∀ k, MemLp (fun x => fderiv ℝ θ x (e k)) 4 volume
  memLp_dd : ∀ j k, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j)) 2 volume

/-- The phase `e^{iθ}`. -/
@[expose] noncomputable def cphase (θ : Plane → ℝ) (x : Plane) : ℂ :=
  Complex.exp (Complex.I * (θ x : ℂ))

theorem norm_cphase (θ : Plane → ℝ) (x : Plane) : ‖cphase θ x‖ = 1 := by
  rw [cphase, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem eLpNorm_cphase_mul {θ : Plane → ℝ} (hθ : Continuous θ) {f : Plane → ℂ}
    (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => cphase θ x * f x) p volume = eLpNorm f p volume := by
  have hc : Continuous (cphase θ) := by unfold cphase; fun_prop
  exact eLpNorm_congr_norm_ae (hc.aestronglyMeasurable.mul hf) hf
    (Eventually.of_forall fun x => by rw [norm_mul, norm_cphase, one_mul])

theorem contDiff_cphase {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (cphase θ) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)).cexp

theorem fderiv_cphase {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) (x v : Plane) :
    fderiv ℝ (cphase θ) x v =
      cphase θ x * (Complex.I * ((fderiv ℝ θ x v : ℝ) : ℂ)) := by
  have h1 : HasFDerivAt (fun y => Complex.I * (θ y : ℂ))
      (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ θ x)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (hθ.differentiable (by simp) x).hasFDerivAt).const_mul Complex.I
  change fderiv ℝ (fun y => Complex.exp (Complex.I * (θ y : ℂ))) x v = _
  rw [h1.cexp.fderiv]
  simp [cphase]

section Config

variable {θ : Plane → ℝ}

lemma gaugeAux_contDiff_d (h : IsSmoothGauge θ) (k : Fin 2) :
    ContDiff ℝ ∞ fun x => fderiv ℝ θ x (e k) :=
  (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma gt_comm (h : IsSmoothGauge θ) (j k : Fin 2) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j) =
      fderiv ℝ (fun y => fderiv ℝ θ y (e j)) x (e k) :=
  fderiv_apply_comm (h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (e j) (e k)

lemma gaugeAux_F (Y : FEConfig) (h : IsSmoothGauge θ) :
    (fun x => (Y.da 0 1 x + fderiv ℝ (fun y => fderiv ℝ θ y (e 1)) x (e 0)) -
      (Y.da 1 0 x + fderiv ℝ (fun y => fderiv ℝ θ y (e 0)) x (e 1))) =
      fun x => Y.da 0 1 x - Y.da 1 0 x := by
  funext x
  rw [gt_comm h 0 1]
  ring

lemma gaugeAux_norm (_h : IsSmoothGauge θ) (φ : Plane → ℂ) (x : Plane) :
    ‖cphase θ x * φ x‖ = ‖φ x‖ := by rw [norm_mul, norm_cphase, one_mul]

lemma gaugeAux_G (Y : FEConfig) (h : IsSmoothGauge θ) :
    gaussTension (fun x => cphase θ x * Y.φ x)
      (fun x => (Y.da 0 1 x + fderiv ℝ (fun y => fderiv ℝ θ y (e 1)) x (e 0)) -
        (Y.da 1 0 x + fderiv ℝ (fun y => fderiv ℝ θ y (e 0)) x (e 1))) = Y.G := by
  rw [gaugeAux_F Y h]
  funext x
  simp only [gaussTension, FEConfig.G, FEConfig.F, gaugeAux_norm h]

private lemma gt_locInt {f : Plane → ℂ} (hf : LocallyIntegrable f) {c : Plane → ℂ}
    (hc : Continuous c) : LocallyIntegrable fun x => c x * f x := by
  rw [← locallyIntegrableOn_univ] at hf ⊢
  exact hf.continuousOn_mul hc.continuousOn isOpen_univ.isLocallyClosed

lemma hasWeakCovD_gauge (Y : FEConfig) (h : IsSmoothGauge θ) (j : Fin 2) :
    HasWeakCovD univ (conn fun k x => Y.a k x + fderiv ℝ θ x (e k)) (e j)
      (fun x => cphase θ x * Y.φ x) (fun x => cphase θ x * Y.Dφ j x) := by
  have hc : ∀ (a : Fin 2 → Plane → ℝ) x, conn a x (e j) = a j x := by
    intro a x
    simp only [conn, Fin.sum_univ_two, add_apply, smul_apply, PiLp.proj_apply, e,
      PiLp.single_apply]
    fin_cases j <;> simp
  obtain ⟨hA, hW⟩ := Y.weak_Dφ j
  have hφ : LocallyIntegrable Y.φ := locallyIntegrableOn_univ.1 hW.1
  have hA' : LocallyIntegrable fun x => (Y.a j x : ℂ) * Y.φ x := by
    have := locallyIntegrableOn_univ.1 hA
    simpa only [hc] using this
  have hp : Continuous (cphase θ) := (contDiff_cphase h.smooth).continuous
  have hd : Continuous fun x => ((fderiv ℝ θ x (e j) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (gaugeAux_contDiff_d h j).continuous
  have hint : LocallyIntegrable fun x =>
      ((Y.a j x + fderiv ℝ θ x (e j) : ℝ) : ℂ) * (cphase θ x * Y.φ x) := by
    have h1 := (gt_locInt hA' hp).add (gt_locInt hφ (hd.mul hp))
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add]
    ring
  refine ⟨?_, ?_⟩
  · simp only [hc]
    exact locallyIntegrableOn_univ.2 hint
  · have h1 := HasWeakDeriv.smul_smooth (𝕜 := ℂ) (F := ℂ) (h := hW) isOpen_univ
      (contDiff_cphase h.smooth).contDiffOn
    simp only [smul_eq_mul] at h1
    refine h1.congr_right MeasurableSet.univ fun x _ => ?_
    simp only [hc, fderiv_cphase h.smooth, Complex.ofReal_add]
    ring

/-- The configuration `(A_Y + ∇θ, e^{iθ} φ_Y)`. -/
@[expose] noncomputable def gaugeConfig (Y : FEConfig) (θ : Plane → ℝ) (h : IsSmoothGauge θ) :
    FEConfig where
  a k x := Y.a k x + fderiv ℝ θ x (e k)
  φ x := cphase θ x * Y.φ x
  da j k x := Y.da j k x + fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j)
  Dφ j x := cphase θ x * Y.Dφ j x
  dG := Y.dG
  weak_da j k := HasWeakDeriv.add (Y.weak_da j k) (hasWeakDeriv_of_contDiffOn isOpen_univ
    ((gaugeAux_contDiff_d h k).of_le (by exact_mod_cast le_top)).contDiffOn (e j))
  weak_Dφ := hasWeakCovD_gauge Y h
  weak_dG j := by
    rw [gaugeAux_G Y h]
    exact Y.weak_dG j
  memLp_a k := (Y.memLp_a k).add (h.memLp_d k)
  memLp_da j k := (Y.memLp_da j k).add (h.memLp_dd j k)
  memLp_Dφ j := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_cphase_mul h.smooth.continuous (Y.memLp_Dφ j).aestronglyMeasurable 2).le.trans_lt
      (Y.memLp_Dφ j).eLpNorm_lt_top)
  memLp_charge := by
    simp only [gaugeAux_norm h]
    exact Y.memLp_charge
  memLp_G := by
    rw [gaugeAux_G Y h]
    exact Y.memLp_G
  memLp_dG := Y.memLp_dG

private lemma gt_memLp_phi (Y : FEConfig) : AEStronglyMeasurable Y.φ volume := by
  obtain ⟨-, hW⟩ := Y.weak_Dφ 0
  exact (locallyIntegrableOn_univ.1 hW.1).aestronglyMeasurable

theorem gaugeConfig_F (Y : FEConfig) (h : IsSmoothGauge θ) : (gaugeConfig Y θ h).F = Y.F := by
  exact gaugeAux_F Y h

theorem gaugeConfig_G (Y : FEConfig) (h : IsSmoothGauge θ) : (gaugeConfig Y θ h).G = Y.G := by
  exact gaugeAux_G Y h

theorem gaugeConfig_higgsEnergy (Y : FEConfig) (h : IsSmoothGauge θ) (lam : ℝ) :
    (gaugeConfig Y θ h).higgsEnergy lam = Y.higgsEnergy lam := by
  have h1 : ∀ j, eLpNorm ((gaugeConfig Y θ h).Dφ j) 2 volume = eLpNorm (Y.Dφ j) 2 volume :=
    fun j => eLpNorm_cphase_mul h.smooth.continuous (Y.memLp_Dφ j).aestronglyMeasurable 2
  have h2 : (fun x => 1 - ‖(gaugeConfig Y θ h).φ x‖ ^ 2) = fun x => 1 - ‖Y.φ x‖ ^ 2 := by
    funext x
    change 1 - ‖cphase θ x * Y.φ x‖ ^ 2 = _
    rw [gaugeAux_norm h]
  unfold FEConfig.higgsEnergy
  simp only [h1, h2, gaugeConfig_F]

end Config

/-! ### The flow -/

/-- A function of `x`, as a function on heat-time × space. -/
@[expose] def lift (θ : Plane → ℝ) (z : HPlane) : ℝ := θ z.2

private lemma gt_contDiff_lift {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (lift θ) :=
  hθ.comp contDiff_snd

theorem fderiv_lift {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) (z v : HPlane) :
    fderiv ℝ (lift θ) z v = fderiv ℝ θ z.2 v.2 := by
  have h : HasFDerivAt (lift θ) ((fderiv ℝ θ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) z :=
    (hθ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  rw [h.fderiv]
  rfl

theorem gaugeA_lift_ex {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) (B : HConn) (z : HPlane)
    (k : Fin 2) : gaugeA (lift θ) B z (ex k) = B z (ex k) + fderiv ℝ θ z.2 (e k) := by
  rw [gaugeA, add_apply, fderiv_lift hθ]
  rfl

section Flow

variable {θ : Plane → ℝ} {T : ℝ} {B : HConn} {ψ : HPlane → ℂ}

private lemma gt_covD_gauge (hθ : ContDiff ℝ ∞ θ) {U : HPlane → ℂ} {z : HPlane}
    (hU : DifferentiableAt ℝ U z) (v : HPlane) :
    covD (gaugeA (lift θ) B) v (gaugeΦ (lift θ) U) z =
      cphase θ z.2 * covD B v U z := by
  have h := covD_gauge (A := B) hU
    ((gt_contDiff_lift hθ).differentiable (by simp) z) v
  rw [h, ← mul_assoc, cphase, ← Complex.exp_add]
  simp [lift]

/-- `𝐃_J` of the gauge transform is `e^{iθ} 𝐃_J`. -/
theorem iterCovD_gaugeA (hθ : ContDiff ℝ ∞ θ) (hB : ContDiffOn ℝ ∞ B (slab T))
    (hψ : ContDiffOn ℝ ∞ ψ (slab T)) (J : List (Fin 2)) :
    EqOn (iterCovD (gaugeA (lift θ) B) ex J (gaugeΦ (lift θ) ψ))
      (gaugeΦ (lift θ) (iterCovD B ex J ψ)) (slab T) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    have hd : DifferentiableAt ℝ (iterCovD B ex J ψ) z :=
      ((contDiffOn_iterCovD (isOpen_slab T) hB hψ ex J).contDiffAt
        ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)
    change covD (gaugeA (lift θ) B) (ex j) _ z = _
    rw [covD_congr (isOpen_slab T) ih (ex j) hz, gt_covD_gauge hθ hd]
    rfl

private lemma gt_covD_slab (hθ : ContDiff ℝ ∞ θ) (hψ : ContDiffOn ℝ ∞ ψ (slab T)) {z : HPlane}
    (hz : z ∈ slab T) (v : HPlane) :
    covD (gaugeA (lift θ) B) v (gaugeΦ (lift θ) ψ) z = cphase θ z.2 * covD B v ψ z :=
  gt_covD_gauge hθ ((hψ.contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)) v

private lemma gt_curv (hθ : ContDiff ℝ ∞ θ) (hB : ContDiffOn ℝ ∞ B (slab T)) (v w : HPlane) :
    EqOn (curv (gaugeA (lift θ) B) v w) (curv B v w) (slab T) := fun z hz =>
  (curv_gaugeA ((hB.contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp))
    ((gt_contDiff_lift hθ).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) v w).symm

theorem magField_gaugeA (hθ : ContDiff ℝ ∞ θ) (hB : ContDiffOn ℝ ∞ B (slab T)) :
    EqOn (magField (gaugeA (lift θ) B)) (magField B) (slab T) :=
  gt_curv hθ hB (ex 0) (ex 1)

theorem gaussField_gaugeA (hθ : ContDiff ℝ ∞ θ) (hB : ContDiffOn ℝ ∞ B (slab T)) :
    EqOn (gaussField (gaugeA (lift θ) B) (gaugeΦ (lift θ) ψ)) (gaussField B ψ) (slab T) := by
  intro z hz
  have h : ‖gaugeΦ (lift θ) ψ z‖ = ‖ψ z‖ := by
    rw [gaugeΦ, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [gaussField, gaussTension, magField_gaugeA hθ hB hz, h]

private lemma gt_eventually (hT : 0 < T) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 T :=
  Ioo_mem_nhdsGT hT

/-- The gauge transform of a caloric flow by a smooth `s`-independent gauge function is a caloric
flow. -/
theorem isCaloricFlow_gauge {Y : FEConfig} (hθ : IsSmoothGauge θ) (hT : 0 < T)
    (h : IsCaloricFlow T Y B ψ) :
    IsCaloricFlow T (gaugeConfig Y θ hθ) (gaugeA (lift θ) B) (gaugeΦ (lift θ) ψ) := by
  have hs := hθ.smooth
  have hB := h.ym.smooth
  have hψ := h.smooth
  have hslab := isOpen_slab T
  have hmem : ∀ {s : ℝ}, s ∈ Ioo 0 T → ∀ x : Plane, ((s, x) : HPlane) ∈ slab T := fun hs x =>
    mem_slab.2 hs
  refine
    { ym := ⟨?_, fun z hz j => ?_⟩
      caloric := fun z hz => ?_
      smooth := (contDiff_cphase hs |>.comp contDiff_snd).contDiffOn.mul hψ
      eq := fun z hz => ?_
      mag := ⟨?_, fun K hK => ?_⟩
      trace_a := fun k K hK => ?_
      trace_φ := fun K hK => ?_
      trace_Dφ := fun j K hK => ?_
      bound_Dφ := ?_ }
  · have e1 : gaugeA (lift θ) B = fun z => B z + fderiv ℝ (lift θ) z := rfl
    rw [e1]
    exact hB.add ((gt_contDiff_lift hs).fderiv_right (m := ∞) (by simp)).contDiffOn
  · rw [gt_curv hs hB es (ex j) hz, h.ym.eq z hz j]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [((gt_curv hs hB (ex l) (ex j)).eventuallyEq_of_mem (hslab.mem_nhds hz)).fderiv_eq]
  · rw [gaugeA, add_apply, h.caloric z hz, fderiv_lift hs]
    simp [es]
  · have hcov : ∀ j : Fin 2, covD (gaugeA (lift θ) B) (ex j)
        (covD (gaugeA (lift θ) B) (ex j) (gaugeΦ (lift θ) ψ)) z =
          cphase θ z.2 * covD B (ex j) (covD B (ex j) ψ) z := fun j =>
      iterCovD_gaugeA hs hB hψ [j, j] hz
    have h0 := h.eq z hz
    simp only [parOp, covLap, hcov, gt_covD_slab hs hψ hz, ← Finset.mul_sum] at h0 ⊢
    rw [← mul_sub, h0, mul_zero]
  · refine (h.mag.memLp).ae_eq ?_
    exact ae_restrict_of_forall_mem (measurableSet_slab T) fun z hz =>
      (magField_gaugeA hs hB hz).symm
  · rw [gaugeConfig_F]
    refine (h.mag.trace K hK).congr' ?_
    filter_upwards [gt_eventually hT] with s hsT
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [magField_gaugeA hs hB (hmem hsT x)]
  · refine (h.trace_a k K hK).congr fun s => eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [gaugeConfig, gaugeA_lift_ex hs]
    ring
  · refine (h.trace_φ K hK).congr' ?_
    filter_upwards [gt_eventually hT] with s hsT
    have hc : Continuous fun x : Plane => ψ (s, x) :=
      continuous_slice_of_continuousOn_slab hψ.continuousOn hsT
    have hm : AEStronglyMeasurable (fun x => ψ (s, x) - Y.φ x) (volume.restrict K) :=
      hc.aestronglyMeasurable.sub
        ((gt_memLp_phi Y).mono_measure Measure.restrict_le_self)
    refine eLpNorm_congr_norm_ae hm ?_ (Eventually.of_forall fun x => ?_)
    · refine ((contDiff_cphase hs).continuous.aestronglyMeasurable.mul hm).congr
        (Eventually.of_forall fun x => ?_)
      simp only [gaugeConfig, gaugeΦ, cphase, lift, Pi.mul_apply]
      ring
    · change ‖_‖ = ‖cphase θ x * ψ (s, x) - cphase θ x * Y.φ x‖
      rw [← mul_sub, gaugeAux_norm hθ (fun x => ψ (s, x) - Y.φ x)]
  · refine (h.trace_Dφ j K hK).congr' ?_
    filter_upwards [gt_eventually hT] with s hsT
    have hc : Continuous fun x : Plane => covD B (ex j) ψ (s, x) :=
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD hslab hB hψ ex [j]).continuousOn hsT
    have hm : AEStronglyMeasurable (fun x => covD B (ex j) ψ (s, x) - Y.Dφ j x)
        (volume.restrict K) :=
      hc.aestronglyMeasurable.sub
        ((Y.memLp_Dφ j).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    have e1 : (fun x => covD (gaugeA (lift θ) B) (ex j) (gaugeΦ (lift θ) ψ) (s, x) -
        (gaugeConfig Y θ hθ).Dφ j x) =
          fun x => cphase θ x * (covD B (ex j) ψ (s, x) - Y.Dφ j x) := by
      funext x
      rw [gt_covD_slab hs hψ (hmem hsT x), mul_sub]
      rfl
    rw [e1]
    refine eLpNorm_congr_norm_ae hm
      ((contDiff_cphase hs).continuous.aestronglyMeasurable.mul hm)
      (Eventually.of_forall fun x => ?_)
    rw [gaugeAux_norm hθ (fun x => covD B (ex j) ψ (s, x) - Y.Dφ j x)]
  · obtain ⟨M, hM, hb⟩ := h.bound_Dφ
    refine ⟨M, hM, fun s hsT j => le_of_eq_of_le ?_ (hb s hsT j)⟩
    have hc : Continuous fun x : Plane => covD B (ex j) ψ (s, x) :=
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD hslab hB hψ ex [j]).continuousOn hsT
    have e1 : (fun x => covD (gaugeA (lift θ) B) (ex j) (gaugeΦ (lift θ) ψ) (s, x)) =
        fun x => cphase θ x * covD B (ex j) ψ (s, x) := by
      funext x
      exact gt_covD_slab hs hψ (hmem hsT x) _
    rw [e1, eLpNorm_cphase_mul hs.continuous hc.aestronglyMeasurable]

/-- The gauge transform of an `𝔈`-caloric extension by a smooth gauge function is an `𝔈`-caloric
extension. -/
theorem isSmoothExt_gauge {lam S : ℝ} {Y : FEConfig} (hθ : IsSmoothGauge θ) (hS : 0 < S)
    (h : IsSmoothExt lam S Y B ψ) :
    IsSmoothExt lam S (gaugeConfig Y θ hθ) (gaugeA (lift θ) B) (gaugeΦ (lift θ) ψ) := by
  refine ⟨?_, ?_⟩
  · have h1 := h.mem
    unfold MemE at h1 ⊢
    rw [gaugeConfig_higgsEnergy]
    exact h1
  · obtain ⟨T, hT, hf⟩ := h.flow
    exact ⟨T, hT, isCaloricFlow_gauge hθ (hS.trans hT) hf⟩

end Flow

end Magnetic
