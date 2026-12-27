module

public import css_gwp.Caloric.Defs
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.GradientSmoothing.Tools
public import css_gwp.Caloric.GradientSmoothing.L2
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.ParabolicInterpolation
import css_gwp.Magnetic.MaximumPrinciple
import css_gwp.Magnetic.HeatPropagator
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.Heat.HeatOp

/-!
# Smoothing and Strichartz estimates for `𝐃φ` (Section 3.1)

For a solution of the covariant heat equation in caloric gauge on `(0, S) × ℝ²` with
`‖F₀‖₂ ≤ S^{-1/2}`:

* `covD_smoothing`: parabolic smoothing for `𝐃φ` in `L^p`, `2 ≤ p ≤ ∞`, with constants that do not
  depend on `p`;
* `covD_strichartz`: the parabolic Strichartz estimate for `𝐃φ`, `2 < p ≤ ∞`.

The `L²` bounds are in `css_gwp.Caloric.GradientSmoothing.L2`. The smoothing estimate follows from
them by parabolic interpolation. The Strichartz estimate follows from the parabolic maximum
principle and the Strichartz estimate for the linear heat equation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-! ### The weight `s^{1/2}` -/

private theorem iterCovD_sqrt_mul (hA : ContDiffOn ℝ ∞ A (slab S)) {W : HPlane → ℂ}
    (hW : ContDiffOn ℝ ∞ W (slab S)) (J : List (Fin 2)) :
    EqOn (iterCovD A ex J (fun z => (√z.1 : ℂ) * W z))
      (fun z => (√z.1 : ℂ) * iterCovD A ex J W z) (slab S) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    have hslab := isOpen_slab S
    have hzn := hslab.mem_nhds hz
    have hz1 : z.1 ≠ 0 := (mem_slab.1 hz).1.ne'
    have hd : HasFDerivAt (fun y : HPlane => √y.1)
        ((1 / (2 * √z.1)) • ContinuousLinearMap.fst ℝ ℝ Plane) z :=
      (Real.hasDerivAt_sqrt hz1).comp_hasFDerivAt z hasFDerivAt_fst
    have hW' : DifferentiableAt ℝ (iterCovD A ex J W) z :=
      ((contDiffOn_iterCovD hslab hA hW ex J).contDiffAt hzn).differentiableAt (by simp)
    change covD A (ex j) (iterCovD A ex J fun z => (√z.1 : ℂ) * W z) z = _
    rw [covD_congr_of_eventuallyEq (ih.eventuallyEq_of_mem hzn),
      covD_ofReal_mul hd.differentiableAt hW', hd.fderiv]
    simp [ex, iterCovD]

private theorem contDiffOn_sqrt_mul {W : HPlane → ℂ} (hW : ContDiffOn ℝ ∞ W (slab S)) :
    ContDiffOn ℝ ∞ (fun z => (√z.1 : ℂ) * W z) (slab S) := by
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_).mul hW
  exact contDiffOn_fst.sqrt fun z hz => (mem_slab.1 hz).1.ne'

private theorem parNorm_sqrt_mul (hA : ContDiffOn ℝ ∞ A (slab S)) {W : HPlane → ℂ}
    (hW : ContDiffOn ℝ ∞ W (slab S)) (α : ℝ) (m : ℕ) (p : ℝ≥0∞) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    parNorm A α m p (fun z => (√z.1 : ℂ) * W z) s = parNorm A (α + 1 / 2) m p W s := by
  have h : ∀ J : Fin m → Fin 2,
      eLpNorm (fun x => iterCovD A ex (List.ofFn J) (fun z => (√z.1 : ℂ) * W z) (s, x)) p volume =
        ENNReal.ofReal (√s) *
          eLpNorm (fun x => iterCovD A ex (List.ofFn J) W (s, x)) p volume := by
    intro J
    have h1 : (fun x => iterCovD A ex (List.ofFn J) (fun z => (√z.1 : ℂ) * W z) (s, x)) =
        (√s : ℂ) • fun x => iterCovD A ex (List.ofFn J) W (s, x) := by
      funext x
      exact iterCovD_sqrt_mul hA hW _ (mem_slab.2 hs)
    rw [h1, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : ENNReal.ofReal (s ^ (α + 1 / 2 + (m : ℝ) / 2)) =
      ENNReal.ofReal (s ^ (α + (m : ℝ) / 2)) * ENNReal.ofReal (√s) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_add hs.1]
    ring_nf
  unfold parNorm
  rw [Finset.sum_congr rfl fun J _ => h J, ← Finset.mul_sum, h2, mul_assoc]

private theorem aesm_parNorm (hA : ContDiffOn ℝ ∞ A (slab S)) {U : HPlane → ℂ}
    (hU : ContDiffOn ℝ ∞ U (slab S)) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    AEStronglyMeasurable (parNorm A α n p U) (heatMeasure (Ioo 0 S)) :=
  ((aemeasurable_parNorm hA hU α n p).mono_ac
    (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable

private theorem scaleNorm_two_sum_le {ι : Type*} [Fintype ι] {I : Set ℝ} {f : ι → ℝ → ℝ≥0∞} :
    scaleNorm I 2 (fun s => ∑ i, f i s) ≤ ∑ i, scaleNorm I 2 (f i) := by
  have h : (fun s => ∑ i, f i s) = ∑ i, f i := by
    funext s
    simp
  rw [scaleNorm, h]
  exact eLpNorm_sum_le one_le_two

/-! ### Smoothing -/

/-- **Parabolic smoothing for `𝐃φ`**, `2 ≤ p ≤ ∞` (`eq:Dphi-sobolev`):
`‖s^{1/2-1/p}(s^{1/2}𝐃)^{(n)}𝐃φ‖_{L^∞_s L^p_x}` and
`‖s^{1/2-1/p}(s^{1/2}𝐃)^{(n+1)}𝐃φ‖_{L²_{ds/s} L^p_x}` are bounded by `‖𝐃φ̄‖₂`. -/
theorem covD_smoothing (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ)
    (φ : HPlane → ℂ) (p : ℝ≥0∞), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → 2 ≤ p →
    supNorm (Ioo 0 S) (parNorm A (-(p⁻¹).toReal) (n + 1) p φ) +
        scaleNorm (Ioo 0 S) 2 (parNorm A (-(p⁻¹).toReal) (n + 2) p φ) ≤
      C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  choose C2 hC2 using covD_smoothing_two
  obtain ⟨CI, hCI⟩ := parabolic_interpolation_sup
  obtain ⟨CL, hCL⟩ := parabolic_interpolation
  set Km : ℝ≥0 := ∑ m ∈ Finset.range (n + 3), C2 m with hKm
  refine ⟨2 * (CI * Km) + 4 * (CL * Km), fun S X A φ p hS h hF hp => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hslab := isOpen_slab S
  have hA := h.ym.smooth
  have hU : ∀ j : Fin 2, ContDiffOn ℝ ∞ (covD A (ex j) φ) (slab S) := fun j =>
    contDiffOn_covD hslab hA h.smooth (ex j)
  have hKle : ∀ m ∈ Finset.range (n + 3), (C2 m : ℝ≥0∞) * D ≤ Km * D := fun m hm =>
    mul_le_mul_left (ENNReal.coe_le_coe.2
      (Finset.single_le_sum (f := C2) (fun _ _ => zero_le) hm)) _
  set a : ℝ := (p⁻¹).toReal with ha
  have he : -a + 1 / 2 = 1 / 2 - a := by ring
  have hsup : supNorm (Ioo 0 S) (parNorm A (-a) (n + 1) p φ) ≤ (2 * (CI * Km) : ℝ≥0) * D := by
    have h1 : ∀ j : Fin 2,
        supNorm (Ioo 0 S) (parNorm A (1 / 2 - a) n p (covD A (ex j) φ)) ≤ CI * (Km * D) := by
      intro j
      exact hCI S A (covD A (ex j) φ) n p (Km * D) hA (hU j) hp fun m hm =>
        have hm' : m ∈ Finset.range (n + 3) := Finset.mem_range.2 (by omega)
        ((hC2 m S X A φ hS h hF j).1).trans (hKle m hm')
    refine iSup₂_le fun s hs => ?_
    rw [parNorm_succ_eq_sum_covD, he]
    refine (Finset.sum_le_sum fun j _ => (le_supNorm hs).trans (h1 j)).trans_eq ?_
    rw [Fin.sum_univ_two, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  have hL2 : scaleNorm (Ioo 0 S) 2 (parNorm A (-a) (n + 2) p φ) ≤ (4 * (CL * Km) : ℝ≥0) * D := by
    set W : Fin 2 → Fin 2 → HPlane → ℂ := fun j i => covD A (ex i) (covD A (ex j) φ) with hW
    have hWs : ∀ j i, ContDiffOn ℝ ∞ (W j i) (slab S) := fun j i =>
      contDiffOn_covD hslab hA (hU j) (ex i)
    set V : Fin 2 → Fin 2 → HPlane → ℂ := fun j i z => (√z.1 : ℂ) * W j i z with hV
    have hVs : ∀ j i, ContDiffOn ℝ ∞ (V j i) (slab S) := fun j i => contDiffOn_sqrt_mul (hWs j i)
    have h1 : ∀ j i, scaleNorm (Ioo 0 S) 2 (parNorm A (1 / 2 - a) n p (V j i)) ≤
        CL * (Km * D) := by
      intro j i
      refine hCL S A (V j i) n p 2 (Km * D) hA (hVs j i) hp le_rfl fun m hm => ?_
      have hm' : m ∈ Finset.range (n + 3) := Finset.mem_range.2 (by omega)
      refine le_trans ?_ (((hC2 m S X A φ hS h hF j).2).trans (hKle m hm'))
      refine eLpNorm_mono_eNorm_ae (aesm_parNorm hA (hVs j i) 0 m 2) ?_
      rw [ae_heatMeasure_iff measurableSet_Ioo (fun s hs => hs.1)]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      rw [eNorm_eq_self, eNorm_eq_self, parNorm_sqrt_mul hA (hWs j i) 0 m 2 hs,
        parNorm_succ_eq_sum_covD]
      exact Finset.single_le_sum
        (f := fun i => parNorm A (0 + 1 / 2) m 2 (covD A (ex i) (covD A (ex j) φ)) s)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    have h2 : scaleNorm (Ioo 0 S) 2 (parNorm A (-a) (n + 2) p φ) =
        scaleNorm (Ioo 0 S) 2 (fun s => ∑ j, ∑ i, parNorm A (1 / 2 - a) n p (V j i) s) := by
      refine eLpNorm_congr_ae ?_
      refine (ae_heatMeasure_iff measurableSet_Ioo (fun s hs => hs.1)).2 ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      rw [parNorm_succ_eq_sum_covD]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [parNorm_succ_eq_sum_covD, he]
      exact Finset.sum_congr rfl fun i _ => (parNorm_sqrt_mul hA (hWs j i) _ n p hs).symm
    rw [h2]
    refine scaleNorm_two_sum_le.trans ?_
    refine (Finset.sum_le_sum fun j _ => scaleNorm_two_sum_le.trans
      (Finset.sum_le_sum fun i _ => h1 j i)).trans_eq ?_
    simp only [Fin.sum_univ_two, ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  refine (add_le_add hsup hL2).trans_eq ?_
  rw [ENNReal.coe_add, add_mul]

/-! ### Strichartz -/

private theorem hasTrace_one_of_two {U : HPlane → ℂ} {U₀ : Plane → ℂ}
    (hU : ContinuousOn U (slab S)) (hS : 0 < S) (hU₀ : AEStronglyMeasurable U₀ volume)
    (h : HasTrace 2 U U₀) : HasTrace 1 U U₀ := by
  intro K hK
  set c : ℝ≥0∞ := (volume.restrict K) univ ^
    (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hc
  have hct : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have h1 := ENNReal.Tendsto.mul_const (h K hK) (Or.inr hct)
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
    ((continuous_slice_of_continuousOn_slab hU hs).aestronglyMeasurable.sub hU₀).restrict

/-- The Duhamel term of the maximum principle, in `L^p`. -/
private theorem eLpNorm_duhamel_le {N : HPlane → ℂ} (hN : ContinuousOn N (slab S))
    {p : ℝ≥0∞} (hp : 2 ≤ p) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (hN2 : ∀ r ∈ Ioo 0 s, eLpNorm (fun y => N (r, y)) 2 volume ≠ ⊤) {f : Plane → ℝ}
    (hf : MemLp f p volume)
    (hfle : ∀ x, ‖f x‖ₑ ≤ ∫⁻ r in Ioo 0 s, heatL (s - r) (fun y => ‖N (r, y)‖ₑ) x) :
    eLpNorm f p volume ≤ ∫⁻ r in Ioo 0 s,
      ENNReal.ofReal ((s - r) ^ (-(1 / 2 - (p⁻¹).toReal))) *
        eLpNorm (fun y => N (r, y)) 2 volume := by
  have hr : ∀ r ∈ Ioo 0 s, r ∈ Ioo 0 S := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
  have hNm : ∀ r ∈ Ioo 0 s, AEStronglyMeasurable (fun y => N (r, y)) volume := fun r h =>
    (continuous_slice_of_continuousOn_slab hN (hr r h)).aestronglyMeasurable
  have hfin : ∀ r ∈ Ioo 0 s, ∀ x, heatL (s - r) (fun y => ‖N (r, y)‖ₑ) x ≠ ⊤ := by
    intro r h x
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hN2 r h))
      (Heat.heatL_enorm_le_eLpNorm (sub_pos.2 h.2) one_le_two (hNm r h) x)
  set W : ℝ → Plane → ℝ := fun r x => (heatL (s - r) (fun y => ‖N (r, y)‖ₑ) x).toReal with hW
  have hWe : ∀ r ∈ Ioo 0 s, ∀ x, ‖W r x‖ₑ = heatL (s - r) (fun y => ‖N (r, y)‖ₑ) x := by
    intro r h x
    rw [hW, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin r h x)]
  have hWm : ∀ r ∈ Ioo 0 s, AEStronglyMeasurable (W r) volume := fun r h =>
    (Heat.aemeasurable_heatL (s - r) (hNm r h).eNorm).ennreal_toReal.aestronglyMeasurable
  have hslice : ∀ r ∈ Ioo 0 s, eLpNorm (W r) p volume ≤
      ENNReal.ofReal ((s - r) ^ (-(1 / 2 - (p⁻¹).toReal))) *
        eLpNorm (fun y => N (r, y)) 2 volume := by
    intro r h
    have := Heat.eLpNorm_le_of_enorm_le_heatL (h := W r) (hWm r h) (hNm r h) (sub_pos.2 h.2)
      one_le_two hp ENNReal.one_ne_top (fun x => by rw [one_mul, hWe r h x])
    rwa [one_mul, show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp] at this
  by_cases hpt : p = ⊤
  · subst hpt
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => (hfle x).trans ?_)
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r h => ?_)
    have h1 := Heat.heatL_enorm_le_eLpNorm (sub_pos.2 h.2) one_le_two (hNm r h) x
    rwa [show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp,
      show (1 / 2 : ℝ) = 1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal by simp] at h1
  have hmeas : AEMeasurable (fun q : ℝ × Plane => ‖W q.1 q.2‖ₑ)
      ((volume.restrict (Ioo 0 s)).prod volume) := by
    classical
    set M : HPlane → ℂ := (slab S).indicator N with hM
    have hMm : Measurable M := by
      have := hN.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) (measurableSet_slab S)
      rw [show (fun _ : HPlane => (0 : ℂ)) = 0 from rfl, piecewise_eq_indicator] at this
      exact this
    have hG : Measurable (fun q : ℝ × Plane =>
        ∫⁻ y, ENNReal.ofReal (heatKernel (s - q.1) (q.2 - y)) * ‖M (q.1, y)‖ₑ) := by
      refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × Plane) × Plane =>
        ENNReal.ofReal (heatKernel (s - w.1.1) (w.1.2 - w.2)) * ‖M (w.1.1, w.2)‖ₑ) ?_
      refine Measurable.mul ?_ (hMm.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)).eNorm
      unfold heatKernel
      fun_prop
    refine hG.aemeasurable.congr ?_
    have : ∀ᵐ q ∂(volume.restrict (Ioo 0 s)).prod (volume : Measure Plane), q.1 ∈ Ioo 0 s :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [this] with q hq
    rw [hWe q.1 hq q.2]
    refine lintegral_congr fun y => ?_
    have hmem : ((q.1, y) : HPlane) ∈ slab S := mem_slab.2 (hr _ hq)
    simp only [hM, indicator_of_mem hmem]
  have h2 : 1 < p := lt_of_lt_of_le ENNReal.one_lt_two hp
  refine (Heat.eLpNorm_le_lintegral_eLpNorm (ν := volume.restrict (Ioo 0 s)) h2 hpt hf hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioo hWm) (Eventually.of_forall fun x => ?_)).trans
    (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hslice))
  refine (hfle x).trans_eq ?_
  exact (setLIntegral_congr_fun measurableSet_Ioo fun r h => hWe r h x).symm

/-- **Parabolic Strichartz estimate for `𝐃φ`**, `2 < p ≤ ∞` (`eq:Dphi-strichartz-heat`):
`‖s^{1/2-1/p}𝐃φ‖_{L²_{ds/s} L^p_x} ≤ C_p ‖𝐃φ̄‖₂`. -/
theorem covD_strichartz {p : ℝ≥0∞} (hp : 2 < p) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    scaleNorm (Ioo 0 S) 2 (parNorm A (-(p⁻¹).toReal) 1 p φ) ≤
      C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨CH, hCH⟩ := heat_strichartz 0 hp.le (fun h => hp.ne' h.1)
  obtain ⟨CN, hCN⟩ := eLpNorm_parOp_covD_le
  obtain ⟨CS, hCS⟩ := covD_smoothing 0
  refine ⟨CH + 16 * CN, fun S X A φ hS h hF => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set M := eLpNorm X.F 2 volume with hMdef
  set a : ℝ := (p⁻¹).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha2 : a ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤) (ENNReal.inv_le_inv.2 hp.le)
    simpa [ha] using this
  have hslab := isOpen_slab S
  have hA := h.ym.smooth
  have hU : ∀ j : Fin 2, ContDiffOn ℝ ∞ (covD A (ex j) φ) (slab S) := fun j =>
    contDiffOn_covD hslab hA h.smooth (ex j)
  have hDt : D ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => (X.memLp_Dφ j).eLpNorm_ne_top
  have hMt : M ≠ ⊤ := (hF.trans_lt ENNReal.ofReal_lt_top).ne
  have hMS : M * ENNReal.ofReal (√S) ≤ 1 := by
    refine (mul_le_mul_left hF _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_add hS,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  set B : ℝ≥0∞ := CN * M * D with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hMt) hDt
  set u : Fin 2 → Plane → ℂ := fun j x => ((‖X.Dφ j x‖ : ℝ) : ℂ) with hu
  have hu2 : ∀ j, MemLp (u j) 2 volume := fun j => (X.memLp_Dφ j).norm.ofReal
  have hunorm : ∀ j, eLpNorm (u j) 2 volume = eLpNorm (X.Dφ j) 2 volume := fun j =>
    eLpNorm_congr_norm_ae (hu2 j).aestronglyMeasurable (X.memLp_Dφ j).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [hu])
  set Φ : Fin 2 → ℝ → ℝ≥0∞ := fun j s =>
    ENNReal.ofReal (s ^ (1 / 2 - a + ((0 : ℕ) : ℝ) / 2)) * gradNorm 0 p (heat s (u j)) with hΦ
  have hgrad : ∀ (j : Fin 2) (s : ℝ),
      gradNorm 0 p (heat s (u j)) = eLpNorm (heat s (u j)) p volume := by
    intro j s
    simp [gradNorm]
  set E : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (√s) with hE
  -- the pointwise bound in heat-time
  have key : ∀ s ∈ Ioo 0 S, ∀ j : Fin 2,
      ENNReal.ofReal (s ^ (1 / 2 - a)) * eLpNorm (fun x => covD A (ex j) φ (s, x)) p volume ≤
        Φ j s + 8 * B * E s := by
    intro s hs j
    have hs0 := hs.1
    set N := parOp A (covD A (ex j) φ) with hNdef
    have hNc : ContinuousOn N (slab S) := (contDiffOn_parOp hslab hA (hU j)).continuousOn
    have hN2 : ∀ r ∈ Ioo 0 s, eLpNorm (fun y => N (r, y)) 2 volume ≤
        B * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := fun r hr =>
      hCN S X A φ hS h hF r ⟨hr.1, hr.2.trans hs.2⟩ j
    have hUm : AEStronglyMeasurable (fun x => covD A (ex j) φ (s, x)) volume :=
      (continuous_slice_of_continuousOn_slab (hU j).continuousOn hs).aestronglyMeasurable
    have hUp : MemLp (fun x => covD A (ex j) φ (s, x)) p volume := by
      have h1 := (le_self_add.trans (hCS S X A φ p hS h hF hp.le))
      have h2 : ENNReal.ofReal (s ^ (1 / 2 - a)) *
          eLpNorm (fun x => covD A (ex j) φ (s, x)) p volume ≤
            parNorm A (-a) (0 + 1) p φ s := by
        rw [parNorm_succ_eq_sum_covD, show -a + 1 / 2 = 1 / 2 - a by ring]
        refine le_of_eq_of_le (parNorm_order_zero A _ p _ s).symm ?_
        exact Finset.single_le_sum (f := fun i => parNorm A (1 / 2 - a) 0 p (covD A (ex i) φ) s)
          (fun _ _ => zero_le) (Finset.mem_univ j)
      have h3 := (h2.trans (le_supNorm hs)).trans h1
      refine (memLp_iff_eLpNorm_of_ne_zero (lt_trans two_pos hp).ne').2
        (lt_top_iff_ne_top.2 fun htop => ?_)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs0 _)).ne'] at h3
      exact (ENNReal.mul_ne_top ENNReal.coe_ne_top hDt) (top_le_iff.1 h3)
    have hDm : AEStronglyMeasurable (fun y => ‖X.Dφ j y‖ₑ) volume :=
      (X.memLp_Dφ j).aestronglyMeasurable.eNorm.aestronglyMeasurable
    have hadm : Heat.HeatAdm (u j) := Heat.heatAdm_of_memLp one_le_two (hu2 j)
    have hheatc : Continuous (heat s (u j)) := Heat.continuous_heat hadm hs0
    have hlin : ∀ x, heatL s (fun y => ‖X.Dφ j y‖ₑ) x = ‖heat s (u j) x‖ₑ := by
      intro x
      set g : Plane → ℝ := fun y => heatKernel s (x - y) * ‖X.Dφ j y‖ with hg
      have hg0 : ∀ y, 0 ≤ g y := fun y =>
        mul_nonneg (Heat.heatKernel_nonneg hs0.le _) (norm_nonneg _)
      have hge : ∀ y, ENNReal.ofReal (heatKernel s (x - y)) * ‖X.Dφ j y‖ₑ =
          ENNReal.ofReal (g y) := fun y => by
        rw [hg]
        dsimp only
        rw [ENNReal.ofReal_mul (Heat.heatKernel_nonneg hs0.le _), ofReal_norm]
      have hfinite : heatL s (fun y => ‖X.Dφ j y‖ₑ) x ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (X.memLp_Dφ j).eLpNorm_ne_top) (Heat.heatL_enorm_le_eLpNorm hs0 one_le_two
            (X.memLp_Dφ j).aestronglyMeasurable x)
      have hgm : AEStronglyMeasurable g volume :=
        ((Heat.continuous_heatKernel s).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (X.memLp_Dφ j).aestronglyMeasurable.norm
      have hgi : Integrable g volume := by
        refine (lintegral_ofReal_ne_top_iff_integrable hgm (Eventually.of_forall hg0)).1 ?_
        rwa [← lintegral_congr hge]
      have h1 : heat s (u j) x = ((∫ y, g y : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [hu, hg, Complex.real_smul]
      rw [h1, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg hg0),
        ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
      exact lintegral_congr hge
    have hmax : ∀ x, ‖covD A (ex j) φ (s, x)‖ₑ ≤ ‖heat s (u j) x‖ₑ +
        ∫⁻ r in Ioo 0 s, heatL (s - r) (fun y => ‖N (r, y)‖ₑ) x := by
      intro x
      rw [← hlin]
      exact parabolic_maximum_principle (contDiffOn_infty.1 hA 1)
        (contDiffOn_infty.1 (hU j) 2) (h.expGrowth_covD j)
        (hasTrace_one_of_two (hU j).continuousOn hS (X.memLp_Dφ j).aestronglyMeasurable
          (h.trace_Dφ j)) hs x
    set f : Plane → ℝ := fun x => max (‖covD A (ex j) φ (s, x)‖ - ‖heat s (u j) x‖) 0 with hf
    have hfm : AEStronglyMeasurable f volume :=
      ((hUm.norm.aemeasurable.sub hheatc.norm.aemeasurable).max
        aemeasurable_const).aestronglyMeasurable
    have hfp : MemLp f p volume := by
      refine hUp.mono hfm (Eventually.of_forall fun x => ?_)
      rw [hf]
      dsimp only
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (norm_nonneg _)) (norm_nonneg _)
    have hfle : ∀ x, ‖f x‖ₑ ≤
        ∫⁻ r in Ioo 0 s, heatL (s - r) (fun y => ‖N (r, y)‖ₑ) x := by
      intro x
      have h1 : ‖f x‖ₑ = ‖covD A (ex j) φ (s, x)‖ₑ - ‖heat s (u j) x‖ₑ := by
        rw [Real.eNorm_eq_ofReal (le_max_right _ _), ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_sub _ (norm_nonneg _)]
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      rw [h1]
      exact tsub_le_iff_left.2 (hmax x)
    have hfb : eLpNorm f p volume ≤ B * ENNReal.ofReal (8 * s ^ a) := by
      refine (eLpNorm_duhamel_le hNc hp.le hs (fun r hr => ne_top_of_le_ne_top
        (ENNReal.mul_ne_top hBt ENNReal.ofReal_ne_top) (hN2 r hr)) hfp hfle).trans ?_
      have h1 := lintegral_Ioo_beta_le (s := s) (a := 1 / 2 - a) hs0 (by linarith) (by linarith)
      rw [show 1 / 2 - (1 / 2 - a) = a by ring] at h1
      refine le_trans ?_ (mul_le_mul_right h1 B)
      rw [← lintegral_const_mul' _ _ hBt]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)
      refine (mul_le_mul_right (hN2 r hr) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.2 hr.2).le _), ← ha]
      ring
    have htri : eLpNorm (fun x => covD A (ex j) φ (s, x)) p volume ≤
        eLpNorm (heat s (u j)) p volume + eLpNorm f p volume := by
      have h1 : eLpNorm (fun x => covD A (ex j) φ (s, x)) p volume ≤
          eLpNorm ((fun x => ‖heat s (u j) x‖) + f) p volume := by
        refine eLpNorm_mono_real hUm fun x => ?_
        have := le_max_left (‖covD A (ex j) φ (s, x)‖ - ‖heat s (u j) x‖) 0
        simp only [Pi.add_apply, hf]
        linarith
      refine h1.trans ((eLpNorm_add_le (le_trans one_le_two hp.le)).trans_eq ?_)
      rw [eLpNorm_norm _ hheatc.aestronglyMeasurable]
    have h2 : ENNReal.ofReal (s ^ (1 / 2 - a)) * ENNReal.ofReal (8 * s ^ a) = 8 * E s := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← ENNReal.ofReal_ofNat 8, hE]
      dsimp only
      rw [← ENNReal.ofReal_mul (by norm_num), Real.sqrt_eq_rpow, mul_left_comm,
        ← Real.rpow_add hs0, show 1 / 2 - a + a = 1 / 2 by ring]
    refine (mul_le_mul_right (htri.trans (add_le_add_right hfb _)) _).trans_eq ?_
    rw [mul_add]
    congr 1
    · rw [hΦ]
      dsimp only
      rw [hgrad, show 1 / 2 - a + ((0 : ℕ) : ℝ) / 2 = 1 / 2 - a by simp]
    · rw [mul_left_comm, h2]
      ring
  have hsum : ∀ s ∈ Ioo 0 S,
      parNorm A (-a) (0 + 1) p φ s ≤ ∑ j, (Φ j s + 8 * B * E s) := by
    intro s hs
    rw [parNorm_succ_eq_sum_covD]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [parNorm_order_zero, show -a + 1 / 2 = 1 / 2 - a by ring]
    exact key s hs j
  have hEm : AEStronglyMeasurable E (heatMeasure (Ioo 0 S)) :=
    ((show AEMeasurable E (volume.restrict (Ioo 0 S)) by fun_prop).mono_ac
      (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable
  have hΦm : ∀ j, AEStronglyMeasurable (Φ j) (heatMeasure (Ioo 0 S)) := by
    intro j
    have hadm : Heat.HeatAdm (u j) := Heat.heatAdm_of_memLp one_le_two (hu2 j)
    have hc : ContinuousOn (fun z : HPlane => heat z.1 (u j) z.2) (slab S) :=
      (Heat.contDiffOn_heat hadm).continuousOn.mono
        (prod_mono (fun _ hs => hs.1) Subset.rfl)
    have hm : AEMeasurable (Φ j) (volume.restrict (Ioo 0 S)) := by
      refine AEMeasurable.mul (by fun_prop) ?_
      simp only [hgrad]
      exact aemeasurable_sliceNorm hc p
    exact (hm.mono_ac (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable
  have hΦb : ∀ j, scaleNorm (Ioo 0 S) 2 (Φ j) ≤ CH * eLpNorm (X.Dφ j) 2 volume := by
    intro j
    rw [← hunorm]
    refine le_trans (eLpNorm_mono_measure _ ?_) (hCH (u j) (hu2 j))
    refine Measure.le_iff.2 fun t ht => ?_
    rw [heatMeasure, heatMeasure, withDensity_apply _ ht, withDensity_apply _ ht]
    exact lintegral_mono' (Measure.restrict_mono le_rfl
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) le_rfl
  have hEb : scaleNorm (Ioo 0 S) 2 (fun s => 8 * B * E s) ≤ 8 * B * ENNReal.ofReal (√S) := by
    have h8 : (8 : ℝ≥0∞) * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hBt
    have h1 : scaleNorm (Ioo 0 S) 2 (fun s => 8 * B * E s) ≤
        (8 * B).toNNReal • scaleNorm (Ioo 0 S) 2 E := by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' ((show AEMeasurable (fun s => 8 * B * E s) (heatMeasure (Ioo 0 S)) from
        hEm.aemeasurable.const_mul _).aestronglyMeasurable)
        (Eventually.of_forall fun s => ?_) 2
      rw [eNorm_eq_self, eNorm_eq_self, ENNReal.coe_toNNReal h8]
    refine h1.trans_eq ?_
    rw [ENNReal.smul_def, ENNReal.coe_toNNReal h8, smul_eq_mul, hE, scaleNorm_two_sqrt hS.le]
  have hb : ∀ j, scaleNorm (Ioo 0 S) 2 (fun s => Φ j s + 8 * B * E s) ≤
      CH * eLpNorm (X.Dφ j) 2 volume + 8 * CN * D := by
    intro j
    refine (eLpNorm_add_le (f := Φ j) (g := fun s => 8 * B * E s) one_le_two).trans
      (add_le_add (hΦb j) (hEb.trans ?_))
    calc 8 * B * ENNReal.ofReal (√S) = 8 * CN * D * (M * ENNReal.ofReal (√S)) := by
          rw [hB]; ring
      _ ≤ 8 * CN * D * 1 := mul_le_mul_right hMS _
      _ = _ := mul_one _
  have hmono : scaleNorm (Ioo 0 S) 2 (parNorm A (-a) (0 + 1) p φ) ≤
      scaleNorm (Ioo 0 S) 2 (fun s => ∑ j, (Φ j s + 8 * B * E s)) := by
    refine eLpNorm_mono_eNorm_ae (aesm_parNorm hA h.smooth _ _ _) ?_
    rw [ae_heatMeasure_iff measurableSet_Ioo (fun s hs => hs.1)]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    rw [eNorm_eq_self, eNorm_eq_self]
    exact hsum s hs
  refine hmono.trans (scaleNorm_two_sum_le.trans ((Finset.sum_le_sum fun j _ => hb j).trans_eq ?_))
  simp only [Fin.sum_univ_two, hD, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

end Magnetic
