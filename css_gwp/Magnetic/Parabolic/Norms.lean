module

public import css_gwp.Magnetic.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measurability and elementary properties of the parabolic norms

* the slab `(0, S) × ℝ²` is open and measurable, and its measure is a product;
* `s ↦ ‖f(s)‖_{L^p_x}` is measurable on `(0, S)` if `f` is continuous on the slab
  (`aemeasurable_sliceNorm`), hence so are `parNorm`, `parNormDiff` for smooth data;
* `scaleNorm I 1 g = ∫_I g ds/s`, `scaleNorm I 2 g = (∫_I g² ds/s)^{1/2}`, Cauchy–Schwarz,
  monotonicity and the triangle inequality in `L^q_{ds/s}(I)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-! ### The slab -/

/-- The slab `(0, S) × ℝ²` is open. -/
theorem isOpen_slab (S : ℝ) : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ

/-- The slab `(0, S) × ℝ²` is measurable. -/
theorem measurableSet_slab (S : ℝ) : MeasurableSet (slab S) := (isOpen_slab S).measurableSet

theorem mem_slab {S : ℝ} {z : HPlane} : z ∈ slab S ↔ z.1 ∈ Ioo 0 S := by simp [slab]

/-- Lebesgue measure on the slab is the product of the Lebesgue measures. -/
theorem volume_restrict_slab (S : ℝ) :
    (volume : Measure HPlane).restrict (slab S) =
      ((volume : Measure ℝ).restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
  rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

variable {F : Type*} [NormedAddCommGroup F]

/-- A function which is continuous on the slab is a.e. strongly measurable there. -/
theorem aestronglyMeasurable_of_continuousOn_slab {S : ℝ} {f : HPlane → F}
    (hf : ContinuousOn f (slab S)) : AEStronglyMeasurable f (volume.restrict (slab S)) :=
  hf.aestronglyMeasurable (measurableSet_slab S)

/-- The slices of a function which is continuous on the slab are continuous. -/
theorem continuous_slice_of_continuousOn_slab {S : ℝ} {f : HPlane → F}
    (hf : ContinuousOn f (slab S)) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    Continuous fun x : Plane => f (s, x) :=
  hf.comp_continuous (Continuous.prodMk_right s) fun _ => mem_slab.2 hs

/-! ### Slice norms -/

/-- `‖f‖²_{L²} = ∫ |f|²`. -/
theorem eLpNorm_two_sq {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {f : α → F}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simpa using h

/-- The `L^∞` norm of a continuous function on `ℝ²` is a pointwise bound. -/
theorem eNorm_le_eLpNorm_top_of_continuous {g : Plane → F} (hg : Continuous g) (x : Plane) :
    ‖g x‖ₑ ≤ eLpNorm g ⊤ volume := by
  by_contra hx
  rw [not_le, eLpNorm_exponent_top hg.aestronglyMeasurable] at hx
  have hopen : IsOpen {y | eLpNormEssSup g volume < ‖g y‖ₑ} :=
    isOpen_lt continuous_const hg.eNorm
  have h0 : volume {y | eLpNormEssSup g volume < ‖g y‖ₑ} = 0 := by
    have h := ae_le_eLpNormEssSup (f := g) (μ := (volume : Measure Plane))
    rw [ae_iff] at h
    simpa only [not_le] using h
  rw [hopen.measure_eq_zero_iff (volume : Measure Plane)] at h0
  exact (h0 ▸ hx : x ∈ (∅ : Set Plane))

/-- The `L^∞` norm of a continuous function on `ℝ²` is the supremum over a dense sequence. -/
theorem eLpNorm_top_eq_iSup_denseSeq {g : Plane → F} (hg : Continuous g) :
    eLpNorm g ⊤ volume = ⨆ n, ‖g (TopologicalSpace.denseSeq Plane n)‖ₑ := by
  refine le_antisymm ?_ (iSup_le fun n => eNorm_le_eLpNorm_top_of_continuous hg _)
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
  have hcl : IsClosed {y | ‖g y‖ₑ ≤ ⨆ n, ‖g (TopologicalSpace.denseSeq Plane n)‖ₑ} :=
    isClosed_le hg.eNorm continuous_const
  have hsub : closure (range (TopologicalSpace.denseSeq Plane)) ⊆
      {y | ‖g y‖ₑ ≤ ⨆ n, ‖g (TopologicalSpace.denseSeq Plane n)‖ₑ} := by
    refine hcl.closure_subset_iff.2 ?_
    rintro _ ⟨n, rfl⟩
    exact le_iSup (fun n => ‖g (TopologicalSpace.denseSeq Plane n)‖ₑ) n
  rw [(TopologicalSpace.denseRange_denseSeq Plane).closure_range] at hsub
  exact hsub (mem_univ x)

/-- `s ↦ ‖f(s)‖_{L^p_x}` is measurable on `(0, S)` if `f` is continuous on `(0, S) × ℝ²`, for
every `0 ≤ p ≤ ∞`. -/
theorem aemeasurable_sliceNorm {S : ℝ} {f : HPlane → F} (hf : ContinuousOn f (slab S))
    (p : ℝ≥0∞) : AEMeasurable (fun s => eLpNorm (fun x => f (s, x)) p (volume : Measure Plane))
      (volume.restrict (Ioo 0 S)) := by
  have hae : ∀ {g h : ℝ → ℝ≥0∞}, (∀ s ∈ Ioo 0 S, h s = g s) →
      AEMeasurable h (volume.restrict (Ioo 0 S)) → AEMeasurable g (volume.restrict (Ioo 0 S)) :=
    fun hgh hm => hm.congr (ae_restrict_of_forall_mem measurableSet_Ioo hgh)
  rcases eq_or_ne p 0 with rfl | hp0
  · refine hae (h := fun _ => 0) (fun s hs => ?_) aemeasurable_const
    simp [eLpNorm, (continuous_slice_of_continuousOn_slab hf hs).aestronglyMeasurable]
  rcases eq_or_ne p ⊤ with rfl | hpt
  · refine hae (h := fun s => ⨆ n, ‖f (s, TopologicalSpace.denseSeq Plane n)‖ₑ)
      (fun s hs => (eLpNorm_top_eq_iSup_denseSeq
        (continuous_slice_of_continuousOn_slab hf hs)).symm) (AEMeasurable.iSup fun n => ?_)
    have hc : ContinuousOn (fun s : ℝ => f (s, TopologicalSpace.denseSeq Plane n)) (Ioo 0 S) :=
      hf.comp (Continuous.prodMk_left _).continuousOn fun s hs => mem_slab.2 hs
    exact (hc.aestronglyMeasurable measurableSet_Ioo).eNorm
  · refine hae (h := fun s => (∫⁻ x, ‖f (s, x)‖ₑ ^ p.toReal) ^ (1 / p.toReal))
      (fun s hs => (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (continuous_slice_of_continuousOn_slab hf hs).aestronglyMeasurable).symm) ?_
    have h1 : AEMeasurable (fun z : HPlane => ‖f z‖ₑ ^ p.toReal)
        (((volume : Measure ℝ).restrict (Ioo 0 S)).prod (volume : Measure Plane)) := by
      rw [← volume_restrict_slab]
      exact (aestronglyMeasurable_of_continuousOn_slab hf).eNorm.pow_const _
    exact h1.lintegral_prod_right'.pow_const _

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffOn_covD_aux {Ω : Set E} (hΩ : IsOpen Ω) {A : E → E →L[ℝ] ℝ} {Φ : E → ℂ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hΦ : ContDiffOn ℝ ∞ Φ Ω) (v : E) :
    ContDiffOn ℝ ∞ (covD A v Φ) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x v) Ω :=
    (hΦ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun x => ((A x v : ℝ) : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  exact h1.sub ((contDiffOn_const.mul h2).mul hΦ)

private lemma contDiffOn_iterCovD_aux {ι : Type*} {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → E →L[ℝ] ℝ} {Φ : E → ℂ} (hA : ContDiffOn ℝ ∞ A Ω) (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (d : ι → E) (J : List ι) : ContDiffOn ℝ ∞ (iterCovD A d J Φ) Ω := by
  induction J with
  | nil => exact hΦ
  | cons j J ih => exact contDiffOn_covD_aux hΩ hA ih (d j)

end Smooth

private lemma aemeasurable_powWeight (S β : ℝ) :
    AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ β)) (volume.restrict (Ioo 0 S)) :=
  (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ β)).aemeasurable

/-- `s ↦ ‖s^α (s^{1/2} 𝐃)^{(n)} U(s)‖_{L^p_x}` is measurable on `(0, S)` for smooth `A`, `U`. -/
theorem aemeasurable_parNorm {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S)) (α : ℝ) (n : ℕ)
    (p : ℝ≥0∞) : AEMeasurable (parNorm A α n p U) (volume.restrict (Ioo 0 S)) := by
  refine (aemeasurable_powWeight S _).mul (Finset.aemeasurable_fun_sum _ fun J _ => ?_)
  exact aemeasurable_sliceNorm
    (contDiffOn_iterCovD_aux (isOpen_slab S) hA hU ex (List.ofFn J)).continuousOn p

/-- `s ↦ ‖s^α δ(s^{1/2} 𝐃)^{(n)} U(s)‖_{L^p_x}` is measurable on `(0, S)` for smooth data. -/
theorem aemeasurable_parNormDiff {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ} {U U' : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S))
    (hU : ContDiffOn ℝ ∞ U (slab S)) (hU' : ContDiffOn ℝ ∞ U' (slab S)) (α : ℝ) (n : ℕ)
    (p : ℝ≥0∞) : AEMeasurable (parNormDiff A A' α n p U U') (volume.restrict (Ioo 0 S)) := by
  refine (aemeasurable_powWeight S _).mul (Finset.aemeasurable_fun_sum _ fun J _ => ?_)
  exact aemeasurable_sliceNorm
    (f := fun z => iterCovD A ex (List.ofFn J) U z - iterCovD A' ex (List.ofFn J) U' z)
    ((contDiffOn_iterCovD_aux (isOpen_slab S) hA hU ex (List.ofFn J)).continuousOn.sub
      (contDiffOn_iterCovD_aux (isOpen_slab S) hA' hU' ex (List.ofFn J)).continuousOn) p

/-! ### The norms `L^q_{ds/s}(I)` -/

private lemma measurable_inv_weight : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹ := by fun_prop

/-- The measure `ds/s` on `I` is absolutely continuous with respect to Lebesgue measure on `I`. -/
theorem heatMeasure_absolutelyContinuous (I : Set ℝ) : heatMeasure I ≪ volume.restrict I :=
  withDensity_absolutelyContinuous _ _

/-- The null sets of `ds/s` on `I ⊆ (0, ∞)` are the Lebesgue null sets. -/
theorem ae_heatMeasure_iff {I : Set ℝ} (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0) {P : ℝ → Prop} :
    (∀ᵐ s ∂heatMeasure I, P s) ↔ ∀ᵐ s ∂volume.restrict I, P s := by
  rw [heatMeasure, ae_withDensity_iff measurable_inv_weight]
  refine eventually_congr (ae_restrict_of_forall_mem hI fun s hs => ?_)
  have : ENNReal.ofReal s⁻¹ ≠ 0 := by
    simpa using hI0 hs
  simp [this]

/-- Integration against `ds/s` on `I`. -/
theorem lintegral_heatMeasure {I : Set ℝ} {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict I)) :
    ∫⁻ s, g s ∂heatMeasure I = ∫⁻ s in I, g s * ENNReal.ofReal s⁻¹ := by
  rw [heatMeasure, lintegral_withDensity_eq_lintegral_mul₀ measurable_inv_weight.aemeasurable hg]
  exact lintegral_congr fun s => mul_comm _ _

private lemma aesm_heat {I : Set ℝ} {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict I)) :
    AEStronglyMeasurable g (heatMeasure I) :=
  (hg.mono_ac (heatMeasure_absolutelyContinuous I)).aestronglyMeasurable

/-- `‖g‖_{L¹_{ds/s}(I)} = ∫_I g ds/s`. -/
theorem scaleNorm_one_eq {I : Set ℝ} {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict I)) :
    scaleNorm I 1 g = ∫⁻ s in I, g s * ENNReal.ofReal s⁻¹ := by
  rw [scaleNorm, eLpNorm_one_eq_lintegral_eNorm (aesm_heat hg), ← lintegral_heatMeasure hg]
  rfl

/-- `‖g‖_{L²_{ds/s}(I)} = (∫_I g² ds/s)^{1/2}`. -/
theorem scaleNorm_two_eq {I : Set ℝ} {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict I)) :
    scaleNorm I 2 g = (∫⁻ s in I, g s ^ 2 * ENNReal.ofReal s⁻¹) ^ (1 / 2 : ℝ) := by
  rw [scaleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (aesm_heat hg), ← lintegral_heatMeasure (hg.pow_const 2)]
  simp

/-- Cauchy–Schwarz in `L²_{ds/s}(I)`. -/
theorem scaleNorm_one_mul_le {I : Set ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict I)) (hg : AEMeasurable g (volume.restrict I)) :
    scaleNorm I 1 (fun s => f s * g s) ≤ scaleNorm I 2 f * scaleNorm I 2 g := by
  have hac := heatMeasure_absolutelyContinuous I
  have hfg : AEMeasurable (fun s => f s * g s) (volume.restrict I) := hf.mul hg
  rw [scaleNorm_one_eq hfg, scaleNorm_two_eq hf, scaleNorm_two_eq hg,
    ← lintegral_heatMeasure hfg, ← lintegral_heatMeasure (hf.pow_const 2),
    ← lintegral_heatMeasure (hg.pow_const 2)]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (heatMeasure I) Real.HolderConjugate.two_two
    (hf.mono_ac hac) (hg.mono_ac hac)
  simpa using h

/-- Monotonicity of `‖·‖_{L^q_{ds/s}(I)}` in the function. -/
theorem scaleNorm_mono_ae {I : Set ℝ} {q : ℝ≥0∞} {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict I)) (h : ∀ᵐ s ∂volume.restrict I, f s ≤ g s) :
    scaleNorm I q f ≤ scaleNorm I q g :=
  eLpNorm_mono_eNorm_ae (aesm_heat hf) (heatMeasure_absolutelyContinuous I h)

/-- Monotonicity of `‖·‖_{L^q_{ds/s}(I)}` in the function. -/
theorem scaleNorm_mono {I : Set ℝ} (hI : MeasurableSet I) {q : ℝ≥0∞} {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict I)) (h : ∀ s ∈ I, f s ≤ g s) :
    scaleNorm I q f ≤ scaleNorm I q g :=
  scaleNorm_mono_ae hf (ae_restrict_of_forall_mem hI h)

/-- Monotonicity of `‖·‖_{L^q_{ds/s}(I)}` in the interval. -/
theorem scaleNorm_mono_set {I J : Set ℝ} (hIJ : I ⊆ J) (q : ℝ≥0∞) (g : ℝ → ℝ≥0∞) :
    scaleNorm I q g ≤ scaleNorm J q g := by
  refine eLpNorm_mono_measure g (Measure.le_iff.2 fun s hs => ?_)
  rw [heatMeasure, heatMeasure, withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono_measure (Measure.restrict_mono hIJ le_rfl) s) le_rfl

/-- A constant factor comes out of `‖·‖_{L^q_{ds/s}(I)}`. -/
theorem scaleNorm_const_mul_le {I : Set ℝ} {q : ℝ≥0∞} (c : NNReal) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict I)) :
    scaleNorm I q (fun s => c * g s) ≤ c * scaleNorm I q g :=
  eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (aesm_heat (hg.const_mul (c : ℝ≥0∞)))
    (Eventually.of_forall fun _ => le_rfl) q

/-- Triangle inequality in `L^q_{ds/s}(I)`. -/
theorem scaleNorm_add_le {I : Set ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (f g : ℝ → ℝ≥0∞) :
    scaleNorm I q (fun s => f s + g s) ≤ scaleNorm I q f + scaleNorm I q g :=
  eLpNorm_add_le hq

/-- Triangle inequality for finite sums in `L^q_{ds/s}(I)`. -/
theorem scaleNorm_sum_le {ι : Type*} {I : Set ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (t : Finset ι)
    (g : ι → ℝ → ℝ≥0∞) :
    scaleNorm I q (fun s => ∑ i ∈ t, g i s) ≤ ∑ i ∈ t, scaleNorm I q (g i) := by
  have h := eLpNorm_sum_le (μ := heatMeasure I) (f := g) (s := t) hq
  simpa only [scaleNorm, Finset.sum_fn] using h

/-! ### The supremum norm -/

theorem le_supNorm {I : Set ℝ} {g : ℝ → ℝ≥0∞} {s : ℝ} (hs : s ∈ I) : g s ≤ supNorm I g :=
  le_iSup₂ (f := fun s (_ : s ∈ I) => g s) s hs

theorem supNorm_le {I : Set ℝ} {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s ∈ I, g s ≤ c) :
    supNorm I g ≤ c := iSup₂_le h

end Magnetic
