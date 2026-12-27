module

public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Translation in heat time

The covariant derivatives, the curvature, the parabolic operator, the Yang–Mills heat flow and the
hypotheses on the data are invariant under translations in the heat time. The last section contains
the semicontinuity and change of variables tools for passing from a dyadic interval of heat times to
an interval starting at zero.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `𝐃_w` commutes with translations. -/
theorem covD_comp_add_right (A : E → E →L[ℝ] ℝ) (w : E) (Φ : E → ℂ) (v : E) :
    covD (fun y => A (y + v)) w (fun y => Φ (y + v)) = fun x => covD A w Φ (x + v) := by
  funext x
  rw [covD_apply, covD_apply, fderiv_comp_add_right]

/-- The curvature commutes with translations. -/
theorem curv_comp_add_right (A : E → E →L[ℝ] ℝ) (u w v : E) :
    curv (fun y => A (y + v)) u w = fun x => curv A u w (x + v) := by
  funext x
  rw [curv_apply, curv_apply, fderiv_comp_add_right (f := fun y => A y w),
    fderiv_comp_add_right (f := fun y => A y u)]

/-- `𝐃_J` commutes with translations. -/
theorem iterCovD_comp_add_right {ι : Type*} (A : E → E →L[ℝ] ℝ) (d : ι → E) (J : List ι)
    (Φ : E → ℂ) (v : E) :
    iterCovD (fun y => A (y + v)) d J (fun y => Φ (y + v)) =
      fun x => iterCovD A d J Φ (x + v) := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [iterCovD_cons, iterCovD_cons, ih, covD_comp_add_right]

/-- `𝐃^j 𝐃_j` commutes with translations. -/
theorem covLap_comp_add_right {ι : Type*} [Fintype ι] (A : E → E →L[ℝ] ℝ) (d : ι → E)
    (Φ : E → ℂ) (v : E) :
    covLap (fun y => A (y + v)) d (fun y => Φ (y + v)) = fun x => covLap A d Φ (x + v) := by
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covD_comp_add_right A (d j) Φ v, covD_comp_add_right]

end General

/-- The parabolic operator commutes with translations. -/
theorem parOp_comp_add_right (A : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ) (v z : HPlane) :
    parOp (fun y => A (y + v)) (fun y => U (y + v)) z = parOp A U (z + v) := by
  rw [parOp_apply, parOp_apply, covD_comp_add_right, covLap_comp_add_right]

/-- The translate by `(c, 0)` of the slab `(0, c)` lies in the slab `(0, S)` if `2c ≤ S`. -/
theorem add_mem_slab {S c : ℝ} (_hc : 0 < c) (hcS : c + c ≤ S) {z : HPlane} (hz : z ∈ slab c) :
    z + (c, 0) ∈ slab S := by
  rw [mem_slab, mem_Ioo] at hz
  rw [mem_slab, mem_Ioo, Prod.fst_add]
  exact ⟨by linarith [hz.1, hz.2], by linarith [hz.2]⟩

/-- Smoothness is preserved by the translation in heat time. -/
theorem contDiffOn_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S c : ℝ}
    (hc : 0 < c) (hcS : c + c ≤ S) {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (slab S)) :
    ContDiffOn ℝ ∞ (fun z => f (z + (c, 0))) (slab c) :=
  hf.comp (by fun_prop : ContDiff ℝ ∞ fun z : HPlane => z + (c, 0)).contDiffOn
    fun _ hz => add_mem_slab hc hcS hz

/-- The translate of a solution of the Yang–Mills heat flow is a solution. -/
theorem IsYMHeatFlow.translate {S c : ℝ} (hc : 0 < c) (hcS : c + c ≤ S)
    {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A) :
    IsYMHeatFlow c (fun z => A (z + (c, 0))) := by
  refine ⟨contDiffOn_translate hc hcS hA.smooth, fun z hz j => ?_⟩
  have h := hA.eq (z + (c, 0)) (add_mem_slab hc hcS hz) j
  rw [curv_comp_add_right]
  simp only [curv_comp_add_right]
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_comp_add_right]

/-- The magnetic field of the translated connection. -/
theorem magField_comp_add_right (A : HPlane → HPlane →L[ℝ] ℝ) (v : HPlane) :
    magField (fun y => A (y + v)) = fun z => magField A (z + v) := by
  funext z
  exact congrFun (curv_comp_add_right A (ex 0) (ex 1) v) z

/-- `L^p` on the slab `(c, 2c)` gives `L^p` on the slab `(0, c)` for the translate. -/
theorem memLp_slab_translate {F : Type*} [NormedAddCommGroup F] {c : ℝ} {p : ℝ≥0∞}
    {f : HPlane → F} (hf : MemLp f p (volume.restrict (Ioo c (c + c) ×ˢ (univ : Set Plane)))) :
    MemLp (fun z => f (z + (c, 0))) p (volume.restrict (slab c)) := by
  have hmp : MeasurePreserving (fun z : HPlane => z + (c, 0)) volume volume := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) c).prod
      (MeasurePreserving.id (volume : Measure Plane))
    have he : (fun z : HPlane => z + (c, 0)) = Prod.map (fun t : ℝ => t + c) id := by
      funext z
      ext <;> simp
    rw [he, Measure.volume_eq_prod]
    exact h
  have hpre : (fun z : HPlane => z + (c, 0)) ⁻¹' (Ioo c (c + c) ×ˢ (univ : Set Plane)) =
      slab c := by
    ext z
    simp [slab]
  have h := hmp.restrict_preimage (s := Ioo c (c + c) ×ˢ (univ : Set Plane))
    (measurableSet_Ioo.prod MeasurableSet.univ)
  rw [hpre] at h
  exact hf.comp_measurePreserving h

/-- A function which is continuous on the slab has, at every time `c` of the slab, the trace
`f(c)` for its translate. -/
theorem hasTrace_translate {F : Type*} [NormedAddCommGroup F] {S c : ℝ} (hc : c ∈ Ioo 0 S)
    {f : HPlane → F} (hf : ContinuousOn f (slab S)) (p : ℝ≥0∞) :
    HasTrace p (fun z => f (z + (c, 0))) (fun x => f (c, x)) := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hunif : ∀ ε > 0, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖f ((s, x) + (c, 0)) - f (c, x)‖ ≤ ε := by
    intro ε hε
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have hcx : ∀ y : Plane, ContinuousAt f (c, y) := fun y =>
      hf.continuousAt ((isOpen_slab S).mem_nhds (mem_slab.2 hc))
    have h1 : Tendsto (fun q : ℝ × Plane => f (q + (c, 0))) (𝓝 (0, x)) (𝓝 (f (c, x))) := by
      have hg : Tendsto (fun q : ℝ × Plane => q + (c, 0)) (𝓝 (0, x)) (𝓝 (c, x)) := by
        have hco : Continuous fun q : ℝ × Plane => q + (c, 0) := by fun_prop
        simpa using hco.tendsto (0, x)
      exact (hcx x).tendsto.comp hg
    have h2 : Tendsto (fun q : ℝ × Plane => f (c, q.2)) (𝓝 (0, x)) (𝓝 (f (c, x))) := by
      have hg : Tendsto (fun q : ℝ × Plane => ((c, q.2) : HPlane)) (𝓝 (0, x)) (𝓝 (c, x)) := by
        have hco : Continuous fun q : ℝ × Plane => ((c, q.2) : HPlane) := by fun_prop
        exact hco.tendsto (0, x)
      exact (hcx x).tendsto.comp hg
    have h3 := (h1.sub h2).norm
    rw [sub_self, norm_zero] at h3
    exact (h3.eventually (ge_mem_nhds hε)).mono fun q hq => hq
  have hcont : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x => f ((s, x) + (c, 0)) - f (c, x)) (volume.restrict K) := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), s + c ∈ Ioo 0 S := by
      have h : Tendsto (fun s : ℝ => s + c) (𝓝 0) (𝓝 c) := by
        have hco : Continuous fun s : ℝ => s + c := by fun_prop
        simpa using hco.tendsto 0
      exact h.eventually (isOpen_Ioo.mem_nhds hc)
    filter_upwards [nhdsWithin_le_nhds hmem] with s hs
    have h1 := continuous_slice_of_continuousOn_slab hf hs
    have h2 := continuous_slice_of_continuousOn_slab hf hc
    have h3 : Continuous fun x : Plane => f ((s, x) + (c, 0)) - f (c, x) := by
      have he : (fun x : Plane => f ((s, x) + (c, 0)) - f (c, x)) =
          fun x => f (s + c, x) - f (c, x) := by
        funext x
        rw [Prod.mk_add_mk, add_zero]
      rw [he]
      exact h1.sub h2
    exact h3.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr' (hcont.mono fun s hs => ?_)
    exact (eLpNorm_exponent_zero hs).symm
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hconst : Tendsto (fun δ : ℝ =>
      volume.restrict K univ ^ p.toReal⁻¹ * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [ENNReal.ofReal_zero] at h
    have h2 := ENNReal.Tendsto.const_mul h1
      (a := volume.restrict K univ ^ p.toReal⁻¹)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (measure_ne_top _ _)))
    rwa [mul_zero] at h2
  obtain ⟨δ, hδε, hδ⟩ := ((hconst.eventually (ge_mem_nhds hε)).and self_mem_nhdsWithin).exists
  filter_upwards [nhdsWithin_le_nhds (hunif δ hδ), hcont] with s hs hm
  refine le_trans (eLpNorm_le_of_ae_bound hm ?_) hδε
  exact ae_restrict_of_forall_mem hK.measurableSet hs

/-! ### Tools for dyadic intervals -/

/-- `liminf` is superadditive. -/
private lemma liminf_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun k => u k + v k) atTop := by
  have hmono : ∀ w : ℕ → ℝ≥0∞, Monotone fun k => ⨅ i ≥ k, w i := fun w a b hab =>
    le_iInf₂ fun i hi => iInf₂_le i (hab.trans hi)
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add_iSup_of_monotone (hmono u) (hmono v)]
  exact iSup_mono fun _ => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (iInf₂_le i hi)

private lemma sum_liminf_le {ι : Type*} (t : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ t, liminf (u i) atTop ≤ liminf (fun k => ∑ i ∈ t, u i k) atTop := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (liminf_add_liminf_le _ _)

/-- Lower semicontinuity in heat time of the `L²` norms of the slices. -/
theorem sum_eLpNorm_le_liminf {ι : Type*} [Fintype ι] {S t : ℝ} {f : ι → HPlane → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (slab S)) (ht : t ∈ Ioo 0 S) {u : ℕ → ℝ}
    (hu : ∀ k, u k ∈ Ioo 0 S) (hut : Tendsto u atTop (𝓝 t)) :
    ∑ i, eLpNorm (fun x : Plane => f i (t, x)) 2 volume ≤
      liminf (fun k => ∑ i, eLpNorm (fun x : Plane => f i (u k, x)) 2 volume) atTop := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_liminf_le _ _)
  refine Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun k => (continuous_slice_of_continuousOn_slab (hf i) (hu k)).aestronglyMeasurable) _
    (continuous_slice_of_continuousOn_slab (hf i) ht).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h : ContinuousAt (f i) (t, x) :=
    (hf i).continuousAt ((isOpen_slab S).mem_nhds (mem_slab.2 ht))
  exact h.tendsto.comp (hut.prodMk_nhds tendsto_const_nhds)

private lemma rpow_le_two_rpow_abs {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo c (c + c)) (γ : ℝ) :
    (c + c) ^ γ ≤ 2 ^ |γ| * t ^ γ := by
  have ht0 : 0 < t := hc.trans ht.1
  have h1 : 1 ≤ (c + c) / t := by rw [le_div_iff₀ ht0]; linarith [ht.2]
  have h2 : (c + c) / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith [ht.1]
  have h : ((c + c) / t) ^ γ ≤ 2 ^ |γ| :=
    (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self γ)).trans
      (Real.rpow_le_rpow (by positivity) h2 (abs_nonneg γ))
  rw [Real.div_rpow (by positivity) ht0.le, div_le_iff₀ (by positivity)] at h
  exact h

/-- The source term of the smoothing estimate on `(0, c)` for the translated data is bounded by
the `L²_{ds/s}` norm on `[c, 2c]`. -/
theorem source_dyadic {c γ : ℝ} (hc : 0 < c) (m : ℕ) {h : ℝ → ℝ≥0∞} {G : ℝ → ℝ≥0∞}
    (hG : ∀ t, G t = ENNReal.ofReal (t ^ (1 + γ + (m : ℝ) / 2)) * h t)
    (hGm : AEMeasurable G (volume.restrict (Icc c (c + c)))) {F : ℝ → ℝ≥0∞}
    (hF : ∀ σ, F σ = ENNReal.ofReal (σ ^ (1 + (m : ℝ) / 2)) * h (σ + c))
    (hFm : AEMeasurable F (volume.restrict (Ioo 0 c))) :
    ENNReal.ofReal ((c + c) ^ γ) * scaleNorm (Ioo 0 c) 1 F ≤
      ENNReal.ofReal (2 ^ |γ|) * scaleNorm (Icc c (c + c)) 2 G := by
  have hshift : scaleNorm (Ioo 0 c) 1 F = ∫⁻ t in Ioo c (c + c),
      ENNReal.ofReal ((t - c) ^ (1 + (m : ℝ) / 2)) * h t * ENNReal.ofReal (t - c)⁻¹ := by
    have hpre : (fun σ : ℝ => σ + c) ⁻¹' Ioo c (c + c) = Ioo 0 c := by
      simp
    have e := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight c).measurableEmbedding
      (fun t => ENNReal.ofReal ((t - c) ^ (1 + (m : ℝ) / 2)) * h t * ENNReal.ofReal (t - c)⁻¹)
      (Ioo c (c + c))
    rw [hpre] at e
    rw [scaleNorm_one_eq hFm, ← e]
    exact lintegral_congr fun σ => by rw [hF, add_sub_cancel_right]
  have hpt : ∀ t ∈ Ioo c (c + c), ENNReal.ofReal ((c + c) ^ γ) *
      (ENNReal.ofReal ((t - c) ^ (1 + (m : ℝ) / 2)) * h t * ENNReal.ofReal (t - c)⁻¹) ≤
      ENNReal.ofReal (2 ^ |γ|) * (G t * ENNReal.ofReal t⁻¹) := by
    intro t ht
    have ht0 : 0 < t := hc.trans ht.1
    have htc : 0 < t - c := sub_pos.2 ht.1
    have e1 : (t - c) ^ (1 + (m : ℝ) / 2) * (t - c)⁻¹ = (t - c) ^ ((m : ℝ) / 2) := by
      rw [Real.rpow_add htc, Real.rpow_one]
      field_simp
    have e2 : t ^ (1 + γ + (m : ℝ) / 2) * t⁻¹ = t ^ γ * t ^ ((m : ℝ) / 2) := by
      rw [Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]
      field_simp
    have hreal : (c + c) ^ γ * ((t - c) ^ (1 + (m : ℝ) / 2) * (t - c)⁻¹) ≤
        2 ^ |γ| * (t ^ (1 + γ + (m : ℝ) / 2) * t⁻¹) := by
      rw [e1, e2, ← mul_assoc]
      exact mul_le_mul (rpow_le_two_rpow_abs hc ht γ)
        (Real.rpow_le_rpow htc.le (by linarith) (by positivity)) (by positivity) (by positivity)
    have h' := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (p := (2 : ℝ) ^ |γ|) (by positivity),
      ENNReal.ofReal_mul (p := t ^ (1 + γ + (m : ℝ) / 2)) (by positivity)] at h'
    rw [hG]
    calc _ = (ENNReal.ofReal ((c + c) ^ γ) *
          (ENNReal.ofReal ((t - c) ^ (1 + (m : ℝ) / 2)) * ENNReal.ofReal (t - c)⁻¹)) * h t := by
          ring
      _ ≤ (ENNReal.ofReal (2 ^ |γ|) * (ENNReal.ofReal (t ^ (1 + γ + (m : ℝ) / 2)) *
          ENNReal.ofReal t⁻¹)) * h t := mul_le_mul' h' le_rfl
      _ = _ := by ring
  have hone : scaleNorm (Icc c (c + c)) 2 (fun _ => 1) ≤ 1 := by
    rw [scaleNorm_two_eq aemeasurable_const]
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    have hle : ∀ t ∈ Icc c (c + c),
        (1 : ℝ≥0∞) ^ 2 * ENNReal.ofReal t⁻¹ ≤ ENNReal.ofReal c⁻¹ := by
      intro t ht
      rw [one_pow, one_mul]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hc ht.1)
    refine (setLIntegral_mono measurable_const hle).trans (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_right,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hcs : scaleNorm (Icc c (c + c)) 1 G ≤ scaleNorm (Icc c (c + c)) 2 G := by
    have h1 := scaleNorm_one_mul_le (I := Icc c (c + c)) (f := fun _ => 1) aemeasurable_const hGm
    simp only [one_mul] at h1
    exact h1.trans ((mul_le_mul' hone le_rfl).trans_eq (one_mul _))
  rw [hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono_ae ?_ (Eventually.of_forall hpt)).trans ?_
  · exact ((hGm.mono_set Ioo_subset_Icc_self).mul
      (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal t⁻¹).aemeasurable).const_mul _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (le_trans ?_ hcs)
  rw [scaleNorm_one_eq hGm]
  exact lintegral_mono_set Ioo_subset_Icc_self

end Magnetic
