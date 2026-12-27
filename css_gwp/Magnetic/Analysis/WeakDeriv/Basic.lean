module

public import css_gwp.Magnetic.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Calculus of weak derivatives: linear operations and smooth factors

Let `E` be a finite dimensional real normed space with a Haar measure and `Ω ⊆ E`.
`HasWeakDeriv Ω v f g` says `g = ∂_v f` in the sense of distributions on `Ω`. This file contains

* linearity (`add`, `sub`, `neg`, `const_smul`, `sum`, `clm_comp`), restriction (`mono`),
  invariance under a.e. equality (`congr_ae`) and uniqueness (`ae_unique`);
* `hasWeakDeriv_of_contDiffOn`: classical derivatives are weak derivatives;
* `HasWeakDeriv.smul_smooth`, `HasWeakDeriv.bilin_smooth`: the product rule with a smooth factor;
* `HasWeakDeriv.of_tendsto_ae`: closedness under dominated a.e. convergence.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- Lebesgue measure on `ℝ × ℝ²` is a Haar measure. -/
instance instIsAddHaarMeasureHPlane : (volume : Measure HPlane).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {Ω : Set E} {v : E}

omit [NormedSpace ℝ E] [MeasureSpace E] [NormedSpace ℝ F] in
/-- A test function vanishes off its domain. -/
lemma eq_zero_of_notMem_of_tsupport_subset {ψ : E → F} (hs : tsupport ψ ⊆ Ω) {x : E}
    (hx : x ∉ Ω) : ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hs h)

omit [MeasureSpace E] in
/-- The derivative of a test function vanishes off its domain. -/
lemma fderiv_eq_zero_of_notMem_of_tsupport_subset {ψ : E → F} (hs : tsupport ψ ⊆ Ω) {x : E}
    (hx : x ∉ Ω) : fderiv ℝ ψ x v = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ ψ x v)
    fun h => hx (hs (tsupport_fderiv_apply_subset ℝ v h))

omit [NormedSpace ℝ E] in
/-- A test function times a locally integrable function is integrable. -/
lemma integrable_smul_of_tsupport_subset [BorelSpace E] {f : E → F}
    (hf : LocallyIntegrableOn f Ω) {ψ : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) : Integrable fun x => ψ x • f x := by
  have h1 : IntegrableOn f (tsupport ψ) := hf.integrableOn_compact_subset hs hc
  have h2 : IntegrableOn (fun x => ψ x • f x) (tsupport ψ) := by
    obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hc
    exact h1.bdd_smul M hψ.aestronglyMeasurable (Eventually.of_forall hM)
  rwa [integrableOn_iff_integrable_of_support_subset] at h2
  intro x hx
  exact subset_tsupport ψ fun h => hx (by simp [h])

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A measurable function dominated on `Ω` by a locally integrable one is locally integrable. -/
lemma locallyIntegrableOn_of_le {a : E → F} {R : E → ℝ} (hR : LocallyIntegrableOn R Ω)
    (hm : AEStronglyMeasurable a (volume.restrict Ω))
    (hb : ∀ᵐ x ∂volume.restrict Ω, ‖a x‖ ≤ R x) : LocallyIntegrableOn a Ω := by
  intro x hx
  obtain ⟨t, ht, hti⟩ := hR x hx
  exact ⟨t ∩ Ω, inter_mem ht self_mem_nhdsWithin,
    Integrable.mono' (hti.mono_set inter_subset_left) (hm.mono_set inter_subset_right)
      (ae_mono (Measure.restrict_mono_set volume inter_subset_right) hb)⟩

namespace HasWeakDeriv

variable {f f' g g' : E → F}

/-- Restriction to a smaller set. -/
theorem mono {Ω' : Set E} (h : HasWeakDeriv Ω v f g) (hs : Ω' ⊆ Ω) : HasWeakDeriv Ω' v f g :=
  ⟨h.1.mono_set hs, h.2.1.mono_set hs, fun ψ hψ hc hsupp => h.2.2 ψ hψ hc (hsupp.trans hs)⟩

/-- Weak derivatives only depend on the a.e. classes on `Ω`. -/
theorem congr_ae (h : HasWeakDeriv Ω v f g) (hf : f =ᵐ[volume.restrict Ω] f')
    (hg : g =ᵐ[volume.restrict Ω] g') : HasWeakDeriv Ω v f' g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun ψ hψ hc hs => ?_⟩
  have h1 : ∫ x, fderiv ℝ ψ x v • f' x = ∫ x, fderiv ℝ ψ x v • f x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hf] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [hx hxΩ]
    · simp only [fderiv_eq_zero_of_notMem_of_tsupport_subset hs hxΩ, zero_smul]
  have h2 : ∫ x, ψ x • g' x = ∫ x, ψ x • g x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hg] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [hx hxΩ]
    · simp only [eq_zero_of_notMem_of_tsupport_subset hs hxΩ, zero_smul]
  rw [h1, h2, h.2.2 ψ hψ hc hs]

/-- Rewriting the weak derivative pointwise on `Ω`. -/
theorem congr_right (h : HasWeakDeriv Ω v f g) (hΩ : MeasurableSet Ω) (hg : EqOn g g' Ω) :
    HasWeakDeriv Ω v f g' :=
  h.congr_ae EventuallyEq.rfl ((ae_restrict_iff' hΩ).2 (Eventually.of_forall hg))

theorem zero : HasWeakDeriv Ω v (fun _ => (0 : F)) (fun _ => 0) :=
  ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ _ _ => by simp⟩

section Linear

variable [BorelSpace E]

theorem add (h : HasWeakDeriv Ω v f g) (h' : HasWeakDeriv Ω v f' g') :
    HasWeakDeriv Ω v (fun x => f x + f' x) (fun x => g x + g' x) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun ψ hψ hc hs => ?_⟩
  have hd : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x v := hc.fderiv_apply ℝ v
  have hds := (tsupport_fderiv_apply_subset ℝ v).trans hs
  simp only [smul_add]
  rw [integral_add (integrable_smul_of_tsupport_subset h.1 hd hdc hds)
      (integrable_smul_of_tsupport_subset h'.1 hd hdc hds),
    integral_add (integrable_smul_of_tsupport_subset h.2.1 hψ.continuous hc hs)
      (integrable_smul_of_tsupport_subset h'.2.1 hψ.continuous hc hs),
    h.2.2 ψ hψ hc hs, h'.2.2 ψ hψ hc hs, neg_add]

/-- Weak derivatives commute with continuous linear maps. -/
theorem clm_comp [CompleteSpace F] [CompleteSpace G] (T : F →L[ℝ] G) (h : HasWeakDeriv Ω v f g) :
    HasWeakDeriv Ω v (fun x => T (f x)) (fun x => T (g x)) := by
  refine ⟨T.locallyIntegrableOn_comp h.1, T.locallyIntegrableOn_comp h.2.1,
    fun ψ hψ hc hs => ?_⟩
  have hd : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x v := hc.fderiv_apply ℝ v
  have hds := (tsupport_fderiv_apply_subset ℝ v).trans hs
  simp only [← map_smul]
  rw [T.integral_comp_comm (integrable_smul_of_tsupport_subset h.1 hd hdc hds),
    T.integral_comp_comm (integrable_smul_of_tsupport_subset h.2.1 hψ.continuous hc hs),
    h.2.2 ψ hψ hc hs, map_neg]

omit [BorelSpace E] in
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (h : HasWeakDeriv Ω v f g) :
    HasWeakDeriv Ω v (fun x => c • f x) (fun x => c • g x) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun ψ hψ hc hs => ?_⟩
  simp only [smul_comm _ c]
  rw [integral_smul, integral_smul, h.2.2 ψ hψ hc hs, smul_neg]

omit [BorelSpace E] in
theorem neg (h : HasWeakDeriv Ω v f g) : HasWeakDeriv Ω v (fun x => -f x) (fun x => -g x) := by
  simpa only [neg_smul, one_smul] using h.const_smul (-1 : ℝ)

theorem sub (h : HasWeakDeriv Ω v f g) (h' : HasWeakDeriv Ω v f' g') :
    HasWeakDeriv Ω v (fun x => f x - f' x) (fun x => g x - g' x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} (s : Finset ι) {f g : ι → E → F}
    (h : ∀ i ∈ s, HasWeakDeriv Ω v (f i) (g i)) :
    HasWeakDeriv Ω v (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Linear

/-- Weak derivatives are unique up to null sets. -/
theorem ae_unique [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] (hΩ : IsOpen Ω)
    (h : HasWeakDeriv Ω v f g) (h' : HasWeakDeriv Ω v f g') : g =ᵐ[volume.restrict Ω] g' := by
  have key := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h.2.1.sub h'.2.1)
    fun ψ hψ hc hs => by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_smul_of_tsupport_subset h.2.1 hψ.continuous hc hs)
        (integrable_smul_of_tsupport_subset h'.2.1 hψ.continuous hc hs), sub_eq_zero]
      exact neg_injective ((h.2.2 ψ hψ hc hs).symm.trans (h'.2.2 ψ hψ hc hs))
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 key] with x hx
  exact sub_eq_zero.1 hx

/-- **Closedness**: weak derivatives pass to dominated a.e. limits. -/
theorem of_tendsto_ae [BorelSpace E] [SecondCountableTopology E] {fn gn : ℕ → E → F}
    {P Q : E → ℝ} (hΩ : MeasurableSet Ω)
    (h : ∀ n, HasWeakDeriv Ω v (fn n) (gn n)) (hP : LocallyIntegrableOn P Ω)
    (hQ : LocallyIntegrableOn Q Ω) (hfP : ∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖fn n x‖ ≤ P x)
    (hgQ : ∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖gn n x‖ ≤ Q x)
    (hf : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hg : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => gn n x) atTop (𝓝 (g x))) :
    HasWeakDeriv Ω v f g := by
  -- local integrability of the limits
  have loc : ∀ {an : ℕ → E → F} {a : E → F} {R : E → ℝ}, (∀ n, LocallyIntegrableOn (an n) Ω) →
      LocallyIntegrableOn R Ω → (∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖an n x‖ ≤ R x) →
      (∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => an n x) atTop (𝓝 (a x))) →
      LocallyIntegrableOn a Ω := by
    intro an a R han hR hb hlim
    have hm : AEStronglyMeasurable a (volume.restrict Ω) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (han n).aestronglyMeasurable) hlim
    refine locallyIntegrableOn_of_le hR hm ?_
    filter_upwards [ae_all_iff.2 hb, hlim] with x hx hl
    exact le_of_tendsto' hl.norm hx
  -- convergence of the integrals against a weight
  have lim : ∀ {an : ℕ → E → F} {a : E → F} {R : E → ℝ}, (∀ n, LocallyIntegrableOn (an n) Ω) →
      LocallyIntegrableOn R Ω → (∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖an n x‖ ≤ R x) →
      (∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => an n x) atTop (𝓝 (a x))) →
      ∀ χ : E → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
      Tendsto (fun n => ∫ x, χ x • an n x) atTop (𝓝 (∫ x, χ x • a x)) := by
    intro an a R han hR hb hlim χ hχ hc hs
    refine tendsto_integral_of_dominated_convergence (fun x => ‖χ x‖ • R x)
      (fun n => (integrable_smul_of_tsupport_subset (han n) hχ hc hs).1)
      (integrable_smul_of_tsupport_subset hR hχ.norm hc.norm ?_) (fun n => ?_) ?_
    · refine (closure_mono ?_).trans hs
      intro x hx h0; exact hx (by simp [h0])
    · filter_upwards [(ae_restrict_iff' hΩ).1 (hb n)] with x hx
      rw [norm_smul, smul_eq_mul]
      by_cases hxΩ : x ∈ Ω
      · exact mul_le_mul_of_nonneg_left (hx hxΩ) (norm_nonneg _)
      · simp [eq_zero_of_notMem_of_tsupport_subset hs hxΩ]
    · filter_upwards [(ae_restrict_iff' hΩ).1 hlim] with x hx
      by_cases hxΩ : x ∈ Ω
      · exact (hx hxΩ).const_smul _
      · simp [eq_zero_of_notMem_of_tsupport_subset hs hxΩ]
  refine ⟨loc (fun n => (h n).1) hP hfP hf, loc (fun n => (h n).2.1) hQ hgQ hg,
    fun ψ hψ hc hs => ?_⟩
  have h1 := lim (fun n => (h n).1) hP hfP hf (fun x => fderiv ℝ ψ x v)
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have h2 := lim (fun n => (h n).2.1) hQ hgQ hg ψ hψ.continuous hc hs
  exact tendsto_nhds_unique h1 (by simpa only [(h _).2.2 ψ hψ hc hs] using h2.neg)

end HasWeakDeriv

section Smooth

variable [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Classical derivatives are weak derivatives** for `C¹` functions on an open set. -/
theorem hasWeakDeriv_of_contDiffOn (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ 1 f Ω) (v : E) :
    HasWeakDeriv Ω v f (fun x => fderiv ℝ f x v) := by
  have hf' : ContinuousOn (fun x => fderiv ℝ f x v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have h1 : LocallyIntegrableOn f Ω := hf.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have h2 : LocallyIntegrableOn (fun x => fderiv ℝ f x v) Ω :=
    hf'.locallyIntegrableOn hΩ.measurableSet
  refine ⟨h1, h2, fun ψ hψ hc hs => ?_⟩
  have hd : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure E))
    (f := ψ) (g := f) (v := v)
    (integrable_smul_of_tsupport_subset h1 hd (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs))
    (integrable_smul_of_tsupport_subset h2 hψ.continuous hc hs)
    (integrable_smul_of_tsupport_subset h1 hψ.continuous hc hs)
    (fun x _ => hψ.differentiable (by simp) x)
    (fun x hx => (hf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hs hx)))
  rw [this, neg_neg]

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- A test function on `Ω` times a function smooth on `Ω` is smooth. -/
lemma contDiff_smul_of_tsupport_subset (hΩ : IsOpen Ω) {φ : E → F} {n : WithTop ℕ∞}
    (hφ : ContDiffOn ℝ n φ Ω) {ψ : E → ℝ} (hψ : ContDiff ℝ n ψ) (hs : tsupport ψ ⊆ Ω) :
    ContDiff ℝ n fun x => ψ x • φ x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hψ.contDiffAt.smul (hφ.contDiffAt (hΩ.mem_nhds hx))
  · have h0 : (fun x => ψ x • φ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

namespace HasWeakDeriv

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Product rule with a smooth real factor. -/
theorem smul_smooth_real [LocallyCompactSpace E] (hΩ : IsOpen Ω) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ Ω) {g g' : E → F} (h : HasWeakDeriv Ω v g g') :
    HasWeakDeriv Ω v (fun x => φ x • g x) (fun x => fderiv ℝ φ x v • g x + φ x • g' x) := by
  have hφ' : ContinuousOn (fun x => fderiv ℝ φ x v) Ω :=
    (hφ.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have hlc : IsLocallyClosed Ω := hΩ.isLocallyClosed
  have h1 := h.1.continuousOn_smul hlc hφ.continuousOn
  have h2 := h.1.continuousOn_smul hlc hφ'
  have h3 := h.2.1.continuousOn_smul hlc hφ.continuousOn
  refine ⟨h1, h2.add h3, fun ψ hψ hc hs => ?_⟩
  have hd : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψφ : ContDiff ℝ ∞ fun x => ψ x • φ x := contDiff_smul_of_tsupport_subset hΩ hφ hψ hs
  have hsupp : tsupport (fun x => ψ x • φ x) ⊆ tsupport ψ :=
    closure_mono fun x hx h0 => hx (by simp [h0])
  have key := h.2.2 _ hψφ (hc.mono' (subset_closure.trans hsupp)) (hsupp.trans hs)
  have hder : ∀ x, fderiv ℝ (fun x => ψ x • φ x) x v • g x =
      fderiv ℝ ψ x v • φ x • g x + ψ x • fderiv ℝ φ x v • g x := by
    intro x
    by_cases hx : x ∈ Ω
    · have := ((hψ.differentiable (by simp) x).hasFDerivAt.mul
        ((hφ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt).fderiv
      simp only [smul_eq_mul]
      erw [this]
      simp only [add_apply, smul_apply, smul_eq_mul, add_smul, mul_smul]
      rw [smul_comm (φ x), add_comm]
    · rw [fderiv_eq_zero_of_notMem_of_tsupport_subset (hsupp.trans hs) hx,
        fderiv_eq_zero_of_notMem_of_tsupport_subset hs hx,
        eq_zero_of_notMem_of_tsupport_subset hs hx]
      simp
  have i1 := integrable_smul_of_tsupport_subset h1 hd (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have i2 := integrable_smul_of_tsupport_subset h2 hψ.continuous hc hs
  have i3 := integrable_smul_of_tsupport_subset h3 hψ.continuous hc hs
  simp only [hder] at key
  rw [integral_add i1 i2] at key
  simp only [smul_add]
  rw [integral_add i2 i3]
  simp only [smul_assoc] at key
  rw [neg_add_rev, ← key]
  abel

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Product rule for a continuous bilinear map with one smooth factor. -/
theorem bilin_smooth [FiniteDimensional ℝ F] [CompleteSpace G] [CompleteSpace H]
    (B : F →L[ℝ] G →L[ℝ] H) (hΩ : IsOpen Ω) {φ : E → F} (hφ : ContDiffOn ℝ ∞ φ Ω) {g g' : E → G}
    (h : HasWeakDeriv Ω v g g') :
    HasWeakDeriv Ω v (fun x => B (φ x) (g x))
      (fun x => B (fderiv ℝ φ x v) (g x) + B (φ x) (g' x)) := by
  set b := Module.finBasis ℝ F with hb
  set c : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i) with hc
  have hrepr : ∀ y : F, y = ∑ i, c i y • b i := fun y => (b.sum_repr y).symm
  have hB : ∀ (y : F) (z : G), B y z = ∑ i, c i y • B (b i) z := by
    intro y z
    conv_lhs => rw [hrepr y]
    simp
  have key := HasWeakDeriv.sum Finset.univ fun i _ =>
    smul_smooth_real hΩ ((c i).contDiff.comp_contDiffOn hφ) (h.clm_comp (B (b i)))
  refine (key.congr_right hΩ.measurableSet fun x hx => ?_).congr_ae
    (Eventually.of_forall fun x => (hB _ _).symm) EventuallyEq.rfl
  have hd : ∀ i, fderiv ℝ (c i ∘ φ) x v = c i (fderiv ℝ φ x v) := fun i => by
    rw [((c i).hasFDerivAt.comp x ((hφ.differentiableOn (by simp)).differentiableAt
      (hΩ.mem_nhds hx)).hasFDerivAt).fderiv]
    rfl
  simp only [hd, Function.comp]
  rw [Finset.sum_add_distrib, ← hB, ← hB]

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- **Product rule with a smooth real or complex factor**:
`∂_v (φ g) = (∂_v φ) g + φ ∂_v g` for `φ` smooth on `Ω`. -/
theorem smul_smooth {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [CompleteSpace F] (hΩ : IsOpen Ω) {φ : E → 𝕜} (hφ : ContDiffOn ℝ ∞ φ Ω) {g g' : E → F}
    (h : HasWeakDeriv Ω v g g') :
    HasWeakDeriv Ω v (fun x => φ x • g x) (fun x => fderiv ℝ φ x v • g x + φ x • g' x) :=
  bilin_smooth (ContinuousLinearMap.lsmul ℝ 𝕜) hΩ hφ h

end HasWeakDeriv

end Smooth

end Magnetic
