module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.HeatEquation.Adjoint
public import css_gwp.Magnetic.Heat.HeatBounds

/-!
# Gaussian weights and slice bounds for solutions of the heat equation

Estimates shared by the heat flow (`HeatEquation.Homogeneous`) and the Duhamel integral
(`HeatEquation.Duhamel`): a function `U` on the slab `(0, S) × ℝ²` whose slices are controlled by
the heat flow of an integrable weighted quantity is locally integrable up to `s = 0` and has
Gaussian growth. The file also contains the basic properties of the operator `-∂_s - Δ` on test
functions.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-! ### The Gaussian weight -/

/-- The Gaussian weight `e^{-c|y|²}`, valued in `[0, ∞]`. -/
@[expose] noncomputable def gaussW (c : ℝ) (y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2))

/-- The Gaussian weight is measurable. -/
theorem measurable_gaussW (c : ℝ) : Measurable (gaussW c) := by
  unfold gaussW; fun_prop

/-- The weighted norm of an integrable weighted function is finite. -/
theorem lintegral_gaussW_mul_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ}
    {y : α → Plane} {f : α → ℂ} (h : Integrable (fun a => Real.exp (-c * ‖y a‖ ^ 2) • f a) μ) :
    ∫⁻ a, gaussW c (y a) * ‖f a‖ₑ ∂μ < ⊤ := by
  have h2 := h.hasFiniteIntegral
  unfold HasFiniteIntegral at h2
  refine (lintegral_congr fun a => ?_).trans_lt h2
  rw [eNorm_smul, Real.eNorm_of_nonneg (Real.exp_pos _).le, gaussW]

/-- A function which is integrable against the Gaussian weight is integrable where the space
variable is bounded. -/
theorem integrableOn_of_gaussW {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ}
    {y : α → Plane} (hy : Measurable y) {f : α → ℂ}
    (h : Integrable (fun a => Real.exp (-c * ‖y a‖ ^ 2) • f a) μ) {A : Set α}
    (hA : MeasurableSet A) {ρ : ℝ} (hρ : ∀ a ∈ A, ‖y a‖ ≤ ρ) : IntegrableOn f A μ := by
  have hm : Measurable fun a => Real.exp (c * ‖y a‖ ^ 2) := by fun_prop
  have h1 : IntegrableOn (fun a => Real.exp (c * ‖y a‖ ^ 2) •
      (Real.exp (-c * ‖y a‖ ^ 2) • f a)) A μ := by
    refine (Integrable.restrict h).bdd_smul (Real.exp (|c| * ρ ^ 2)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with a ha
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul (le_abs_self c) (pow_le_pow_left₀ (norm_nonneg _) (hρ a ha) 2)
      (sq_nonneg _) (abs_nonneg _)
  refine h1.congr (ae_of_all _ fun a => ?_)
  simp only [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]

/-- **Gaussian weights and the heat kernel**: if `4cS < 1` then for `c'` large
`∫ e^{-c'|x|²} G_σ(x - y) dx ≤ M e^{-c|y|²}` for `0 < σ ≤ S`. -/
theorem exists_lintegral_gaussW_heatKernel_le {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) :
    ∃ c' : ℝ, ∃ M : ℝ≥0, ∀ σ ∈ Ioc 0 S, ∀ y : Plane,
      ∫⁻ x, gaussW c' x * ENNReal.ofReal (heatKernel σ (x - y)) ≤ M * gaussW c y := by
  rcases le_or_gt c 0 with hc0 | hc0
  · refine ⟨0, 1, fun σ hσ y => ?_⟩
    have h1 : (1 : ℝ≥0∞) ≤ gaussW c y := by
      rw [gaussW, ENNReal.one_le_ofReal, Real.one_le_exp_iff]
      exact mul_nonneg (neg_nonneg.2 hc0) (sq_nonneg _)
    have h0 : ∀ x : Plane, gaussW 0 x = 1 := fun x => by simp [gaussW]
    simp only [h0, one_mul, ENNReal.coe_one]
    exact (lintegral_heatKernel_sub_right hσ.1 y).le.trans h1
  set θ : ℝ := (1 + 4 * c * S) / 2 with hθ
  have h4 : 0 < 4 * c * S := by positivity
  have hθ0 : 0 < θ := by rw [hθ]; linarith only [h4]
  have hθ1 : 0 < 1 - θ := by rw [hθ]; linarith only [hc]
  have hθc : 4 * c * S < θ := by rw [hθ]; linarith only [hc]
  set a : ℝ := θ / (4 * S * c) - 1 with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, one_lt_div (by positivity)]; linarith only [hθc]
  refine ⟨c * (1 + a⁻¹), (1 - θ)⁻¹.toNNReal, fun σ hσ y => ?_⟩
  have hσ0 : 0 < σ := hσ.1
  have hσ' : 0 < σ / (1 - θ) := by positivity
  have key : ∀ x : Plane, Real.exp (-(c * (1 + a⁻¹)) * ‖x‖ ^ 2) * heatKernel σ (x - y) ≤
      (1 - θ)⁻¹ * Real.exp (-c * ‖y‖ ^ 2) * heatKernel (σ / (1 - θ)) (x - y) := by
    intro x
    set r := ‖x - y‖ with hr
    have hy : ‖y‖ ≤ r + ‖x‖ := by
      have h := norm_le_norm_add_norm_sub x y
      linarith only [h, hr]
    have hsq : ‖y‖ ^ 2 ≤ (1 + a) * r ^ 2 + (1 + a⁻¹) * ‖x‖ ^ 2 := by
      have h1 : ‖y‖ ^ 2 ≤ (r + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      have h2 : (1 + a) * r ^ 2 + (1 + a⁻¹) * ‖x‖ ^ 2 - (r + ‖x‖) ^ 2
          = (a * r - ‖x‖) ^ 2 / a := by
        field_simp
        ring
      have h3 : 0 ≤ (a * r - ‖x‖) ^ 2 / a := by positivity
      linarith only [h1, h2, h3]
    have hca : c * (1 + a) = θ / (4 * S) := by
      rw [ha]; field_simp; ring
    have hexp : -(c * (1 + a⁻¹)) * ‖x‖ ^ 2 + -(r ^ 2) / (4 * σ) ≤
        -c * ‖y‖ ^ 2 + -(r ^ 2) / (4 * (σ / (1 - θ))) := by
      have h1 : -(r ^ 2) / (4 * (σ / (1 - θ))) = -((1 - θ) * r ^ 2 / (4 * σ)) := by
        field_simp
      have h2 : θ * r ^ 2 / (4 * S) ≤ θ * r ^ 2 / (4 * σ) := by
        gcongr
        exact hσ.2
      have h3 : c * ‖y‖ ^ 2 ≤ θ * r ^ 2 / (4 * S) + c * (1 + a⁻¹) * ‖x‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hsq hc0.le
        have h' : θ * r ^ 2 / (4 * S) = c * (1 + a) * r ^ 2 := by rw [hca]; ring
        linarith only [h, h']
      have h5 : -(r ^ 2) / (4 * σ) =
          -(θ * r ^ 2 / (4 * σ)) + -((1 - θ) * r ^ 2 / (4 * σ)) := by ring
      linarith only [h1, h2, h3, h5]
    have hpre : (4 * Real.pi * σ)⁻¹ = (1 - θ)⁻¹ * (4 * Real.pi * (σ / (1 - θ)))⁻¹ := by
      field_simp
    have h := Real.exp_le_exp.2 hexp
    rw [Real.exp_add, Real.exp_add] at h
    unfold heatKernel
    rw [← hr, hpre]
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ (1 - θ)⁻¹ * (4 * Real.pi * (σ / (1 - θ)))⁻¹ by positivity)
    refine le_of_eq_of_le ?_ (h'.trans_eq ?_) <;> ring
  calc ∫⁻ x, gaussW (c * (1 + a⁻¹)) x * ENNReal.ofReal (heatKernel σ (x - y))
      ≤ ∫⁻ x, ENNReal.ofReal ((1 - θ)⁻¹) * gaussW c y *
          ENNReal.ofReal (heatKernel (σ / (1 - θ)) (x - y)) := by
        refine lintegral_mono fun x => ?_
        rw [gaussW, gaussW, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (key x)
    _ = ENNReal.ofReal ((1 - θ)⁻¹) * gaussW c y := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (show gaussW c y ≠ ⊤ from ENNReal.ofReal_ne_top)), lintegral_heatKernel_sub_right hσ' y, mul_one]
    _ = _ := rfl

/-! ### Slices and slabs -/

/-- Integrating the heat flow of `g ≥ 0` against a weight reduces to the adjoint flow of the
weight. -/
theorem lintegral_mul_heatL_le {μ : Measure Plane} [SFinite μ] {φ g W : Plane → ℝ≥0∞}
    (hφ : Measurable φ) (hg : Measurable g) (hW : Measurable W) {M : ℝ≥0} {σ : ℝ}
    (h : ∀ y, (∫⁻ x, φ x * ENNReal.ofReal (heatKernel σ (x - y)) ∂μ) * g y ≤ M * (W y * g y)) :
    ∫⁻ x, φ x * heatL σ g x ∂μ ≤ M * ∫⁻ y, W y * g y := by
  have hk : Measurable fun p : Plane × Plane => ENNReal.ofReal (heatKernel σ (p.1 - p.2)) :=
    (measurable_heatKernel_uncurry.comp (f := fun p : Plane × Plane => (σ, p.1 - p.2))
      (by fun_prop)).ennreal_ofReal
  have h1 : ∀ x, φ x * heatL σ g x =
      ∫⁻ y, φ x * ENNReal.ofReal (heatKernel σ (x - y)) * g y := by
    intro x
    rw [heatL, ← lintegral_const_mul]
    · simp only [mul_assoc]
    · exact (hk.comp (measurable_prodMk_left (x := x))).mul hg
  have hk1 : ∀ y : Plane, Measurable fun x => φ x * ENNReal.ofReal (heatKernel σ (x - y)) :=
    fun y => hφ.mul ((continuous_heatKernel σ).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hjoint : Measurable fun p : Plane × Plane =>
      φ p.1 * ENNReal.ofReal (heatKernel σ (p.1 - p.2)) * g p.2 :=
    ((hφ.comp measurable_fst).mul hk).mul (hg.comp measurable_snd)
  rw [lintegral_congr h1, lintegral_lintegral_swap hjoint.aemeasurable,
    ← lintegral_const_mul (M : ℝ≥0∞) (f := fun y => W y * g y) (hW.mul hg)]
  refine lintegral_mono fun y => ?_
  rw [lintegral_mul_const _ (hk1 y)]
  exact h y

/-- A uniform bound on the slices gives a bound on the slab. -/
theorem lintegral_prod_le_of_slice {μ : Measure Plane} [SFinite μ] {φ : Plane → ℝ≥0∞}
    (hφ : Measurable φ) {Ψ : HPlane → ℝ≥0∞} (hΨ : Measurable Ψ) {T : ℝ} {B : ℝ≥0∞}
    (h : ∀ s ∈ Ioo 0 T, ∫⁻ x, φ x * Ψ (s, x) ∂μ ≤ B) :
    ∫⁻ z, φ z.2 * Ψ z ∂((volume.restrict (Ioo 0 T)).prod μ) ≤ B * ENNReal.ofReal T := by
  rw [lintegral_prod (fun z : HPlane => φ z.2 * Ψ z) ((hφ.comp measurable_snd).mul hΨ).aemeasurable]
  refine (setLIntegral_mono measurable_const h).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero]

/-- The restriction of Lebesgue measure to a slab is a product measure. -/
theorem volume_restrict_prod (I : Set ℝ) (K : Set Plane) :
    (volume.restrict (I ×ˢ K) : Measure HPlane) = (volume.restrict I).prod (volume.restrict K) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- The restriction of Lebesgue measure to `I × ℝ²` is a product measure. -/
theorem volume_restrict_prod_univ (I : Set ℝ) :
    (volume.restrict (I ×ˢ univ) : Measure HPlane) = (volume.restrict I).prod volume := by
  rw [volume_restrict_prod, Measure.restrict_univ]

/-- The property of the slices of `Ψ` satisfied by the heat flow and by the Duhamel integral: every
weight whose adjoint flow is bounded by `M e^{-c|y|²}` has integral at most `M T` against every
slice. -/
@[expose] def SliceBound (S c : ℝ) (T : ℝ≥0∞) (Ψ : HPlane → ℝ≥0∞) : Prop :=
  ∀ (μ : Measure Plane) [SFinite μ] (φ : Plane → ℝ≥0∞) (M : ℝ≥0), Measurable φ →
    (∀ σ ∈ Ioc 0 S, ∀ y, ∫⁻ x, φ x * ENNReal.ofReal (heatKernel σ (x - y)) ∂μ ≤ M * gaussW c y) →
    ∀ s ∈ Ioo 0 S, ∫⁻ x, φ x * Ψ (s, x) ∂μ ≤ M * T

/-- Under `SliceBound`, the integrals over bounded cylinders are finite. -/
theorem SliceBound.lintegral_cylinder_lt_top {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1)
    {T : ℝ≥0∞} (hT : T < ⊤) {Ψ : HPlane → ℝ≥0∞} (hΨ : Measurable Ψ) (h : SliceBound S c T Ψ)
    (ρ : ℝ) : ∫⁻ z in Ioo 0 S ×ˢ Metric.closedBall 0 ρ, Ψ z < ⊤ := by
  obtain ⟨K, hK⟩ := exists_lintegral_heatKernel_le_gauss hS hc ρ
  have h1 := h (volume.restrict (Metric.closedBall 0 ρ)) (fun _ => 1) K measurable_const
    fun σ hσ y => by simpa only [one_mul, gaussW] using hK σ hσ y
  have h2 := lintegral_prod_le_of_slice (μ := volume.restrict (Metric.closedBall 0 ρ))
    (φ := fun _ => 1) measurable_const hΨ h1
  simp only [one_mul] at h2
  rw [volume_restrict_prod]
  exact h2.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hT)
    ENNReal.ofReal_lt_top)

/-- A function dominated by `Ψ` with `SliceBound` is locally integrable up to `s = 0`. -/
theorem SliceBound.locIntegrableToZero {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1)
    {T : ℝ≥0∞} (hT : T < ⊤) {Ψ : HPlane → ℝ≥0∞} (hΨ : Measurable Ψ) (h : SliceBound S c T Ψ)
    {U : HPlane → ℂ} (hU : StronglyMeasurable U) (hle : ∀ z ∈ slab S, ‖U z‖ₑ ≤ Ψ z) :
    LocIntegrableToZero S U := by
  intro T' hT' K hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨hU.aestronglyMeasurable, ?_⟩
  have hsub : Ioo 0 T' ×ˢ K ⊆ Ioo 0 S ×ˢ Metric.closedBall (0 : Plane) ρ :=
    prod_mono (Ioo_subset_Ioo_right hT'.le) hρ
  refine (setLIntegral_mono hΨ fun z hz => hle z ⟨(hsub hz).1, mem_univ _⟩).trans_lt
    ((lintegral_mono_set hsub).trans_lt (h.lintegral_cylinder_lt_top hS hc hT hΨ ρ))

/-- A function dominated by `Ψ` with `SliceBound` satisfies Tychonoff's growth condition. -/
theorem SliceBound.gaussGrowth {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1)
    {T : ℝ≥0∞} (hT : T < ⊤) {Ψ : HPlane → ℝ≥0∞} (hΨ : Measurable Ψ) (h : SliceBound S c T Ψ)
    {U : HPlane → ℂ} (hle : ∀ z ∈ slab S, ‖U z‖ₑ ≤ Ψ z) : GaussGrowth S U := by
  obtain ⟨c', M, hM⟩ := exists_lintegral_gaussW_heatKernel_le hS hc
  refine ⟨c', ?_⟩
  have h1 := h volume (gaussW c') M (measurable_gaussW c') hM
  have h2 := lintegral_prod_le_of_slice (μ := volume) (measurable_gaussW c') hΨ h1
  refine (setLIntegral_mono (f := fun z : HPlane => gaussW c' z.2 * ‖U z‖ₑ)
    (((measurable_gaussW c').comp measurable_snd).mul hΨ)
    fun z hz => mul_le_mul_right (hle z hz) _).trans_lt ?_
  rw [slab, volume_restrict_prod_univ]
  exact h2.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hT)
    ENNReal.ofReal_lt_top)

/-! ### The adjoint operator applied to a test function -/

/-- `(-∂_s - Δ) η`. -/
@[expose] noncomputable def bwdHeatOp (η : HPlane → ℝ) (z : HPlane) : ℝ :=
  -fderiv ℝ η z es - lap ex η z

/-- `(-∂_s - Δ) η` is continuous. -/
theorem continuous_bwdHeatOp {η : HPlane → ℝ} (hη : ContDiff ℝ ∞ η) :
    Continuous (bwdHeatOp η) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (by simp)
  have h2 : ∀ v : HPlane, ContDiff ℝ ∞ (fun z => fderiv ℝ η z v) := fun v =>
    h1.clm_apply contDiff_const
  unfold bwdHeatOp lap
  exact ((h2 es).continuous.neg).sub <| continuous_finsetSum _ fun j _ =>
    (((h2 (ex j)).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

/-- `(-∂_s - Δ) η` vanishes outside the support of `η`. -/
theorem bwdHeatOp_eq_zero {η : HPlane → ℝ} {z : HPlane} (hz : z ∉ tsupport η) :
    bwdHeatOp η z = 0 := by
  have h1 : fderiv ℝ η z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have h2 : ∀ j : Fin 2, fderiv ℝ (fun y => fderiv ℝ η y (ex j)) z = 0 := fun j => by
    have h : (fun y => fderiv ℝ η y (ex j)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hz).eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]
      simp
    rw [h.fderiv_eq]
    simp
  unfold bwdHeatOp lap
  simp [h1, h2]

/-- A bounded factor vanishing for large `|x|` is integrable against `Ψ` with `SliceBound`. -/
theorem SliceBound.lintegral_eNorm_mul_lt_top {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1)
    {T : ℝ≥0∞} (hT : T < ⊤) {Ψ : HPlane → ℝ≥0∞} (hΨ : Measurable Ψ) (h : SliceBound S c T Ψ)
    {κ : HPlane → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) :
    ∫⁻ z in slab S, ‖κ z‖ₑ * Ψ z < ⊤ := by
  obtain ⟨ρ, hρ⟩ := hκc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hκ.bounded_above_of_compact_support hκc
  have h1 : ∀ z ∈ slab S, ‖κ z‖ₑ * Ψ z ≤
      (Ioo 0 S ×ˢ Metric.closedBall (0 : Plane) ρ).indicator
        (fun z => ENNReal.ofReal B * Ψ z) z := by
    intro z hz
    by_cases hz' : z ∈ tsupport κ
    · have h2 := hρ hz'
      rw [mem_closedBall_zero_iff] at h2
      rw [indicator_of_mem (show z ∈ Ioo 0 S ×ˢ Metric.closedBall (0 : Plane) ρ from
        ⟨hz.1, mem_closedBall_zero_iff.2 ((norm_snd_le z).trans h2)⟩), ← ofReal_norm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB z)) _
    · rw [image_eq_zero_of_notMem_tsupport hz']
      simp
  refine (setLIntegral_mono' (measurableSet_Ioo.prod MeasurableSet.univ) h1).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_closedBall),
    lintegral_const_mul _ hΨ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.lintegral_cylinder_lt_top hS hc hT hΨ ρ)

end Magnetic
