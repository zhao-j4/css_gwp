module

public import css_gwp.Caloric.GaussTension.Duhamel
public import css_gwp.Caloric.GaussTension.Source
public import css_gwp.Magnetic.ParabolicSmoothing
public import css_gwp.Magnetic.ParabolicInterpolation
public import css_gwp.Magnetic.Parabolic.Commuted
public import css_gwp.Magnetic.Heat.Initial
public import css_gwp.Magnetic.Heat.Strichartz
public import css_gwp.Magnetic.Analysis.WeakPartial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The equation for `∂_j G`

`(∂_s - Δ) ∂_j G = ∂_j |𝐃φ|²` classically, and
`∂_j G(s) = e^{sΔ} ∂_j Ḡ + ∫₀^s e^{(s-r)Δ} ∂_j |𝐃φ(r)|² dr`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-! ### The equation for `∂_j G` -/

/-- `∂_j G` as a complex function. -/
@[expose] noncomputable def dGauss (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (j : Fin 2)
    (z : HPlane) : ℂ :=
  fderiv ℝ (gaussC A φ) z (ex j)

/-- `∂_j |𝐃φ|²` as a complex function. -/
@[expose] noncomputable def dSource (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (j : Fin 2)
    (z : HPlane) : ℂ :=
  fderiv ℝ (gaussSource A φ) z (ex j)

/-- `∂_j G` is smooth on the slab. -/
theorem contDiffOn_dGauss (h : IsCaloricFlow S X A φ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (dGauss A φ j) (slab S) :=
  contDiffOn_fderiv_apply (isOpen_slab S) (contDiffOn_gaussC h) (ex j)

/-- `∂_j |𝐃φ|²` is smooth on the slab. -/
theorem contDiffOn_dSource (h : IsCaloricFlow S X A φ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (dSource A φ j) (slab S) :=
  contDiffOn_fderiv_apply (isOpen_slab S) (contDiffOn_gaussSource h) (ex j)

/-- For the zero connection `𝐃_v` is `∂_v`. -/
theorem covD_zero_connection (v : HPlane) (Φ : HPlane → ℂ) :
    covD (0 : HPlane → HPlane →L[ℝ] ℝ) v Φ = fun z => fderiv ℝ Φ z v := by
  funext z
  simp [covD_apply]

private theorem iterD_zero_fun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : List (Fin 2)) : iterD ex J (0 : HPlane → F) = 0 := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext z
    change fderiv ℝ (iterD ex J (0 : HPlane → F)) z (ex j) = 0
    rw [ih]
    simp

private theorem magField_zero_conn : magField (0 : HPlane → HPlane →L[ℝ] ℝ) = 0 := by
  funext z
  simp [magField, curv_apply]

/-- The zero connection solves the Yang–Mills heat flow. -/
theorem gauss_isYMHeatFlow_zero (S : ℝ) : IsYMHeatFlow S 0 := by
  refine ⟨contDiffOn_const, fun z _ j => ?_⟩
  have h : ∀ v w : HPlane, curv (0 : HPlane → HPlane →L[ℝ] ℝ) v w = 0 := fun v w => by
    funext y
    simp [curv_apply]
  simp [h]

/-- The zero connection has zero magnetic data. -/
theorem gauss_hasMagneticData_zero (S : ℝ) : HasMagneticData S 0 0 := by
  refine ⟨?_, fun K _ => ?_⟩
  · rw [magField_zero_conn]
    exact MemLp.zero
  · rw [magField_zero_conn]
    simp

/-- `(∂_s - Δ) G = |𝐃φ|²`, complex form. -/
theorem parOp_zero_gaussC (h : IsCaloricFlow S X A φ) {z : HPlane} (hz : z ∈ slab S) :
    parOp 0 (gaussC A φ) z = gaussSource A φ z := by
  have hΩ := isOpen_slab S
  have hof : ∀ (f : HPlane → ℝ) (y : HPlane) (v : HPlane), DifferentiableAt ℝ f y →
      fderiv ℝ (fun w => (f w : ℂ)) y v = (fderiv ℝ f y v : ℂ) := fun f y v hf =>
    fderiv_ofReal hf v
  have hG := contDiffOn_gaussField h
  have hd : ∀ y ∈ slab S, DifferentiableAt ℝ (gaussField A φ) y := fun y hy =>
    (hG.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hd2 : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ (gaussField A φ) y v) z := fun v =>
    ((contDiffOn_fderiv_apply hΩ hG v).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have h1 : ∀ v, (fun y => fderiv ℝ (gaussC A φ) y v) =ᶠ[𝓝 z]
      fun y => (fderiv ℝ (gaussField A φ) y v : ℂ) := fun v => by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact hof _ y v (hd y hy)
  have key := heat_gaussField h.ym h.smooth h.eq hz
  rw [parOp, covLap]
  simp only [covD_zero_connection]
  have e0 := (h1 es).self_of_nhds
  dsimp only at e0
  rw [e0]
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ (gaussC A φ) y (ex j)) z (ex j) =
      (fderiv ℝ (fun y => fderiv ℝ (gaussField A φ) y (ex j)) z (ex j) : ℂ) := fun j => by
    rw [(h1 (ex j)).fderiv_eq]
    exact hof _ z _ (hd2 (ex j))
  simp only [h2]
  rw [gaussSource, ← key, lap]
  push_cast
  rfl

/-- `(∂_s - Δ) ∂_j G = ∂_j |𝐃φ|²`. -/
theorem parOp_zero_dGauss (h : IsCaloricFlow S X A φ) (j : Fin 2) {z : HPlane} (hz : z ∈ slab S) :
    parOp 0 (dGauss A φ j) z = dSource A φ j z := by
  obtain ⟨c, _, hc⟩ := parOp_iterCovD [j]
  have key := hc S 0 (gaussC A φ) (gaussSource A φ) (gauss_isYMHeatFlow_zero S) (contDiffOn_gaussC h)
    (fun z hz => parOp_zero_gaussC h hz) z hz
  have e1 : ∀ f : HPlane → ℂ, iterCovD (0 : HPlane → HPlane →L[ℝ] ℝ) ex [j] f =
      fun z => fderiv ℝ f z (ex j) := fun f => covD_zero_connection (ex j) f
  rw [e1, e1] at key
  change parOp 0 (fun z => fderiv ℝ (gaussC A φ) z (ex j)) z = _
  rw [key]
  have h0 : ∀ ab : List (Fin 2) × List (Fin 2),
      c ab.1 ab.2 * ((iterD ex ab.1 (magField (0 : HPlane → HPlane →L[ℝ] ℝ)) z : ℝ) : ℂ) *
        iterCovD 0 ex ab.2 (gaussC A φ) z = 0 := fun ab => by
    rw [magField_zero_conn, iterD_zero_fun]
    simp
  simp only [h0, finsum_zero, zero_add]
  rfl

/-! ### The Duhamel formula for `∂_j G` -/

private theorem aesm_heat_slice {f : HPlane → ℂ} (hf : ContinuousOn f (slab S)) {s : ℝ}
    (hs : s ≤ S) (x : Plane) :
    AEStronglyMeasurable (fun r => heat (s - r) (fun y => f (r, y)) x)
      (volume.restrict (Ioo 0 s)) := by
  have hm : AEStronglyMeasurable (fun q : ℝ × Plane => heatKernel (s - q.1) (x - q.2) • f q)
      ((volume.restrict (Ioo 0 s)).prod (volume : Measure Plane)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
    refine ContinuousOn.smul (f := fun q : ℝ × Plane => heatKernel (s - q.1) (x - q.2)) ?_
      (hf.mono (prod_mono (Ioo_subset_Ioo_right hs) Subset.rfl))
    intro q hq
    have h1 : 0 < s - q.1 := sub_pos.2 hq.1.2
    refine ContinuousAt.continuousWithinAt ?_
    have h2 : ContinuousAt (fun p : ℝ × Plane => heatKernel p.1 p.2) (s - q.1, x - q.2) :=
      contDiffOn_heatKernel.continuousOn.continuousAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h1, mem_univ _⟩)
    exact h2.comp (f := fun q : ℝ × Plane => (s - q.1, x - q.2))
      (by fun_prop : Continuous fun q : ℝ × Plane => (s - q.1, x - q.2)).continuousAt
  exact hm.integral_prod_right'

private theorem hasWeakPartial_slice {f : Plane → ℂ} (hf : ContDiff ℝ 1 f) (j : Fin 2) :
    HasWeakPartial j f (fun x => fderiv ℝ f x (e j)) := by
  have hdf : Continuous fun x => fderiv ℝ f x (e j) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hf.continuous.locallyIntegrable, hdf.locallyIntegrable, fun ψ hψ hψc => ?_⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x (e j) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (𝕜 := ℝ)
    (f := ψ) (g := f) (v := e j)
    ((hdψ.smul hf.continuous).integrable_of_hasCompactSupport
      ((hψc.fderiv_apply ℝ (e j)).smul_right))
    ((hψ.continuous.smul hdf).integrable_of_hasCompactSupport hψc.smul_right)
    ((hψ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hψc.smul_right)
    (fun x _ => (hψ1.differentiable one_ne_zero).differentiableAt)
    (fun x _ => (hf.differentiable one_ne_zero).differentiableAt)
  rw [key, neg_neg]

/-- The slices of `|𝐃φ|²` are `C¹`. -/
theorem contDiff_gaussSource_slice (h : IsCaloricFlow S X A φ) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    ContDiff ℝ 1 fun x => gaussSource A φ (r, x) := by
  have h1 : ContDiffOn ℝ 1 (gaussSource A φ) (slab S) :=
    (contDiffOn_gaussSource h).of_le (by exact_mod_cast le_top)
  refine contDiffOn_univ.1 (h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ => ?_)
  exact ⟨hr, mem_univ _⟩

/-- `∂_j |𝐃φ|²` is the derivative of the slice. -/
theorem dSource_slice (h : IsCaloricFlow S X A φ) (j : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 S)
    (x : Plane) : fderiv ℝ (fun y => gaussSource A φ (r, y)) x (e j) = dSource A φ j (r, x) :=
  (iterD_slice (contDiffOn_gaussSource h) hr [j] x).symm

/-- `∂_j |𝐃φ(s)|² ∈ L²`. -/
theorem memLp_dSource_slice (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) {r : ℝ}
    (hr : r ∈ Ioo 0 S) : MemLp (fun x => dSource A φ j (r, x)) 2 volume :=
  memLp_iterD_gaussSource hS h hF hr [j] (by simp)

/-- `∂_j Ḡ` is the weak derivative of `Ḡ`, complex form. -/
theorem hasWeakPartial_gauss_data (X : FEConfig) (j : Fin 2) :
    HasWeakPartial j (fun x => (X.G x : ℂ)) (fun x => (X.dG j x : ℂ)) := by
  have hw : HasWeakDeriv univ (e j) X.G (X.dG j) := X.weak_dG j
  refine ⟨X.memLp_G_top.ofReal.locallyIntegrable le_top,
    (X.memLp_dG j).ofReal.locallyIntegrable one_le_two, fun ψ hψ hψc => ?_⟩
  have key := hw.2.2 ψ hψ hψc (subset_univ _)
  have e1 : (fun x => fderiv ℝ ψ x (e j) • (X.G x : ℂ)) =
      fun x => ((fderiv ℝ ψ x (e j) • X.G x : ℝ) : ℂ) := by
    funext x
    simp [Complex.real_smul]
  have e2 : (fun x => ψ x • (X.dG j x : ℂ)) = fun x => ((ψ x • X.dG j x : ℝ) : ℂ) := by
    funext x
    simp [Complex.real_smul]
  rw [e1, e2, integral_complex_ofReal, integral_complex_ofReal, key, Complex.ofReal_neg]

/-- `∂_j` commutes with the Duhamel integral of `|𝐃φ|²`. -/
theorem hasDerivAt_duhamel_gaussSource (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) {s : ℝ}
    (hs : s ∈ Ioo 0 S) (x : Plane) :
    HasDerivAt (fun t : ℝ => duhamel (gaussSource A φ) (s, x + t • e j))
      (∫ r in Ioo 0 s, heat (s - r) (fun y => dSource A φ j (r, y)) x) 0 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaussSource_le hS h hF
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  set L : ℝ := (2 * M ^ 2).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hMM : (2 * M ^ 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hM)
  have hs0 : 0 < s := hs.1
  set N := gaussSource A φ with hN
  have hrS : ∀ r ∈ Ioo 0 s, r ∈ Ioo 0 S := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
  have hL1 : ∀ r ∈ Ioo 0 s, (eLpNorm (fun y => N (r, y)) 1 volume).toReal ≤ L := by
    intro r hr
    refine ENNReal.toReal_mono hMM ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      (continuous_gaussSource_slice h (hrS r hr)).aestronglyMeasurable]
    exact lintegral_gaussSource_slice_le h (hrS r hr) (hb r (hrS r hr))
  have hK1 : ∀ r ∈ Ioo 0 s, s / 2 < r → ∀ y, ‖N (r, y)‖ ≤ 2 * K / s := by
    intro r hr hr2 y
    refine (hK r (hrS r hr) y).trans ?_
    rw [div_le_div_iff₀ hr.1 hs0]
    nlinarith only [hr2, hK0]
  have hadm : ∀ r ∈ Ioo 0 s, HeatAdm (fun y => N (r, y)) := fun r hr =>
    heatAdm_of_memLp le_rfl (memLp_one_gaussSource_slice h (hrS r hr))
  set F : ℝ → ℝ → ℂ := fun t r => heat (s - r) (fun y => N (r, y)) (x + t • e j) with hFdef
  set F' : ℝ → ℝ → ℂ := fun t r =>
    heat (s - r) (fun y => dSource A φ j (r, y)) (x + t • e j) with hF'def
  have hderiv : ∀ r ∈ Ioo 0 s, ∀ t,
      fderiv ℝ (heat (s - r) fun y => N (r, y)) (x + t • e j) (e j) = F' t r := by
    intro r hr t
    have ht : 0 < s - r := sub_pos.2 hr.2
    refine fderiv_heat_of_hasWeakPartial (hadm r hr)
      (heatAdm_of_memLp one_le_two (memLp_dSource_slice hS h hF j (hrS r hr))) ?_ ht _
    have := hasWeakPartial_slice (contDiff_gaussSource_slice h (hrS r hr)) j
    rwa [show (fun y => fderiv ℝ (fun y => gaussSource A φ (r, y)) y (e j)) =
      fun y => dSource A φ j (r, y) from funext fun y => dSource_slice h j (hrS r hr) y] at this
  set bound : ℝ → ℝ := fun r => 2 * (s / 2) ^ (-(1 / 2) - 1 : ℝ) * L +
    2 * (s - r) ^ (-(1 / 2) : ℝ) * (2 * K / s) with hbound
  have hFm : ∀ t, AEStronglyMeasurable (F t) (volume.restrict (Ioo 0 s)) := fun t =>
    aesm_heat_slice (contDiffOn_gaussSource h).continuousOn hs.2.le _
  have hFi : Integrable (F 0) (volume.restrict (Ioo 0 s)) := by
    refine Integrable.mono' (g := fun _ => (s / 2)⁻¹ * L + 2 * K / s)
      (integrableOn_const measure_Ioo_lt_top.ne) (hFm 0)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
    have ht : 0 < s - r := sub_pos.2 hr.2
    have hc0 : 0 ≤ 2 * K / s := div_nonneg (mul_nonneg zero_le_two hK0) hs0.le
    rcases le_or_gt r (s / 2) with hr2 | hr2
    · have h1 := norm_heat_le_of_memLp ht le_rfl (memLp_one_gaussSource_slice h (hrS r hr))
        (x + (0 : ℝ) • e j)
      rw [show (-((1 : ℝ≥0∞)⁻¹).toReal) = -1 by simp, Real.rpow_neg_one] at h1
      have h3 : (s - r)⁻¹ ≤ (s / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      refine h1.trans ((mul_le_mul h3 (hL1 r hr) ENNReal.toReal_nonneg (by positivity)).trans ?_)
      exact le_add_of_nonneg_right hc0
    · refine (norm_heat_le_of_bound ht (Eventually.of_forall (hK1 r hr hr2)) _).trans ?_
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) hL0)
  have hbi : Integrable bound (volume.restrict (Ioo 0 s)) := by
    have h1 : IntegrableOn (fun r : ℝ => (s - r) ^ (-(1 / 2) : ℝ)) (Ioo 0 s) := by
      have h2 : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) volume 0 s :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h3 := (h2.comp_sub_left s).symm
      simp only [sub_self, sub_zero] at h3
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le).1 h3).mono_set
        Ioo_subset_Ioc_self
    refine (integrableOn_const measure_Ioo_lt_top.ne).add ?_
    exact (h1.const_mul 2).mul_const (2 * K / s)
  have hbd : ∀ᵐ r ∂volume.restrict (Ioo 0 s), ∀ t ∈ (univ : Set ℝ), ‖F' t r‖ ≤ bound r := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr t _ => ?_
    have ht : 0 < s - r := sub_pos.2 hr.2
    have hc0 : 0 ≤ 2 * K / s := div_nonneg (mul_nonneg zero_le_two hK0) hs0.le
    rw [← hderiv r hr t]
    rcases le_or_gt r (s / 2) with hr2 | hr2
    · have h1 := norm_fderiv_heat_le_of_memLp ht le_rfl
        (memLp_one_gaussSource_slice h (hrS r hr)) j (x + t • e j)
      rw [show (-(1 / 2) - ((1 : ℝ≥0∞)⁻¹).toReal : ℝ) = -(1 / 2) - 1 by simp] at h1
      have h3 : (s - r) ^ (-(1 / 2) - 1 : ℝ) ≤ (s / 2) ^ (-(1 / 2) - 1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) (hL1 r hr)
        ENNReal.toReal_nonneg (by positivity)).trans ?_)
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg ht.le _)) hc0)
    · refine (norm_fderiv_heat_le_of_bound
        (continuous_gaussSource_slice h (hrS r hr)).aestronglyMeasurable ht
        (Eventually.of_forall (hK1 r hr hr2)) j _).trans ?_
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) hL0)
  have hdiff : ∀ᵐ r ∂volume.restrict (Ioo 0 s), ∀ t ∈ (univ : Set ℝ),
      HasDerivAt (fun t => F t r) (F' t r) t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr t _ => ?_
    have ht : 0 < s - r := sub_pos.2 hr.2
    have h1 : HasDerivAt (fun t : ℝ => x + t • e j) (e j) t := by
      simpa using ((hasDerivAt_id t).smul_const (e j)).const_add x
    have h2 := ((differentiable_heat (hadm r hr) ht).differentiableAt
      (x := x + t • e j)).hasFDerivAt.comp_hasDerivAt t h1
    rw [hderiv r hr t] at h2
    exact h2
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 s))
    (F := F) (F' := F') (bound := bound) (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (Eventually.of_forall hFm) hFi
    (aesm_heat_slice (contDiffOn_dSource h j).continuousOn hs.2.le _) hbd hbi hdiff).2
  have e0 : (∫ r in Ioo 0 s, heat (s - r) (fun y => dSource A φ j (r, y)) x) =
      ∫ r in Ioo 0 s, F' 0 r := by
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp [hF'def]
  rw [e0]
  exact key

/-- `∂_j G(s) = e^{sΔ} ∂_j Ḡ + ∫₀^s e^{(s-r)Δ} ∂_j |𝐃φ(r)|² dr`. -/
theorem dGauss_eq_duhamel (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) {s : ℝ}
    (hs : s ∈ Ioo 0 S) (x : Plane) :
    dGauss A φ j (s, x) = heat s (fun y => (X.dG j y : ℂ)) x +
      ∫ r in Ioo 0 s, heat (s - r) (fun y => dSource A φ j (r, y)) x := by
  have hG : MemLp (fun x => (X.G x : ℂ)) ⊤ volume := X.memLp_G_top.ofReal
  have hadm := heatAdm_of_memLp le_top hG
  have h1 : HasDerivAt (fun t : ℝ => x + t • e j) (e j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
  have hx : x + (0 : ℝ) • e j = x := by simp
  have d1 : HasDerivAt (fun t : ℝ => heat s (fun x => (X.G x : ℂ)) (x + t • e j))
      (heat s (fun y => (X.dG j y : ℂ)) x) 0 := by
    have h2 := ((differentiable_heat hadm hs.1).differentiableAt
      (x := x + (0 : ℝ) • e j)).hasFDerivAt.comp_hasDerivAt 0 h1
    rw [hx, fderiv_heat_of_hasWeakPartial hadm
      (heatAdm_of_memLp one_le_two (X.memLp_dG j).ofReal) (hasWeakPartial_gauss_data X j) hs.1] at h2
    exact h2
  have d2 := d1.add (hasDerivAt_duhamel_gaussSource hS h hF j hs x)
  have d3 : HasDerivAt (fun t : ℝ => gaussC A φ (s, x + t • e j))
      (dGauss A φ j (s, x)) 0 := by
    have hz : ((s, x) : HPlane) ∈ slab S := ⟨hs, mem_univ _⟩
    have h2 : HasDerivAt (fun t : ℝ => ((s, x + t • e j) : HPlane)) (ex j) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk h1
    have h3 : DifferentiableAt ℝ (gaussC A φ) (s, x + (0 : ℝ) • e j) := by
      rw [hx]
      exact ((contDiffOn_gaussC h).contDiffAt ((isOpen_slab S).mem_nhds hz)).differentiableAt
        (by simp)
    have h4 := h3.hasFDerivAt.comp_hasDerivAt 0 h2
    rw [hx] at h4
    exact h4
  refine d3.unique (d2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  have hz : ((s, x + t • e j) : HPlane) ∈ slab S := ⟨hs, mem_univ _⟩
  exact gaussField_eq_duhamel hS h hF hz

end Magnetic
