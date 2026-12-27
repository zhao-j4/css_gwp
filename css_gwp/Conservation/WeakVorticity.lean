module

public import css_gwp.Conservation.Defs
public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Analysis.WeakDeriv
public import css_gwp.Caloric.CoulombGauge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The vorticity of a finite-energy configuration (Appendix A, Lemma A.3)

The identity (A.6) `ω(A, φ) = (1 - |φ|²) F₁₂ + 2 Im(conj(𝐃₁φ) 𝐃₂φ)` for `(A, φ) ∈ 𝔈`, in the sense
of distributions, and the decomposition of the charge current into `L² + L^{4/3}`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### The curl of `Im(conj φ ∇φ)` -/

/-- The curl identity for a smooth complex function. -/
private lemma integral_curl_of_contDiff {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    (∫ x, fderiv ℝ η x (e 0) * (conj (u x) * fderiv ℝ u x (e 1)).im) -
        ∫ x, fderiv ℝ η x (e 1) * (conj (u x) * fderiv ℝ u x (e 0)).im =
      -∫ x, η x * (2 * (conj (fderiv ℝ u x (e 0)) * fderiv ℝ u x (e 1)).im) := by
  have hd : ∀ v : Plane, ContDiff ℝ ∞ fun x => fderiv ℝ u x v := fun v =>
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  set w : Plane → Plane → ℝ := fun v x => (conj (u x) * fderiv ℝ u x v).im with hw
  have hws : ∀ v, ContDiff ℝ ∞ (w v) := fun v =>
    Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hu).mul (hd v))
  have hdw : ∀ v z x, fderiv ℝ (w v) x z =
      (conj (u x) * fderiv ℝ (fun y => fderiv ℝ u y v) x z +
        fderiv ℝ u x v * conj (fderiv ℝ u x z)).im := by
    intro v z x
    have h1 : HasFDerivAt (fun y => conj (u y))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
        (hu.differentiable (by simp) x).hasFDerivAt
    have h2 := h1.mul ((hd v).differentiable (by simp) x).hasFDerivAt
    have h3 : HasFDerivAt (w v) _ x := Complex.imCLM.hasFDerivAt.comp x h2
    rw [h3.fderiv]
    rfl
  have hsym : ∀ x, fderiv ℝ (fun y => fderiv ℝ u y (e 1)) x (e 0) =
      fderiv ℝ (fun y => fderiv ℝ u y (e 0)) x (e 1) := by
    intro x
    have hs : IsSymmSndFDerivAt ℝ u x :=
      hu.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply hdu (differentiableAt_const _),
      fderiv_clm_apply hdu (differentiableAt_const _)]
    simpa using hs.eq (e 0) (e 1)
  have hwk : ∀ v z, ∫ x, fderiv ℝ η x z * w v x = -∫ x, η x * fderiv ℝ (w v) x z := by
    intro v z
    have h := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      ((hws v).of_le (by simp)).contDiffOn z
    simpa only [smul_eq_mul] using h.2.2 η hη hc (subset_univ _)
  have hint : ∀ v z, Integrable fun x => η x * fderiv ℝ (w v) x z := by
    intro v z
    exact (hη.continuous.mul (((hws v).continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  change (∫ x, fderiv ℝ η x (e 0) * w (e 1) x) - ∫ x, fderiv ℝ η x (e 1) * w (e 0) x = _
  rw [hwk, hwk, neg_sub_neg, ← integral_sub (hint _ _) (hint _ _), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hdw, hsym]
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Weighted pairing `∫ h Im(conj u v)` is continuous for `u, v ∈ L²`. -/
private lemma tendsto_integral_im_conj_mul {u v : ℕ → Plane → ℂ} {f g : Plane → ℂ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : ∀ n, MemLp (v n) 2 volume) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hul : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0))
    (hvl : Tendsto (fun n => eLpNorm (v n - g) 2 volume) atTop (𝓝 0)) {h : Plane → ℝ}
    (hh : Continuous h) (hc : HasCompactSupport h) :
    Tendsto (fun n => ∫ x, h x * (conj (u n x) * v n x).im) atTop
      (𝓝 (∫ x, h x * (conj (f x) * g x).im)) := by
  obtain ⟨M, hM⟩ := hh.bounded_above_of_compact_support hc
  have hhm : MemLp (fun x => (h x : ℂ)) ⊤ volume :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp hh).aestronglyMeasurable M
      (Eventually.of_forall fun x => by simpa using hM x)
  have hmul : ∀ w : Plane → ℂ, MemLp w 2 volume → MemLp (fun x => (h x : ℂ) * w x) 2 volume :=
    fun w hw => MemLp.fun_mul hhm hw
  have key : ∀ (a b : Plane → ℂ) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume),
      (inner ℂ (ha.toLp a) ((hmul b hb).toLp _)).im = ∫ x, h x * (conj (a x) * b x).im := by
    intro a b ha hb
    have hi : Integrable fun x => (h x : ℂ) * (conj (a x) * b x) := by
      refine ((L2.integrable_inner (𝕜 := ℂ) (ha.toLp a) ((hmul b hb).toLp _))).congr ?_
      filter_upwards [ha.coeFn_toLp, (hmul b hb).coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      ring
    have h1 : inner ℂ (ha.toLp a) ((hmul b hb).toLp _) =
        ∫ x, (h x : ℂ) * (conj (a x) * b x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha.coeFn_toLp, (hmul b hb).coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      ring
    rw [h1]
    change RCLike.im (∫ x, (h x : ℂ) * (conj (a x) * b x)) = _
    rw [← integral_im hi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact Complex.im_ofReal_mul _ _
  have t1 : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).2 hul
  have t2 : Tendsto (fun n => (hmul (v n) (hv n)).toLp _) atTop (𝓝 ((hmul g hg).toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => hmul (v n) (hv n)) _
      (hmul g hg)).2 ?_
    have hb : ∀ n, eLpNorm ((fun x => (h x : ℂ) * v n x) - fun x => (h x : ℂ) * g x) 2 volume ≤
        ENNReal.ofReal M * eLpNorm (v n - g) 2 volume := by
      intro n
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hmul _ (hv n)).sub (hmul g hg)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_) 2
      simp only [Pi.sub_apply, ← mul_sub, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hvl
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hb
  have := (Complex.continuous_im.tendsto _).comp (t1.inner (𝕜 := ℂ) t2)
  simp only [Function.comp_def, fun n => key (u n) (v n) (hu n) (hv n), key f g hf hg] at this
  exact this

/-- The curl of `Im(conj φ ∇φ)` is `2 Im(conj(∂₁φ) ∂₂φ)`, for `φ` with `φ, ∇φ ∈ L²_loc`. -/
private lemma integral_curl_im_conj {φ : Plane → ℂ} {g : Fin 2 → Plane → ℂ}
    (hd : ∀ k, HasWeakDeriv univ (e k) φ (g k))
    (hφ : ∀ K, IsCompact K → MemLp φ 2 (volume.restrict K))
    (hg : ∀ k K, IsCompact K → MemLp (g k) 2 (volume.restrict K)) {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    (∫ x, fderiv ℝ η x (e 0) * (conj (φ x) * g 1 x).im) -
        ∫ x, fderiv ℝ η x (e 1) * (conj (φ x) * g 0 x).im =
      -∫ x, η x * (2 * (conj (g 0 x) * g 1 x).im) := by
  set S := cthickening 1 (tsupport η) with hSdef
  have hS : IsCompact S := IsCompact.cthickening hc
  have hsub : tsupport η ⊆ S := self_subset_cthickening _
  set f := S.indicator φ with hfdef
  set h : Fin 2 → Plane → ℂ := fun k => S.indicator (g k) with hhdef
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 (hφ S hS)
  have hh : ∀ k, MemLp (h k) 2 volume := fun k =>
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 (hg k S hS)
  have hfl : LocallyIntegrable f := hf.locallyIntegrable (by norm_num)
  set u : ℕ → Plane → ℂ := fun n => moll n f with hudef
  set v : Fin 2 → ℕ → Plane → ℂ := fun k n => moll n (h k) with hvdef
  have hus : ∀ n, ContDiff ℝ ∞ (u n) := fun n => contDiff_moll n hfl
  have hum : ∀ n, MemLp (u n) 2 volume := fun n => memLp_moll (by norm_num) (by norm_num) n hf
  have hvm : ∀ k n, MemLp (v k n) 2 volume := fun k n =>
    memLp_moll (by norm_num) (by norm_num) n (hh k)
  have hul : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_moll_sub (by norm_num) (by norm_num) hf
  have hvl : ∀ k, Tendsto (fun n => eLpNorm (v k n - h k) 2 volume) atTop (𝓝 0) := fun k =>
    tendsto_eLpNorm_moll_sub (by norm_num) (by norm_num) (hh k)
  have hder : ∀ k n, ∀ x ∈ tsupport η, fderiv ℝ (u n) x (e k) = v k n x := by
    intro k n x hx
    refine (hd k).fderiv_moll_indicator hS (subset_univ _) ?_
    refine (closedBall_subset_closedBall ?_).trans (closedBall_subset_cthickening hx 1)
    change 1 / ((n : ℝ) + 2) ≤ 1
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hdη : ∀ z : Plane, Continuous fun x => fderiv ℝ η x z := fun z =>
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdηc : ∀ z : Plane, HasCompactSupport fun x => fderiv ℝ η x z := fun z =>
    hc.fderiv_apply ℝ z
  have hdη0 : ∀ z : Plane, ∀ x ∉ tsupport η, fderiv ℝ η x z = 0 := fun z x hx =>
    fderiv_eq_zero_of_notMem_of_tsupport_subset Subset.rfl hx
  have hn : ∀ n, (∫ x, fderiv ℝ η x (e 0) * (conj (u n x) * v 1 n x).im) -
      (∫ x, fderiv ℝ η x (e 1) * (conj (u n x) * v 0 n x).im) =
      -∫ x, η x * (2 * (conj (v 0 n x) * v 1 n x).im) := by
    intro n
    have e1 : ∀ z : Plane, ∀ k, (fun x => fderiv ℝ η x z * (conj (u n x) * v k n x).im) =
        fun x => fderiv ℝ η x z * (conj (u n x) * fderiv ℝ (u n) x (e k)).im := by
      intro z k
      funext x
      by_cases hx : x ∈ tsupport η
      · rw [hder k n x hx]
      · rw [hdη0 z x hx, zero_mul, zero_mul]
    have e2 : (fun x => η x * (2 * (conj (v 0 n x) * v 1 n x).im)) =
        fun x => η x * (2 * (conj (fderiv ℝ (u n) x (e 0)) * fderiv ℝ (u n) x (e 1)).im) := by
      funext x
      by_cases hx : x ∈ tsupport η
      · rw [hder 0 n x hx, hder 1 n x hx]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
    rw [e1, e1, e2]
    exact integral_curl_of_contDiff (hus n) hη hc
  have t1 := tendsto_integral_im_conj_mul hum (hvm 1) hf (hh 1) hul (hvl 1)
    (hdη (e 0)) (hdηc (e 0))
  have t2 := tendsto_integral_im_conj_mul hum (hvm 0) hf (hh 0) hul (hvl 0)
    (hdη (e 1)) (hdηc (e 1))
  have t3 := tendsto_integral_im_conj_mul (hvm 0) (hvm 1) (hh 0) (hh 1) (hvl 0) (hvl 1)
    hη.continuous hc
  have e3 : ∀ n, (∫ x, η x * (2 * (conj (v 0 n x) * v 1 n x).im)) =
      2 * ∫ x, η x * (conj (v 0 n x) * v 1 n x).im := by
    intro n
    rw [← integral_const_mul]
    simp only [mul_left_comm]
  have lim := tendsto_nhds_unique (t1.sub t2)
    ((t3.const_mul 2).neg.congr fun n => by rw [hn, e3])
  have r1 : ∀ z : Plane, ∀ k, (∫ x, fderiv ℝ η x z * (conj (f x) * h k x).im) =
      ∫ x, fderiv ℝ η x z * (conj (φ x) * g k x).im := by
    intro z k
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [hfdef, hhdef, indicator_of_mem (hsub hx)]
    · simp only [hdη0 z x hx, zero_mul]
  have r2 : (∫ x, η x * (conj (h 0 x) * h 1 x).im) =
      ∫ x, η x * (conj (g 0 x) * g 1 x).im := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [hhdef, indicator_of_mem (hsub hx)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [r1, r1, r2] at lim
  rw [lim, ← integral_const_mul]
  simp only [mul_left_comm]

/-! ### The identity (A.6) -/

private lemma conn_apply_e (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn a x (e j) = a j x := by
  simp [conn, e, Fin.sum_univ_two, PiLp.single_apply]
  fin_cases j <;> simp

private lemma holder442 : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩

/-- `φ ∈ L⁴_loc` for a finite-energy configuration. -/
private lemma memLp_four_φ (X : FEConfig) {K : Set Plane} (hK : IsCompact K) :
    MemLp X.φ 4 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hm : AEStronglyMeasurable X.φ (volume.restrict K) :=
    (X.memLp_restrict_φ K hK).aestronglyMeasurable
  have h2 : MemLp (fun x => ‖X.φ x‖ ^ (2 : ℝ≥0∞).toReal) (4 / 2) (volume.restrict K) := by
    have e42 : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    rw [e42]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine MemLp.mono' (g := fun x => 1 + |1 - ‖X.φ x‖ ^ 2|)
      ((memLp_const 1).add (X.memLp_charge.restrict K).abs) (hm.norm.pow 2)
      (Eventually.of_forall fun x => ?_)
    have h1 := neg_le_abs (1 - ‖X.φ x‖ ^ 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith
  exact (memLp_norm_rpow_iff hm (by norm_num) (by norm_num)).1 h2

/-- (A.6) for finite-energy configurations: `ω(A, φ)`, taken in the sense of distributions, is the
integrable function `(1 - |φ|²) F₁₂ + 2 Im(conj(𝐃₁φ) 𝐃₂φ)`. -/
theorem vorticity_identity (X : FEConfig) :
    Integrable X.vort ∧ HasWeakCurl (fun k x => X.a k x + X.current k x) X.vort := by
  have hF : MemLp X.F 2 volume := (X.memLp_da 0 1).sub (X.memLp_da 1 0)
  have i1 : Integrable fun x => (1 - ‖X.φ x‖ ^ 2) * X.F x := X.memLp_charge.integrable_mul hF
  have i2 : Integrable fun x => (conj (X.Dφ 0 x) * X.Dφ 1 x).im :=
    ((X.memLp_Dφ 0).star.integrable_mul (X.memLp_Dφ 1)).im
  have hvort : Integrable X.vort := i1.add (i2.const_mul 2)
  refine ⟨hvort, hvort.locallyIntegrable, fun η hη hc => ?_⟩
  have := holder442
  have hφ2 := X.memLp_restrict_φ
  have hφ4 : ∀ K, IsCompact K → MemLp X.φ 4 (volume.restrict K) := fun K hK => memLp_four_φ X hK
  set g : Fin 2 → Plane → ℂ := fun k x => X.Dφ k x + Complex.I * (X.a k x : ℂ) * X.φ x with hgdef
  have hd : ∀ k, HasWeakDeriv univ (e k) X.φ (g k) := by
    intro k
    have h := (X.weak_Dφ k).2
    simp only [conn_apply_e] at h
    exact h
  have haφ : ∀ k K, IsCompact K →
      MemLp (fun x => (X.a k x : ℂ) * X.φ x) 2 (volume.restrict K) := fun k K hK =>
    MemLp.fun_mul (r := 2) ((X.memLp_a k).ofReal.restrict K) (hφ4 K hK)
  have hg : ∀ k K, IsCompact K → MemLp (g k) 2 (volume.restrict K) := by
    intro k K hK
    refine (((X.memLp_Dφ k).restrict K).add ((haφ k K hK).const_mul Complex.I)).ae_eq
      (Eventually.of_forall fun x => ?_)
    simp only [hgdef, Pi.add_apply, mul_assoc]
  have hB := integral_curl_im_conj hd hφ2 hg hη hc
  -- local integrability
  have li : ∀ f : Plane → ℝ, (∀ K, IsCompact K → Integrable f (volume.restrict K)) →
      LocallyIntegrable f := fun f h => (locallyIntegrable_iff).2 fun K hK => h K hK
  set ρ : Plane → ℝ := fun x => ‖X.φ x‖ ^ 2 with hρ
  have hρ2 : ∀ K, IsCompact K → MemLp ρ 2 (volume.restrict K) := by
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine ((memLp_const 1).sub (X.memLp_charge.restrict K)).ae_eq
      (Eventually.of_forall fun x => ?_)
    simp [hρ]
  -- the weak derivative of `|φ|²`
  have hρd : ∀ k, HasWeakDeriv univ (e k) ρ (fun x => 2 * (conj (X.φ x) * X.Dφ k x).re) := by
    intro k
    have h0 : LocallyIntegrableOn (fun x => ‖X.φ x‖ * ‖X.φ x‖) univ := by
      rw [locallyIntegrableOn_univ]
      exact li _ fun K hK => (hφ2 K hK).norm.integrable_mul (hφ2 K hK).norm
    have h1 : LocallyIntegrableOn (fun x => ‖g k x‖ * ‖X.φ x‖) univ := by
      rw [locallyIntegrableOn_univ]
      exact li _ fun K hK => (hg k K hK).norm.integrable_mul (hφ2 K hK).norm
    have h2 : LocallyIntegrableOn (fun x => ‖X.φ x‖ * ‖g k x‖) univ := by
      simpa only [mul_comm] using h1
    have h := HasWeakDeriv.bilin
      ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) isOpen_univ
      (hd k) (hd k) h0 h1 h2
    have h' := h.clm_comp Complex.reCLM
    refine h'.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change (conj (X.φ x) * X.φ x).re = ‖X.φ x‖ ^ 2
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · change (conj (g k x) * X.φ x + conj (X.φ x) * g k x).re = 2 * (conj (X.φ x) * X.Dφ k x).re
      simp only [hgdef, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
  have haρ : ∀ k, LocallyIntegrable fun x => X.a k x * ρ x := fun k => li _ fun K hK => by
    exact ((X.memLp_a k).restrict K |>.mono_exponent_of_measure_support_ne_top (s := univ)
      (q := 4) (p := 2) (by simp) (by
        rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top.ne)
      (by norm_num)).integrable_mul (hρ2 K hK)
  have haφ' : ∀ j k K, IsCompact K →
      Integrable (fun x => X.a j x * (2 * (conj (X.φ x) * X.Dφ k x).re)) (volume.restrict K) := by
    intro j k K hK
    have h1 : Integrable (fun x => conj ((X.a j x : ℂ) * X.φ x) * X.Dφ k x)
        (volume.restrict K) :=
      (haφ j K hK).star.integrable_mul ((X.memLp_Dφ k).restrict K)
    refine (h1.re.const_mul 2).congr (Eventually.of_forall fun x => ?_)
    simp only [RCLike.re_to_complex, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.re_ofReal_mul]
    ring
  have hda : ∀ j k, LocallyIntegrable fun x => X.da j k x * ρ x := fun j k => li _ fun K hK =>
    ((X.memLp_da j k).restrict K).integrable_mul (hρ2 K hK)
  have hprod : ∀ j k, HasWeakDeriv univ (e j) (fun x => X.a k x * ρ x)
      (fun x => X.da j k x * ρ x + X.a k x * (2 * (conj (X.φ x) * X.Dφ j x).re)) := by
    intro j k
    have h0 : LocallyIntegrableOn (fun x => ‖X.a k x‖ * ‖ρ x‖) univ := by
      rw [locallyIntegrableOn_univ]
      refine li _ fun K hK => ?_
      refine ((haρ k).integrableOn_isCompact hK).norm.congr (Eventually.of_forall fun x => ?_)
      exact norm_mul _ _
    have h1 : LocallyIntegrableOn (fun x => ‖X.da j k x‖ * ‖ρ x‖) univ := by
      rw [locallyIntegrableOn_univ]
      refine li _ fun K hK => ?_
      refine ((hda j k).integrableOn_isCompact hK).norm.congr (Eventually.of_forall fun x => ?_)
      exact norm_mul _ _
    have h2 : LocallyIntegrableOn
        (fun x => ‖X.a k x‖ * ‖2 * (conj (X.φ x) * X.Dφ j x).re‖) univ := by
      rw [locallyIntegrableOn_univ]
      refine li _ fun K hK => (haφ' k j K hK).norm.congr (Eventually.of_forall fun x => ?_)
      exact norm_mul _ _
    exact HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ (X.weak_da j k) (hρd j)
      h0 h1 h2
  -- the pieces
  have hdη : ∀ z : Plane, Continuous fun x => fderiv ℝ η x z := fun z =>
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdηc : ∀ z : Plane, HasCompactSupport fun x => fderiv ℝ η x z := fun z =>
    hc.fderiv_apply ℝ z
  have it : ∀ (f : Plane → ℝ), LocallyIntegrable f → ∀ z : Plane,
      Integrable fun x => fderiv ℝ η x z * f x := fun f hf z => by
    simpa only [smul_eq_mul] using
      hf.integrable_smul_left_of_hasCompactSupport (hdη z) (hdηc z)
  have iη : ∀ (f : Plane → ℝ), LocallyIntegrable f → Integrable fun x => η x * f x :=
    fun f hf => by
      simpa only [smul_eq_mul] using
        hf.integrable_smul_left_of_hasCompactSupport hη.continuous hc
  have hal : ∀ k, LocallyIntegrable (X.a k) := fun k =>
    (X.memLp_a k).locallyIntegrable (by norm_num)
  set β : Fin 2 → Plane → ℝ := fun k x => (conj (X.φ x) * g k x).im with hβ
  have hβl : ∀ k, LocallyIntegrable (β k) := fun k => li _ fun K hK =>
    ((hφ2 K hK).star.integrable_mul (hg k K hK)).im
  have hcur : ∀ k x, X.current k x = β k x - X.a k x * ρ x := by
    intro k x
    simp only [FEConfig.current, hβ, hgdef, hρ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have ha : ∀ j k, ∫ x, fderiv ℝ η x (e j) * X.a k x = -∫ x, η x * X.da j k x := fun j k => by
    simpa only [smul_eq_mul] using (X.weak_da j k).2.2 η hη hc (subset_univ _)
  have hp : ∀ j k, ∫ x, fderiv ℝ η x (e j) * (X.a k x * ρ x) =
      -((∫ x, η x * (X.da j k x * ρ x)) +
        ∫ x, η x * (X.a k x * (2 * (conj (X.φ x) * X.Dφ j x).re))) := fun j k => by
    have h := (hprod j k).2.2 η hη hc (subset_univ _)
    simp only [smul_eq_mul, mul_add] at h
    rw [h, integral_add (iη _ (hda j k))]
    exact iη _ (li _ fun K hK => haφ' k j K hK)
  have hsplit : ∀ j k, ∫ x, fderiv ℝ η x (e j) * (X.a k x + X.current k x) =
      (∫ x, fderiv ℝ η x (e j) * X.a k x) + (∫ x, fderiv ℝ η x (e j) * β k x) -
        ∫ x, fderiv ℝ η x (e j) * (X.a k x * ρ x) := by
    intro j k
    rw [← integral_add (it _ (hal k) _) (it _ (hβl k) _), ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hcur]
      ring
    · exact (it _ (hal k) _).add (it _ (hβl k) _)
    · exact it _ (haρ k) _
  have i01 : Integrable fun x => fderiv ℝ η x (e 0) * (X.a 1 x + X.current 1 x) := by
    refine it _ (li _ fun K hK => ?_) _
    refine (((hal 1).add ((hβl 1).sub (haρ 1))).integrableOn_isCompact hK).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hcur]
  have i10 : Integrable fun x => fderiv ℝ η x (e 1) * (X.a 0 x + X.current 0 x) := by
    refine it _ (li _ fun K hK => ?_) _
    refine (((hal 0).add ((hβl 0).sub (haρ 0))).integrableOn_isCompact hK).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hcur]
  have hβc : (∫ x, fderiv ℝ η x (e 0) * β 1 x) - ∫ x, fderiv ℝ η x (e 1) * β 0 x =
      -∫ x, η x * (2 * (conj (g 0 x) * g 1 x).im) := hB
  rw [integral_sub i01 i10, hsplit, hsplit, ha, ha, hp, hp]
  -- collect the right side
  have j1 : Integrable fun x => η x * (2 * (conj (g 0 x) * g 1 x).im) :=
    iη _ (li _ fun K hK => (((hg 0 K hK).star.integrable_mul (hg 1 K hK)).im).const_mul 2)
  have k1 := iη _ (hda 0 1)
  have k2 := iη _ (hda 1 0)
  have k3 := iη _ (li _ fun K hK => haφ' 1 0 K hK)
  have k4 := iη _ (li _ fun K hK => haφ' 0 1 K hK)
  have k5 := iη _ ((X.memLp_da 0 1).locallyIntegrable (by norm_num))
  have k6 := iη _ ((X.memLp_da 1 0).locallyIntegrable (by norm_num))
  have final : ∫ x, η x * X.vort x =
      (∫ x, η x * X.da 0 1 x) - (∫ x, η x * X.da 1 0 x) +
      (∫ x, η x * (2 * (conj (g 0 x) * g 1 x).im)) -
      ((∫ x, η x * (X.da 0 1 x * ρ x)) +
        ∫ x, η x * (X.a 1 x * (2 * (conj (X.φ x) * X.Dφ 0 x).re))) +
      ((∫ x, η x * (X.da 1 0 x * ρ x)) +
        ∫ x, η x * (X.a 0 x * (2 * (conj (X.φ x) * X.Dφ 1 x).re))) := by
    have s1 : Integrable fun x => η x * X.da 0 1 x - η x * X.da 1 0 x := k5.sub k6
    have s2 : Integrable fun x => η x * X.da 0 1 x - η x * X.da 1 0 x +
        η x * (2 * (conj (g 0 x) * g 1 x).im) := s1.add j1
    have s3 : Integrable fun x => η x * (X.da 0 1 x * ρ x) +
        η x * (X.a 1 x * (2 * (conj (X.φ x) * X.Dφ 0 x).re)) := k1.add k3
    have s4 : Integrable fun x => η x * X.da 0 1 x - η x * X.da 1 0 x +
        η x * (2 * (conj (g 0 x) * g 1 x).im) - (η x * (X.da 0 1 x * ρ x) +
        η x * (X.a 1 x * (2 * (conj (X.φ x) * X.Dφ 0 x).re))) := s2.sub s3
    have s5 : Integrable fun x => η x * (X.da 1 0 x * ρ x) +
        η x * (X.a 0 x * (2 * (conj (X.φ x) * X.Dφ 1 x).re)) := k2.add k4
    rw [← integral_sub k5 k6, ← integral_add s1 j1, ← integral_add k1 k3, ← integral_add k2 k4,
      ← integral_sub s2 s3, ← integral_add s4 s5]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [FEConfig.vort, FEConfig.F, hgdef, hρ,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_im, Complex.mul_im,
      Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [final]
  linear_combination hβc

/-! ### The current -/

/-- The charge current of a finite-energy configuration lies in `L² + L^{4/3}`. -/
theorem exists_current_decomp (X : FEConfig) : ∃ J₁ J₂ : Fin 2 → Plane → ℝ,
    (∀ k, MemLp (J₁ k) 2 volume) ∧ (∀ k, MemLp (J₂ k) (4 / 3) volume) ∧
      ∀ k x, X.current k x = J₁ k x + J₂ k x := by
  have hm : AEStronglyMeasurable X.φ volume := by
    have := (X.weak_Dφ 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  set χ : ℝ → ℝ := (Ioi 2).indicator 1 with hχ
  have hχm : Measurable χ := measurable_const.indicator measurableSet_Ioi
  set J₂ : Fin 2 → Plane → ℝ := fun k x => χ ‖X.φ x‖ * X.current k x with hJ₂
  have hcm : ∀ k, AEStronglyMeasurable (X.current k) volume := fun k =>
    Complex.continuous_im.comp_aestronglyMeasurable
      (hm.star.mul (X.memLp_Dφ k).aestronglyMeasurable)
  have hJ₂m : ∀ k, AEStronglyMeasurable (J₂ k) volume := fun k =>
    ((hχm.comp_aemeasurable hm.norm.aemeasurable).aestronglyMeasurable).mul (hcm k)
  have hcur : ∀ k x, ‖X.current k x‖ ≤ ‖X.φ x‖ * ‖X.Dφ k x‖ := by
    intro k x
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  refine ⟨fun k x => X.current k x - J₂ k x, J₂, fun k => ?_, fun k => ?_, fun k x => by ring⟩
  · refine MemLp.of_le_mul (c := 2) (X.memLp_Dφ k) ((hcm k).sub (hJ₂m k))
      (Eventually.of_forall fun x => ?_)
    by_cases h : ‖X.φ x‖ ∈ Ioi (2 : ℝ)
    · have : χ ‖X.φ x‖ = 1 := by rw [hχ, indicator_of_mem h, Pi.one_apply]
      simp only [hJ₂, this, one_mul, sub_self, norm_zero]
      positivity
    · have : χ ‖X.φ x‖ = 0 := by rw [hχ, indicator_of_notMem h]
      simp only [hJ₂, this, zero_mul, sub_zero]
      refine (hcur k x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa using h
  · have h4 : MemLp (fun x => ‖1 - ‖X.φ x‖ ^ 2‖ ^ (2⁻¹ : ℝ≥0∞).toReal) 4 volume := by
      have h := X.memLp_charge.norm_rpow_div (q := 2⁻¹) (Or.inl (by norm_num))
        (ENNReal.inv_ne_top.2 (by norm_num))
      have e4 : (2 : ℝ≥0∞) / 2⁻¹ = 4 := by rw [div_eq_mul_inv, inv_inv]; norm_num
      rwa [e4] at h
    have h43 : ENNReal.HolderTriple 4 2 (4 / 3) := by
      refine ⟨?_⟩
      rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ENNReal.eq_div_iff (by norm_num) (by norm_num), mul_add,
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
      rw [show (2 * 2 : ℝ≥0∞) * (2 * 2)⁻¹ = 1 from
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      norm_num
    have hp : MemLp (fun x => ‖1 - ‖X.φ x‖ ^ 2‖ ^ (2⁻¹ : ℝ≥0∞).toReal * ‖X.Dφ k x‖)
        (4 / 3) volume := MemLp.fun_mul h4 (X.memLp_Dφ k).norm
    refine MemLp.of_le_mul (c := 2) hp (hJ₂m k) (Eventually.of_forall fun x => ?_)
    by_cases h : ‖X.φ x‖ ∈ Ioi (2 : ℝ)
    · have h1 : χ ‖X.φ x‖ = 1 := by rw [hχ, indicator_of_mem h, Pi.one_apply]
      simp only [hJ₂, h1, one_mul]
      refine (hcur k x).trans ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h2 : (2 : ℝ) < ‖X.φ x‖ := h
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow,
        Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by nlinarith)]
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ‖X.φ x‖ ^ 2 - 1 by nlinarith)
      have hs0 := Real.sqrt_nonneg (‖X.φ x‖ ^ 2 - 1)
      nlinarith
    · have : χ ‖X.φ x‖ = 0 := by rw [hχ, indicator_of_notMem h]
      simp only [hJ₂, this, zero_mul, norm_zero]
      positivity

end Magnetic
