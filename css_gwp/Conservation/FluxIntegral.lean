module

public import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Conservation of the integral of a density with integrable flux

Let `f, g_1, g_2` be `C¹` functions on the slab `(0, T) × ℝ²` with `∂_t f = ∂^j g_j`, such that
`f(t, ·)` is integrable and `∫₀ᵀ ∑_j ‖g_j(t)‖_{L¹_x} dt < ∞`. Then `∫ f(t, x) dx` does not depend
on `t`. This is the integration argument behind the conservation laws of Appendix A.

## Main statements

* `integral_slice_eq_of_flux`: constancy on `(0, T)`.
* `integral_slice_eq_of_flux_Icc`: constancy on `[0, T]` if `f` is continuous up to the boundary.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

variable {T : ℝ} {f : HPlane → ℝ} {g : Fin 2 → HPlane → ℝ}

/-- Cutoff functions on the plane with first derivatives of size `O(1/n)`. -/
private theorem exists_planeCutoff : ∃ (χ : ℕ → Plane → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ n,
    ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ (∀ x, 0 ≤ χ n x) ∧ (∀ x, χ n x ≤ 1) ∧
    (∀ x, ‖x‖ ≤ (n : ℝ) + 1 → χ n x = 1) ∧ ∀ j x, |fderiv ℝ (χ n) x (e j)| ≤ C / ((n : ℝ) + 1) := by
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have h1 : ∀ j, ∃ C, ∀ y, ‖fderiv ℝ b y (e j)‖ ≤ C := fun j =>
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).bounded_above_of_compact_support
      (b.hasCompactSupport.fderiv_apply ℝ (e j))
  choose C hC using h1
  have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
  refine ⟨fun n x => b (((n : ℝ) + 1)⁻¹ • x), C 0 + C 1, add_nonneg (hC0 0) (hC0 1), fun n => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨hb.comp (contDiff_const_smul _),
    b.hasCompactSupport.comp_smul (inv_ne_zero hn.ne'), fun x => b.nonneg, fun x => b.le_one,
    fun x hx => ?_, fun j x => ?_⟩
  · refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hn.le]
    exact (inv_mul_le_iff₀ hn).2 (by simpa [b] using hx)
  · have h := ((hb.differentiable (by simp)) (((n : ℝ) + 1)⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹))
    have h' : fderiv ℝ (fun y => b (((n : ℝ) + 1)⁻¹ • y)) x (e j) =
        ((n : ℝ) + 1)⁻¹ * fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x) (e j) := by
      have h2 : HasFDerivAt (fun y => b (((n : ℝ) + 1)⁻¹ • y))
          ((fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x)).comp
            (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Plane)) x := h
      rw [h2.fderiv]
      simp
    rw [h', abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le), inv_mul_eq_div]
    gcongr
    refine (hC j _).trans ?_
    fin_cases j
    exacts [le_add_of_nonneg_right (hC0 1), le_add_of_nonneg_left (hC0 0)]

/-- A function which is `C¹` on the slab is `C¹` on `ℝ²` at every interior time. -/
theorem contDiff_slice_one (hf : ContDiffOn ℝ 1 f (slab T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 1 (fun x : Plane => f (t, x)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hz : slab T ∈ 𝓝 ((t, x) : HPlane) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
  exact (hf.contDiffAt hz).comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- The increment of the cut off integral is bounded by the flux through the region where the
cutoff is not constant. -/
private theorem abs_cutoff_increment_le (hf : ContDiffOn ℝ 1 f (slab T))
    (hg : ∀ j, ContDiffOn ℝ 1 (g j) (slab T))
    (heq : ∀ z ∈ slab T, fderiv ℝ f z es = ∑ j, fderiv ℝ (g j) z (ex j))
    (hL : ∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume < ⊤)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {K : ℝ} (hK : 0 ≤ K)
    (hdχ : ∀ j x, |fderiv ℝ χ x (e j)| ≤ K) {s t : ℝ} (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T)
    (hst : s ≤ t) :
    |(∫ x, χ x * f (t, x)) - ∫ x, χ x * f (s, x)| ≤
      K * (∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume).toReal := by
  have hsub : Icc s t ⊆ Ioo 0 T := Icc_subset_Ioo hs.1 ht.2
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hd : ContinuousOn (fun z => fderiv ℝ f z es) (slab T) :=
    (hf.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  set F : ℝ → Plane → ℝ := fun τ x => χ x * fderiv ℝ f (τ, x) es with hF
  have hFc : ContinuousOn (fun z : ℝ × Plane => F z.1 z.2) (Icc s t ×ˢ univ) :=
    (hχ.continuous.comp continuous_snd).continuousOn.mul
      (hd.mono (prod_mono hsub Subset.rfl))
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc s t)).prod volume) := by
    have h1 : IntegrableOn (fun z : ℝ × Plane => F z.1 z.2) (Icc s t ×ˢ tsupport χ) :=
      (hFc.mono (prod_mono Subset.rfl (subset_univ _))).integrableOn_compact
        (isCompact_Icc.prod hc)
    have h2 : IntegrableOn (fun z : ℝ × Plane => F z.1 z.2) (Icc s t ×ˢ univ) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) ?_
      rintro ⟨τ, x⟩ ⟨hz, hz'⟩
      have hx : x ∉ tsupport χ := fun hx => hz' ⟨hz.1, hx⟩
      simp [hF, image_eq_zero_of_notMem_tsupport hx]
    have h3 := h2.mono_set (prod_mono Ioc_subset_Icc_self (Subset.rfl (s := (univ : Set Plane))))
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at h3
  have hint : ∀ τ ∈ Icc s t, Integrable (fun x => χ x * f (τ, x)) := fun τ hτ =>
    (hχ.continuous.mul (contDiff_slice_one hf (hsub hτ)).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  have hftc : ∀ x, χ x * f (t, x) - χ x * f (s, x) = ∫ τ in Ioc s t, F τ x := by
    intro x
    rw [← intervalIntegral.integral_of_le hst]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => χ x * f (τ, x))
      (fun τ hτ => ?_) ?_
    · rw [uIcc_of_le hst] at hτ
      have hz : slab T ∈ 𝓝 ((τ, x) : HPlane) := hopen.mem_nhds ⟨hsub hτ, mem_univ x⟩
      have h1 : HasFDerivAt f (fderiv ℝ f (τ, x)) (τ, x) :=
        ((hf.contDiffAt hz).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
      exact (h1.comp_hasDerivAt τ h2).const_mul _
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hst]
      exact hFc.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ => ⟨hτ, mem_univ x⟩
  have hswap : (∫ x, χ x * f (t, x)) - (∫ x, χ x * f (s, x)) =
      ∫ τ in Ioc s t, ∫ x, F τ x := by
    rw [← integral_sub (hint t ⟨hst, le_rfl⟩) (hint s ⟨le_rfl, hst⟩),
      integral_integral_swap hFi]
    exact integral_congr_ae (Eventually.of_forall hftc)
  have hspace : ∀ τ ∈ Ioc s t, ‖∫ x, F τ x‖ₑ ≤
      ENNReal.ofReal K * ∑ j, eLpNorm (fun x : Plane => g j (τ, x)) 1 volume := by
    intro τ hτ
    have hτ' : τ ∈ Ioo 0 T := hsub (Ioc_subset_Icc_self hτ)
    have hgs : ∀ j, ContDiff ℝ 1 (fun x : Plane => g j (τ, x)) := fun j =>
      contDiff_slice_one (hg j) hτ'
    have hdg : ∀ j, Continuous fun x : Plane => fderiv ℝ (fun y => g j (τ, y)) x (e j) :=
      fun j => ((hgs j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hχ' : ∀ j, Continuous fun x : Plane => fderiv ℝ χ x (e j) := fun j =>
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint1 : ∀ j, Integrable fun x => fderiv ℝ (fun y => g j (τ, y)) x (e j) * χ x :=
      fun j => ((hdg j).mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
    have hint2 : ∀ j, Integrable fun x => g j (τ, x) * fderiv ℝ χ x (e j) := fun j =>
      ((hgs j).continuous.mul (hχ' j)).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (e j)).mul_left
    have h1 : ∫ x, F τ x = -∑ j, ∫ x, g j (τ, x) * fderiv ℝ χ x (e j) := by
      have h2 : ∀ x, F τ x = ∑ j, fderiv ℝ (fun y => g j (τ, y)) x (e j) * χ x := by
        intro x
        have hz : slab T ∈ 𝓝 ((τ, x) : HPlane) := hopen.mem_nhds ⟨hτ', mem_univ x⟩
        simp only [hF]
        rw [heq _ ⟨hτ', mem_univ x⟩, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fderiv_slice (((hg j).contDiffAt hz).differentiableAt one_ne_zero), mul_comm]
        rfl
      simp only [h2]
      rw [integral_finsetSum _ fun j _ => hint1 j, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (hint1 j) (hint2 j)
        (((hgs j).continuous.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left)
        (fun y _ => (hgs j).differentiable one_ne_zero y)
        fun y _ => hχ.differentiable (by simp) y, neg_neg]
    rw [h1, eNorm_neg, Finset.mul_sum]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hgs j).continuous.aestronglyMeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [eNorm_mul, mul_comm]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hdχ j x)
  have hbound : ‖(∫ x, χ x * f (t, x)) - ∫ x, χ x * f (s, x)‖ₑ ≤
      ENNReal.ofReal K *
        ∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume := by
    rw [hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (setLIntegral_mono' measurableSet_Ioc hspace).trans ?_
    exact lintegral_mono_set (Ioc_subset_Icc_self.trans hsub)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.ne) hbound
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at h

/-- The cut off integrals converge to the integral. -/
theorem tendsto_integral_cutoff {χ : ℕ → Plane → ℝ} (hχ : ∀ n, ContDiff ℝ ∞ (χ n))
    (h0 : ∀ n x, 0 ≤ χ n x) (h1 : ∀ n x, χ n x ≤ 1)
    (h2 : ∀ (n : ℕ) x, ‖x‖ ≤ (n : ℝ) + 1 → χ n x = 1) {u : Plane → ℝ} (hu : Integrable u) :
    Tendsto (fun n => ∫ x, χ n x * u x) atTop (𝓝 (∫ x, u x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
    (fun n => (hχ n).continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable) hu.norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (h0 n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 n x)
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [h2 n x (by linarith), one_mul]

/-- If `∂_t f = ∂^j g_j` on `(0, T) × ℝ²`, the flux `g` is in `L¹_t L¹_x` and the slices of `f` are
integrable, then `∫ f(t, x) dx` is the same for all `t ∈ (0, T)`. -/
theorem integral_slice_eq_of_flux (hf : ContDiffOn ℝ 1 f (slab T))
    (hg : ∀ j, ContDiffOn ℝ 1 (g j) (slab T))
    (heq : ∀ z ∈ slab T, fderiv ℝ f z es = ∑ j, fderiv ℝ (g j) z (ex j))
    (hfi : ∀ t ∈ Ioo 0 T, Integrable (fun x : Plane => f (t, x)))
    (hL : ∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume < ⊤) :
    ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, ∫ x, f (s, x) = ∫ x, f (t, x) := by
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · exact (this t ht s hs (le_of_not_ge hst)).symm
  obtain ⟨χ, C, hC, hχ⟩ := exists_planeCutoff
  set L := (∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume).toReal
  have hlim := (tendsto_integral_cutoff (fun n => (hχ n).1) (fun n => (hχ n).2.2.1)
    (fun n => (hχ n).2.2.2.1) (fun n => (hχ n).2.2.2.2.1) (hfi t ht)).sub
    (tendsto_integral_cutoff (fun n => (hχ n).1) (fun n => (hχ n).2.2.1)
    (fun n => (hχ n).2.2.2.1) (fun n => (hχ n).2.2.2.2.1) (hfi s hs))
  have h0 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) * L) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * L)
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  have h := tendsto_nhds_unique hlim (squeeze_zero_norm (fun n =>
    abs_cutoff_increment_le hf hg heq hL (hχ n).1 (hχ n).2.1 (by positivity)
      (hχ n).2.2.2.2.2 hs ht hst) h0)
  linarith

/-- The same on the closed interval `[0, T]`, for `f` continuous on `[0, T] × ℝ²`. -/
theorem integral_slice_eq_of_flux_Icc (hT : 0 < T) (hfc : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (slab T)) (hg : ∀ j, ContDiffOn ℝ 1 (g j) (slab T))
    (heq : ∀ z ∈ slab T, fderiv ℝ f z es = ∑ j, fderiv ℝ (g j) z (ex j))
    (hfi : ∀ t ∈ Icc 0 T, Integrable (fun x : Plane => f (t, x)))
    (hL : ∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume < ⊤) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∫ x, f (s, x) = ∫ x, f (t, x) := by
  intro s hs t ht
  obtain ⟨χ, C, hC, hχ⟩ := exists_planeCutoff
  set L := (∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume).toReal
  have hcont : ∀ n, ContinuousOn (fun τ => ∫ x, χ n x * f (τ, x)) (Icc 0 T) := by
    intro n
    have h1 : Continuous fun τ : Icc (0 : ℝ) T => ∫ x, χ n x * f (τ.1, x) := by
      refine continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun (τ : Icc (0 : ℝ) T) x => χ n x * f (τ.1, x)) ?_ (hχ n).2.1
        |>.congr fun τ => ?_
      · exact ((hχ n).1.continuous.comp continuous_snd).mul
          (hfc.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
            continuous_snd) fun p => ⟨p.1.2, mem_univ _⟩)
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]
    exact continuousOn_iff_continuous_domRestrict.2 h1
  have hbd : ∀ n : ℕ, |(∫ x, χ n x * f (t, x)) - ∫ x, χ n x * f (s, x)| ≤
      C / ((n : ℝ) + 1) * L := by
    intro n
    have hioo : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T,
        |(∫ x, χ n x * f (b, x)) - ∫ x, χ n x * f (a, x)| ≤ C / ((n : ℝ) + 1) * L := by
      intro a ha b hb
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm]
        exact this b hb a ha (le_of_not_ge hab)
      exact abs_cutoff_increment_le hf hg heq hL (hχ n).1 (hχ n).2.1 (by positivity)
        (hχ n).2.2.2.2.2 ha hb hab
    have hmaps : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T,
        |(∫ x, χ n x * f (p.2, x)) - ∫ x, χ n x * f (p.1, x)| ≤ C / ((n : ℝ) + 1) * L := by
      intro p hp
      have hcl : closure (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T) = Icc 0 T ×ˢ Icc 0 T := by
        rw [closure_prod_eq, closure_Ioo hT.ne]
      refine le_on_closure (s := Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T)
        (f := fun p : ℝ × ℝ => |(∫ x, χ n x * f (p.2, x)) - ∫ x, χ n x * f (p.1, x)|)
        (g := fun _ => C / ((n : ℝ) + 1) * L) (fun q hq => hioo q.1 hq.1 q.2 hq.2) ?_
        continuousOn_const (hcl ▸ hp)
      rw [hcl]
      have h2 : ContinuousOn (fun q : ℝ × ℝ => ∫ x, χ n x * f (q.2, x)) (Icc 0 T ×ˢ Icc 0 T) :=
        (hcont n).comp continuousOn_snd fun q (hq : q ∈ Icc 0 T ×ˢ Icc 0 T) => hq.2
      have h3 : ContinuousOn (fun q : ℝ × ℝ => ∫ x, χ n x * f (q.1, x)) (Icc 0 T ×ˢ Icc 0 T) :=
        (hcont n).comp continuousOn_fst fun q (hq : q ∈ Icc 0 T ×ˢ Icc 0 T) => hq.1
      exact (h2.sub h3).abs
    exact hmaps (s, t) ⟨hs, ht⟩
  have hlim := (tendsto_integral_cutoff (fun n => (hχ n).1) (fun n => (hχ n).2.2.1)
    (fun n => (hχ n).2.2.2.1) (fun n => (hχ n).2.2.2.2.1) (hfi t ht)).sub
    (tendsto_integral_cutoff (fun n => (hχ n).1) (fun n => (hχ n).2.2.1)
    (fun n => (hχ n).2.2.2.1) (fun n => (hχ n).2.2.2.2.1) (hfi s hs))
  have h0 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) * L) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * L)
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  have h := tendsto_nhds_unique hlim (squeeze_zero_norm hbd h0)
  linarith

end Magnetic
