module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.Helmholtz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import css_gwp.Configurations.SmoothRep
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The Helmholtz decomposition of `H^∞` vector fields

The `L²` Helmholtz projections commute with derivatives and map `H^∞(ℝ²)` into itself. The
construction of the orthogonal decomposition follows `css_gwp.Magnetic.Helmholtz`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

public section

namespace Magnetic

/-! ### The orthogonal decomposition in `L²` -/

private abbrev PHField := PiLp 2 (fun _ : Fin 2 => Lp ℝ 2 (volume : Measure Plane))

private lemma ph_inner_field (f g : PHField) : ⟪f, g⟫_ℝ = ⟪f 0, g 0⟫_ℝ + ⟪f 1, g 1⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]

private lemma ph_inner_coe (g : Lp ℝ 2 (volume : Measure Plane)) {f : Plane → ℝ}
    (hf : MemLp f 2 volume) : ⟪hf.toLp f, g⟫_ℝ = ∫ x, f x * g x := by
  have := inner_toLp_eq_integral hf (Lp.memLp g)
  rwa [Lp.toLp_coeFn] at this

private lemma ph_memLp_dirD {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (v : Plane) : MemLp (fun x => fderiv ℝ ψ x v) 2 volume :=
  (contDiff_dirD hψ v).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)

/-- The gradients of test functions, as elements of `L²(ℝ²; ℝ²)`. -/
private def ph_gradSet : Set PHField :=
  {g | ∃ (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ),
    ∀ j : Fin 2, g j = (ph_memLp_dirD hψ hc (e j)).toLp _}

/-- Existence of the Helmholtz decomposition in `L²`, with the bounds coming from the
orthogonality of the two parts. -/
theorem exists_isHelmholtz_two_le {A : Fin 2 → Plane → ℝ} (hA : ∀ j, MemLp (A j) 2 volume) :
    ∃ B C, IsHelmholtz 2 A B C ∧ ∀ k, eLpNorm (B k) 2 volume ≤ ∑ j, eLpNorm (A j) 2 volume ∧
      eLpNorm (C k) 2 volume ≤ ∑ j, eLpNorm (A j) 2 volume := by
  set K : Submodule ℝ PHField := (Submodule.span ℝ ph_gradSet).topologicalClosure with hK
  have : CompleteSpace K :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set a : PHField := WithLp.toLp 2 fun j => (hA j).toLp (A j) with ha
  set c : PHField := K.starProjection a with hc
  set b : PHField := a - c with hb
  have hcK : c ∈ K := K.starProjection_apply_mem a
  have hbK : b ∈ Kᗮ := K.sub_starProjection_mem_orthogonal a
  have horth : ‖a‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
    have h0 : ⟪b, c⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hcK hbK
    have h1 : a = b + c := by rw [hb]; abel
    rw [h1, norm_add_sq_real, h0]
    ring
  have hcomp : ∀ (f : PHField), ‖f‖ ≤ ‖a‖ → ∀ k : Fin 2,
      eLpNorm (f k) 2 volume ≤ ∑ j, eLpNorm (A j) 2 volume := by
    intro f hf k
    have h1 : ∀ j, eLpNorm (A j) 2 volume = ‖a j‖ₑ := fun j => by
      change _ = ‖(hA j).toLp (A j)‖ₑ
      rw [Lp.eNorm_toLp]
    have h2 : ‖f k‖ ≤ ∑ j, ‖a j‖ := by
      refine (PiLp.norm_apply_le f k).trans (hf.trans ?_)
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg (a 0), norm_nonneg (a 1)]
    simp only [h1, ← Lp.eNorm_def, ← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    exact ENNReal.ofReal_le_ofReal h2
  have hbn : ‖b‖ ≤ ‖a‖ := by nlinarith [norm_nonneg b, norm_nonneg a, sq_nonneg ‖c‖]
  have hcn : ‖c‖ ≤ ‖a‖ := by nlinarith [norm_nonneg c, norm_nonneg a, sq_nonneg ‖b‖]
  refine ⟨fun j => b j, fun j => c j, ⟨fun j => Lp.memLp _, fun j => Lp.memLp _, fun j => ?_,
    fun ψ hψ hψc => ?_, fun ψ hψ hψc => ?_⟩, fun k => ⟨hcomp b hbn k, hcomp c hcn k⟩⟩
  · have h1 : b j + c j = (hA j).toLp (A j) := by
      have : b + c = a := by rw [hb]; abel
      exact congrArg (fun f : PHField => f j) this
    filter_upwards [(hA j).coeFn_toLp, Lp.coeFn_add (b j) (c j)] with x hx hx'
    rw [← hx, ← h1, hx']
    rfl
  · set g : PHField := WithLp.toLp 2 fun j => (ph_memLp_dirD hψ hψc (e j)).toLp _ with hg
    have hgK : g ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, hψc, fun j => rfl⟩)
    have h0 := Submodule.inner_right_of_mem_orthogonal hgK hbK
    rw [ph_inner_field] at h0
    change ⟪(ph_memLp_dirD hψ hψc (e 0)).toLp _, b 0⟫_ℝ
      + ⟪(ph_memLp_dirD hψ hψc (e 1)).toLp _, b 1⟫_ℝ = 0 at h0
    rw [ph_inner_coe, ph_inner_coe] at h0
    rw [integral_add, h0]
    · exact integrable_dirD_mul hψ hψc ((Lp.memLp (b 0)).locallyIntegrable one_le_two) _
    · exact integrable_dirD_mul hψ hψc ((Lp.memLp (b 1)).locallyIntegrable one_le_two) _
  · set w : PHField := WithLp.toLp 2 ![-(ph_memLp_dirD hψ hψc (e 1)).toLp _,
      (ph_memLp_dirD hψ hψc (e 0)).toLp _] with hw
    have hinner : ∀ f : PHField, ⟪w, f⟫_ℝ
        = ∫ x, (fderiv ℝ ψ x (e 0) * f 1 x - fderiv ℝ ψ x (e 1) * f 0 x) := by
      intro f
      rw [ph_inner_field]
      change ⟪-(ph_memLp_dirD hψ hψc (e 1)).toLp _, f 0⟫_ℝ
        + ⟪(ph_memLp_dirD hψ hψc (e 0)).toLp _, f 1⟫_ℝ = _
      rw [inner_neg_left, ph_inner_coe, ph_inner_coe, integral_sub, neg_add_eq_sub]
      · exact integrable_dirD_mul hψ hψc ((Lp.memLp (f 1)).locallyIntegrable one_le_two) _
      · exact integrable_dirD_mul hψ hψc ((Lp.memLp (f 0)).locallyIntegrable one_le_two) _
    have hspan : K ≤ (Submodule.span ℝ {w})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      refine Submodule.span_le.2 fun g hg => ?_
      obtain ⟨χ, hχ, hχc, hgj⟩ := hg
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, hinner]
      have e1 : (fun x => fderiv ℝ ψ x (e 0) * g 1 x - fderiv ℝ ψ x (e 1) * g 0 x)
          =ᵐ[volume] fun x => fderiv ℝ ψ x (e 0) * fderiv ℝ χ x (e 1)
            - fderiv ℝ ψ x (e 1) * fderiv ℝ χ x (e 0) := by
        filter_upwards [(ph_memLp_dirD hχ hχc (e 0)).coeFn_toLp,
          (ph_memLp_dirD hχ hχc (e 1)).coeFn_toLp] with x h0 h1
        rw [hgj 0, hgj 1, h0, h1]
      rw [integral_congr_ae e1]
      exact integral_dirD_cross_eq_zero hψ hψc hχ hχc
    have hcw := hspan hcK
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hinner] at hcw
    exact hcw

/-! ### Difference quotients -/

/-- Minkowski's inequality for an integral over an interval. -/
theorem eLpNorm_two_intervalIntegral_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Plane → ℝ → G} (hF : Continuous (Function.uncurry F)) (a b : ℝ) {M : ℝ≥0∞}
    (h : ∀ s ∈ uIoc a b, eLpNorm (fun x => F x s) 2 volume ≤ M) :
    eLpNorm (fun x => ∫ s in a..b, F x s) 2 volume ≤ ENNReal.ofReal |b - a| * M := by
  set I := uIoc a b with hI
  have hvol : volume I = ENNReal.ofReal |b - a| := by rw [hI, Real.volume_uIoc]
  have hmeas : AEStronglyMeasurable (fun x => ∫ s in a..b, F x s) volume := by
    have : Continuous fun x => ∫ s in a..b, F x s :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b
    exact this.aestronglyMeasurable
  have hsl : ∀ x, Continuous (F x) := fun x => hF.comp (continuous_const.prodMk continuous_id)
  have hsq : ∀ f : Plane → G, AEStronglyMeasurable f volume →
      eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    intro f hf
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (p := 2) two_ne_zero hf
    simpa using this
  have hpt : ∀ x, ‖∫ s in a..b, F x s‖ₑ ^ 2 ≤
      ENNReal.ofReal |b - a| * ∫⁻ s in I, ‖F x s‖ₑ ^ 2 := by
    intro x
    have h1 : ‖∫ s in a..b, F x s‖ₑ ≤ ∫⁻ s in I, ‖F x s‖ₑ := by
      have : ‖∫ s in a..b, F x s‖ₑ = ‖∫ s in I, F x s‖ₑ := by
        rw [hI, ← ofReal_norm, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
      rw [this]
      exact eNorm_integral_le_lintegral_eNorm _
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) Real.HolderConjugate.two_two
      (f := fun s => ‖F x s‖ₑ) (g := fun _ => 1) ((hsl x).eNorm.aemeasurable) aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul, hvol] at h2
    refine (pow_le_pow_left' (h1.trans h2) 2).trans_eq ?_
    have hr : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ 2 = y := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [mul_pow, hr, hr, mul_comm]
    simp only [ENNReal.rpow_two]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [hsq _ hmeas]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap, mul_pow, sq
    (ENNReal.ofReal |b - a|), mul_assoc]
  · refine mul_le_mul_right ?_ _
    refine (setLIntegral_mono measurable_const fun s hs => ?_).trans_eq
      ((setLIntegral_const I (M ^ 2)).trans (by rw [hvol, mul_comm]))
    have hm : AEStronglyMeasurable (fun x => F x s) volume :=
      (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    rw [← hsq _ hm]
    exact pow_le_pow_left' (h s hs) 2
  · exact (hF.eNorm.measurable.pow_const 2).aemeasurable

/-- `‖f(· + h e_j) - f‖_{L²} ≤ |h| ‖∂_j f‖_{L²}`. -/
theorem eLpNorm_two_translate_sub_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 2) (h : ℝ) :
    eLpNorm (fun x => f (x + h • e j) - f x) 2 volume ≤
      ENNReal.ofReal |h| * eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume := by
  have hg : Continuous fun x => fderiv ℝ f x (e j) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF : Continuous (Function.uncurry fun (x : Plane) (s : ℝ) =>
      fderiv ℝ f (x + s • e j) (e j)) :=
    hg.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have he : (fun x => f (x + h • e j) - f x) =
      fun x => ∫ s in (0 : ℝ)..h, fderiv ℝ f (x + s • e j) (e j) := by
    funext x
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (x + s • e j))
        (fderiv ℝ f (x + s • e j) (e j)) s := by
      intro s
      have hl : HasDerivAt (fun s : ℝ => x + s • e j) (e j) s := by
        simpa using ((hasDerivAt_id s).smul_const (e j)).const_add x
      exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simp
  rw [he]
  have := eLpNorm_two_intervalIntegral_le hF 0 h
    (M := eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume) fun s _ => by
      exact (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
        (measurePreserving_add_right volume (s • e j))).le
  simpa using this

/-- The second order remainder of the difference quotient. -/
theorem eLpNorm_two_translate_sub_sub_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 2)
    (h : ℝ) :
    eLpNorm (fun x => f (x + h • e j) - f x - h * fderiv ℝ f x (e j)) 2 volume ≤
      ENNReal.ofReal |h| * (ENNReal.ofReal |h| *
        eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e j)) 2 volume) := by
  set g : Plane → ℝ := fun x => fderiv ℝ f x (e j) with hgdef
  have hg : ContDiff ℝ ∞ g := contDiff_dirD hf (e j)
  have hF : Continuous (Function.uncurry fun (x : Plane) (s : ℝ) => g (x + s • e j) - g x) :=
    (hg.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub
      (hg.continuous.comp continuous_fst)
  have he : (fun x => f (x + h • e j) - f x - h * g x) =
      fun x => ∫ s in (0 : ℝ)..h, (g (x + s • e j) - g x) := by
    funext x
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (x + s • e j) - s * g x)
        (g (x + s • e j) - g x) s := by
      intro s
      have hl : HasDerivAt (fun s : ℝ => x + s • e j) (e j) s := by
        simpa using ((hasDerivAt_id s).smul_const (e j)).const_add x
      have h1 := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl
      have h2 := h1.sub ((hasDerivAt_id s).mul_const (g x))
      rw [one_mul] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    ring
  rw [he]
  have := eLpNorm_two_intervalIntegral_le hF 0 h
    (M := ENNReal.ofReal |h| * eLpNorm (fun x => fderiv ℝ g x (e j)) 2 volume) fun s hs => by
      refine (eLpNorm_two_translate_sub_le hg j s).trans (mul_le_mul_left ?_ _)
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      simpa using this
  simpa using this

/-! ### Invariance properties -/

/-- Translations preserve the Helmholtz decomposition. -/
theorem IsHelmholtz.translate {p : ℝ≥0∞} {A B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz p A B C)
    (v : Plane) : IsHelmholtz p (fun k x => A k (x + v)) (fun k x => B k (x + v))
      (fun k x => C k (x + v)) := by
  have mp := measurePreserving_add_right (volume : Measure Plane) v
  have htest : ∀ (Z : Fin 2 → Plane → ℝ) (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContDiff ℝ ∞ (fun y => ψ (y - v)) ∧ HasCompactSupport (fun y => ψ (y - v)) ∧
        ∀ (u w : Plane) (i k : Fin 2) (c : ℝ),
          ∫ x, (fderiv ℝ ψ x u * Z i (x + v) + c * (fderiv ℝ ψ x w * Z k (x + v))) =
            ∫ x, (fderiv ℝ (fun y => ψ (y - v)) x u * Z i x +
              c * (fderiv ℝ (fun y => ψ (y - v)) x w * Z k x)) := by
    intro Z ψ hψ hc
    refine ⟨hψ.comp (contDiff_id.sub contDiff_const), ?_, fun u w i k c => ?_⟩
    · exact hc.comp_homeomorph (Homeomorph.subRight v)
    · rw [← integral_add_right_eq_self (fun x => fderiv ℝ (fun y => ψ (y - v)) x u * Z i x +
        c * (fderiv ℝ (fun y => ψ (y - v)) x w * Z k x)) v]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [fderiv_comp_sub, add_sub_cancel_right]
  refine ⟨fun k => (h.memLp_df k).comp_measurePreserving mp,
    fun k => (h.memLp_cf k).comp_measurePreserving mp,
    fun k => (h.add k).comp_tendsto mp.quasiMeasurePreserving.tendsto_ae, fun ψ hψ hc => ?_,
    fun ψ hψ hc => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := htest B ψ hψ hc
    have := h3 (e 0) (e 1) 0 1 1
    simp only [one_mul] at this
    rw [this]
    exact h.div_free _ h1 h2
  · obtain ⟨h1, h2, h3⟩ := htest C ψ hψ hc
    have := h3 (e 0) (e 1) 1 0 (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    rw [this]
    exact h.curl_free _ h1 h2

/-- The Helmholtz decomposition is linear. -/
theorem IsHelmholtz.sub_smul {A B C A' B' C' : Fin 2 → Plane → ℝ} (h : IsHelmholtz 2 A B C)
    (h' : IsHelmholtz 2 A' B' C') (c : ℝ) :
    IsHelmholtz 2 (fun k x => A k x - c * A' k x) (fun k x => B k x - c * B' k x)
      (fun k x => C k x - c * C' k x) := by
  have key : ∀ (Z Z' : Fin 2 → Plane → ℝ), (∀ k, MemLp (Z k) 2 volume) →
      (∀ k, MemLp (Z' k) 2 volume) → ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ (u w : Plane) (i k : Fin 2) (s : ℝ),
      ∫ x, (fderiv ℝ ψ x u * (Z i x - c * Z' i x) + s * (fderiv ℝ ψ x w * (Z k x - c * Z' k x))) =
        (∫ x, (fderiv ℝ ψ x u * Z i x + s * (fderiv ℝ ψ x w * Z k x))) -
          c * ∫ x, (fderiv ℝ ψ x u * Z' i x + s * (fderiv ℝ ψ x w * Z' k x)) := by
    intro Z Z' hZ hZ' ψ hψ hc u w i k s
    have I : ∀ (Y : Fin 2 → Plane → ℝ), (∀ k, MemLp (Y k) 2 volume) → Integrable fun x =>
        fderiv ℝ ψ x u * Y i x + s * (fderiv ℝ ψ x w * Y k x) := fun Y hY =>
      (integrable_dirD_mul hψ hc ((hY i).locallyIntegrable one_le_two) u).add
        ((integrable_dirD_mul hψ hc ((hY k).locallyIntegrable one_le_two) w).const_mul s)
    rw [← integral_const_mul, ← integral_sub (I Z hZ) ((I Z' hZ').const_mul c)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  refine ⟨fun k => (h.memLp_df k).sub ((h'.memLp_df k).const_mul c),
    fun k => (h.memLp_cf k).sub ((h'.memLp_cf k).const_mul c), fun k => ?_,
    fun ψ hψ hc => ?_, fun ψ hψ hc => ?_⟩
  · filter_upwards [h.add k, h'.add k] with x h1 h2
    rw [h1, h2]; ring
  · have h1 := key B B' h.memLp_df h'.memLp_df ψ hψ hc (e 0) (e 1) 0 1 1
    simp only [one_mul] at h1
    rw [h1, h.div_free ψ hψ hc, h'.div_free ψ hψ hc, mul_zero, sub_zero]
  · have h1 := key C C' h.memLp_cf h'.memLp_cf ψ hψ hc (e 0) (e 1) 1 0 (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at h1
    rw [h1, h.curl_free ψ hψ hc, h'.curl_free ψ hψ hc, mul_zero, sub_zero]

/-- The parts of any `L²` Helmholtz decomposition are bounded by the field. -/
theorem IsHelmholtz.eLpNorm_le {A B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz 2 A B C)
    (k : Fin 2) : eLpNorm (B k) 2 volume ≤ ∑ j, eLpNorm (A j) 2 volume ∧
      eLpNorm (C k) 2 volume ≤ ∑ j, eLpNorm (A j) 2 volume := by
  have hA : ∀ j, MemLp (A j) 2 volume := fun j =>
    ((h.memLp_df j).add (h.memLp_cf j)).ae_eq (h.add j).symm
  obtain ⟨B', C', h', hb⟩ := exists_isHelmholtz_two_le hA
  have hu := h.unique one_le_two ENNReal.ofNat_ne_top h' k
  rw [eLpNorm_congr_ae hu.1, eLpNorm_congr_ae hu.2]
  exact hb k

/-! ### The projections commute with derivatives -/

/-- `f ∈ H^∞` implies `∂_j f ∈ H^∞`. -/
theorem Hinf.dirD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
    (hf : Hinf f) (j : Fin 2) : Hinf fun x => fderiv ℝ f x (e j) := by
  refine ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun J => ?_⟩
  have := hf.2 (J ++ [j])
  rwa [iterD_append] at this

/-- `f ∈ H^∞` implies `∂_J f ∈ H^∞`. -/
theorem Hinf.iterD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
    (hf : Hinf f) (J : List (Fin 2)) : Hinf (Magnetic.iterD e J f) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact ih.dirD j

private lemma ph_abs_integral_mul_le {f g : Plane → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    ‖∫ x, f x * g x‖ₑ ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (f := g) (φ := f)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hm : AEStronglyMeasurable (f • g) volume :=
    hf.aestronglyMeasurable.smul hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm] at this
  exact this

private lemma ph_le_sq {D h : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hb : ‖h * D‖ₑ ≤ ENNReal.ofReal |h| * ENNReal.ofReal |h| * K) (hh : 0 < h) :
    |D| ≤ h * K.toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hK) hb
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    Real.norm_eq_abs, abs_mul, abs_of_pos hh, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 hh

/-- The `L²` decomposition of `∂_j A` consists of the weak derivatives of the decomposition of
`A ∈ H^∞`. -/
theorem IsHelmholtz.hasWeakDeriv {A B C B' C' : Fin 2 → Plane → ℝ} (hA : ∀ k, Hinf (A k))
    (h : IsHelmholtz 2 A B C) (j : Fin 2)
    (h' : IsHelmholtz 2 (fun k x => fderiv ℝ (A k) x (e j)) B' C') (k : Fin 2) :
    HasWeakDeriv univ (e j) (B k) (B' k) ∧ HasWeakDeriv univ (e j) (C k) (C' k) := by
  set M : ℝ≥0∞ := ∑ k, eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (A k) y (e j)) x (e j))
    2 volume with hM
  have hMtop : M ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ =>
    (((hA k).dirD j).dirD j).2 [] |>.eLpNorm_ne_top
  have hrem : ∀ s : ℝ, IsHelmholtz 2
      (fun k x => A k (x + s • e j) - A k x - s * fderiv ℝ (A k) x (e j))
      (fun k x => B k (x + s • e j) - B k x - s * B' k x)
      (fun k x => C k (x + s • e j) - C k x - s * C' k x) := by
    intro s
    have h1 := (h.translate (s • e j)).sub_smul h 1
    simp only [one_mul] at h1
    exact h1.sub_smul h' s
  have hbound : ∀ (s : ℝ),
      ∑ i, eLpNorm (fun x => A i (x + s • e j) - A i x - s * fderiv ℝ (A i) x (e j)) 2 volume ≤
        ENNReal.ofReal |s| * (ENNReal.ofReal |s| * M) := by
    intro s
    rw [hM, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => eLpNorm_two_translate_sub_sub_le (hA i).1 j s
  have key : ∀ (Z Z' : Plane → ℝ), MemLp Z 2 volume → MemLp Z' 2 volume →
      (∀ s : ℝ, eLpNorm (fun x => Z (x + s • e j) - Z x - s * Z' x) 2 volume ≤
        ENNReal.ofReal |s| * (ENNReal.ofReal |s| * M)) → HasWeakDeriv univ (e j) Z Z' := by
    intro Z Z' hZ hZ' hrZ
    refine ⟨(hZ.locallyIntegrable one_le_two).locallyIntegrableOn _,
      (hZ'.locallyIntegrable one_le_two).locallyIntegrableOn _, fun ψ hψ hc _ => ?_⟩
    simp only [smul_eq_mul]
    set dψ : Plane → ℝ := fun x => fderiv ℝ ψ x (e j) with hdψ
    have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
    have hdψ2 : MemLp dψ 2 volume :=
      (contDiff_dirD hψ (e j)).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (e j))
    have hddψ : MemLp (fun x => fderiv ℝ dψ x (e j)) 2 volume :=
      (contDiff_dirD (contDiff_dirD hψ (e j)) (e j)).continuous.memLp_of_hasCompactSupport
        ((hc.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e j))
    set K : ℝ≥0∞ := eLpNorm ψ 2 volume * M +
      eLpNorm (fun x => fderiv ℝ dψ x (e j)) 2 volume * eLpNorm Z 2 volume with hK
    have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hψ2.eLpNorm_ne_top hMtop,
        ENNReal.mul_ne_top hddψ.eLpNorm_ne_top hZ.eLpNorm_ne_top⟩
    set D : ℝ := (∫ x, ψ x * Z' x) + ∫ x, dψ x * Z x with hD
    have hsmall : ∀ s : ℝ, 0 < s → |D| ≤ s * K.toReal := by
      intro s hs
      refine ph_le_sq hKtop ?_ hs
      have mp := measurePreserving_add_right (volume : Measure Plane) (s • e j)
      have mm := measurePreserving_add_right (volume : Measure Plane) ((-s) • e j)
      set r1 : Plane → ℝ := fun x => Z (x + s • e j) - Z x - s * Z' x with hr1
      set r2 : Plane → ℝ := fun x => ψ (x + (-s) • e j) - ψ x - (-s) * dψ x with hr2
      have hr1m : MemLp r1 2 volume :=
        ((hZ.comp_measurePreserving mp).sub hZ).sub (hZ'.const_mul s)
      have hr2m : MemLp r2 2 volume :=
        ((hψ2.comp_measurePreserving mm).sub hψ2).sub (hdψ2.const_mul (-s))
      have htr : ∫ x, ψ x * Z (x + s • e j) = ∫ x, ψ (x + (-s) • e j) * Z x := by
        rw [← integral_add_right_eq_self (fun x => ψ (x + (-s) • e j) * Z x) (s • e j)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [neg_smul, add_neg_cancel_right]
      have i1 : Integrable fun x => ψ x * Z (x + s • e j) :=
        hψ2.integrable_mul (hZ.comp_measurePreserving mp)
      have i2 : Integrable fun x => ψ x * Z x := hψ2.integrable_mul hZ
      have i3 : Integrable fun x => ψ x * Z' x := hψ2.integrable_mul hZ'
      have i4 : Integrable fun x => ψ (x + (-s) • e j) * Z x :=
        (hψ2.comp_measurePreserving mm).integrable_mul hZ
      have i5 : Integrable fun x => dψ x * Z x := hdψ2.integrable_mul hZ
      have e1 : ∫ x, ψ x * r1 x =
          (∫ x, ψ x * Z (x + s • e j)) - (∫ x, ψ x * Z x) - s * ∫ x, ψ x * Z' x := by
        have i12 : Integrable fun x => ψ x * Z (x + s • e j) - ψ x * Z x := i1.sub i2
        rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 (i3.const_mul s)]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hr1]; ring)
      have e2 : ∫ x, r2 x * Z x =
          (∫ x, ψ (x + (-s) • e j) * Z x) - (∫ x, ψ x * Z x) - (-s) * ∫ x, dψ x * Z x := by
        have i42 : Integrable fun x => ψ (x + (-s) • e j) * Z x - ψ x * Z x := i4.sub i2
        rw [← integral_const_mul, ← integral_sub i4 i2, ← integral_sub i42 (i5.const_mul (-s))]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hr2]; ring)
      have e3 : s * D = (∫ x, r2 x * Z x) - ∫ x, ψ x * r1 x := by
        rw [e1, e2, htr, hD]; ring
      rw [e3, sub_eq_add_neg]
      refine (eNorm_add_le _ _).trans ?_
      rw [eNorm_neg, hK, mul_add, add_comm]
      refine add_le_add ?_ ?_
      · refine (ph_abs_integral_mul_le hψ2 hr1m).trans ?_
        refine (mul_le_mul_right (hrZ s) _).trans_eq ?_
        ring
      · refine (ph_abs_integral_mul_le hr2m hZ).trans ?_
        have h2 := eLpNorm_two_translate_sub_sub_le hψ j (-s)
        rw [abs_neg] at h2
        refine (mul_le_mul_left h2 _).trans_eq ?_
        ring
    have hD0 : D = 0 := by
      refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
      have hk : 0 ≤ K.toReal := ENNReal.toReal_nonneg
      have h1 := hsmall (ε / (K.toReal + 1)) (by positivity)
      refine h1.trans ?_
      rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [hD] at hD0
    linarith
  refine ⟨key _ _ (h.memLp_df k) (h'.memLp_df k) fun s => ?_,
    key _ _ (h.memLp_cf k) (h'.memLp_cf k) fun s => ?_⟩
  · exact ((hrem s).eLpNorm_le k).1.trans (hbound s)
  · exact ((hrem s).eLpNorm_le k).2.trans (hbound s)

/-- **The Helmholtz decomposition of an `H^∞` field** has a smooth representative, whose
derivatives of every order are in `L²` and decompose the derivatives of the field. -/
theorem exists_smooth_isHelmholtz {A : Fin 2 → Plane → ℝ} (hA : ∀ k, Hinf (A k)) :
    ∃ B C : Fin 2 → Plane → ℝ, (∀ k, ContDiff ℝ ∞ (B k)) ∧ (∀ k, ContDiff ℝ ∞ (C k)) ∧
      ∀ J, IsHelmholtz 2 (fun k => Magnetic.iterD e J (A k))
        (fun k => Magnetic.iterD e J (B k)) (fun k => Magnetic.iterD e J (C k)) := by
  have hex : ∀ J, ∃ B C : Fin 2 → Plane → ℝ,
      IsHelmholtz 2 (fun k => Magnetic.iterD e J (A k)) B C := fun J =>
    exists_isHelmholtz_two fun k => ((hA k).iterD J).2 []
  choose B C h using hex
  have hw : ∀ j J k, HasWeakDeriv univ (e j) (B J k) (B (j :: J) k) ∧
      HasWeakDeriv univ (e j) (C J k) (C (j :: J) k) := fun j J k =>
    IsHelmholtz.hasWeakDeriv (fun k => (hA k).iterD J) (h J) j (h (j :: J)) k
  have hloc : ∀ (f : Plane → ℝ), MemLp f 2 volume → MemLpLoc f 2 := fun f hf K _ => hf.restrict K
  have hB : ∀ k, ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ J, Magnetic.iterD e J g =ᵐ[volume] B J k :=
    fun k => exists_contDiff_rep_real (V := fun J => B J k) (fun j J => (hw j J k).1)
      fun J => hloc _ ((h J).memLp_df k)
  have hC : ∀ k, ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ J, Magnetic.iterD e J g =ᵐ[volume] C J k :=
    fun k => exists_contDiff_rep_real (V := fun J => C J k) (fun j J => (hw j J k).2)
      fun J => hloc _ ((h J).memLp_cf k)
  choose b hb hbae using hB
  choose c hc hcae using hC
  refine ⟨b, c, hb, hc, fun J => ?_⟩
  refine ⟨fun k => ((h J).memLp_df k).ae_eq (hbae k J).symm,
    fun k => ((h J).memLp_cf k).ae_eq (hcae k J).symm, fun k => ?_,
    fun ψ hψ hψc => ?_, fun ψ hψ hψc => ?_⟩
  · filter_upwards [(h J).add k, hbae k J, hcae k J] with x h1 h2 h3
    rw [h1, h2, h3]
  · rw [← (h J).div_free ψ hψ hψc]
    refine integral_congr_ae ?_
    filter_upwards [hbae 0 J, hbae 1 J] with x h0 h1
    rw [h0, h1]
  · rw [← (h J).curl_free ψ hψ hψc]
    refine integral_congr_ae ?_
    filter_upwards [hcae 0 J, hcae 1 J] with x h0 h1
    rw [h0, h1]

/-- A smooth decomposition of an `H^∞` field commutes with derivatives. -/
theorem IsHelmholtz.iterD {w B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz 2 w B C)
    (hw : ∀ k, Hinf (w k)) (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hC : ∀ k, ContDiff ℝ ∞ (C k))
    (J : List (Fin 2)) : IsHelmholtz 2 (fun k => Magnetic.iterD e J (w k))
      (fun k => Magnetic.iterD e J (B k)) (fun k => Magnetic.iterD e J (C k)) := by
  obtain ⟨B', C', hB', hC', h'⟩ := exists_smooth_isHelmholtz hw
  have hu := fun k => h.unique one_le_two ENNReal.ofNat_ne_top (h' []) k
  have eB : B = B' := funext fun k =>
    ((hB k).continuous.ae_eq_iff_eq volume (hB' k).continuous).1 (hu k).1
  have eC : C = C' := funext fun k =>
    ((hC k).continuous.ae_eq_iff_eq volume (hC' k).continuous).1 (hu k).2
  rw [eB, eC]
  exact h' J

/-- The Helmholtz projections are bounded on every `H^n`: classical form on `ℝ²`. -/
theorem helmholtz_gradNorm_le {w B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz 2 w B C)
    (hw : ∀ k, Hinf (w k)) (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hC : ∀ k, ContDiff ℝ ∞ (C k)) (n : ℕ) :
    ∑ k, (gradNorm n 2 (B k) + gradNorm n 2 (C k)) ≤ 8 * ∑ k, gradNorm n 2 (w k) := by
  simp only [gradNorm, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  have hJ := h.iterD hw hB hC (List.ofFn J)
  set S := ∑ k, eLpNorm (Magnetic.iterD e (List.ofFn J) (w k)) 2 volume with hS
  have h1 : ∀ k : Fin 2, eLpNorm (Magnetic.iterD e (List.ofFn J) (B k)) 2 volume +
      eLpNorm (Magnetic.iterD e (List.ofFn J) (C k)) 2 volume ≤ S + S := fun k =>
    add_le_add (hJ.eLpNorm_le k).1 (hJ.eLpNorm_le k).2
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Fin.sum_univ_two, show (S + S) + (S + S) = 4 * S by ring]
  exact mul_le_mul_left (by norm_num) _

end Magnetic
