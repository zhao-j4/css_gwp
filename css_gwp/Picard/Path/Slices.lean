module

public import css_gwp.Picard.Path.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import css_gwp.Magnetic.Parabolic.Norms

/-!
# Time slices of paths in `C^∞([0, T]; H^∞)`

Every time slice, including `t = 0, T`, is in `H^∞` with bounds uniform in `t`; the path is
Lipschitz in time with values in every `H^N`; and `‖f(t)‖²_{L²}` is differentiable.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-! ### Iterated spatial derivatives of a path -/

/-- The iterated spatial derivative `∂_J f` of a path, computed on time slices. -/
@[expose] noncomputable def iterSD : List (Fin 2) → (HPlane → F) → HPlane → F
  | [], f => f
  | j :: J, f => sderiv j (iterSD J f)

/-- The derivatives of a time slice are the slices of `iterSD`. -/
theorem iterD_slice_eq_iterSD (J : List (Fin 2)) (f : HPlane → F) (t : ℝ) :
    iterD e J (fun x => f (t, x)) = fun x => iterSD J f (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterD_cons, ih]
    rfl

/-- `C^∞([0, T]; H^∞)` is stable under `iterSD`. -/
theorem HinfPath.iterSD (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) (J : List (Fin 2)) :
    HinfPath T (Magnetic.iterSD J f) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact ih.sderiv hT j

/-! ### Slices are square integrable -/

/-- The slices of a path, also at `t = 0, T`, are continuous. -/
theorem HinfPath.continuous_slice {f : HPlane → F} (hf : HinfPath T f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Continuous fun x : Plane => f (t, x) :=
  (contDiff_slice_closed hf.1 ht).continuous

/-- The `L²` bound of a path holds up to `t = 0, T`. -/
theorem HinfPath.eLpNorm_slice_le (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T, eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤ M := by
  obtain ⟨M, hM, hfM⟩ := hf.2 []
  refine ⟨M.toNNReal, fun t ht => ?_⟩
  rw [ENNReal.coe_toNNReal hM]
  have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hptw : ∀ x : Plane, Tendsto (fun n => f (u n, x)) atTop (𝓝 (f (t, x))) := by
    intro x
    have h1 : ContinuousWithinAt (fun s : ℝ => f (s, x)) (Icc 0 T) t :=
      (hf.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs, mem_univ x⟩) t ht
    exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun n => Ioo_subset_Icc_self (hu n)⟩)
  refine le_trans (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
    (f := fun n x => f (u n, x))
    (fun n => (hf.continuous_slice (Ioo_subset_Icc_self (hu n))).aestronglyMeasurable)
    (fun x => f (t, x)) (hf.continuous_slice ht).aestronglyMeasurable
    (Eventually.of_forall hptw)) ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hfM (u n) (hu n))

/-- The time slices, including `t = 0, T`, belong to `H^∞`. -/
theorem HinfPath.slice (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) :
    ∀ t ∈ Icc 0 T, Hinf fun x => f (t, x) := by
  intro t ht
  refine ⟨contDiff_slice_closed hf.1 ht, fun J => ?_⟩
  have hJ := hf.iterSD hT J
  rw [iterD_slice_eq_iterSD]
  obtain ⟨M, hM⟩ := hJ.eLpNorm_slice_le hT
  unfold MemLp
  rw [inhmgELpNorm_eq_eLpNorm one_le_two]
  exact (hM t ht).trans_lt ENNReal.coe_lt_top

/-- Uniform bounds in every `H^N`. -/
theorem HinfPath.slice_bound (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) (N : ℕ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T, hNorm N (fun x => f (t, x)) ≤ M := by
  have h : ∀ J : List (Fin 2), ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e J fun x => f (t, x)) 2 volume ≤ M := by
    intro J
    simp only [iterD_slice_eq_iterSD]
    exact (hf.iterSD hT J).eLpNorm_slice_le hT
  choose M hM using h
  refine ⟨∑ n ∈ Finset.range (N + 1), ∑ J : Fin n → Fin 2, M (List.ofFn J), fun t ht => ?_⟩
  push_cast
  exact Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun J _ => hM _ t ht

/-! ### Time integrals -/

omit [NormedSpace ℝ F] in
/-- Minkowski's inequality in time: if `|k(x)| ≤ ∫_a^b |h(r, x)| dr` and `‖h(r)‖_{L²} ≤ M`, then
`‖k‖_{L²} ≤ M (b - a)`. -/
theorem eLpNorm_two_le_of_le_lintegral {G : Type*} [NormedAddCommGroup G] {h : HPlane → F}
    {k : Plane → G} {a b : ℝ} {M : ℝ≥0∞} (hh : ContinuousOn h (Icc a b ×ˢ univ))
    (hk : AEStronglyMeasurable k volume)
    (hkh : ∀ x, ‖k x‖ₑ ≤ ∫⁻ r in Ioc a b, ‖h (r, x)‖ₑ)
    (hM : ∀ r ∈ Ioo a b, eLpNorm (fun x : Plane => h (r, x)) 2 volume ≤ M) :
    eLpNorm k 2 volume ≤ M * ENNReal.ofReal (b - a) := by
  set δ := ENNReal.ofReal (b - a) with hδ
  have hmeas : AEMeasurable (fun z : HPlane => ‖h z‖ₑ ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume : Measure Plane)) := by
    have h1 : (volume.restrict (Ioc a b)).prod (volume : Measure Plane) =
        (volume.prod volume).restrict (Ioc a b ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1]
    exact ((hh.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)).eNorm.pow_const 2
  have hcs : ∀ x : Plane, ‖k x‖ₑ ^ 2 ≤ δ * ∫⁻ r in Ioc a b, ‖h (r, x)‖ₑ ^ 2 := by
    intro x
    have hm : AEMeasurable (fun r => ‖h (r, x)‖ₑ) (volume.restrict (Ioc a b)) := by
      have hc : ContinuousOn (fun r => h (r, x)) (Ioc a b) :=
        hh.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨Ioc_subset_Icc_self hr, mem_univ x⟩
      exact (hc.aestronglyMeasurable measurableSet_Ioc).eNorm
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc a b))
      Real.HolderConjugate.two_two (f := fun _ => 1) (g := fun r => ‖h (r, x)‖ₑ)
      aemeasurable_const hm
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioc] at h2
    have h3 := pow_le_pow_left' ((hkh x).trans h2) 2
    have hr : ∀ c : ℝ≥0∞, (c ^ (1 / 2 : ℝ)) ^ 2 = c := by
      intro c
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [mul_pow, hr, hr] at h3
    simpa only [← hδ, ENNReal.rpow_two] using h3
  have h4 : eLpNorm k 2 volume ^ 2 ≤ (M * δ) ^ 2 := by
    rw [eLpNorm_two_sq hk]
    refine le_trans (lintegral_mono hcs) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap (f := fun x r => ‖h (r, x)‖ₑ ^ 2) hmeas.prod_swap]
    have h5 : ∫⁻ r in Ioc a b, ∫⁻ x : Plane, ‖h (r, x)‖ₑ ^ 2 ≤ M ^ 2 * δ := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      refine le_trans (setLIntegral_mono measurable_const (g := fun _ => M ^ 2) fun r hr => ?_) ?_
      · have hc : Continuous fun x : Plane => h (r, x) :=
          continuousOn_univ.1 (hh.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x _ => ⟨Ioo_subset_Icc_self hr, mem_univ x⟩)
        rw [← eLpNorm_two_sq hc.aestronglyMeasurable]
        exact pow_le_pow_left' (hM r hr) 2
      · rw [setLIntegral_const, Real.volume_Ioo, hδ]
    refine le_trans (mul_le_mul_right h5 δ) (le_of_eq ?_)
    ring
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h4

/-- The derivative in `t` of a path, at every time of `[0, T]`. -/
theorem HinfPath.hasDerivWithinAt_time (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r => f (r, x)) (Magnetic.tderiv T f (t, x)) (Icc 0 T) t := by
  have h : DifferentiableOn ℝ (fun r : ℝ => f (r, x)) (Icc 0 T) :=
    (hf.1.differentiableOn (by simp)).comp
      (differentiable_id.prodMk (differentiable_const x)).differentiableOn
      fun s hs => ⟨hs, mem_univ x⟩
  have := hT
  exact (h t ht).hasDerivWithinAt

/-- `|f(t, x) - f(s, x)| ≤ ∫_s^t |∂_t f(r, x)| dr`, also when `F` is not complete. -/
theorem HinfPath.enorm_sub_le_lintegral (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) (x : Plane) :
    ‖f (t, x) - f (s, x)‖ₑ ≤ ∫⁻ r in Ioc s t, ‖Magnetic.tderiv T f (r, x)‖ₑ := by
  let ι : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hι : ∀ v : F, ‖ι v‖ₑ = ‖v‖ₑ := fun v => by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (UniformSpace.Completion.norm_coe v)
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have hc : ContinuousOn (fun r => f (r, x)) (Icc 0 T) :=
    hf.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr, mem_univ x⟩
  have hg : ContinuousOn (fun r => Magnetic.tderiv T f (r, x)) (Icc 0 T) :=
    (hf.tderiv hT).1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr, mem_univ x⟩
  have hftc : ∫ r in s..t, ι (Magnetic.tderiv T f (r, x)) = ι (f (t, x)) - ι (f (s, x)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r => ι (f (r, x))) hst (ι.continuous.comp_continuousOn (hc.mono hsub))
      (fun r hr => ?_) ?_
    · have hr' : r ∈ Ioo 0 T := Ioo_subset_Ioo hs.1 ht.2 hr
      have h := (hf.hasDerivWithinAt_time hT (Ioo_subset_Icc_self hr') x).hasDerivAt
        (Icc_mem_nhds hr'.1 hr'.2)
      exact ι.hasFDerivAt.comp_hasDerivAt r h
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hst]
      exact ι.continuous.comp_continuousOn (hg.mono hsub)
  rw [← hι (f (t, x) - f (s, x)), map_sub, ← hftc, intervalIntegral.integral_of_le hst]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  exact lintegral_congr fun r => hι _

/-- Lipschitz continuity in time in `L²`. -/
theorem HinfPath.eLpNorm_sub_le (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) :
    ∃ M : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => f (t, x) - f (s, x)) 2 volume ≤ M * ENNReal.ofReal |t - s| := by
  have hg := hf.tderiv hT
  obtain ⟨M, hM⟩ := hg.eLpNorm_slice_le hT
  refine ⟨M, fun s hs t ht => ?_⟩
  wlog hst : s ≤ t generalizing s t
  · have h := this t ht s hs (le_of_not_ge hst)
    rw [abs_sub_comm] at h
    refine le_of_eq_of_le ?_ h
    exact eLpNorm_sub_comm (fun x : Plane => f (t, x)) (fun x => f (s, x)) 2 volume
  rw [abs_of_nonneg (sub_nonneg.2 hst)]
  refine eLpNorm_two_le_of_le_lintegral (h := Magnetic.tderiv T f)
    (hg.1.continuousOn.mono (prod_mono (Icc_subset_Icc hs.1 ht.2) Subset.rfl))
    ((hf.continuous_slice ht).sub (hf.continuous_slice hs)).aestronglyMeasurable
    (hf.enorm_sub_le_lintegral hT hs ht hst) fun r hr => ?_
  exact hM r ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩

/-- Lipschitz continuity in time, with values in `H^N`. -/
theorem HinfPath.lipschitz (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) (N : ℕ) :
    ∃ M : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      hNorm N (fun x => f (t, x) - f (s, x)) ≤ M * ENNReal.ofReal |t - s| := by
  have h : ∀ J : List (Fin 2), ∃ M : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e J fun x => f (t, x) - f (s, x)) 2 volume ≤ M * ENNReal.ofReal |t - s| := by
    intro J
    obtain ⟨M, hM⟩ := (hf.iterSD hT J).eLpNorm_sub_le hT
    refine ⟨M, fun s hs t ht => ?_⟩
    have h1 := (contDiff_slice_closed hf.1 ht).contDiffOn (s := univ)
    have h2 := (contDiff_slice_closed hf.1 hs).contDiffOn (s := univ)
    have heq : (iterD e J fun x => f (t, x) - f (s, x)) =
        fun x => Magnetic.iterSD J f (t, x) - Magnetic.iterSD J f (s, x) := by
      funext x
      have h3 := iterD_add_eqOn (d := e) isOpen_univ h1 h2.neg J (mem_univ x)
      have h4 : iterD e J (fun z => -f (s, z)) x = -iterD e J (fun z => f (s, z)) x :=
        iterD_clm_eqOn (d := e) isOpen_univ h2 (-ContinuousLinearMap.id ℝ F) J (mem_univ x)
      have hs' : (fun x => f (t, x) - f (s, x)) = fun z => f (t, z) + -f (s, z) :=
        funext fun z => sub_eq_add_neg _ _
      rw [hs']
      refine h3.trans ?_
      change _ + iterD e J (fun z => -f (s, z)) x = _
      rw [h4, iterD_slice_eq_iterSD, iterD_slice_eq_iterSD]
      exact (sub_eq_add_neg _ _).symm
    rw [heq]
    exact hM s hs t ht
  choose M hM using h
  refine ⟨∑ n ∈ Finset.range (N + 1), ∑ J : Fin n → Fin 2, M (List.ofFn J),
    fun s hs t ht => ?_⟩
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun J _ => hM _ s hs t ht

/-! ### The derivative of the `L²` norm -/

/-- The derivative of `‖f(t)‖²_{L²}`. -/
theorem HinfPath.hasDerivAt_sq (hT : 0 < T) {f : HPlane → ℂ} (hf : HinfPath T f) :
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => ∫ x : Plane, ‖f (s, x)‖ ^ 2)
      (2 * ∫ x : Plane, (conj (f (t, x)) * fderiv ℝ f (t, x) es).re) t := by
  intro t ht
  have htc := Ioo_subset_Icc_self ht
  have hg := hf.tderiv hT
  have hmf : ∀ s ∈ Icc 0 T, MemLp (fun x : Plane => f (s, x)) 2 volume := fun s hs => by
    simpa using (hf.slice hT s hs).2 []
  have hmg : MemLp (fun x : Plane => Magnetic.tderiv T f (t, x)) 2 volume := by
    simpa using (hg.slice hT t htc).2 []
  obtain ⟨M, hM⟩ := hg.eLpNorm_sub_le hT
  classical
  let u : ℝ → Lp ℂ 2 (volume : Measure Plane) := fun s =>
    if h : MemLp (fun x : Plane => f (s, x)) 2 volume then h.toLp _ else 0
  have hu : ∀ s ∈ Icc 0 T, u s =ᵐ[volume] fun x => f (s, x) := fun s hs => by
    simp only [u, dite_eq_left (hmf s hs)]
    exact (hmf s hs).coeFn_toLp
  set v : Lp ℂ 2 (volume : Measure Plane) := hmg.toLp _ with hv
  have hbound : ∀ s ∈ Ioo 0 T, ‖u s - u t - (s - t) • v‖ ≤ M * ‖(s - t) ^ 2‖ := by
    intro s hs
    have hsc := Ioo_subset_Icc_self hs
    have hae : ⇑(u s - u t - (s - t) • v) =ᵐ[volume]
        fun x => f (s, x) - f (t, x) - (s - t) • Magnetic.tderiv T f (t, x) := by
      filter_upwards [Lp.coeFn_sub (u s - u t) ((s - t) • v), Lp.coeFn_sub (u s) (u t),
        Lp.coeFn_smul (s - t) v, hu s hsc, hu t htc, hmg.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, hv, h6]
    have hR : eLpNorm (fun x : Plane => f (s, x) - f (t, x) - (s - t) • Magnetic.tderiv T f (t, x))
        2 volume ≤ M * ENNReal.ofReal ((s - t) ^ 2) := by
      set a := min s t with ha
      set b := max s t with hb
      have hab : b - a = |s - t| := by rw [ha, hb, max_sub_min_eq_abs']
      have hsub : Icc a b ⊆ Icc 0 T :=
        Icc_subset_Icc (le_min hsc.1 htc.1) (max_le hsc.2 htc.2)
      set w : HPlane → ℂ := fun z => Magnetic.tderiv T f z - Magnetic.tderiv T f (t, z.2) with hw
      have hwc : ContinuousOn w (Icc a b ×ˢ univ) :=
        (hg.1.continuousOn.mono (prod_mono hsub Subset.rfl)).sub
          ((hg.continuous_slice htc).comp continuous_snd).continuousOn
      have hcont : Continuous fun x : Plane =>
          f (s, x) - f (t, x) - (s - t) • Magnetic.tderiv T f (t, x) :=
        ((hf.continuous_slice hsc).sub (hf.continuous_slice htc)).sub
          ((hg.continuous_slice htc).const_smul (s - t))
      have key : ∀ x, ‖f (s, x) - f (t, x) - (s - t) • Magnetic.tderiv T f (t, x)‖ₑ ≤
          ∫⁻ r in Ioc a b, ‖w (r, x)‖ₑ := by
        intro x
        have hc : ContinuousOn (fun r => Magnetic.tderiv T f (r, x)) (Icc a b) :=
          (hg.1.continuousOn.mono (prod_mono hsub Subset.rfl)).comp
            (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, mem_univ x⟩
        have hint : IntervalIntegrable (fun r => Magnetic.tderiv T f (r, x)) volume t s := by
          refine (hc.mono ?_).intervalIntegrable
          rw [uIcc_comm]
          exact Subset.rfl
        have hftc : ∫ r in t..s, Magnetic.tderiv T f (r, x) = f (s, x) - f (t, x) := by
          have hsub' : uIcc t s ⊆ Icc 0 T := by rw [uIcc_comm]; exact hsub
          refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
            (f := fun r => f (r, x))
            (hf.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun r hr => ⟨hsub' hr, mem_univ x⟩) (fun r hr => ?_) hint
          have hr' : r ∈ Ioo 0 T :=
            ⟨(le_min htc.1 hsc.1).trans_lt hr.1, hr.2.trans_le (max_le htc.2 hsc.2)⟩
          exact ((hf.hasDerivWithinAt_time hT (Ioo_subset_Icc_self hr') x).hasDerivAt
            (Icc_mem_nhds hr'.1 hr'.2)).hasDerivWithinAt
        have h7 : ∫ r in t..s, w (r, x) =
            f (s, x) - f (t, x) - (s - t) • Magnetic.tderiv T f (t, x) := by
          simp only [hw]
          rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hftc,
            intervalIntegral.integral_const]
        rw [← h7, ← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq,
          ofReal_norm, uIoc_comm]
        exact eNorm_integral_le_lintegral_eNorm _
      refine (eLpNorm_two_le_of_le_lintegral (M := M * ENNReal.ofReal |s - t|) hwc
        hcont.aestronglyMeasurable key fun r hr => ?_).trans (le_of_eq ?_)
      · have hrc : r ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hr)
        refine (hM t htc r hrc).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
        have h1 : a ≤ r := hr.1.le
        have h2 : r ≤ b := hr.2.le
        rcases le_total s t with h | h
        · rw [ha, min_eq_left h] at h1
          rw [hb, max_eq_right h] at h2
          rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 h)]
          linarith
        · rw [ha, min_eq_right h] at h1
          rw [hb, max_eq_left h] at h2
          rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h)]
          linarith
      · rw [hab, mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
    rw [Lp.norm_def, eLpNorm_congr_ae hae, Real.norm_of_nonneg (sq_nonneg _)]
    refine (ENNReal.toReal_mono ?_ hR).trans (le_of_eq ?_)
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.coe_toReal]
  have hder : HasDerivAt u v t := by
    rw [hasDerivAt_iff_isLittleO]
    have hO : (fun s => u s - u t - (s - t) • v) =O[𝓝 t] fun s => (s - t) ^ 2 := by
      refine Asymptotics.IsBigO.of_bound M ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hbound s hs
    refine hO.trans_isLittleO ?_
    exact (Asymptotics.isLittleO_pow_sub_sub t one_lt_two).congr_left fun s => by
      rw [Real.norm_eq_abs, sq_abs]
  have hinner : ∀ (p q : Lp ℂ 2 (volume : Measure Plane)) (p' q' : Plane → ℂ),
      p =ᵐ[volume] p' → q =ᵐ[volume] q' → inner ℝ p q = ∫ x, (conj (p' x) * q' x).re := by
    intro p q p' q' hp hq
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp, hq] with x h1 h2
    rw [h1, h2, Complex.inner, mul_comm]
  have hsq : ∀ s ∈ Icc 0 T, ‖u s‖ ^ 2 = ∫ x : Plane, ‖f (s, x)‖ ^ 2 := by
    intro s hs
    rw [← real_inner_self_eq_norm_sq, hinner (u s) (u s) _ _ (hu s hs) (hu s hs)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Complex.sq_norm, Complex.normSq_apply]
  have h2 := hder.norm_sq
  rw [hinner (u t) v _ _ (hu t htc) hmg.coeFn_toLp] at h2
  have h3 : (fun x : Plane => (conj (f (t, x)) * Magnetic.tderiv T f (t, x)).re) =
      fun x => (conj (f (t, x)) * fderiv ℝ f (t, x) es).re := by
    funext x
    rw [tderiv_eq hf.1 (t, x) ⟨ht, mem_univ x⟩]
  rw [h3] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (hsq s (Ioo_subset_Icc_self hs)).symm

end Magnetic
