module

public import css_gwp.Magnetic.Defs
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import css_gwp.Magnetic.Analysis.WeakPartial
import css_gwp.Magnetic.Analysis.SobolevH1
import css_gwp.Caloric.GeneralMetric.Mollify
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Smooth representatives

A function on `ℝ²` which has weak derivatives of every order in `L²_loc` is a.e. equal to a smooth
function, whose classical derivatives are the weak ones (Sobolev embedding). Used in Appendix B.

The proof: Ladyzhenskaya's inequality gives `L⁴_loc` for all weak derivatives, Morrey's estimate
then gives continuous representatives, and a continuous function with continuous weak derivatives
is classically differentiable.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution

public section

namespace Magnetic

/-! ### Morrey's estimate -/

/-- If `χ ∈ L¹_loc` has weak derivatives in `L⁴(ℝ²)`, then `χ` has a continuous representative. -/
theorem exists_continuous_rep_of_memLp_four {χ : Plane → ℝ} {dχ : Fin 2 → Plane → ℝ}
    (h : ∀ k, HasWeakDeriv univ (e k) χ (dχ k)) (h4 : ∀ k, MemLp (dχ k) 4 volume) :
    ∃ g : Plane → ℝ, Continuous g ∧ χ =ᵐ[volume] g := by
  have hχ : LocallyIntegrable χ := locallyIntegrableOn_univ.1 (h 0).1
  set D : ℝ≥0∞ := mollConst * ∑ k, eLpNorm (dχ k) 4 volume with hD
  have hDtop : D ≠ ⊤ := ENNReal.mul_ne_top mollConst_ne_top
    (ENNReal.sum_ne_top.2 fun k _ => (h4 k).eLpNorm_ne_top)
  set r : ℕ → ℝ := fun n => (mollifierBump Plane n).rOut ^ (1 / 2 : ℝ) with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (mollifierBump Plane n).rOut_pos.le _
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have := (tendsto_rOut_mollifierBump (E := Plane)).rpow_const (p := (1 / 2 : ℝ))
      (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  have hb : ∀ n, ∀ᵐ x, ‖moll n χ x - χ x‖ ≤ D.toReal * r n := by
    intro n
    filter_upwards [ae_enorm_moll_sub_le h h4 n] with x hx
    rw [mul_right_comm, ← hD] at hx
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hDtop ENNReal.ofReal_ne_top) hx
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hr0 n)] at this
  have hc : ∀ n, Continuous (moll n χ) := fun n => (contDiff_moll n hχ).continuous
  -- the mollifications are uniformly Cauchy
  have hpair : ∀ n m x, dist (moll n χ x) (moll m χ x) ≤ D.toReal * (r n + r m) := by
    intro n m
    have hae : ∀ᵐ x, dist (moll n χ x) (moll m χ x) ≤ D.toReal * (r n + r m) := by
      filter_upwards [hb n, hb m] with x h1 h2
      rw [← dist_eq_norm] at h1 h2
      rw [mul_add]
      exact (dist_triangle_right _ _ (χ x)).trans (add_le_add h1 h2)
    have hcl : IsClosed {x | dist (moll n χ x) (moll m χ x) ≤ D.toReal * (r n + r m)} :=
      isClosed_le ((hc n).dist (hc m)) continuous_const
    intro x
    have := (Measure.dense_of_ae hae).closure_eq
    rw [hcl.closure_eq] at this
    exact (Set.ext_iff.1 this x).2 trivial
  have hcau : UniformCauchySeqOn (fun n => moll n χ) atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    have h0 : Tendsto (fun n => D.toReal * r n) atTop (𝓝 0) := by
      simpa using hrlim.const_mul D.toReal
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually_lt_const (half_pos hε))
    refine ⟨N, fun m hm n hn x _ => (hpair m n x).trans_lt ?_⟩
    rw [mul_add]
    linarith [hN m hm, hN n hn]
  have hex : ∀ x, ∃ l, Tendsto (fun n => moll n χ x) atTop (𝓝 l) := fun x =>
    cauchySeq_tendsto_of_complete (hcau.cauchySeq (mem_univ x))
  choose g hg using hex
  refine ⟨g, ?_, ?_⟩
  · have hu : TendstoUniformlyOn (fun n => moll n χ) g atTop univ :=
      hcau.tendstoUniformlyOn_of_tendsto fun x _ => hg x
    exact continuousOn_univ.1 (hu.continuousOn (Frequently.of_forall fun n => (hc n).continuousOn))
  · filter_upwards [ae_tendsto_moll hχ] with x hx
    exact tendsto_nhds_unique hx (hg x)

/-! ### From `L²_loc` to `L⁴_loc` -/

private lemma memLp_two_cutoff_mul {χ f : Plane → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hf : MemLpLoc f 2) : MemLp (fun x => χ x * f x) 2 volume := by
  have h1 : MemLp ((tsupport χ).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet.nullMeasurableSet).2 (hf _ hc)
  have h2 : MemLp χ ⊤ volume := hχ.memLp_top_of_hasCompactSupport hc volume
  have h3 : MemLp (fun x => χ x * (tsupport χ).indicator f x) 2 volume := h2.fun_mul h1
  refine h3.ae_eq (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport χ
  · simp [indicator_of_mem hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma fderiv_bump_eq_zero_or (χ : ContDiffBump (0 : Plane)) (v : Plane) :
    HasCompactSupport (fun x => fderiv ℝ (χ : Plane → ℝ) x v) ∧
      Continuous fun x => fderiv ℝ (χ : Plane → ℝ) x v :=
  ⟨χ.hasCompactSupport.fderiv_apply ℝ v,
    ((χ.contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const⟩

/-- A function in `L²_loc` with weak derivatives in `L²_loc` is in `L⁴_loc` (Ladyzhenskaya). -/
theorem memLpLoc_four_of_weak {f : Plane → ℝ} {df : Fin 2 → Plane → ℝ}
    (h : ∀ k, HasWeakDeriv univ (e k) f (df k)) (hf : MemLpLoc f 2)
    (hdf : ∀ k, MemLpLoc (df k) 2) : MemLpLoc f 4 := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : Plane) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  have hχ : ContDiff ℝ ∞ (χ : Plane → ℝ) := χ.contDiff
  set u : Plane → ℝ := fun x => χ x * f x with hu
  set du : Fin 2 → Plane → ℝ := fun k x => fderiv ℝ χ x (e k) * f x + χ x * df k x with hdu
  have hw : ∀ k, HasWeakDeriv univ (e k) u (du k) := fun k =>
    (h k).smul_smooth_real isOpen_univ hχ.contDiffOn
  have hu2 : MemLp u 2 volume := memLp_two_cutoff_mul χ.continuous χ.hasCompactSupport hf
  have hdu2 : ∀ k, MemLp (du k) 2 volume := fun k =>
    (memLp_two_cutoff_mul (fderiv_bump_eq_zero_or χ (e k)).2
      (fderiv_bump_eq_zero_or χ (e k)).1 hf).add
      (memLp_two_cutoff_mul χ.continuous χ.hasCompactSupport (hdf k))
  set U : Plane → ℂ := fun x => (u x : ℂ) with hU
  set G : Fin 2 → Plane → ℂ := fun k x => (du k x : ℂ) with hG
  have hUw : ∀ k, HasWeakPartial k U (G k) := by
    intro k
    have := (hw k).clm_comp Complex.ofRealCLM
    exact ⟨locallyIntegrableOn_univ.1 this.1, locallyIntegrableOn_univ.1 this.2.1,
      fun ψ h1 h2 => this.2.2 ψ h1 h2 (subset_univ _)⟩
  obtain ⟨C, hC⟩ := ladyzhenskaya_H1
  have h4 := hC U G (hu2.ofReal (K := ℂ)) (fun k => (hdu2 k).ofReal (K := ℂ)) hUw
  have hfin : eLpNorm U 4 volume ^ 2 < ⊤ := by
    refine h4.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (hu2.ofReal (K := ℂ)).eLpNorm_lt_top) ?_)
    exact (((hdu2 0).ofReal (K := ℂ)).norm.add ((hdu2 1).ofReal (K := ℂ)).norm).eLpNorm_lt_top
  have hU4 : MemLp U 4 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
    exact (ENNReal.pow_lt_top_iff.1 hfin).resolve_right two_ne_zero
  have hu4 : MemLp u 4 volume := by
    have := hU4.re
    simpa [hU] using this
  refine (hu4.restrict K).ae_eq ?_
  refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  have h1 : χ x = 1 := χ.one_of_mem_closedBall
    (closedBall_subset_closedBall (le_max_left _ _) (hR hx))
  simp [hu, h1]

/-! ### Continuous representatives -/

/-- Real functions with weak derivatives of every order in `L²_loc` have continuous
representatives. -/
private lemma sr_continuous_rep {V : List (Fin 2) → Plane → ℝ}
    (hV : ∀ j J, HasWeakDeriv univ (e j) (V J) (V (j :: J))) (h2 : ∀ J, MemLpLoc (V J) 2)
    (J : List (Fin 2)) : ∃ g : Plane → ℝ, Continuous g ∧ V J =ᵐ[volume] g := by
  have h4 : ∀ J, MemLpLoc (V J) 4 := fun J =>
    memLpLoc_four_of_weak (fun k => hV k J) (h2 J) fun k => h2 (k :: J)
  have loc : ∀ n : ℕ, ∃ g : Plane → ℝ, Continuous g ∧
      ∀ᵐ x, x ∈ ball (0 : Plane) (n + 1) → V J x = g x := by
    intro n
    let χ : ContDiffBump (0 : Plane) :=
      ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
    have hχ : ContDiff ℝ ∞ (χ : Plane → ℝ) := χ.contDiff
    have hcut : ∀ {a f : Plane → ℝ}, Continuous a → HasCompactSupport a → MemLpLoc f 4 →
        MemLp (fun x => a x * f x) 4 volume := by
      intro a f ha hac hf
      have h1 : MemLp ((tsupport a).indicator f) 4 volume :=
        (memLp_indicator_iff_restrict (isClosed_tsupport a).measurableSet.nullMeasurableSet).2 (hf
            _ hac)
      have h2' : MemLp a ⊤ volume := ha.memLp_top_of_hasCompactSupport hac volume
      have h3 : MemLp (fun x => a x * (tsupport a).indicator f x) 4 volume := h2'.fun_mul h1
      refine h3.ae_eq (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport a
      · simp [indicator_of_mem hx]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    obtain ⟨g, hg, hae⟩ := exists_continuous_rep_of_memLp_four
      (χ := fun x => χ x * V J x)
      (dχ := fun k x => fderiv ℝ χ x (e k) * V J x + χ x * V (k :: J) x)
      (fun k => (hV k J).smul_smooth_real isOpen_univ hχ.contDiffOn)
      (fun k => (hcut (fderiv_bump_eq_zero_or χ (e k)).2 (fderiv_bump_eq_zero_or χ (e k)).1
        (h4 J)).add (hcut χ.continuous χ.hasCompactSupport (h4 (k :: J))))
    refine ⟨g, hg, ?_⟩
    filter_upwards [hae] with x hx hxb
    have h1 : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hxb)
    rw [← hx, h1, one_mul]
  choose g hg hae using loc
  have hcompat : ∀ n m : ℕ, n ≤ m → EqOn (g n) (g m) (ball (0 : Plane) (n + 1)) := by
    intro n m hnm
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball (hg n).continuousOn
      (hg m).continuousOn
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hae n, hae m] with x h1 h2' hx
    have hx' : x ∈ ball (0 : Plane) (m + 1) :=
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hnm 1) hx
    rw [← h1 hx, ← h2' hx']
  have hmem : ∀ x : Plane, x ∈ ball (0 : Plane) (⌊‖x‖⌋₊ + 1) := fun x => by
    rw [mem_ball_zero_iff]
    exact Nat.lt_floor_add_one _
  set G : Plane → ℝ := fun x => g ⌊‖x‖⌋₊ x with hG
  have hGn : ∀ n : ℕ, EqOn G (g n) (ball (0 : Plane) (n + 1)) := by
    intro n x hx
    rcases le_total ⌊‖x‖⌋₊ n with h | h
    · exact hcompat _ _ h (hmem x)
    · exact (hcompat _ _ h hx).symm
  refine ⟨G, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    exact (hg ⌊‖x‖⌋₊).continuousAt.congr
      ((hGn _).symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hmem x)))
  · have : ∀ᵐ x, ∀ n : ℕ, x ∈ ball (0 : Plane) (n + 1) → V J x = g n x := ae_all_iff.2 hae
    filter_upwards [this] with x hx
    exact hx _ (hmem x)

/-! ### Classical differentiability -/

private lemma sr_tendstoLocallyUniformly {f : Plane → ℝ} (hf : Continuous f) :
    TendstoLocallyUniformlyOn (fun n => moll n f) f atTop univ := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun K _ hK => ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc : UniformContinuousOn f (cthickening 1 K) :=
    (hK.cthickening).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff_le.1 huc (ε / 2) (half_pos hε)
  have hr := (tendsto_rOut_mollifierBump (E := Plane)).eventually_lt_const (lt_min hδ one_pos)
  filter_upwards [hr] with n hn x hx
  have hb : ∀ y ∈ ball x (mollifierBump Plane n).rOut, dist (f y) (f x) ≤ ε / 2 := by
    intro y hy
    rw [mem_ball] at hy
    have h1 : dist y x ≤ 1 := hy.le.trans (hn.le.trans (min_le_right _ _))
    exact hδf y (mem_cthickening_of_dist_le _ _ _ _ hx h1) x (self_subset_cthickening _ hx)
      (hy.le.trans (hn.le.trans (min_le_left _ _)))
  have := (mollifierBump Plane n).dist_normed_convolution_le (μ := volume)
    hf.aestronglyMeasurable hb
  rw [dist_comm]
  exact lt_of_le_of_lt this (half_lt_self hε)

private lemma sr_clm_coord (L : Plane →L[ℝ] ℝ) :
    L = ∑ k, L (e k) • (EuclideanSpace.proj k : Plane →L[ℝ] ℝ) := by
  ext v
  have hv : v = ∑ k, v k • e k := by
    ext i
    fin_cases i <;> simp [e, Fin.sum_univ_two]
  conv_lhs => rw [hv]
  simp [map_smul, mul_comm]

/-- A continuous function with continuous weak partial derivatives is differentiable. -/
theorem hasFDerivAt_of_continuous_hasWeakDeriv {f : Plane → ℝ} {g : Fin 2 → Plane → ℝ}
    (hf : Continuous f) (hg : ∀ k, Continuous (g k))
    (h : ∀ k, HasWeakDeriv univ (e k) f (g k)) (x : Plane) :
    HasFDerivAt f (∑ k, g k x • (EuclideanSpace.proj k : Plane →L[ℝ] ℝ)) x := by
  have hfi : LocallyIntegrable f := hf.locallyIntegrable
  set P : Fin 2 → Plane →L[ℝ] ℝ := fun k => EuclideanSpace.proj k with hP
  have hd : ∀ (n : ℕ) (y : Plane), fderiv ℝ (moll n f) y = ∑ k, moll n (g k) y • P k := by
    intro n y
    rw [sr_clm_coord (fderiv ℝ (moll n f) y)]
    exact Finset.sum_congr rfl fun k _ => by rw [fderiv_moll_eq (h k)]
  have hlim : TendstoLocallyUniformlyOn (fun n y => ∑ k, moll n (g k) y • P k)
      (fun y => ∑ k, g k y • P k) atTop univ := by
    have hk : ∀ k, TendstoLocallyUniformlyOn (fun n y => moll n (g k) y • P k)
        (fun y => g k y • P k) atTop univ := by
      intro k
      have := (ContinuousLinearMap.toSpanSingleton ℝ (P k)).uniformContinuous
        |>.comp_tendstoLocallyUniformlyOn (sr_tendstoLocallyUniformly (hg k))
      exact this
    have := (hk 0).add (hk 1)
    simp only [Fin.sum_univ_two]
    exact this
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f :=
      fun n => moll n f) isOpen_univ hlim (fun n y _ => ?_)
    (fun y _ => ?_) (mem_univ x)
  · rw [← hd n y]
    exact ((contDiff_moll n hfi).differentiable (by simp) y).hasFDerivAt
  · exact (sr_tendstoLocallyUniformly hf).tendsto_at (mem_univ y)

private lemma sr_contDiff {G : List (Fin 2) → Plane → ℝ} (hc : ∀ J, Continuous (G J))
    (h : ∀ j J, HasWeakDeriv univ (e j) (G J) (G (j :: J))) (m : ℕ) :
    ∀ J, ContDiff ℝ m (G J) := by
  have hd : ∀ J x, HasFDerivAt (G J)
      (∑ k, G (k :: J) x • (EuclideanSpace.proj k : Plane →L[ℝ] ℝ)) x := fun J x =>
    hasFDerivAt_of_continuous_hasWeakDeriv (hc J) (fun k => hc (k :: J)) (fun k => h k J) x
  induction m with
  | zero => exact fun J => contDiff_zero.2 (hc J)
  | succ m ih =>
    intro J
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ?_, hd J⟩
    exact ContDiff.sum fun k _ => (ih (k :: J)).smul contDiff_const

/-- **Smooth representative**, real case: if `V J = ∂_J f` weakly for every word `J` and all
`V J ∈ L²_loc(ℝ²)`, then `f = V []` is a.e. equal to a smooth `g` with `∂_J g = V J` a.e. -/
theorem exists_contDiff_rep_real {V : List (Fin 2) → Plane → ℝ}
    (hV : ∀ j J, HasWeakDeriv univ (e j) (V J) (V (j :: J))) (h2 : ∀ J, MemLpLoc (V J) 2) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ J, iterD e J g =ᵐ[volume] V J := by
  choose G hc hae using sr_continuous_rep hV h2
  have hw : ∀ j J, HasWeakDeriv univ (e j) (G J) (G (j :: J)) := fun j J =>
    (hV j J).congr_ae (ae_restrict_of_ae (hae J)) (ae_restrict_of_ae (hae (j :: J)))
  have hsm : ∀ J, ContDiff ℝ ∞ (G J) := fun J =>
    contDiff_infty.2 fun m => sr_contDiff hc hw m J
  have hit : ∀ J, iterD e J (G []) = G J := by
    intro J
    induction J with
    | nil => rfl
    | cons j J ih =>
      funext x
      change fderiv ℝ (iterD e J (G [])) x (e j) = _
      rw [ih, (hasFDerivAt_of_continuous_hasWeakDeriv (hc J) (fun k => hc (k :: J))
        (fun k => hw k J) x).fderiv]
      fin_cases j <;> simp [e, Fin.sum_univ_two]
  exact ⟨G [], hsm [], fun J => (hit J).symm ▸ (hae J).symm⟩

/-- A continuous linear map commutes with `∂_J` on smooth functions. -/
theorem iterD_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} (d : ι → E) (L : F →L[ℝ] G) {f : E → F} (hf : ContDiff ℝ ∞ f) (J : List ι) :
    iterD d J (fun x => L (f x)) = fun x => L (iterD d J f x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have h1 : ContDiff ℝ ∞ (iterD d J f) :=
      contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn d J)
    rw [iterD_cons, iterD_cons, ih]
    have h2 := L.hasFDerivAt.comp x (h1.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun T : E →L[ℝ] G => T (d j)) h2.fderiv

/-- **Smooth representative** (Sobolev embedding `H^∞_loc ⊂ C^∞`): if `V J = ∂_J f` weakly for
every word `J` and all `V J ∈ L²_loc(ℝ²)`, then `f = V []` is a.e. equal to a smooth `g` with
`∂_J g = V J` a.e. The values may lie in any finite-dimensional space, e.g. `ℝ` or `ℂ`. -/
theorem exists_contDiff_rep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : List (Fin 2) → Plane → F}
    (hV : ∀ j J, HasWeakDeriv univ (e j) (V J) (V (j :: J))) (h2 : ∀ J, MemLpLoc (V J) 2) :
    ∃ g : Plane → F, ContDiff ℝ ∞ g ∧ ∀ J, iterD e J g =ᵐ[volume] V J := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let b := Module.finBasis ℝ F
  set L : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap with hL
  have h : ∀ i, ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ J,
      iterD e J g =ᵐ[volume] fun x => L i (V J x) :=
    fun i => exists_contDiff_rep_real (V := fun J x => L i (V J x))
      (fun j J => (hV j J).clm_comp (L i))
      (fun J K hK => (L i).comp_memLp' (h2 J K hK))
  choose g hg hae using h
  have hsm : ContDiff ℝ ∞ fun x => ∑ i, g i x • b i :=
    ContDiff.sum fun i _ => (hg i).smul contDiff_const
  refine ⟨fun x => ∑ i, g i x • b i, hsm, fun J => ?_⟩
  have hco : ∀ i, (fun x => L i (∑ i, g i x • b i)) = g i := by
    intro i
    funext x
    change b.coord i (∑ i, g i x • b i) = g i x
    rw [Module.Basis.coord_apply, b.repr_sum_self]
  have : ∀ᵐ x, ∀ i, iterD e J (g i) x = L i (V J x) := ae_all_iff.2 fun i => hae i J
  filter_upwards [this] with x hx
  refine b.ext_elem fun i => ?_
  have h1 := congrFun (iterD_clm_comp e (L i) hsm J) x
  rw [hco i] at h1
  exact h1.symm.trans (hx i)

end Magnetic
