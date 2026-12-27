module

public import css_gwp.Picard.Path.Slices
public import css_gwp.Picard.PathHelmholtz.Slice
import css_gwp.Picard.Path.Family
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Configurations.SmoothRep
import css_gwp.Picard.Background.Jet
import css_gwp.Magnetic.Covariant.IterD

/-!
# The Helmholtz decomposition of paths in `C^∞([0, T]; H^∞)`

The Helmholtz projections of a vector field in `C^∞_t H^∞_x` belong to the same class, the
decomposition holds pointwise and commutes with the derivatives in `t` and `x`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A smooth function in `H²` is bounded by its `H²` norm. -/
theorem norm_le_hNorm_two : ∃ C : ℝ≥0, ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → hNorm 2 f < ⊤ →
    ∀ x, ‖f x‖ₑ ≤ C * hNorm 2 f := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  refine ⟨C, fun f hf hfin x => ?_⟩
  set Φ : Plane → ℂ := fun x => Complex.ofRealCLM (f x) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp hf
  set U : List (Fin 2) → Plane → ℂ := fun J => iterCovD (0 : Plane → Plane →L[ℝ] ℝ) e J Φ
    with hU
  have hnorm : ∀ (n : ℕ), jetNorm U n 2 = gradNorm n 2 f := by
    intro n
    refine Finset.sum_congr rfl fun J _ => ?_
    have h1 : U (List.ofFn J) = fun x => Complex.ofRealCLM (iterD e (List.ofFn J) f x) := by
      simp only [hU, iterCovD_zero]
      exact iterD_clm_comp e Complex.ofRealCLM hf _
    rw [h1]
    exact eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.continuous.comp (contDiff_iterD hf _).continuous).aestronglyMeasurable
      (contDiff_iterD hf _).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real _)
  have hle : ∀ n, n ≤ 2 → gradNorm n 2 f ≤ hNorm 2 f := fun n hn =>
    Finset.single_le_sum (f := fun n => gradNorm n 2 f) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega))
  have h0 : eLpNorm Φ 2 volume = gradNorm 0 2 f := by
    rw [← hnorm]
    simp [jetNorm, hU]
  have hA : MemLpLoc (0 : Plane → Plane →L[ℝ] ℝ) 2 := fun S _ => MemLp.zero
  have hmem : MemHA (0 : Plane → Plane →L[ℝ] ℝ) 2 Φ U :=
    ⟨isCovJet_of_contDiff contDiff_const hΦs 2, fun n hn =>
      (hnorm n).trans_lt ((hle n hn).trans_lt hfin)⟩
  have h1 := hC 0 Φ U hA hmem
  have h2 : eLpNorm Φ ⊤ volume ≤ C * hNorm 2 f := by
    refine h1.trans ?_
    rw [h0, hnorm, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (hle 0 (by omega)) (by norm_num))
      (ENNReal.rpow_le_rpow (hle 2 le_rfl) (by norm_num))).trans_eq ?_
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  have hc : Continuous fun x => ‖f x‖ₑ := hf.continuous.eNorm
  have hae : ∀ᵐ x, ‖f x‖ₑ ≤ C * hNorm 2 f := by
    rw [eLpNorm_exponent_top hΦs.continuous.aestronglyMeasurable] at h2
    filter_upwards [ae_le_eLpNormEssSup (f := Φ) (μ := volume)] with x hx
    have : ‖Φ x‖ₑ = ‖f x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact congrArg _ (Complex.norm_real _)
    rw [this] at hx
    exact hx.trans h2
  have hopen : IsOpen {x | C * hNorm 2 f < ‖f x‖ₑ} := isOpen_lt continuous_const hc
  have h0' : volume {x | C * hNorm 2 f < ‖f x‖ₑ} = 0 := by
    have := ae_iff.1 hae
    simpa only [not_le] using this
  have hempty := hopen.eq_empty_of_measure_zero h0'
  exact not_lt.1 fun h => (Set.eq_empty_iff_forall_notMem.1 hempty x) h

variable {T : ℝ}

/-- The time derivative of a path commutes with the spatial derivatives, up to the boundary. -/
theorem sderiv_tderiv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hT : 0 < T)
    {f : HPlane → F} (hf : HinfPath T f) (j : Fin 2) :
    EqOn (Magnetic.sderiv j (Magnetic.tderiv T f)) (Magnetic.tderiv T (Magnetic.sderiv j f))
      (Icc 0 T ×ˢ univ) := by
  have h1 := (hf.tderiv hT).sderiv hT j
  have h2 := (hf.sderiv hT j).tderiv hT
  have heq : EqOn (Magnetic.sderiv j (Magnetic.tderiv T f))
      (Magnetic.tderiv T (Magnetic.sderiv j f)) (slab T) := by
    intro z hz
    have hn := closedSlab_mem_nhds hz
    have hcd : ContDiffAt ℝ 2 f z := (hf.1.contDiffAt hn).of_le (by norm_cast)
    have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsym : IsSymmSndFDerivAt ℝ f z := hcd.isSymmSndFDerivAt (by simp)
    have e1 : Magnetic.tderiv T f =ᶠ[𝓝 z] fun w => fderiv ℝ f w es := by
      filter_upwards [(isOpen_slab_path T).mem_nhds hz] with w hw
      exact tderiv_eq hf.1 w hw
    have e2 : Magnetic.sderiv j f =ᶠ[𝓝 z] fun w => fderiv ℝ f w (ex j) := by
      filter_upwards [(isOpen_slab_path T).mem_nhds hz] with w hw
      exact sderiv_eq hf.1 j w hw
    rw [sderiv_eq (hf.tderiv hT).1 j z hz, tderiv_eq (hf.sderiv hT j).1 z hz, e1.fderiv_eq,
      e2.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using hsym.eq (ex j) es
  refine heq.of_subset_closure h1.1.continuousOn h2.1.continuousOn (slab_subset_closed T) ?_
  rw [show slab T = Ioo 0 T ×ˢ (univ : Set Plane) from rfl, closure_prod_eq, closure_Ioo hT.ne,
    closure_univ]

/-- The derivatives `∂_J` of the slices commute with `∂_t`. -/
theorem hasDerivWithinAt_iterD_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) (J : List (Fin 2)) :
    ∃ p : HPlane → F, HinfPath T p ∧ ∀ t ∈ Icc 0 T,
      (fun x => p (t, x)) = iterD e J (fun x => f (t, x)) ∧
      (fun x => Magnetic.tderiv T p (t, x)) =
        iterD e J (fun x => Magnetic.tderiv T f (t, x)) := by
  induction J with
  | nil => exact ⟨f, hf, fun t _ => ⟨rfl, rfl⟩⟩
  | cons j J ih =>
    obtain ⟨p, hp, h⟩ := ih
    refine ⟨Magnetic.sderiv j p, hp.sderiv hT j, fun t ht => ⟨?_, ?_⟩⟩
    · funext x
      rw [iterD_cons, ← (h t ht).1]
      rfl
    · funext x
      rw [iterD_cons, ← (h t ht).2, ← sderiv_tderiv_comm hT hp j ⟨ht, mem_univ x⟩]
      rfl

/-- Second order Taylor estimate in time, in `L²_x`. -/
theorem HinfPath.eLpNorm_taylor_le (hT : 0 < T) {f : HPlane → ℝ} (hf : HinfPath T f) :
    ∃ M : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => f (t, x) - f (s, x) - (t - s) * Magnetic.tderiv T f (s, x))
        2 volume ≤ M * ENNReal.ofReal |t - s| * ENNReal.ofReal |t - s| := by
  have hf' := hf.tderiv hT
  obtain ⟨M, hM⟩ := hf'.lipschitz hT 0
  refine ⟨M, fun s hs t ht => ?_⟩
  set g := Magnetic.tderiv T f with hg
  set F : Plane → ℝ → ℝ := fun x r => g ((projIcc 0 T hT.le r : ℝ), x) - g (s, x) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hgc := hf'.1.continuousOn
    refine Continuous.sub (hgc.comp_continuous (by fun_prop) fun p => ⟨Subtype.prop _, mem_univ _⟩)
      (hgc.comp_continuous (by fun_prop) fun p => ⟨hs, mem_univ _⟩)
  have hsub : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs ht
  have he : (fun x : Plane => f (t, x) - f (s, x) - (t - s) * g (s, x)) =
      fun x => ∫ r in s..t, F x r := by
    funext x
    have h1 : ∫ r in s..t, F x r = ∫ r in s..t, (g (r, x) - g (s, x)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [hF, projIcc_of_mem hT.le (hsub hr)]
    have hgx : ContinuousOn (fun r => g (r, x)) (uIcc s t) :=
      (hf'.1.continuousOn.comp (by fun_prop : Continuous fun r : ℝ => (r, x)).continuousOn
        fun r hr => ⟨hr, mem_univ _⟩).mono hsub
    have hd : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun r => f (r, x)) (g (r, x)) (Icc 0 T) r :=
      fun r hr => hf.hasDerivWithinAt_time hT hr x
    have h2 : ∫ r in s..t, g (r, x) = f (t, x) - f (s, x) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (f := fun r => f (r, x)) (f' := fun r => g (r, x)) ?_ (fun r hr => ?_)
        hgx.intervalIntegrable
      · exact (HasDerivWithinAt.continuousOn hd).mono hsub
      · have hr0 : r ∈ Ioo 0 T := by
          have h3 := hsub (left_mem_uIcc (a := s) (b := t))
          have h4 := hsub (right_mem_uIcc (a := s) (b := t))
          exact ⟨(le_min h3.1 h4.1).trans_lt hr.1, hr.2.trans_le (max_le h3.2 h4.2)⟩
        exact ((hd r (Ioo_subset_Icc_self hr0)).hasDerivAt
          (Icc_mem_nhds hr0.1 hr0.2)).hasDerivWithinAt
    rw [h1, intervalIntegral.integral_sub hgx.intervalIntegrable intervalIntegrable_const, h2,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [he, mul_comm ((M : ℝ≥0∞) * _)]
  refine eLpNorm_two_intervalIntegral_le hFc s t fun r hr => ?_
  have hr' : r ∈ uIcc s t := uIoc_subset_uIcc hr
  have h1 := hM s hs r (hsub hr')
  simp only [hNorm, gradNorm, zero_add, Finset.range_one, Finset.sum_singleton, Finset.univ_unique,
    List.ofFn_zero, iterD_nil] at h1
  simp only [hF, projIcc_of_mem hT.le (hsub hr')]
  refine h1.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  exact abs_sub_left_of_mem_uIcc hr'

/-! ### The two parts of a path -/

private lemma ph_exists (v : Fin 2 → Plane → ℝ) : ∃ B C : Fin 2 → Plane → ℝ, (∀ k, Hinf (v k)) →
    (∀ k, ContDiff ℝ ∞ (B k)) ∧ (∀ k, ContDiff ℝ ∞ (C k)) ∧
      ∀ J, IsHelmholtz 2 (fun k => iterD e J (v k))
        (fun k => iterD e J (B k)) (fun k => iterD e J (C k)) := by
  by_cases h : ∀ k, Hinf (v k)
  · obtain ⟨B, C, h1⟩ := exists_smooth_isHelmholtz h
    exact ⟨B, C, fun _ => h1⟩
  · exact ⟨0, 0, fun h' => absurd h' h⟩

private noncomputable def phB (q : Pot) (k : Fin 2) (z : HPlane) : ℝ :=
  (ph_exists fun i x => q i (z.1, x)).choose k z.2

private noncomputable def phC (q : Pot) (k : Fin 2) (z : HPlane) : ℝ :=
  (ph_exists fun i x => q i (z.1, x)).choose_spec.choose k z.2

private lemma ph_spec (hT : 0 < T) {q : Pot} (hq : ∀ k, HinfPath T (q k)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (∀ k, ContDiff ℝ ∞ fun x => phB q k (t, x)) ∧ (∀ k, ContDiff ℝ ∞ fun x => phC q k (t, x)) ∧
      ∀ J, IsHelmholtz 2 (fun k => iterD e J fun x => q k (t, x))
        (fun k => iterD e J fun x => phB q k (t, x))
        (fun k => iterD e J fun x => phC q k (t, x)) :=
  (ph_exists fun i x => q i (t, x)).choose_spec.choose_spec fun k => (hq k).slice hT t ht

/-- The properties of the two parts which are used to apply `hinfPath_of_family`. -/
private lemma ph_props (hT : 0 < T) {q : Pot} (hq : ∀ k, HinfPath T (q k)) (k : Fin 2)
    (P : Pot → Fin 2 → HPlane → ℝ) (hP : P = phB ∨ P = phC) :
    ContinuousOn (P q k) (Icc 0 T ×ˢ univ) ∧
    (∃ M : ℝ≥0, ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => P q k (t, x)) 2 volume ≤ M) ∧
    (∀ j, ∀ t ∈ Icc 0 T, ∀ x : Plane, HasDerivAt (fun r : ℝ => P q k (t, x + r • e j))
      (P (fun i => Magnetic.sderiv j (q i)) k (t, x)) 0) ∧
    ∀ t ∈ Icc 0 T, ∀ x : Plane, HasDerivWithinAt (fun r : ℝ => P q k (r, x))
      (P (fun i => Magnetic.tderiv T (q i)) k (t, x)) (Icc 0 T) t := by
  have hsm : ∀ (p : Pot), (∀ i, HinfPath T (p i)) → ∀ t ∈ Icc 0 T,
      ContDiff ℝ ∞ fun x => P p k (t, x) := by
    intro p hp t ht
    rcases hP with rfl | rfl
    · exact (ph_spec hT hp ht).1 k
    · exact (ph_spec hT hp ht).2.1 k
  -- the decomposition bound for a field `g` with decomposition given by `u`
  obtain ⟨Cs, hCs⟩ := norm_le_hNorm_two
  have hpt : ∀ (g B C : Fin 2 → Plane → ℝ) (u : Plane → ℝ),
      (∀ J, IsHelmholtz 2 (fun k => iterD e J (g k)) (fun k => iterD e J (B k))
        (fun k => iterD e J (C k))) → (u = B k ∨ u = C k) → ContDiff ℝ ∞ u →
      (∑ i, hNorm 2 (g i)) < ⊤ → ∀ x, ‖u x‖ₑ ≤ Cs * ∑ i, hNorm 2 (g i) := by
    intro g B C u h hu hus hfin x
    have hle : hNorm 2 u ≤ ∑ i, hNorm 2 (g i) := by
      unfold hNorm
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n _ => ?_
      unfold gradNorm
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun J _ => ?_
      rcases hu with rfl | rfl
      · exact ((h (List.ofFn J)).eLpNorm_le k).1
      · exact ((h (List.ofFn J)).eLpNorm_le k).2
    exact (hCs u hus (hle.trans_lt hfin) x).trans (mul_le_mul_right hle _)
  have hspec : ∀ (p : Pot), (∀ i, HinfPath T (p i)) → ∀ t ∈ Icc 0 T,
      ∀ J, IsHelmholtz 2 (fun k => iterD e J fun x => p k (t, x))
        (fun k => iterD e J fun x => phB p k (t, x))
        (fun k => iterD e J fun x => phC p k (t, x)) := fun p hp t ht => (ph_spec hT hp ht).2.2
  -- Lipschitz continuity in time, uniformly in `x`
  have hlip : ∃ L : ℝ≥0, ∀ x, LipschitzOnWith L (fun t => P q k (t, x)) (Icc 0 T) := by
    choose M hM using fun i => (hq i).lipschitz hT 2
    refine ⟨Cs * ∑ i, M i, fun x s hs t ht => ?_⟩
    have hg : (∑ i, hNorm 2 fun x => q i (s, x) - q i (t, x)) ≤
        (∑ i, M i : ℝ≥0) * ENNReal.ofReal |s - t| := by
      rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hM i t ht s hs
    have hd : ∀ J, IsHelmholtz 2 (fun k => iterD e J fun x => q k (s, x) - q k (t, x))
        (fun k => iterD e J fun x => phB q k (s, x) - phB q k (t, x))
        (fun k => iterD e J fun x => phC q k (s, x) - phC q k (t, x)) := by
      intro J
      have h := (hspec q hq s hs J).sub_smul (hspec q hq t ht J) 1
      simp only [one_mul] at h
      have hsub : ∀ (f g : Plane → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
          iterD e J (fun x => f x - g x) = fun x => iterD e J f x - iterD e J g x := by
        intro f g hf hg
        have h1 : iterD e J (fun x => (-1 : ℝ) • g x) = fun x => (-1 : ℝ) • iterD e J g x :=
          iterD_clm_comp e ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) hg J
        have h2 := iterD_fun_add (d := e) hf (hg.const_smul (-1 : ℝ)) J
        rw [h1] at h2
        simpa [← sub_eq_add_neg] using h2
      have s1 : ∀ k, iterD e J (fun x => q k (s, x) - q k (t, x)) =
          fun x => iterD e J (fun x => q k (s, x)) x - iterD e J (fun x => q k (t, x)) x :=
        fun k => hsub (fun x => q k (s, x)) (fun x => q k (t, x))
          (contDiff_slice_closed (hq k).1 hs) (contDiff_slice_closed (hq k).1 ht)
      have s2 : ∀ k, iterD e J (fun x => phB q k (s, x) - phB q k (t, x)) =
          fun x => iterD e J (fun x => phB q k (s, x)) x - iterD e J (fun x => phB q k (t, x)) x :=
        fun k => hsub (fun x => phB q k (s, x)) (fun x => phB q k (t, x))
          ((ph_spec hT hq hs).1 k) ((ph_spec hT hq ht).1 k)
      have s3 : ∀ k, iterD e J (fun x => phC q k (s, x) - phC q k (t, x)) =
          fun x => iterD e J (fun x => phC q k (s, x)) x - iterD e J (fun x => phC q k (t, x)) x :=
        fun k => hsub (fun x => phC q k (s, x)) (fun x => phC q k (t, x))
          ((ph_spec hT hq hs).2.1 k) ((ph_spec hT hq ht).2.1 k)
      rw [funext s1, funext s2, funext s3]
      exact h
    have h := hpt _ _ _ (fun x => P q k (s, x) - P q k (t, x)) hd (by
      rcases hP with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl) ((hsm q hq s hs).sub (hsm q hq t ht))
      (hg.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)) x
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
    refine h.trans ((mul_le_mul_right hg _).trans_eq ?_)
    rw [ENNReal.coe_mul, Real.eNorm_eq_ofReal_abs, mul_assoc]
  refine ⟨?_, ?_, fun j t ht x => ?_, fun t ht x => ?_⟩
  · obtain ⟨L, hL⟩ := hlip
    have h : ContinuousOn (P q k) (Icc 0 T ×ˢ univ) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith (P q k) L
        (fun t ht => (hsm q hq t ht).continuous.continuousOn) fun x _ => hL x
    exact h
  · choose M hM using fun i => (hq i).slice_bound hT 0
    refine ⟨∑ i, M i, fun t ht => ?_⟩
    have ht' := Ioo_subset_Icc_self ht
    have h0 := hspec q hq t ht' []
    have h1 : eLpNorm (fun x => P q k (t, x)) 2 volume ≤
        ∑ i, eLpNorm (fun x => q i (t, x)) 2 volume := by
      rcases hP with rfl | rfl
      · exact (h0.eLpNorm_le k).1
      · exact (h0.eLpNorm_le k).2
    refine h1.trans ?_
    rw [ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hM i t ht'
    simpa only [hNorm, gradNorm, zero_add, Finset.range_one, Finset.sum_singleton,
      Finset.univ_unique, List.ofFn_zero, iterD_nil] using this
  · have hq' : ∀ i, HinfPath T (Magnetic.sderiv j (q i)) := fun i => (hq i).sderiv hT j
    have he : (fun y => P (fun i => Magnetic.sderiv j (q i)) k (t, y)) =
        fun y => fderiv ℝ (fun y => P q k (t, y)) y (e j) := by
      have h1 := hspec q hq t ht [j]
      have h2 := hspec _ hq' t ht []
      have hu := h1.unique one_le_two ENNReal.ofNat_ne_top h2 k
      have hcont : ∀ u : Plane → ℝ, ContDiff ℝ ∞ u → Continuous (iterD e [j] u) := fun u hu =>
        (contDiff_iterD hu _).continuous
      rcases hP with rfl | rfl
      · exact (((ph_spec hT hq' ht).1 k).continuous.ae_eq_iff_eq volume
          (hcont _ ((ph_spec hT hq ht).1 k))).1 hu.1.symm
      · exact (((ph_spec hT hq' ht).2.1 k).continuous.ae_eq_iff_eq volume
          (hcont _ ((ph_spec hT hq ht).2.1 k))).1 hu.2.symm
    have hl : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
    have hd := ((hsm q hq t ht).differentiable (by simp) (x + (0 : ℝ) • e j)).hasFDerivAt
      |>.comp_hasDerivAt 0 hl
    rw [zero_smul, add_zero] at hd
    have := congrFun he x
    rw [this]
    exact hd
  · have hq' : ∀ i, HinfPath T (Magnetic.tderiv T (q i)) := fun i => (hq i).tderiv hT
    have htay : ∀ i, ∃ M : ℝ≥0, ∀ J : List (Fin 2), J.length ≤ 2 → ∀ r ∈ Icc 0 T,
        eLpNorm (iterD e J fun x => q i (r, x) - q i (t, x) -
          (r - t) * Magnetic.tderiv T (q i) (t, x)) 2 volume ≤
          M * ENNReal.ofReal |r - t| * ENNReal.ofReal |r - t| := by
      intro i
      have hJ : ∀ J : List (Fin 2), ∃ M : ℝ≥0, ∀ r ∈ Icc 0 T,
          eLpNorm (iterD e J fun x => q i (r, x) - q i (t, x) -
            (r - t) * Magnetic.tderiv T (q i) (t, x)) 2 volume ≤
            M * ENNReal.ofReal |r - t| * ENNReal.ofReal |r - t| := by
        intro J
        obtain ⟨p, hp, h⟩ := hasDerivWithinAt_iterD_slice hT (hq i) J
        obtain ⟨M, hM⟩ := hp.eLpNorm_taylor_le hT
        refine ⟨M, fun r hr => ?_⟩
        have hs1 := contDiff_slice_closed (hq i).1 hr
        have hs2 := contDiff_slice_closed (hq i).1 ht
        have hs3 := contDiff_slice_closed (hq' i).1 ht
        have hL : iterD e J (fun x => q i (r, x) - q i (t, x) -
            (r - t) * Magnetic.tderiv T (q i) (t, x)) =
            fun x => p (r, x) - p (t, x) - (r - t) * Magnetic.tderiv T p (t, x) := by
          have h1 : iterD e J (fun x => (-1 : ℝ) • q i (t, x)) =
              fun x => (-1 : ℝ) • iterD e J (fun x => q i (t, x)) x :=
            iterD_clm_comp e ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) hs2 J
          have h2 : iterD e J (fun x => (-(r - t)) • Magnetic.tderiv T (q i) (t, x)) =
              fun x => (-(r - t)) • iterD e J (fun x => Magnetic.tderiv T (q i) (t, x)) x :=
            iterD_clm_comp e ((-(r - t)) • ContinuousLinearMap.id ℝ ℝ) hs3 J
          have h3 := iterD_fun_add (d := e) (hs1.add (hs2.const_smul (-1 : ℝ)))
            (hs3.const_smul (-(r - t))) J
          have h4 := iterD_fun_add (d := e) hs1 (hs2.const_smul (-1 : ℝ)) J
          rw [h4, h1, h2, ← (h r hr).1, ← (h t ht).1, ← (h t ht).2] at h3
          simpa only [smul_eq_mul, neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg] using h3
        rw [hL]
        exact hM t ht r hr
      choose M hM using hJ
      refine ⟨∑ n ∈ Finset.range 3, ∑ J : Fin n → Fin 2, M (List.ofFn J), fun J hJ r hr =>
        (hM J r hr).trans ?_⟩
      gcongr
      obtain ⟨n, J', rfl⟩ : ∃ n, ∃ J' : Fin n → Fin 2, J = List.ofFn J' :=
        ⟨J.length, J.get, (List.ofFn_get J).symm⟩
      rw [List.length_ofFn] at hJ
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hJ)))
      exact Finset.single_le_sum (f := fun J : Fin n → Fin 2 => M (List.ofFn J))
        (fun _ _ => zero_le) (Finset.mem_univ J')
    choose M hM using htay
    set K : ℝ≥0 := Cs * ∑ i, ∑ n ∈ Finset.range 3, ∑ _J : Fin n → Fin 2, M i with hK
    have hbound : ∀ r ∈ Icc 0 T, ‖P q k (r, x) - P q k (t, x) -
        (r - t) * P (fun i => Magnetic.tderiv T (q i)) k (t, x)‖ ≤ K * |r - t| ^ 2 := by
      intro r hr
      have hg : (∑ i, hNorm 2 fun x => q i (r, x) - q i (t, x) -
          (r - t) * Magnetic.tderiv T (q i) (t, x)) ≤
          (∑ i, ∑ n ∈ Finset.range 3, ∑ _J : Fin n → Fin 2, M i : ℝ≥0) *
            (ENNReal.ofReal |r - t| * ENNReal.ofReal |r - t|) := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold hNorm
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun n hn => ?_
        unfold gradNorm
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun J _ => ?_
        rw [← mul_assoc]
        exact hM i _ (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ (Finset.mem_range.1 hn))
          r hr
      have hd : ∀ J, IsHelmholtz 2
          (fun k => iterD e J fun x => q k (r, x) - q k (t, x) -
            (r - t) * Magnetic.tderiv T (q k) (t, x))
          (fun k => iterD e J fun x => phB q k (r, x) - phB q k (t, x) -
            (r - t) * phB (fun i => Magnetic.tderiv T (q i)) k (t, x))
          (fun k => iterD e J fun x => phC q k (r, x) - phC q k (t, x) -
            (r - t) * phC (fun i => Magnetic.tderiv T (q i)) k (t, x)) := by
        intro J
        have h := (hspec q hq r hr J).sub_smul (hspec q hq t ht J) 1
        simp only [one_mul] at h
        have h' := h.sub_smul (hspec _ hq' t ht J) (r - t)
        have hsub : ∀ (f g u : Plane → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ u →
            iterD e J (fun x => f x - g x - (r - t) * u x) =
              fun x => iterD e J f x - iterD e J g x - (r - t) * iterD e J u x := by
          intro f g u hf hg hu
          have h1 : iterD e J (fun x => (-1 : ℝ) • g x) = fun x => (-1 : ℝ) • iterD e J g x :=
            iterD_clm_comp e ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) hg J
          have h2 : iterD e J (fun x => (-(r - t)) • u x) =
              fun x => (-(r - t)) • iterD e J u x :=
            iterD_clm_comp e ((-(r - t)) • ContinuousLinearMap.id ℝ ℝ) hu J
          have h3 := iterD_fun_add (d := e) (hf.add (hg.const_smul (-1 : ℝ)))
            (hu.const_smul (-(r - t))) J
          have h4 := iterD_fun_add (d := e) hf (hg.const_smul (-1 : ℝ)) J
          rw [h4, h1, h2] at h3
          simpa only [smul_eq_mul, neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg] using h3
        have s1 : ∀ k, iterD e J (fun x => q k (r, x) - q k (t, x) -
            (r - t) * Magnetic.tderiv T (q k) (t, x)) = fun x =>
            iterD e J (fun x => q k (r, x)) x - iterD e J (fun x => q k (t, x)) x -
              (r - t) * iterD e J (fun x => Magnetic.tderiv T (q k) (t, x)) x :=
          fun k => hsub (fun x => q k (r, x)) (fun x => q k (t, x))
            (fun x => Magnetic.tderiv T (q k) (t, x)) (contDiff_slice_closed (hq k).1 hr)
            (contDiff_slice_closed (hq k).1 ht) (contDiff_slice_closed (hq' k).1 ht)
        have s2 : ∀ k, iterD e J (fun x => phB q k (r, x) - phB q k (t, x) -
            (r - t) * phB (fun i => Magnetic.tderiv T (q i)) k (t, x)) = fun x =>
            iterD e J (fun x => phB q k (r, x)) x - iterD e J (fun x => phB q k (t, x)) x -
              (r - t) * iterD e J (fun x => phB (fun i => Magnetic.tderiv T (q i)) k (t, x)) x :=
          fun k => hsub (fun x => phB q k (r, x)) (fun x => phB q k (t, x))
            (fun x => phB (fun i => Magnetic.tderiv T (q i)) k (t, x))
            ((ph_spec hT hq hr).1 k) ((ph_spec hT hq ht).1 k) ((ph_spec hT hq' ht).1 k)
        have s3 : ∀ k, iterD e J (fun x => phC q k (r, x) - phC q k (t, x) -
            (r - t) * phC (fun i => Magnetic.tderiv T (q i)) k (t, x)) = fun x =>
            iterD e J (fun x => phC q k (r, x)) x - iterD e J (fun x => phC q k (t, x)) x -
              (r - t) * iterD e J (fun x => phC (fun i => Magnetic.tderiv T (q i)) k (t, x)) x :=
          fun k => hsub (fun x => phC q k (r, x)) (fun x => phC q k (t, x))
            (fun x => phC (fun i => Magnetic.tderiv T (q i)) k (t, x))
            ((ph_spec hT hq hr).2.1 k) ((ph_spec hT hq ht).2.1 k) ((ph_spec hT hq' ht).2.1 k)
        rw [funext s1, funext s2, funext s3]
        exact h'
      have h := hpt _ _ _ (fun x => P q k (r, x) - P q k (t, x) -
          (r - t) * P (fun i => Magnetic.tderiv T (q i)) k (t, x)) hd (by
        rcases hP with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl)
        (((hsm q hq r hr).sub (hsm q hq t ht)).sub (contDiff_const.mul (hsm _ hq' t ht)))
        (hg.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))) x
      have h' := h.trans (mul_le_mul_right hg _)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq,
        show (Cs : ℝ≥0∞) = ENNReal.ofReal Cs from (ENNReal.ofReal_coe_nnreal).symm,
        ← ENNReal.ofReal_coe_nnreal
          (p := ∑ i, ∑ n ∈ Finset.range 3, ∑ _J : Fin n → Fin 2, M i),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
      rw [hK, NNReal.coe_mul, mul_assoc]
      exact h'
    rw [hasDerivWithinAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun r => ‖r - t‖ ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound K (eventually_mem_nhdsWithin.mono fun r hr => ?_)
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖r - t‖ ^ 2), smul_eq_mul,
        Real.norm_eq_abs]
      exact hbound r hr
    · exact (Asymptotics.isLittleO_pow_sub_sub t one_lt_two).mono nhdsWithin_le_nhds

/-- The Helmholtz decomposition preserves `C^∞_t H^∞_x`, holds pointwise, and commutes with
derivatives. -/
theorem HinfPath.helmholtz (hT : 0 < T) {w : Pot} (hw : ∀ k, HinfPath T (w k)) :
    ∃ B C : Pot, (∀ k, HinfPath T (B k)) ∧ (∀ k, HinfPath T (C k)) ∧
      (∀ t ∈ Icc 0 T, IsHelmholtz 2 (w.at t) (B.at t) (C.at t)) ∧
      ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), (∀ k, w k z = B k z + C k z) ∧
        Magnetic.sderiv 0 (B 0) z + Magnetic.sderiv 1 (B 1) z = 0 ∧
          Magnetic.sderiv 0 (C 1) z - Magnetic.sderiv 1 (C 0) z = 0 := by
  set S : Set (HPlane → ℝ) := {f | ∃ q : Pot, (∀ k, HinfPath T (q k)) ∧
    ∃ k, f = phB q k ∨ f = phC q k} with hS
  have hprops : ∀ f ∈ S, ∃ (q : Pot) (_ : ∀ k, HinfPath T (q k)) (k : Fin 2)
      (P : Pot → Fin 2 → HPlane → ℝ), (P = phB ∨ P = phC) ∧ f = P q k := by
    rintro f ⟨q, hq, k, h | h⟩
    · exact ⟨q, hq, k, phB, Or.inl rfl, h⟩
    · exact ⟨q, hq, k, phC, Or.inr rfl, h⟩
  have hmem : ∀ (P : Pot → Fin 2 → HPlane → ℝ), (P = phB ∨ P = phC) → ∀ (q : Pot),
      (∀ k, HinfPath T (q k)) → ∀ k, P q k ∈ S := by
    rintro P (rfl | rfl) q hq k
    · exact ⟨q, hq, k, Or.inl rfl⟩
    · exact ⟨q, hq, k, Or.inr rfl⟩
  have hfam : ∀ f ∈ S, HinfPath T f := by
    refine hinfPath_of_family hT S (fun f hf => ?_) (fun f hf => ?_) (fun f hf j => ?_)
      (fun f hf => ?_)
    all_goals obtain ⟨q, hq, k, P, hP, rfl⟩ := hprops f hf
    · exact (ph_props hT hq k P hP).1
    · exact (ph_props hT hq k P hP).2.1
    · exact ⟨_, hmem P hP _ (fun i => (hq i).sderiv hT j) k, (ph_props hT hq k P hP).2.2.1 j⟩
    · exact ⟨_, hmem P hP _ (fun i => (hq i).tderiv hT) k, (ph_props hT hq k P hP).2.2.2⟩
  refine ⟨phB w, phC w, fun k => hfam _ (hmem phB (Or.inl rfl) w hw k),
    fun k => hfam _ (hmem phC (Or.inr rfl) w hw k), fun t ht => (ph_spec hT hw ht).2.2 [], ?_⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩
  obtain ⟨hB, hC, h⟩ := ph_spec hT hw ht
  have h0 := h []
  simp only [iterD_nil] at h0
  have hd : ∀ (u : Plane → ℝ), ContDiff ℝ ∞ u → ∀ (v : Plane) (ψ : Plane → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, fderiv ℝ ψ y v * u y = -∫ y, ψ y * fderiv ℝ u y v := by
    intro u hu v ψ hψ hc
    exact (hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      (hu.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn v).2.2 ψ hψ hc (subset_univ _)
  have hcd : ∀ (u : Plane → ℝ), ContDiff ℝ ∞ u → ∀ v : Plane,
      Continuous fun y => fderiv ℝ u y v := fun u hu v => (contDiff_dirD hu v).continuous
  have hzero : ∀ g : Plane → ℝ, Continuous g → (∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → ∫ y, ψ y * g y = 0) → g x = 0 := by
    intro g hg hz
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      hg.locallyIntegrable fun ψ hψ hc => by simpa only [smul_eq_mul] using hz ψ hψ hc
    exact congrFun ((hg.ae_eq_iff_eq volume continuous_const).1 hae) x
  have hint : ∀ (g ψ : Plane → ℝ), Continuous g → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable fun y => ψ y * g y := fun g ψ hg hψ hc =>
    (hψ.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have := ((contDiff_slice_closed (hw k).1 ht).continuous.ae_eq_iff_eq volume
      ((hB k).continuous.add (hC k).continuous)).1 (h0.add k)
    exact congrFun this x
  · refine hzero _ ((hcd _ (hB 0) (e 0)).add (hcd _ (hB 1) (e 1))) fun ψ hψ hc => ?_
    have h1 := h0.div_free ψ hψ hc
    have i : ∀ (j k : Fin 2), Integrable fun y => fderiv ℝ ψ y (e j) * phB w k (t, y) :=
      fun j k => integrable_dirD_mul hψ hc (hB k).continuous.locallyIntegrable _
    rw [integral_add (i 0 0) (i 1 1), hd _ (hB 0) _ ψ hψ hc, hd _ (hB 1) _ ψ hψ hc] at h1
    simp only [Pi.add_apply, mul_add]
    rw [integral_add (hint _ ψ (hcd _ (hB 0) _) hψ hc) (hint _ ψ (hcd _ (hB 1) _) hψ hc)]
    linarith
  · refine hzero _ ((hcd _ (hC 1) (e 0)).sub (hcd _ (hC 0) (e 1))) fun ψ hψ hc => ?_
    have h1 := h0.curl_free ψ hψ hc
    have i : ∀ (j k : Fin 2), Integrable fun y => fderiv ℝ ψ y (e j) * phC w k (t, y) :=
      fun j k => integrable_dirD_mul hψ hc (hC k).continuous.locallyIntegrable _
    rw [integral_sub (i 0 1) (i 1 0), hd _ (hC 1) _ ψ hψ hc, hd _ (hC 0) _ ψ hψ hc] at h1
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub (hint _ ψ (hcd _ (hC 1) _) hψ hc) (hint _ ψ (hcd _ (hC 0) _) hψ hc)]
    linarith

end Magnetic
