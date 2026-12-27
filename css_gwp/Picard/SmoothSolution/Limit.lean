module

public import css_gwp.Picard.SmoothSolution.Bounded
public import css_gwp.Picard.ConnBounds.Basic
public import css_gwp.Picard.Iterates.Energy
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import css_gwp.Magnetic.Covariant.IterD

/-!
# Limits of sequences of paths (Appendix C)

A sequence of paths which is bounded in every `H^N` and Cauchy in `L²`, uniformly in `t`, converges
with all spatial derivatives. If all its time derivatives are good, then the limit is a path in
`C^∞([0, T]; H^∞)`, and all derivatives pass to the limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.Iterates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-! ### From `L²` convergence to uniform convergence -/

/-- Iterated derivatives compose by concatenation. -/
theorem iterD_iterD (K J : List (Fin 2)) (h : Plane → F) :
    iterD e K (iterD e J h) = iterD e (K ++ J) h := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    funext x
    rw [List.cons_append, iterD_cons, iterD_cons, ih]

/-- The norm of derivatives of an iterated derivative. -/
theorem gradNorm_iterD_le (J : List (Fin 2)) (h : Plane → F) (n : ℕ) :
    gradNorm n 2 (iterD e J h) ≤ 2 ^ n * gradNorm (J.length + n) 2 h := by
  have h1 : ∀ K : Fin n → Fin 2, eLpNorm (iterD e (List.ofFn K) (iterD e J h)) 2 volume ≤
      gradNorm (J.length + n) 2 h := by
    intro K
    rw [iterD_iterD]
    have hlen : (List.ofFn K ++ J).length = J.length + n := by
      rw [List.length_append, List.length_ofFn, add_comm]
    exact le_gradNorm_of_length hlen 2 h
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun K _ => h1 K).trans_eq ?_
  simp [nsmul_eq_mul]

/-- A sup bound of `∂_J h` by the gradient norms of `h`. -/
theorem norm_iterD_le : ∃ C : ℝ≥0, ∀ (h : Plane → ℝ), Hinf h → ∀ (J : List (Fin 2)) (x : Plane),
    ‖iterD e J h x‖ₑ ≤
      C * ∑ n ∈ Finset.range 3, 2 ^ n * gradNorm (J.length + n) 2 h := by
  obtain ⟨C, hC⟩ := norm_le_hNorm_two
  refine ⟨C, fun h hh J x => ?_⟩
  have hJ : Hinf (iterD e J h) := hh.iterD J
  have hfin : hNorm 2 (iterD e J h) < ⊤ := hNorm_lt_top hJ 2
  refine (hC _ hJ.1 hfin x).trans (mul_le_mul' le_rfl ?_)
  exact Finset.sum_le_sum fun n _ => gradNorm_iterD_le J h n

/-- **Convergence of all derivatives**: a sequence of paths which is bounded in every `H^N` and
Cauchy in `L²`, uniformly in `t`, converges uniformly with all spatial derivatives. -/
theorem conv0_of_l2 (hT : 0 < T) {f : ℕ → HPlane → ℝ} (hf : ∀ n, HinfPath T (f n))
    (hb : L2B0 T f)
    (hc : Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => f p.1 (t, x) - f p.2 (t, x)) 2 volume) atTop (𝓝 0)) :
    Conv0 T f := by
  refine ⟨fun n => (hf n).1, fun J => ?_⟩
  obtain ⟨C, hC⟩ := norm_iterD_le
  have hsl : ∀ n, ∀ t ∈ Icc 0 T, Hinf fun x => f n (t, x) := fun n => (hf n).slice hT
  have heq : ∀ (n : ℕ) (t : ℝ) (x : Plane),
      iterSD J (f n) (t, x) = iterD e J (fun y => f n (t, y)) x := fun n t x =>
    (congrFun (iterD_slice_eq_iterSD J (f n) t) x).symm
  -- uniform bounds of the gradient norms
  have hB : ∀ k, ∃ B : ℝ≥0, ∀ n, ∀ t ∈ Icc 0 T,
      gradNorm k 2 (fun x => f n (t, x)) ≤ B := by
    intro k
    choose M hM using hb
    refine ⟨∑ K : Fin k → Fin 2, M (List.ofFn K), fun n t ht => ?_⟩
    rw [ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_le_sum fun K _ => ?_
    rw [iterD_slice_eq_iterSD]
    exact hM (List.ofFn K) n t ht
  choose B hB using hB
  constructor
  · set S : ℝ≥0 := C * ∑ n ∈ Finset.range 3, 2 ^ n * B (J.length + n) with hS
    refine ⟨S, fun n => ?_⟩
    rintro ⟨t, x⟩ ⟨ht, -⟩
    rw [heq]
    have h1 : ‖iterD e J (fun y => f n (t, y)) x‖ₑ ≤ (S : ℝ≥0∞) := by
      refine (hC _ (hsl n t ht) J x).trans ?_
      rw [hS, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum]
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun m _ => ?_)
      rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
      exact mul_le_mul' le_rfl (hB _ n t ht)
    rwa [eNorm_eq_nnNorm, ENNReal.coe_le_coe] at h1
  · set δ : ℕ × ℕ → ℝ≥0∞ := fun p => ⨆ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => f p.1 (t, x) - f p.2 (t, x)) 2 volume with hδ
    set β : ℕ → ℕ × ℕ → ℝ≥0∞ := fun k p =>
      2 ^ k * δ p ^ (1 - (k : ℝ) / (k + 1 : ℕ)) * ((2 * B (k + 1) : ℝ≥0) : ℝ≥0∞) ^
        ((k : ℝ) / (k + 1 : ℕ)) with hβ
    have hexp : ∀ k : ℕ, 0 < 1 - (k : ℝ) / (k + 1 : ℕ) := by
      intro k
      rw [sub_pos, div_lt_one (by positivity)]
      exact_mod_cast Nat.lt_succ_self k
    have hβ0 : ∀ k, Tendsto (β k) atTop (𝓝 0) := by
      intro k
      have h1 : Tendsto (fun p => δ p ^ (1 - (k : ℝ) / (k + 1 : ℕ))) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_rpow_const
          (y := 1 - (k : ℝ) / (k + 1 : ℕ))).tendsto 0 |>.comp hc
        rwa [ENNReal.zero_rpow_of_pos (hexp k)] at h
      have h2 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ k) h1
        (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      have h3 := ENNReal.Tendsto.mul_const
        (b := ((2 * B (k + 1) : ℝ≥0) : ℝ≥0∞) ^ ((k : ℝ) / (k + 1 : ℕ))) h2
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top))
      simpa only [mul_zero, zero_mul] using h3
    have hint : ∀ k p, ∀ t ∈ Icc 0 T,
        gradNorm k 2 (fun x => f p.1 (t, x) - f p.2 (t, x)) ≤ β k p := by
      intro k p t ht
      have hd : Hinf fun x => f p.1 (t, x) - f p.2 (t, x) :=
        AffineBounds.hinf_sub (hsl _ t ht) (hsl _ t ht)
      refine (AffineBounds.gradNorm_interpolation hd (Nat.le_succ k)).trans ?_
      refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (hexp k).le))
        (ENNReal.rpow_le_rpow ?_ (by positivity))
      · exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) =>
          eLpNorm (fun x : Plane => f p.1 (t, x) - f p.2 (t, x)) 2 volume) t ht
      · refine (AffineBounds.gradNorm_sub_le (hsl _ t ht).1 (hsl _ t ht).1 _ one_le_two).trans ?_
        rw [two_mul, ENNReal.coe_add]
        exact add_le_add (hB _ _ t ht) (hB _ _ t ht)
    set Φ : ℕ × ℕ → ℝ≥0∞ := fun p =>
      C * ∑ n ∈ Finset.range 3, 2 ^ n * β (J.length + n) p with hΦ
    have hΦ0 : Tendsto Φ atTop (𝓝 0) := by
      have h1 : Tendsto (fun p => ∑ n ∈ Finset.range 3, 2 ^ n * β (J.length + n) p) atTop
          (𝓝 (∑ n ∈ Finset.range 3, 0)) := by
        refine tendsto_finsetSum _ fun n _ => ?_
        have h := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ n) (hβ0 (J.length + n))
          (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
        rwa [mul_zero] at h
      rw [Finset.sum_const_zero] at h1
      have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
      rwa [mul_zero] at h2
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hev := hΦ0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
    rw [eventually_atTop] at hev
    obtain ⟨p, hp⟩ := hev
    refine ⟨max p.1 p.2, fun m hm n hn => ?_⟩
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have h1 := hp (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩
    have hd : Hinf fun x => f m (t, x) - f n (t, x) :=
      AffineBounds.hinf_sub (hsl _ t ht) (hsl _ t ht)
    have h2 : ‖iterD e J (fun x => f m (t, x) - f n (t, x)) x‖ₑ ≤ Φ (m, n) := by
      refine (hC _ hd J x).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => ?_))
      exact mul_le_mul' le_rfl (hint _ (m, n) t ht)
    rw [dist_eq_norm, heq, heq]
    have e1 := congrFun (iterD_fun_sub (d := e) (hsl m t ht).1 (hsl n t ht).1 J) x
    rw [← e1, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
    exact h2.trans_lt h1

/-! ### Limits -/

/-- The pointwise limit of a sequence of functions. -/
@[expose] noncomputable def slim (f : ℕ → HPlane → F) [Nonempty F] (z : HPlane) : F :=
  limUnder atTop fun n => f n z

section Lim

variable [CompleteSpace F] {f : ℕ → HPlane → F}

omit [NormedSpace ℝ F] in
/-- A uniformly Cauchy sequence converges to `slim` at every point. -/
theorem UC.tendsto (h : UC T f) {z : HPlane} (hz : z ∈ cslab T) :
    Tendsto (fun n => f n z) atTop (𝓝 (slim f z)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchy.cauchySeq hz))

omit [NormedSpace ℝ F] in
/-- The convergence to `slim` is uniform on the closed slab. -/
theorem UC.tendstoUniformlyOn (h : UC T f) : TendstoUniformlyOn f (slim f) atTop (cslab T) :=
  h.cauchy.tendstoUniformlyOn_of_tendsto fun _ hz => h.tendsto hz

omit [NormedSpace ℝ F] in
/-- The limit of continuous functions is continuous. -/
theorem UC.continuousOn_slim (h : UC T f) (hf : ∀ n, ContinuousOn (f n) (cslab T)) :
    ContinuousOn (slim f) (cslab T) :=
  h.tendstoUniformlyOn.continuousOn (Eventually.of_forall hf).frequently

end Lim

/-- The limits of the sequences which are good to every order. -/
@[expose] def limitClass (T : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Set (HPlane → F) :=
  {g | ∃ f : ℕ → HPlane → F, (∀ m, Good T m f) ∧ EqOn g (slim f) (cslab T)}

section Family

variable [CompleteSpace F]

private theorem line_deriv {f : ℕ → HPlane → F} (hf : ∀ m, Good T m f)
    (j : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivAt (fun r : ℝ => slim f (t, x + r • e j))
      (slim (fun n => sderiv j (f n)) (t, x)) 0 := by
  have huc : UC T f := (hf 0).conv.conv0.uc []
  have huc' : UC T fun n => sderiv j (f n) := (hf 0).conv.conv0.uc [j]
  have hmem : ∀ r : ℝ, ((t, x + r • e j) : HPlane) ∈ cslab T := fun r => ⟨ht, mem_univ _⟩
  have hd : ∀ n (r : ℝ), HasDerivAt (fun r : ℝ => f n (t, x + r • e j))
      (sderiv j (f n) (t, x + r • e j)) r := by
    intro n r
    have h1 : HasFDerivAt (fun y : Plane => f n (t, y))
        (fderiv ℝ (fun y : Plane => f n (t, y)) (x + r • e j)) (x + r • e j) :=
      (differentiableAt_sl ((hf 0).smooth n) (hmem r)).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) r := by
      simpa using ((hasDerivAt_id r).smul_const (e j)).const_add x
    exact h1.comp_hasDerivAt r h2
  have hu : TendstoUniformly (fun n (r : ℝ) => sderiv j (f n) (t, x + r • e j))
      (fun r => slim (fun n => sderiv j (f n)) (t, x + r • e j)) atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact (huc'.tendstoUniformlyOn.comp fun r : ℝ => ((t, x + r • e j) : HPlane)).mono
      fun r _ => hmem r
  have h := hasDerivAt_of_tendstoUniformly hu (Eventually.of_forall fun n r => hd n r)
    (fun r => huc.tendsto (hmem r)) 0
  simpa only [zero_smul, add_zero] using h

private theorem time_deriv (hT : 0 < T) {f : ℕ → HPlane → F} (hf : ∀ m, Good T m f)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r : ℝ => slim f (r, x))
      (slim (fun n => tderiv T (f n)) (t, x)) (Icc 0 T) t := by
  have huc : UC T f := (hf 0).conv.conv0.uc []
  have huc' : UC T fun n => tderiv T (f n) := (hf 1).conv.2.uc []
  have hmem : ∀ s ∈ Icc 0 T, ((s, x) : HPlane) ∈ cslab T := fun s hs => ⟨hs, mem_univ _⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hsm : ∀ n, Smooth T (tderiv T (f n)) := fun n => smooth_tderiv hT ((hf 0).smooth n)
  have hcont : ∀ n, ContinuousOn (fun s => tderiv T (f n) (s, x)) (Icc 0 T) := fun n =>
    (hsm n).continuousOn.comp (by fun_prop) fun s hs => hmem s hs
  set g' : ℝ → F := fun s => slim (fun n => tderiv T (f n)) (s, x) with hg'
  have hg'c : ContinuousOn g' (Icc 0 T) :=
    (huc'.continuousOn_slim fun n => (hsm n).continuousOn).comp (by fun_prop)
      fun s hs => hmem s hs
  have hint : ∀ u ∈ Icc 0 T, slim f (u, x) = slim f (0, x) + ∫ s in (0 : ℝ)..u, g' s := by
    intro u hu
    have hsub : uIcc 0 u ⊆ Icc 0 T := uIcc_subset_Icc h0 hu
    have hsub' : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc le_rfl hu.2
    have hn : ∀ n, f n (u, x) = f n (0, x) + ∫ s in (0 : ℝ)..u, tderiv T (f n) (s, x) := by
      intro n
      have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => f n (r, x))
          (tderiv T (f n) (s, x)) (Icc 0 T) s := fun s hs =>
        hasDerivWithinAt_tderiv ((hf 0).smooth n) (hmem s hs)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun r => f n (r, x)) (f' := fun s => tderiv T (f n) (s, x)) hu.1
        (fun s hs => (hd s (hsub' hs)).continuousWithinAt.mono hsub')
        (fun s hs => (hd s (hsub' (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le hu.2)))
        (((hcont n).mono hsub).intervalIntegrable)
      rw [h]
      abel
    obtain ⟨M, hM⟩ := huc'.bdd
    have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..u, tderiv T (f n) (s, x)) atTop
        (𝓝 (∫ s in (0 : ℝ)..u, g' s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
        intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
      · exact (((hcont n).mono hsub).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc
      · exact Eventually.of_forall fun s hs =>
          hM n _ (hmem s (hsub (uIoc_subset_uIcc hs)))
      · exact huc'.tendsto (hmem s (hsub (uIoc_subset_uIcc hs)))
    refine tendsto_nhds_unique (huc.tendsto (hmem u hu)) ?_
    have h := (huc.tendsto (hmem 0 h0)).add hI
    exact h.congr fun n => (hn n).symm
  have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  have hFTC : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, g' s) (g' t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hg'c.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable)
      (hg'c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg'c t ht)
  exact (hFTC.const_add (slim f (0, x))).congr (fun u hu => hint u hu) (hint t ht)

/-- Limits of good sequences belong to `C^∞([0, T]; H^∞)`. -/
theorem hinfPath_slim (hT : 0 < T) {f : ℕ → HPlane → F} (hf : ∀ m, Good T m f) :
    HinfPath T (slim f) := by
  refine hinfPath_of_family hT (limitClass T F) ?_ ?_ ?_ ?_ (slim f) ⟨f, hf, fun _ _ => rfl⟩
  · rintro g ⟨f, hf, hg⟩
    exact (((hf 0).conv.conv0.uc []).continuousOn_slim
      fun n => ((hf 0).smooth n).continuousOn).congr hg
  · rintro g ⟨f, hf, hg⟩
    obtain ⟨M, hM⟩ := (hf 0).l2.l2b0 []
    refine ⟨M, fun t ht => ?_⟩
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hmem : ∀ x : Plane, ((t, x) : HPlane) ∈ cslab T := fun x => ⟨ht', mem_univ _⟩
    have e1 : (fun x : Plane => g (t, x)) = fun x => slim f (t, x) := funext fun x => hg (hmem x)
    rw [e1]
    have hm : ∀ n, AEStronglyMeasurable (fun x : Plane => f n (t, x)) volume := fun n =>
      aesm_iterSD hT ((hf 0).smooth n) [] ht'
    have hlim : ∀ᵐ x : Plane, Tendsto (fun n => f n (t, x)) atTop (𝓝 (slim f (t, x))) :=
      Eventually.of_forall fun x => ((hf 0).conv.conv0.uc []).tendsto (hmem x)
    have hsm : AEStronglyMeasurable (fun x : Plane => slim f (t, x)) volume :=
      ((((hf 0).conv.conv0.uc []).continuousOn_slim fun n =>
        ((hf 0).smooth n).continuousOn).comp_continuous (by fun_prop) hmem).aestronglyMeasurable
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ hsm hlim).trans ?_
    exact liminf_le_of_frequently_le' (Eventually.of_forall fun n => hM n t ht').frequently
  · rintro g ⟨f, hf, hg⟩ j
    refine ⟨slim fun n => sderiv j (f n), ⟨_, fun m => (hf m).sderiv hT j, fun _ _ => rfl⟩,
      fun t ht x => ?_⟩
    have e1 : (fun r : ℝ => g (t, x + r • e j)) = fun r => slim f (t, x + r • e j) :=
      funext fun r => hg ⟨ht, mem_univ _⟩
    rw [e1]
    exact line_deriv hf j ht x
  · rintro g ⟨f, hf, hg⟩
    refine ⟨slim fun n => tderiv T (f n), ⟨_, fun m => (hf (m + 1)).dt, fun _ _ => rfl⟩,
      fun t ht x => ?_⟩
    exact (time_deriv hT hf ht x).congr (fun r hr => hg ⟨hr, mem_univ _⟩) (hg ⟨ht, mem_univ _⟩)

/-- Spatial derivatives pass to the limit. -/
theorem sderiv_slim (hT : 0 < T) {f : ℕ → HPlane → F} (hf : ∀ m, Good T m f) (j : Fin 2) :
    EqOn (sderiv j (slim f)) (slim fun n => sderiv j (f n)) (cslab T) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have h1 := line_deriv hf j ht x
  have hmem : ((t, x) : HPlane) ∈ cslab T := ⟨ht, mem_univ _⟩
  have h2 : HasFDerivAt (fun y : Plane => slim f (t, y))
      (fderiv ℝ (fun y : Plane => slim f (t, y)) x) (x + (0 : ℝ) • e j) := by
    rw [zero_smul, add_zero]
    exact (differentiableAt_sl (hinfPath_slim hT hf).1 hmem).hasFDerivAt
  have h3 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
  have h4 := h2.comp_hasDerivAt 0 h3
  exact h4.unique h1

/-- The time derivative passes to the limit. -/
theorem tderiv_slim (hT : 0 < T) {f : ℕ → HPlane → F} (hf : ∀ m, Good T m f) :
    EqOn (tderiv T (slim f)) (slim fun n => tderiv T (f n)) (cslab T) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact (time_deriv hT hf ht x).derivWithin (uniqueDiffOn_Icc hT t ht)

end Family

end Magnetic.Iterates
