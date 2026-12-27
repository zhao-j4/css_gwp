module

public import css_gwp.Caloric.MetricDefs
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import css_gwp.Caloric.GeneralMetric.Approx
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Completeness of `L^p` and of `L² + L^∞`, and closedness of weak derivatives

Limits of Cauchy sequences in `L^p(ℝ²)` and in `L² + L^∞`, almost everywhere convergent
subsequences, and the stability of weak derivatives under convergence in `L¹_loc`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

variable {E : Type*} [NormedAddCommGroup E]

/-- A Cauchy sequence of functions in `L^p` has a limit in `L^p`. -/
theorem exists_memLp_limit_of_cauchy [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → Plane → E} (hf : ∀ n, MemLp (f n) p volume)
    (h : Tendsto (fun q : ℕ × ℕ => eLpNorm (fun x => f q.1 x - f q.2 x) p volume) atTop (𝓝 0)) :
    ∃ g : Plane → E, MemLp g p volume ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - g x) p volume) atTop (𝓝 0) := by
  set F : ℕ → Lp E p (volume : Measure Plane) := fun n => (hf n).toLp (f n) with hF
  have hc : CauchySeq F := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨⟨N, M⟩, hN⟩ := eventually_atTop.1 (h.eventually_lt_const hε)
    refine ⟨max N M, fun m hm n hn => ?_⟩
    rw [hF, Lp.edist_toLp_toLp]
    exact hN (m, n) ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, Lp.memLp g, ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F g).1 hg).congr fun n => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hf n).coeFn_toLp] with x hx
  simp only [hF, Pi.sub_apply, hx]

/-- A sequence converging in `L²` has an almost everywhere convergent subsequence. -/
theorem exists_ae_tendsto_of_eLpNorm_two {f : ℕ → Plane → E} {g : Plane → E}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 volume) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x, Tendsto (fun k => f (ns k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h).exists_seq_tendsto_ae

private theorem limit_sum_geom {N n : ℕ} (h : N ≤ n) :
    (∑ k ∈ Finset.Ico N n, (2⁻¹ : ℝ≥0∞) ^ (k + 1)) + 2⁻¹ ^ n = 2⁻¹ ^ N := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, add_assoc, ← two_mul, pow_succ' _ n, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, ih]

/-- A sequence which is Cauchy in `L² + L^∞` has a limit, and a subsequence converging to it almost
everywhere. -/
theorem exists_normL2Linf_limit {f : ℕ → Plane → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (h : Tendsto (fun q : ℕ × ℕ => normL2Linf (fun x => f q.1 x - f q.2 x)) atTop (𝓝 0)) :
    ∃ g : Plane → ℂ, AEStronglyMeasurable g volume ∧
      Tendsto (fun n => normL2Linf (fun x => f n x - g x)) atTop (𝓝 0) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x, Tendsto (fun k => f (ns k) x) atTop (𝓝 (g x)) := by
  set δ : ℕ → ℝ≥0∞ := fun k => 2⁻¹ ^ k with hδ
  have hδ0 : ∀ k, δ k ≠ 0 := fun k => pow_ne_zero _ (by simp)
  have hδt : ∀ k, δ k ≠ ⊤ := fun k => ENNReal.pow_ne_top (by simp)
  -- the subsequence
  have hN : ∀ k, ∀ᶠ N in atTop, ∀ m ≥ N, ∀ n ≥ N,
      normL2Linf (fun x => f m x - f n x) < δ (k + 1) := by
    intro k
    obtain ⟨⟨N, M⟩, hN⟩ := eventually_atTop.1
      (h.eventually_lt_const (pos_iff_ne_zero.2 (hδ0 (k + 1))))
    filter_upwards [eventually_ge_atTop (max N M)] with K hK m hm n hn
    exact hN (m, n) ⟨le_trans (le_max_left _ _) (hK.trans hm),
      le_trans (le_max_right _ _) (hK.trans hn)⟩
  obtain ⟨ns, hns, hP⟩ := extraction_forall_of_eventually hN
  have hsplit : ∀ k, ∃ g : Plane → ℂ, eLpNorm g 2 volume +
      eLpNorm (fun x => f (ns (k + 1)) x - f (ns k) x - g x) ⊤ volume < δ (k + 1) := fun k =>
    iInf_lt_iff.1 (hP k (ns (k + 1)) (hns.monotone (Nat.le_succ k)) (ns k) le_rfl)
  choose g hg using hsplit
  have hgm : ∀ k, AEStronglyMeasurable (g k) volume := fun k => by
    by_contra hn
    have := le_self_add.trans_lt (hg k)
    rw [eLpNorm_of_not_aestronglyMeasurable hn] at this
    exact not_top_lt this
  set r : ℕ → Plane → ℂ := fun k x => f (ns (k + 1)) x - f (ns k) x - g k x with hr
  have hrm : ∀ k, AEStronglyMeasurable (r k) volume := fun k =>
    ((hf _).sub (hf _)).sub (hgm k)
  set G : ℕ → Plane → ℂ := fun n x => ∑ k ∈ Finset.range n, g k x with hG
  set H : ℕ → Plane → ℂ := fun n x => ∑ k ∈ Finset.range n, r k x with hH
  have hGm : ∀ n, AEStronglyMeasurable (G n) volume := fun n =>
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => hgm k
  have hfGH : ∀ n x, f (ns n) x = f (ns 0) x + (G n x + H n x) := by
    intro n x
    simp only [hG, hH, hr, ← Finset.sum_add_distrib, add_sub_cancel]
    rw [Finset.sum_range_sub (fun k => f (ns k) x), add_sub_cancel]
  -- the `L²` part
  have hGd : ∀ N n, N ≤ n → eLpNorm (fun x => G n x - G N x) 2 volume + δ n ≤ δ N := by
    intro N n hNn
    have e : (fun x => G n x - G N x) = ∑ k ∈ Finset.Ico N n, g k := by
      funext x
      rw [Finset.sum_apply, Finset.sum_Ico_eq_sub _ hNn]
    rw [e, hδ]
    refine le_trans (add_le_add ((eLpNorm_sum_le one_le_two).trans
      (Finset.sum_le_sum fun k _ => (le_self_add.trans (hg k).le))) le_rfl)
      (limit_sum_geom hNn).le
  have hGae : ∀ᵐ x, ∃ l, Tendsto (fun n => G n x) atTop (𝓝 l) := by
    refine Lp.ae_tendsto_of_cauchy_eLpNorm' (p := 2) (B := fun N => 2 * δ N) hGm one_le_two ?_ ?_
    · rw [ENNReal.tsum_mul_left, hδ, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    · intro N n m hn hm
      have e : eLpNorm' (G n - G m) 2 volume = eLpNorm (G n - G m) 2 volume := by
        rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top ((hGm n).sub (hGm m)),
          ENNReal.toReal_ofNat]
      have h1 : eLpNorm (fun x => G n x - G N x) 2 volume ≤ δ N :=
        le_self_add.trans (hGd N n hn)
      have h2 : eLpNorm (fun x => G m x - G N x) 2 volume ≤ δ N - δ m :=
        ENNReal.le_sub_of_add_le_right (hδt m) (hGd N m hm)
      have h3 : δ N - δ m < δ N := ENNReal.sub_lt_self (hδt N) (hδ0 N) (hδ0 m)
      have e2 : G n - G m = (fun x => G n x - G N x) - fun x => G m x - G N x := by
        funext x; simp
      rw [e, two_mul, e2]
      refine (eLpNorm_sub_le one_le_two).trans_lt ?_
      exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (hδt N) h1) h1 (h2.trans_lt h3)
  -- the `L^∞` part
  have hr' : ∀ᵐ x, ∀ k, ‖r k x‖ₑ ≤ δ (k + 1) := by
    refine ae_all_iff.2 fun k => ?_
    have h1 := ae_le_eLpNormEssSup (f := r k) (μ := (volume : Measure Plane))
    filter_upwards [h1] with x hx
    rw [← eLpNorm_exponent_top (hrm k)] at hx
    exact hx.trans (le_add_self.trans (hg k).le)
  have hHd : ∀ᵐ x, ∀ N n, N ≤ n → ‖H n x - H N x‖ₑ ≤ δ N := by
    filter_upwards [hr'] with x hx N n hNn
    have e : H n x - H N x = ∑ k ∈ Finset.Ico N n, r k x := by
      rw [Finset.sum_Ico_eq_sub _ hNn]
    rw [e]
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hx k).trans ?_)
    exact le_self_add.trans (limit_sum_geom hNn).le
  have hHae : ∀ᵐ x, ∃ l, Tendsto (fun n => H n x) atTop (𝓝 l) := by
    filter_upwards [hr'] with x hx
    have hs : Summable fun k => r k x := by
      refine Summable.of_norm_bounded (g := fun k => (2⁻¹ : ℝ) ^ (k + 1))
        ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
        fun k => ?_
      have := ENNReal.toReal_mono (hδt (k + 1)) (hx k)
      simpa [hδ] using this
    exact ⟨_, hs.hasSum.tendsto_sum_nat⟩
  -- the limit
  have hae : ∀ᵐ x, ∃ l, Tendsto (fun n => f (ns n) x) atTop (𝓝 l) := by
    filter_upwards [hGae, hHae] with x ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨_, (tendsto_const_nhds.add (ha.add hb)).congr fun n => (hfGH n x).symm⟩
  obtain ⟨ψ, hψm, hψ⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae (fun n => hf (ns n)) hae
  obtain ⟨Glim, hGlm, hGl⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hGm hGae
  have hGl' := hGlm.aestronglyMeasurable (μ := (volume : Measure Plane))
  have htail : ∀ N, normL2Linf (fun x => f (ns N) x - ψ x) ≤ δ N + δ N := by
    intro N
    have h1 : eLpNorm (fun x => Glim x - G N x) 2 volume ≤ δ N := by
      refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n x => G n x - G N x)
        (fun n => (hGm n).sub (hGm N)) _ (hGl'.sub (hGm N))
        (hGl.mono fun x hx => hx.sub_const _)).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact le_self_add.trans (hGd N n hn)
    have h2 : eLpNorm (fun x => ψ x - f (ns N) x - (Glim x - G N x)) ⊤ volume ≤ δ N := by
      have hm : AEStronglyMeasurable (fun x => ψ x - f (ns N) x - (Glim x - G N x)) volume :=
        (hψm.aestronglyMeasurable.sub (hf _)).sub (hGl'.sub (hGm N))
      rw [eLpNorm_exponent_top hm]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [hψ, hGl, hHd] with x h1 h2 h3
      have h4 : Tendsto (fun n => H n x - H N x) atTop
          (𝓝 (ψ x - f (ns N) x - (Glim x - G N x))) := by
        have := (h1.sub_const (f (ns N) x)).sub (h2.sub_const (G N x))
        refine this.congr fun n => ?_
        rw [hfGH n x, hfGH N x]
        ring
      refine le_of_tendsto h4.eNorm ?_
      filter_upwards [eventually_ge_atTop N] with n hn using h3 N n hn
    refine iInf_le_of_le (fun x => -(Glim x - G N x)) (add_le_add ?_ ?_)
    · exact (eLpNorm_neg (fun x => Glim x - G N x) 2 volume).le.trans h1
    · have e : (fun x => f (ns N) x - ψ x - -(Glim x - G N x)) =
          -fun x => ψ x - f (ns N) x - (Glim x - G N x) := by
        funext x; simp only [Pi.neg_apply]; ring
      rw [e, eLpNorm_neg]
      exact h2
  refine ⟨ψ, hψm.aestronglyMeasurable, ?_, ns, hns, hψ⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have h3 : Tendsto (fun k => δ (k + 1) + (δ k + δ k)) atTop (𝓝 0) := by
    simpa using (hδlim.comp (tendsto_add_atTop_nat 1)).add (hδlim.add hδlim)
  obtain ⟨k, hk⟩ := (h3.eventually_lt_const hε).exists
  filter_upwards [eventually_ge_atTop (ns k)] with n hn
  have e : (fun x => f n x - ψ x) =
      fun x => (f n x - f (ns k) x) + (f (ns k) x - ψ x) := by
    funext x; ring
  rw [e]
  refine (normL2Linf_add_le _ _).trans (le_of_lt (lt_of_le_of_lt ?_ hk))
  exact add_le_add (hP k n hn (ns k) le_rfl).le (htail k)

/-- Convergence in `L^p(K)` implies convergence in `L¹(K)` on a set of finite measure. -/
theorem tendsto_eLpNorm_one_of_restrict {ι : Type*} {l : Filter ι} {u : ι → Plane → E}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {s : Set Plane} (hs : volume s ≠ ⊤)
    (hu : ∀ᶠ i in l, AEStronglyMeasurable (u i) (volume.restrict s))
    (h : Tendsto (fun i => eLpNorm (u i) p (volume.restrict s)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i) 1 (volume.restrict s)) l (𝓝 0) := by
  set C : ℝ≥0∞ := volume s ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) with hC
  have hC' : C ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hs
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    have h1 : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hpt hp
    exact (div_le_one (by linarith)).2 h1
  have h2 := ENNReal.Tendsto.mul_const (b := C) h (Or.inr hC')
  rw [zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hu] with i hi
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hi).trans_eq ?_
  rw [Measure.restrict_apply_univ]

/-- Integrals against a continuous compactly supported weight are continuous for the convergence
in `L¹` on its support. -/
theorem tendsto_integral_smul_of_eLpNorm_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {l : Filter ι} {f : ι → Plane → F} {g : Plane → F} {χ : Plane → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : ∀ i, LocallyIntegrable (f i) volume)
    (hg : LocallyIntegrable g volume)
    (h : Tendsto (fun i => eLpNorm (fun x => f i x - g x) 1 (volume.restrict (tsupport χ)))
      l (𝓝 0)) :
    Tendsto (fun i => ∫ x, χ x • f i x) l (𝓝 (∫ x, χ x • g x)) := by
  have hi : ∀ {u : Plane → F}, LocallyIntegrable u volume → Integrable (fun x => χ x • u x) :=
    fun hu => hu.integrable_smul_left_of_hasCompactSupport hχ hc
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun i => hi (hf i)) ?_
  obtain ⟨M, hM⟩ := hχ.bounded_above_of_compact_support hc
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) h (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have e : ((fun x => χ x • f i x) - fun x => χ x • g x) =
      (tsupport χ).indicator fun x => χ x • (f i x - g x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [indicator_of_mem hx, Pi.sub_apply, smul_sub]
    · rw [indicator_of_notMem hx, Pi.sub_apply, image_eq_zero_of_notMem_tsupport hx, zero_smul,
        zero_smul, sub_self]
  have hm : AEStronglyMeasurable (fun x => f i x - g x) (volume.restrict (tsupport χ)) :=
    ((hf i).aestronglyMeasurable.sub hg.aestronglyMeasurable).restrict
  rw [e, eLpNorm_indicator_eq_eLpNorm_restrict
    (isClosed_tsupport χ).measurableSet.nullMeasurableSet]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hχ.aestronglyMeasurable.smul hm)
    (Eventually.of_forall fun x => ?_) 1
  change ‖χ x • (f i x - g x)‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-- **Closedness**: weak derivatives pass to limits in `L¹_loc`. -/
theorem HasWeakDeriv.of_tendsto_eLpNorm_one [NormedSpace ℝ E] {ι : Type*} {l : Filter ι}
    [l.NeBot] {v : Plane} {f g : ι → Plane → E} {f₀ g₀ : Plane → E}
    (h : ∀ i, HasWeakDeriv univ v (f i) (g i))
    (hf₀ : LocallyIntegrable f₀ volume) (hg₀ : LocallyIntegrable g₀ volume)
    (hf : ∀ K : Set Plane, IsCompact K →
      Tendsto (fun i => eLpNorm (fun x => f i x - f₀ x) 1 (volume.restrict K)) l (𝓝 0))
    (hg : ∀ K : Set Plane, IsCompact K →
      Tendsto (fun i => eLpNorm (fun x => g i x - g₀ x) 1 (volume.restrict K)) l (𝓝 0)) :
    HasWeakDeriv univ v f₀ g₀ := by
  refine ⟨locallyIntegrableOn_univ.2 hf₀, locallyIntegrableOn_univ.2 hg₀,
    fun ψ hψ hc _ => ?_⟩
  have hd : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x v := hc.fderiv_apply ℝ v
  have h1 := tendsto_integral_smul_of_eLpNorm_one hd hdc
    (fun i => locallyIntegrableOn_univ.1 (h i).1) hf₀ (hf _ hdc)
  have h2 := tendsto_integral_smul_of_eLpNorm_one hψ.continuous hc
    (fun i => locallyIntegrableOn_univ.1 (h i).2.1) hg₀ (hg _ hc)
  refine tendsto_nhds_unique h1 (h2.neg.congr fun i => ?_)
  exact ((h i).2.2 ψ hψ hc (subset_univ _)).symm

end Magnetic
