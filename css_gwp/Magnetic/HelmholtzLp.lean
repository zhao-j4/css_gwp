module

public import css_gwp.Magnetic.LpTheory.Duality
public import css_gwp.Magnetic.LpTheory.HeatPairing
public import css_gwp.Magnetic.LpTheory.HeatEmbedding

/-!
# The Helmholtz decomposition in `L^p(ℝ²)`, `1 < p < ∞`

Existence of the decomposition `A = ℙ^df A + ℙ^cf A` with bounds in `L^p`, and boundedness of the
two projections. The bound comes from the heat pairing identity
(`IsHelmholtz.enorm_integral_cf_mul_le`), the bilinear heat embedding and duality; general fields
are reached by truncation.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-! ### Algebra of decompositions -/

private lemma isHelmholtz_congr {p : ℝ≥0∞} {A A' B B' C C' : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) (hA : ∀ j, A' j =ᵐ[volume] A j) (hB : ∀ j, B' j =ᵐ[volume] B j)
    (hC : ∀ j, C' j =ᵐ[volume] C j) : IsHelmholtz p A' B' C' where
  memLp_df j := (h.memLp_df j).ae_eq (hB j).symm
  memLp_cf j := (h.memLp_cf j).ae_eq (hC j).symm
  add j := by
    filter_upwards [hA j, hB j, hC j, h.add j] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  div_free ψ hψ hc := by
    rw [← h.div_free ψ hψ hc]
    refine integral_congr_ae ?_
    filter_upwards [hB 0, hB 1] with x h0 h1
    rw [h0, h1]
  curl_free ψ hψ hc := by
    rw [← h.curl_free ψ hψ hc]
    refine integral_congr_ae ?_
    filter_upwards [hC 0, hC 1] with x h0 h1
    rw [h0, h1]

private lemma isHelmholtz_add {p : ℝ≥0∞} (hp1 : 1 ≤ p) {A B C A' B' C' : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) (h' : IsHelmholtz p A' B' C') :
    IsHelmholtz p (A + A') (B + B') (C + C') where
  memLp_df j := (h.memLp_df j).add (h'.memLp_df j)
  memLp_cf j := (h.memLp_cf j).add (h'.memLp_cf j)
  add j := by
    filter_upwards [h.add j, h'.add j] with x h1 h2
    simp only [Pi.add_apply, h1, h2]
    ring
  div_free ψ hψ hc := by
    have i : ∀ (B : Fin 2 → Plane → ℝ), (∀ k, MemLp (B k) p volume) →
        Integrable (fun x => fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) :=
      fun B hB => (integrable_dirD_mul hψ hc ((hB 0).locallyIntegrable hp1) _).add
        (integrable_dirD_mul hψ hc ((hB 1).locallyIntegrable hp1) _)
    have := integral_add (i B h.memLp_df) (i B' h'.memLp_df)
    rw [h.div_free ψ hψ hc, h'.div_free ψ hψ hc, add_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Pi.add_apply]; ring)
  curl_free ψ hψ hc := by
    have i : ∀ (C : Fin 2 → Plane → ℝ), (∀ k, MemLp (C k) p volume) →
        Integrable (fun x => fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x) :=
      fun C hC => (integrable_dirD_mul hψ hc ((hC 1).locallyIntegrable hp1) _).sub
        (integrable_dirD_mul hψ hc ((hC 0).locallyIntegrable hp1) _)
    have := integral_add (i C h.memLp_cf) (i C' h'.memLp_cf)
    rw [h.curl_free ψ hψ hc, h'.curl_free ψ hψ hc, add_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Pi.add_apply]; ring)

private lemma isHelmholtz_smul {p : ℝ≥0∞} (c : ℝ) {A B C : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) : IsHelmholtz p (c • A) (c • B) (c • C) where
  memLp_df j := (h.memLp_df j).const_smul c
  memLp_cf j := (h.memLp_cf j).const_smul c
  add j := by
    filter_upwards [h.add j] with x h1
    simp only [Pi.smul_apply, smul_eq_mul, h1]
    ring
  div_free ψ hψ hc := by
    have := integral_const_mul (μ := volume) c
      (fun x => fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x)
    rw [h.div_free ψ hψ hc, mul_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
  curl_free ψ hψ hc := by
    have := integral_const_mul (μ := volume) c
      (fun x => fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x)
    rw [h.curl_free ψ hψ hc, mul_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-! ### The a priori bound -/

private lemma exists_bound_cf {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) : ∃ K : ℝ≥0,
    ∀ A B C : Fin 2 → Plane → ℝ, IsHelmholtz 2 A B C → (∀ k, MemLp (A k) p volume) →
      ∀ j, eLpNorm (C j) p volume ≤ K * ∑ k, eLpNorm (A k) p volume := by
  set P := p.toReal with hP
  have hP1 : 1 < P := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
    rwa [ENNReal.toReal_one] at this
  have hpq := Real.HolderConjugate.conjExponent hP1
  set Q := Real.conjExponent P with hQ
  have hPp : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hp
  obtain ⟨K, hK⟩ := bilinear_heat_embedding hpq
  refine ⟨2 * K, fun A B C h hA j => ?_⟩
  have key := eLpNorm_le_of_forall_integral_mul hpq (h.memLp_cf j).aestronglyMeasurable
    (M := (2 * K : ℝ≥0) * ∑ k, eLpNorm (A k) p volume) (fun g hgm ⟨b, hb⟩ hgc => ?_)
  · rwa [hPp] at key
  have hg : ∀ r : ℝ≥0∞, MemLp g r volume := fun r =>
    hgc.memLp_of_bound hgm.aestronglyMeasurable b (Eventually.of_forall hb)
  have := h.enorm_integral_cf_mul_le (hg 1) (hg 2) j
    (M := fun k => K * eLpNorm (A k) p volume * eLpNorm g (ENNReal.ofReal Q) volume)
    (fun k => by
      have := hK (A k) g (by rw [hPp]; exact hA k) (hg _) k j
      rwa [hPp] at this)
  refine this.trans_eq ?_
  simp only [Fin.sum_univ_two, ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

private lemma eLpNorm_df_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {A B C : Fin 2 → Plane → ℝ}
    (hadd : ∀ j, A j =ᵐ[volume] fun x => B j x + C j x) {K : ℝ≥0}
    (hK : ∀ j, eLpNorm (C j) p volume ≤ K * ∑ k, eLpNorm (A k) p volume) (j : Fin 2) :
    eLpNorm (B j) p volume ≤ (K + 1 : ℝ≥0) * ∑ k, eLpNorm (A k) p volume := by
  have h1 : B j =ᵐ[volume] A j - C j := by
    filter_upwards [hadd j] with x hx
    simp [hx]
  rw [eLpNorm_congr_ae h1, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul, add_comm]
  refine (eLpNorm_sub_le hp1).trans (add_le_add ?_ (hK j))
  exact Finset.single_le_sum (f := fun k => eLpNorm (A k) p volume) (fun _ _ => zero_le)
    (Finset.mem_univ j)

/-! ### Passage to the limit -/

private lemma tendsto_integral_dirD {p : ℝ≥0∞} (hp1 : 1 ≤ p) {F : ℕ → Plane → ℝ}
    {G : Plane → ℝ} (hF : ∀ n, MemLp (F n) p volume) (hG : MemLp G p volume)
    (h : Tendsto (fun n => eLpNorm (F n - G) p volume) atTop (𝓝 0))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Plane) :
    Tendsto (fun n => ∫ x, fderiv ℝ ψ x v * F n x) atTop (𝓝 (∫ x, fderiv ℝ ψ x v * G x)) := by
  set q := ENNReal.conjExponent p with hq
  have : ENNReal.HolderConjugate q p :=
    have := ENNReal.HolderConjugate.conjExponent hp1
    ENNReal.HolderConjugate.symm
  set d : Plane → ℝ := fun x => fderiv ℝ ψ x v with hd
  have hdq : MemLp d q volume :=
    (contDiff_dirD hψ v).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hdfin : eLpNorm d q volume ≠ ⊤ :=
    ((memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero q p)).1 hdq).ne
  have h3 := ENNReal.Tendsto.const_mul h (Or.inr hdfin)
  rw [mul_zero] at h3
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => ?_
  have i1 : Integrable (fun x => d x * F n x) :=
    integrable_dirD_mul hψ hc ((hF n).locallyIntegrable hp1) v
  have i2 : Integrable (fun x => d x * G x) :=
    integrable_dirD_mul hψ hc (hG.locallyIntegrable hp1) v
  have e1 : (∫ x, d x * F n x) - (∫ x, d x * G x) = ∫ x, d x * (F n - G) x := by
    rw [← integral_sub i1 i2]
    simp only [Pi.sub_apply, mul_sub]
  rw [eDist_eq_eNorm_sub]
  change ‖(∫ x, d x * F n x) - ∫ x, d x * G x‖ₑ ≤ _
  rw [e1]
  have hm := ((hF n).sub hG).aestronglyMeasurable
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h2 := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1) (μ := volume)
    hdq.aestronglyMeasurable hm
  rw [eLpNorm_one_eq_lintegral_eNorm (hdq.aestronglyMeasurable.smul hm)] at h2
  simpa only [Pi.smul_apply', smul_eq_mul] using h2

private lemma exists_truncation {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {A : Fin 2 → Plane → ℝ} (hA : ∀ j, MemLp (A j) p volume) :
    ∃ T : ℕ → Fin 2 → Plane → ℝ, (∀ n j (r : ℝ≥0∞), MemLp (T n j) r volume) ∧
      (∀ n j, eLpNorm (T n j) p volume ≤ eLpNorm (A j) p volume) ∧
      ∀ j, Tendsto (fun n => eLpNorm (T n j - A j) p volume) atTop (𝓝 0) := by
  have hex : ∀ j, ∃ u : Plane → ℝ, Measurable u ∧ A j =ᵐ[volume] u := fun j =>
    ⟨(hA j).aestronglyMeasurable.mk _, (hA j).aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      (hA j).aestronglyMeasurable.ae_eq_mk⟩
  choose u hum hae using hex
  set S : ℕ → Set Plane := fun n => closedBall 0 n ∩ ⋂ k, {x | ‖u k x‖ ≤ n} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_closedBall.inter (MeasurableSet.iInter fun k =>
      measurableSet_le (hum k).norm measurable_const)
  set T : ℕ → Fin 2 → Plane → ℝ := fun n j => (S n).indicator (u j) with hT
  have hTr : ∀ n j (r : ℝ≥0∞), MemLp (T n j) r volume := by
    intro n j r
    refine HasCompactSupport.memLp_of_bound ?_ ((hum j).indicator (hSm n)).aestronglyMeasurable n
      (Eventually.of_forall fun x => ?_)
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) n)
        fun x hx => ?_
      by_contra hc
      exact hx (indicator_of_notMem (fun h : x ∈ S n => hc h.1) _)
    · by_cases hx : x ∈ S n
      · rw [hT]
        simp only [indicator_of_mem hx]
        exact mem_iInter.1 hx.2 j
      · rw [hT]
        simp only [indicator_of_notMem hx, norm_zero, Nat.cast_nonneg]
  refine ⟨T, hTr, fun n j => ?_, fun j => ?_⟩
  · exact (eLpNorm_indicator_le (u j) (hSm n).nullMeasurableSet).trans_eq (eLpNorm_congr_ae (hae j).symm)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm : ∀ n, AEStronglyMeasurable (T n j - u j) volume := fun n =>
    (((hum j).indicator (hSm n)).sub (hum j)).aestronglyMeasurable
  have hfin : ∫⁻ x, ‖u j x‖ₑ ^ p.toReal ≠ ⊤ := by
    have h1 : eLpNorm (u j) p volume < ⊤ := by
      rw [← eLpNorm_congr_ae (hae j)]
      exact (memLp_iff_eLpNorm_of_ne_zero hp0).1 (hA j)
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp h1).ne
  have hlim : Tendsto (fun n => ∫⁻ x, ‖(T n j - u j) x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := volume)
      (F := fun n x => ‖(T n j - u j) x‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun x => ‖u j x‖ₑ ^ p.toReal)
      (fun n => ((((hum j).indicator (hSm n)).sub (hum j)).eNorm.pow_const _))
      (fun n => Eventually.of_forall fun x => ?_) hfin (Eventually.of_forall fun x => ?_)
    · simpa only [lintegral_zero] using this
    · refine ENNReal.rpow_le_rpow ?_ hP.le
      by_cases hx : x ∈ S n
      · simp [hT, indicator_of_mem hx]
      · simp [hT, indicator_of_notMem hx]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ (max ‖u 0 x‖ ‖u 1 x‖))
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : max ‖x‖ (max ‖u 0 x‖ ‖u 1 x‖) ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
      rw [max_le_iff, max_le_iff] at hn'
      have hx : x ∈ S n := by
        refine ⟨by rw [mem_closedBall, dist_zero_right]; exact hn'.1, mem_iInter.2 fun k => ?_⟩
        fin_cases k
        exacts [hn'.2.1, hn'.2.2]
      simp only [hT, Pi.sub_apply, indicator_of_mem hx, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos hP]
  have h2 := hlim.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun n => ?_
  have h3 : T n j - A j =ᵐ[volume] T n j - u j := EventuallyEq.rfl.sub (hae j)
  rw [eLpNorm_congr_ae h3, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hm n)]

/-! ### Existence -/

/-- **The Helmholtz decomposition in `L^p`, `1 < p < ∞`.** Every `A ∈ L^p(ℝ²; ℝ²)` splits as
`A = ℙ^df A + ℙ^cf A` with a divergence free and a curl free part, both bounded in `L^p` by a
constant (depending only on `p`) times the norm of `A`. -/
theorem exists_isHelmholtz {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) : ∃ K : ℝ≥0,
    ∀ A : Fin 2 → Plane → ℝ, (∀ j, MemLp (A j) p volume) → ∃ B C : Fin 2 → Plane → ℝ,
      IsHelmholtz p A B C ∧ ∀ j, eLpNorm (B j) p volume ≤ K * ∑ k, eLpNorm (A k) p volume ∧
        eLpNorm (C j) p volume ≤ K * ∑ k, eLpNorm (A k) p volume := by
  obtain ⟨K, hK⟩ := exists_bound_cf hp1 hp
  refine ⟨K + 1, fun A hA => ?_⟩
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨T, hTr, hTle, hTlim⟩ := exists_truncation hp1.le hp hA
  choose Bn Cn hn using fun n => exists_isHelmholtz_two (A := T n) fun j => hTr n j 2
  have hfin : ∀ (F : Fin 2 → Plane → ℝ), (∀ k, MemLp (F k) p volume) →
      (K : ℝ≥0∞) * ∑ k, eLpNorm (F k) p volume < ⊤ := fun F hF =>
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.2 fun k _ =>
      (memLp_iff_eLpNorm_of_ne_zero hp0).1 (hF k))
  have hCn : ∀ n j, MemLp (Cn n j) p volume := fun n j =>
    (memLp_iff_eLpNorm_of_ne_zero hp0).2
      ((hK _ _ _ (hn n) (fun k => hTr n k p) j).trans_lt (hfin _ fun k => hTr n k p))
  -- the curl free parts form a Cauchy sequence
  have hdiff : ∀ n m j, eLpNorm (Cn n j - Cn m j) p volume
      ≤ K * ∑ k, eLpNorm (T n k - T m k) p volume := by
    intro n m j
    have h := isHelmholtz_add one_le_two (hn n) (isHelmholtz_smul (-1) (hn m))
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
    exact hK _ _ _ h (fun k => (hTr n k p).sub (hTr m k p)) j
  set δ : ℕ → ℝ≥0∞ := fun n => (K : ℝ≥0∞) * ∑ k, eLpNorm (T n k - A k) p volume with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun k _ => hTlim k
    rw [Finset.sum_const_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.coe_ne_top (r := K)))
    rwa [mul_zero] at h2
  have hδ2 : ∀ n m j, eLpNorm (Cn n j - Cn m j) p volume ≤ δ n + δ m := by
    intro n m j
    refine (hdiff n m j).trans ?_
    rw [hδ]
    simp only
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _
    have : T n k - T m k = (T n k - A k) - (T m k - A k) := by abel
    rw [this]
    exact eLpNorm_sub_le hp1.le
  have hcau : ∀ j, CauchySeq fun n => (hCn n j).toLp (Cn n j) := by
    intro j
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    have h2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ0.eventually_lt_const h2)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Lp.edist_toLp_toLp]
    exact (hδ2 m n j).trans_lt
      ((ENNReal.add_lt_add (hN m hm) (hN n hn)).trans_eq (ENNReal.add_halves ε))
  choose L hL using fun j => cauchySeq_tendsto_of_complete (hcau j)
  set C : Fin 2 → Plane → ℝ := fun j => L j with hC
  set B : Fin 2 → Plane → ℝ := fun j => A j - C j with hB
  have hCm : ∀ j, MemLp (C j) p volume := fun j => Lp.memLp (L j)
  have hBm : ∀ j, MemLp (B j) p volume := fun j => (hA j).sub (hCm j)
  have hClim : ∀ j, Tendsto (fun n => eLpNorm (Cn n j - C j) p volume) atTop (𝓝 0) := by
    intro j
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hL j)).congr fun n => ?_
    exact eLpNorm_congr_ae ((hCn n j).coeFn_toLp.sub EventuallyEq.rfl)
  have hBn : ∀ n j, Bn n j =ᵐ[volume] T n j - Cn n j := by
    intro n j
    filter_upwards [(hn n).add j] with x hx
    simp [hx]
  have hBnm : ∀ n j, MemLp (Bn n j) p volume := fun n j =>
    ((hTr n j p).sub (hCn n j)).ae_eq (hBn n j).symm
  have hBlim : ∀ j, Tendsto (fun n => eLpNorm (Bn n j - B j) p volume) atTop (𝓝 0) := by
    intro j
    have h1 := (hTlim j).add (hClim j)
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    have h2 : Bn n j - B j =ᵐ[volume] (T n j - A j) - (Cn n j - C j) := by
      filter_upwards [hBn n j] with x hx
      simp only [hB, Pi.sub_apply, hx]
      ring
    rw [eLpNorm_congr_ae h2]
    exact eLpNorm_sub_le hp1.le
  have hadd : ∀ j, A j =ᵐ[volume] fun x => B j x + C j x := fun j =>
    Eventually.of_forall fun x => by simp [hB]
  have hCbound : ∀ j, eLpNorm (C j) p volume ≤ K * ∑ k, eLpNorm (A k) p volume := by
    intro j
    have h1 := (hClim j).const_add ((K : ℝ≥0∞) * ∑ k, eLpNorm (A k) p volume)
    rw [add_zero] at h1
    refine ge_of_tendsto' h1 fun n => ?_
    have h2 : C j = Cn n j - (Cn n j - C j) := by abel
    conv_lhs => rw [h2]
    refine (eLpNorm_sub_le hp1.le).trans (add_le_add ?_ le_rfl)
    exact (hK _ _ _ (hn n) (fun k => hTr n k p) j).trans
      (mul_le_mul_right (Finset.sum_le_sum fun k _ => hTle n k) _)
  refine ⟨B, C, ⟨hBm, hCm, hadd, fun ψ hψ hc => ?_, fun ψ hψ hc => ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · have h1 := (tendsto_integral_dirD hp1.le (fun n => hBnm n 0) (hBm 0) (hBlim 0) hψ hc (e 0)).add
      (tendsto_integral_dirD hp1.le (fun n => hBnm n 1) (hBm 1) (hBlim 1) hψ hc (e 1))
    have i : ∀ (F : Plane → ℝ), MemLp F p volume → ∀ v,
        Integrable (fun x => fderiv ℝ ψ x v * F x) := fun F hF v =>
      integrable_dirD_mul hψ hc (hF.locallyIntegrable hp1.le) v
    rw [integral_add (i _ (hBm 0) _) (i _ (hBm 1) _)]
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    rw [← integral_add (i _ (hBnm n 0) _) (i _ (hBnm n 1) _)]
    exact ((hn n).div_free ψ hψ hc).symm
  · have h1 := (tendsto_integral_dirD hp1.le (fun n => hCn n 1) (hCm 1) (hClim 1) hψ hc (e 0)).sub
      (tendsto_integral_dirD hp1.le (fun n => hCn n 0) (hCm 0) (hClim 0) hψ hc (e 1))
    have i : ∀ (F : Plane → ℝ), MemLp F p volume → ∀ v,
        Integrable (fun x => fderiv ℝ ψ x v * F x) := fun F hF v =>
      integrable_dirD_mul hψ hc (hF.locallyIntegrable hp1.le) v
    rw [integral_sub (i _ (hCm 1) _) (i _ (hCm 0) _)]
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    rw [← integral_sub (i _ (hCn n 1) _) (i _ (hCn n 0) _)]
    exact ((hn n).curl_free ψ hψ hc).symm
  · exact eLpNorm_df_le hp1.le hadd hCbound j
  · exact (hCbound j).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _)

/-! ### The projections -/

/-- **The Helmholtz projections in `L^p`, `1 < p < ∞`.** `ℙ^df` and `ℙ^cf` are bounded,
complementary projections on `L^p(ℝ²; ℝ²)`, onto the divergence free and the curl free fields. -/
theorem exists_helmholtz_projections {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    ∃ Pdf Pcf : (Fin 2 → Lp ℝ p (volume : Measure Plane)) →L[ℝ]
        (Fin 2 → Lp ℝ p (volume : Measure Plane)),
      (∀ A, IsHelmholtz p (fun j => A j) (fun j => Pdf A j) (fun j => Pcf A j)) ∧
      (∀ A, Pdf A + Pcf A = A) ∧
      (∀ A, Pdf (Pdf A) = Pdf A) ∧ (∀ A, Pcf (Pcf A) = Pcf A) ∧
      (∀ A, Pdf (Pcf A) = 0) ∧ (∀ A, Pcf (Pdf A) = 0) ∧
      (∀ A, Pdf A = A ↔ HasWeakDiv (fun j => A j) 0) ∧
      (∀ A, Pcf A = A ↔ HasWeakCurl (fun j => A j) 0) := by
  obtain ⟨K, hK⟩ := exists_isHelmholtz hp1 hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set X := Fin 2 → Lp ℝ p (volume : Measure Plane) with hX
  choose B C h hb using fun A : X => hK (fun j => A j) fun j => Lp.memLp (A j)
  set Bl : X → X := fun A j => ((h A).memLp_df j).toLp (B A j) with hBl
  set Cl : X → X := fun A j => ((h A).memLp_cf j).toLp (C A j) with hCl
  have hdec : ∀ A : X, IsHelmholtz p (fun j => A j) (fun j => Bl A j) (fun j => Cl A j) :=
    fun A => isHelmholtz_congr (h A) (fun _ => EventuallyEq.rfl)
      (fun j => ((h A).memLp_df j).coeFn_toLp) (fun j => ((h A).memLp_cf j).coeFn_toLp)
  have huniq : ∀ (A U V : X), IsHelmholtz p (fun j => A j) (fun j => U j) (fun j => V j) →
      Bl A = U ∧ Cl A = V := by
    intro A U V hUV
    exact ⟨funext fun j => Lp.ext ((hdec A).unique hp1.le hp hUV j).1,
      funext fun j => Lp.ext ((hdec A).unique hp1.le hp hUV j).2⟩
  have hadd : ∀ A A' : X, Bl (A + A') = Bl A + Bl A' ∧ Cl (A + A') = Cl A + Cl A' := by
    intro A A'
    exact huniq _ _ _ (isHelmholtz_congr (isHelmholtz_add hp1.le (hdec A) (hdec A'))
      (fun j => Lp.coeFn_add (A j) (A' j)) (fun j => Lp.coeFn_add (Bl A j) (Bl A' j))
      (fun j => Lp.coeFn_add (Cl A j) (Cl A' j)))
  have hsmul : ∀ (c : ℝ) (A : X), Bl (c • A) = c • Bl A ∧ Cl (c • A) = c • Cl A := by
    intro c A
    exact huniq _ _ _ (isHelmholtz_congr (isHelmholtz_smul c (hdec A))
      (fun j => Lp.coeFn_smul c (A j)) (fun j => Lp.coeFn_smul c (Bl A j))
      (fun j => Lp.coeFn_smul c (Cl A j)))
  have hnorm : ∀ (A : X) (F : Plane → ℝ) (hF : MemLp F p volume),
      eLpNorm F p volume ≤ K * ∑ k, eLpNorm (A k) p volume → ‖hF.toLp F‖ ≤ (K * 2) * ‖A‖ := by
    intro A F hF hle
    have hfin : ∀ k, eLpNorm (A k) p volume ≠ ⊤ := fun k => Lp.eLpNorm_ne_top (A k)
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.sum_ne_top.2 fun k _ => hfin k)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun k _ => hfin k, ENNReal.coe_toReal] at h1
    rw [Lp.norm_toLp, mul_assoc]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    simp only [Fin.sum_univ_two, ← Lp.norm_def]
    linarith [norm_le_pi_norm A 0, norm_le_pi_norm A 1]
  have hC0 : ∀ A : X, 0 ≤ (K * 2 : ℝ) * ‖A‖ := fun A => by positivity
  set Pdf : X →L[ℝ] X := LinearMap.mkContinuous
    { toFun := Bl
      map_add' := fun A A' => (hadd A A').1
      map_smul' := fun c A => (hsmul c A).1 } (K * 2)
    (fun A => (pi_norm_le_iff_of_nonneg (hC0 A)).2 fun j => hnorm A (B A j) ((h A).memLp_df j) (hb A j).1) with hPdf
  set Pcf : X →L[ℝ] X := LinearMap.mkContinuous
    { toFun := Cl
      map_add' := fun A A' => (hadd A A').2
      map_smul' := fun c A => (hsmul c A).2 } (K * 2)
    (fun A => (pi_norm_le_iff_of_nonneg (hC0 A)).2 fun j => hnorm A (C A j) ((h A).memLp_cf j) (hb A j).2) with hPcf
  have e1 : ∀ A, Pdf A = Bl A := fun A => rfl
  have e2 : ∀ A, Pcf A = Cl A := fun A => rfl
  have hsum : ∀ A : X, Bl A + Cl A = A := by
    intro A
    funext j
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (Bl A j) (Cl A j), (hdec A).add j] with x hx hx'
    rw [Pi.add_apply, hx, hx']
    rfl
  -- divergence free and curl free fields are fixed
  have hz : ∀ j : Fin 2, ((0 : X) j : Plane → ℝ) =ᵐ[volume] 0 := fun j => Lp.coeFn_zero _ _ _
  have hfixdf : ∀ A : X, (∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * A 0 x + fderiv ℝ ψ x (e 1) * A 1 x) = 0) →
      Bl A = A ∧ Cl A = 0 := by
    intro A hA
    refine huniq A A 0 ⟨fun j => Lp.memLp _, fun j => Lp.memLp _, fun j => ?_, hA,
      fun ψ _ _ => ?_⟩
    · filter_upwards [hz j] with x hx
      simp [hx]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [hz 0, hz 1] with x h0 h1
      simp [h0, h1]
  have hfixcf : ∀ A : X, (∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * A 1 x - fderiv ℝ ψ x (e 1) * A 0 x) = 0) →
      Bl A = 0 ∧ Cl A = A := by
    intro A hA
    refine huniq A 0 A ⟨fun j => Lp.memLp _, fun j => Lp.memLp _, fun j => ?_,
      fun ψ _ _ => ?_, hA⟩
    · filter_upwards [hz j] with x hx
      simp [hx]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [hz 0, hz 1] with x h0 h1
      simp [h0, h1]
  have hdfB : ∀ A : X, Bl (Bl A) = Bl A ∧ Cl (Bl A) = 0 := fun A =>
    hfixdf _ (hdec A).div_free
  have hcfC : ∀ A : X, Bl (Cl A) = 0 ∧ Cl (Cl A) = Cl A := fun A =>
    hfixcf _ (hdec A).curl_free
  refine ⟨Pdf, Pcf, hdec, hsum, fun A => (hdfB A).1, fun A => (hcfC A).2, fun A => (hcfC A).1,
    fun A => (hdfB A).2, fun A => ?_, fun A => ?_⟩
  · rw [e1]
    constructor
    · intro hfix
      refine ⟨locallyIntegrable_zero, fun η hη hc => ?_⟩
      have := (hdec A).div_free η hη hc
      rw [hfix] at this
      simpa using this
    · rintro ⟨-, hw⟩
      exact (hfixdf A fun ψ hψ hc => by simpa using hw ψ hψ hc).1
  · rw [e2]
    constructor
    · intro hfix
      refine ⟨locallyIntegrable_zero, fun η hη hc => ?_⟩
      have := (hdec A).curl_free η hη hc
      rw [hfix] at this
      simpa using this
    · rintro ⟨-, hw⟩
      exact (hfixcf A fun ψ hψ hc => by simpa using hw ψ hψ hc).2

end Magnetic
