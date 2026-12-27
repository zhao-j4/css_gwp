module

public import css_gwp.Picard.FiniteOrder.Uniform
public import css_gwp.Picard.ApproxData.Limits
public import css_gwp.Picard.Path
public import css_gwp.Picard.Fields.Step
public import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Configurations.MagneticSobolev
import css_gwp.Magnetic.Covariant.IterD

/-!
# Uniform convergence from `H^N` bounds and `L²` convergence

Auxiliary file for Appendix C (`FiniteOrder`): if paths are bounded in `H^N`, `N ≥ 6`, and Cauchy
in `L²`, uniformly in `t`, then their spatial derivatives of order at most `4` converge uniformly on
the slab (Gagliardo–Nirenberg and Agmon).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-- A single derivative is bounded by the `H^m` norm. -/
theorem le_hNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {m : ℕ}
    (J : List (Fin 2)) (hJ : J.length ≤ m) : eLpNorm (iterD e J f) 2 volume ≤ hNorm m f := by
  have h1 : eLpNorm (iterD e J f) 2 volume ≤ gradNorm J.length 2 f := by
    have h2 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
      eLpNorm (iterD e (List.ofFn K) f) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ J.get)
    simp only [List.ofFn_get] at h2
    exact h2
  exact h1.trans (Finset.single_le_sum (f := fun n => gradNorm n 2 f) (fun _ _ => zero_le)
    (Finset.mem_range.2 (by omega)))

/-- The derivatives of a time slice on the open slab. -/
theorem iterD_slice_slab {T t : ℝ} {f : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab T))
    (ht : t ∈ Ioo 0 T) (J : List (Fin 2)) :
    iterD e J (fun x => f (t, x)) = fun x => iterD ex J f (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterD_cons, ih]
    exact fderiv_slice_slab (contDiffOn_iterD (isOpen_slab_picard T) hf ex J) ht x j

/-- Interpolation and Agmon: for `g ∈ H^∞` bounded by `B` in `H^N`, `N ≥ 6`, the derivatives of
order at most `4` are small in `L^∞` if `g` is small in `L²`. -/
theorem exists_sup_modulus {N : ℕ} (hN : 6 ≤ N) (B : ℝ≥0) (J : List (Fin 2)) (hJ : J.length ≤ 4) :
    ∃ Φ : ℝ≥0∞ → ℝ≥0∞, Tendsto Φ (𝓝 0) (𝓝 0) ∧ ∀ g : Plane → ℂ, Hinf g → hNorm N g ≤ B →
      ∀ x, ‖iterD e J g x‖ₑ ≤ Φ (eLpNorm g 2 volume) := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  set j := J.length with hj
  set Φ : ℝ≥0∞ → ℝ≥0∞ := fun δ => (C : ℝ≥0∞) *
    (2 ^ j * δ ^ (1 - (j : ℝ) / (5 : ℕ)) * (2 ^ 5 * (B : ℝ≥0∞)) ^ ((j : ℝ) / (5 : ℕ))) ^
      (1 / 2 : ℝ) * (2 ^ 2 * (B : ℝ≥0∞)) ^ (1 / 2 : ℝ) with hΦ
  have hexp : (0 : ℝ) < 1 - (j : ℝ) / (5 : ℕ) := by
    have h4 : (j : ℝ) ≤ 4 := by exact_mod_cast hJ
    push_cast
    linarith
  refine ⟨Φ, ?_, fun g hg hB x => ?_⟩
  · have h1 : Tendsto (fun δ : ℝ≥0∞ => δ ^ (1 - (j : ℝ) / (5 : ℕ))) (𝓝 0) (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := 1 - (j : ℝ) / (5 : ℕ))).tendsto 0
      rwa [ENNReal.zero_rpow_of_pos hexp] at h
    have h2 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ j) h1
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    rw [mul_zero] at h2
    have hb : (2 ^ 5 * (B : ℝ≥0∞)) ^ ((j : ℝ) / (5 : ℕ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.coe_ne_top)
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hb)
    rw [zero_mul] at h3
    have h4 := h3.ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
    have h5 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h4 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h5
    have h6 := ENNReal.Tendsto.mul_const (b := (2 ^ 2 * (B : ℝ≥0∞)) ^ (1 / 2 : ℝ)) h5
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.coe_ne_top)))
    rwa [zero_mul] at h6
  -- jets for the zero connection
  have hsm : ∀ {f : Plane → ℂ}, ContDiff ℝ ∞ f → ∀ n,
      IsCovJet (conn 0) n f (fun K => iterD e K f) := by
    intro f hf n
    refine isCovJet_conn_zero_iff.2 ⟨rfl, fun i K _ => ?_⟩
    exact weakDeriv_smooth (contDiff_iterD hf K) i
  have hA : MemLpLoc (conn (0 : Fin 2 → Plane → ℝ)) 2 := by
    have h0 : conn (0 : Fin 2 → Plane → ℝ) = 0 := by
      funext y; simp [conn]
    rw [h0]
    exact fun K _ => MemLp.zero
  have hle : ∀ K : List (Fin 2), K.length ≤ N → eLpNorm (iterD e K g) 2 volume ≤ B :=
    fun K hK => (le_hNorm K hK).trans hB
  have hjet : ∀ (f : Plane → ℂ) (n : ℕ), (∀ K : Fin n → Fin 2,
      eLpNorm (iterD e (List.ofFn K) f) 2 volume ≤ B) →
      jetNorm (fun K => iterD e K f) n 2 ≤ 2 ^ n * (B : ℝ≥0∞) := by
    intro f n h
    refine (Finset.sum_le_card_nsmul _ _ (B : ℝ≥0∞) fun K _ => h K).trans_eq ?_
    simp [nsmul_eq_mul]
  have hmem : ∀ (f : Plane → ℂ), Hinf f → ∀ n, MemHA (conn 0) n f (fun K => iterD e K f) := by
    intro f hf n
    refine ⟨hsm hf.1 n, fun m _ => ?_⟩
    exact ENNReal.sum_lt_top.2 fun K _ => (hf.2 _).eLpNorm_lt_top
  set w : Plane → ℂ := iterD e J g with hw
  have hwh : Hinf w := by
    refine ⟨contDiff_iterD hg.1 J, fun K => ?_⟩
    rw [hw, ← iterD_append]
    exact hg.2 _
  -- `‖∂_J g‖₂` by interpolation between `‖g‖₂` and `‖∇^5 g‖₂`
  have h1 : eLpNorm w 2 volume ≤ 2 ^ j * eLpNorm g 2 volume ^ (1 - (j : ℝ) / (5 : ℕ)) *
      (2 ^ 5 * (B : ℝ≥0∞)) ^ ((j : ℝ) / (5 : ℕ)) := by
    have h2 := magnetic_L2_interpolation (n := 5) (j := j) (by omega) hA (hmem g hg 5)
    have h3 : eLpNorm w 2 volume ≤ jetNorm (fun K => iterD e K g) j 2 := by
      have h4 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
        eLpNorm (iterD e (List.ofFn K) g) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ J.get)
      simp only [List.ofFn_get] at h4
      exact h4
    refine (h3.trans h2).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by positivity)))
    exact hjet g 5 fun K => hle _ (by rw [List.length_ofFn]; omega)
  have h5 : jetNorm (fun K => iterD e K w) 2 2 ≤ 2 ^ 2 * (B : ℝ≥0∞) := by
    refine hjet w 2 fun K => ?_
    rw [hw, ← iterD_append]
    exact hle _ (by rw [List.length_append, List.length_ofFn]; omega)
  have h6 := hC _ _ _ hA (hmem w hwh 2)
  have h7 : ‖w x‖ₑ ≤ eLpNorm w ⊤ volume := by
    have hae : ∀ᵐ y ∂(volume : Measure Plane), ‖w y‖ₑ ≤ eLpNorm w ⊤ volume := by
      rw [eLpNorm_exponent_top hwh.1.continuous.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hc : IsClosed {y : Plane | ‖w y‖ₑ ≤ eLpNorm w ⊤ volume} :=
      isClosed_le hwh.1.continuous.eNorm continuous_const
    have hd := Measure.dense_of_ae hae
    have hu := hc.closure_eq
    rw [hd.closure_eq] at hu
    exact (hu ▸ mem_univ x : x ∈ {y : Plane | ‖w y‖ₑ ≤ eLpNorm w ⊤ volume})
  refine h7.trans (h6.trans (mul_le_mul' (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow h1 (by norm_num))) (ENNReal.rpow_le_rpow h5 (by norm_num))))

/-- Paths bounded in `H^N`, `N ≥ 6`, and Cauchy in `L²`, uniformly in `t`, have uniformly
convergent derivatives of order at most `4`. -/
theorem sc_of_paths {N : ℕ} (hN : 6 ≤ N) {T : ℝ} {u : ℕ → HPlane → ℂ}
    (hu : ∀ n, HinfPath T (u n)) (B : ℝ≥0)
    (hB : ∀ n, ∀ t ∈ Ioo 0 T, hNorm N (fun x => u n (t, x)) ≤ B)
    (hc : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => u n (t, x) - u m (t, x)) 2 volume ≤ ε) : SC T 4 u := by
  have hsub : slab T ⊆ Icc (0 : ℝ) T ×ˢ (univ : Set Plane) :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  have hs : ∀ n, ContDiffOn ℝ ∞ (u n) (slab T) := fun n => (hu n).1.mono hsub
  have hsl : ∀ n, ∀ t ∈ Ioo 0 T, Hinf fun x => u n (t, x) := by
    intro n t ht
    exact (hu n).slice (lt_trans ht.1 ht.2) t (Ioo_subset_Icc_self ht)
  refine SC.of_words fun J hJ => ⟨fun n => contDiffOn_iterD (isOpen_slab_picard T) (hs n) ex J,
    ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_sup_le
    refine ⟨(C * B : ℝ≥0), fun n z hz => ?_⟩
    obtain ⟨t, x⟩ := z
    have ht : t ∈ Ioo 0 T := hz.1
    have hw : ContDiff ℝ ∞ (iterD e J fun x => u n (t, x)) := contDiff_iterD (hsl n t ht).1 J
    have h := hC _ B hw (fun K hK => by
      rw [← iterD_append]
      exact (le_hNorm _ (by rw [List.length_append]; omega)).trans (hB n t ht)) x
    rw [iterD_slice_slab (hs n) ht, ← ENNReal.coe_mul] at h
    exact_mod_cast h
  · refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨Φ, hΦ, hb⟩ := exists_sup_modulus hN (B + B) J hJ
    have h1 := ENNReal.tendsto_nhds_zero.1 hΦ (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.2 (half_pos hε))
    obtain ⟨δ, hδ, hδΦ⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.1 h1
    obtain ⟨δ', hδ', hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    obtain ⟨n₀, hn₀⟩ := hc δ' (by simpa using hδ')
    refine ⟨n₀, fun n hn m hm z hz => ?_⟩
    obtain ⟨t, x⟩ := z
    have ht : t ∈ Ioo 0 T := hz.1
    have han := hsl n t ht
    have ham := hsl m t ht
    have hsub' : ∀ K : List (Fin 2), iterD e K (fun x => u n (t, x) - u m (t, x)) =
        fun x => iterD e K (fun x => u n (t, x)) x - iterD e K (fun x => u m (t, x)) x := by
      intro K
      have h2 : (fun x => u n (t, x) - u m (t, x)) =
          fun x => u n (t, x) + (-ContinuousLinearMap.id ℝ ℂ) (u m (t, x)) := by
        funext y; simp [sub_eq_add_neg]
      rw [h2, iterD_fun_add (g := fun x => (-ContinuousLinearMap.id ℝ ℂ) (u m (t, x))) han.1
        ((-ContinuousLinearMap.id ℝ ℂ).contDiff.comp ham.1),
        iterD_clm_comp e (-ContinuousLinearMap.id ℝ ℂ) ham.1]
      funext y
      simp [sub_eq_add_neg]
    have hg : Hinf fun x => u n (t, x) - u m (t, x) :=
      ⟨han.1.sub ham.1, fun K => by rw [hsub']; exact (han.2 K).sub (ham.2 K)⟩
    have hgB : hNorm N (fun x => u n (t, x) - u m (t, x)) ≤ (B + B : ℝ≥0) := by
      have h3 : hNorm N (fun x => u n (t, x) - u m (t, x)) ≤
          hNorm N (fun x => u n (t, x)) + hNorm N (fun x => u m (t, x)) := by
        unfold hNorm gradNorm
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun K _ => ?_
        rw [hsub']
        exact eLpNorm_sub_le one_le_two
      refine h3.trans ?_
      rw [ENNReal.coe_add]
      exact add_le_add (hB n t ht) (hB m t ht)
    have h4 := (hb _ hg hgB x).trans (hδΦ (show _ ∈ Iic δ from
      (hn₀ n hn m hm t ht).trans hlt.le))
    rw [hsub', iterD_slice_slab (hs n) ht, iterD_slice_slab (hs m) ht] at h4
    rw [dist_eq_norm]
    have h5 : ‖iterD ex J (u n) (t, x) - iterD ex J (u m) (t, x)‖ ≤ ε / 2 := by
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at h4
    exact h5.trans_lt (half_lt_self hε)

end Magnetic.FiniteOrder
