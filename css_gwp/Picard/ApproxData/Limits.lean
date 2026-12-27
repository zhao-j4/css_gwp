module

public import css_gwp.Picard.ApproxData.Cauchy
public import css_gwp.Picard.LinearEvolution.Mollify
public import css_gwp.Configurations.HigherLipschitz.Core
import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.IterD
import css_gwp.Gauge.Helmholtz.Gradient

/-!
# Limits of Cauchy sequences and mollification of weak jets

Auxiliary file for Appendix C: `L²` limits of the sequences of `ApproxData.Cauchy`, their weak
derivatives, the norms `H^m` of the terms, and the convergence in `H^N` of the mollifications of a
function with a weak jet of order `N`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-! ### `L²` limits -/

/-- Completeness of `L²`. -/
theorem L2C.exists_limit {F : ℕ → Plane → ℂ} (h : L2C F) : ∃ f : Plane → ℂ, MemLp f 2 volume ∧
    Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume) atTop (𝓝 0) := by
  set G : ℕ → Lp ℂ 2 (volume : Measure Plane) := fun n => (h.memLp n).toLp _ with hG
  have hc : CauchySeq G := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    obtain ⟨n₀, hn₀⟩ := h.cauchy δ (by simpa using hδ)
    refine ⟨n₀, fun n hn p hp => lt_of_le_of_lt ?_ hδε⟩
    rw [hG, Lp.edist_toLp_toLp]
    exact hn₀ n hn p hp
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, Lp.memLp g, ?_⟩
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' G g).1 hg |>.congr fun n => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [(h.memLp n).coeFn_toLp] with x hx
  simp only [Pi.sub_apply, hG, hx]

/-- A sequence which converges in `L²` is a Cauchy sequence. -/
theorem L2C.of_tendsto {F : ℕ → Plane → ℂ} {f : Plane → ℂ} (hF : ∀ n, MemLp (F n) 2 volume)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume) atTop (𝓝 0)) : L2C F := by
  refine ⟨hF, fun ε hε => ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.1 h ((ε / 2 : ℝ≥0) : ℝ≥0∞) (ENNReal.coe_pos.2 (half_pos hε)))
  refine ⟨n₀, fun n hn p hp => ?_⟩
  have he : (fun x => F n x - F p x) = (fun x => F n x - f x) - fun x => F p x - f x := by
    funext x; simp
  rw [he]
  refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (hn₀ n hn) (hn₀ p hp)).trans_eq ?_)
  rw [← ENNReal.coe_add, add_halves]

/-- Convergence in `L²` implies convergence of the norms. -/
theorem tendsto_eLpNorm_of_sub {G : Type*} [NormedAddCommGroup G] {F : ℕ → Plane → G}
    {f : Plane → G} (hfin : eLpNorm f 2 volume ≠ ⊤)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 volume) atTop (𝓝 (eLpNorm f 2 volume)) := by
  refine (ENNReal.tendsto_nhds hfin).2 fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h ε hε] with n hn
  constructor
  · refine tsub_le_iff_right.2 ?_
    have he : f = F n - fun x => F n x - f x := by funext x; simp
    conv_lhs => rw [he]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl hn)
  · have he : F n = f + fun x => F n x - f x := by funext x; simp
    conv_lhs => rw [he]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl hn)

/-- An `L²` limit of `Φ(x, u_n(x))`, where `u_n → u` in `L²`, is `Φ(x, u(x))`. -/
theorem ae_eq_of_tendsto_comp {u F : ℕ → Plane → ℂ} {v f : Plane → ℂ} {Φ : Plane → ℂ → ℂ}
    (hΦ : ∀ x, Continuous (Φ x))
    (huv : Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 volume) atTop (𝓝 0))
    (hFf : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume) atTop (𝓝 0))
    (he : ∀ n x, F n x = Φ x (u n x)) : f =ᵐ[volume] fun x => Φ x (v x) := by
  obtain ⟨s, hs, h1⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (f := u) (g := v)
    two_ne_zero huv).exists_seq_tendsto_ae
  obtain ⟨s', hs', h2⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (f := fun i => F (s i))
    (g := f) two_ne_zero (hFf.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h1, h2] with x hx1 hx2
  refine tendsto_nhds_unique hx2 ?_
  refine Tendsto.congr (fun i => (he (s (s' i)) x).symm) ?_
  exact ((hΦ x).tendsto _).comp (hx1.comp hs'.tendsto_atTop)

/-- Convergence in `L²` implies convergence in `L¹` on compact sets. -/
theorem tendsto_lintegral_of_L2 {F : ℕ → Plane → ℂ} {f : Plane → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hf : AEStronglyMeasurable f volume)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume) atTop (𝓝 0))
    {K : Set Plane} (hK : IsCompact K) :
    Tendsto (fun n => ∫⁻ x in K, ‖F n x - f x‖ₑ) atTop (𝓝 0) :=
  tendsto_setLIntegral_of_eLpNorm one_le_two ENNReal.ofNat_ne_top (fun n => (hF n).sub hf) h hK

/-- Weak derivatives pass to `L²` limits. -/
theorem hasWeakDeriv_of_tendsto {f k : ℕ → Plane → ℂ} {g h : Plane → ℂ} {j : Fin 2}
    (hf : ∀ n, HasWeakDeriv univ (e j) (f n) (k n)) (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume)
    (h1 : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 volume) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => k n x - h x) 2 volume) atTop (𝓝 0))
    (hfm : ∀ n, AEStronglyMeasurable (f n) volume)
    (hkm : ∀ n, AEStronglyMeasurable (k n) volume) : HasWeakDeriv univ (e j) g h := by
  refine HasWeakDeriv.of_forall_isCompact_tendsto
    ((hg.locallyIntegrable one_le_two).locallyIntegrableOn _)
    ((hh.locallyIntegrable one_le_two).locallyIntegrableOn _) fun K hK _ => ?_
  exact ⟨f, k, hf, tendsto_lintegral_of_L2 hfm hg.aestronglyMeasurable h1 hK,
    tendsto_lintegral_of_L2 hkm hh.aestronglyMeasurable h2 hK⟩

/-- A smooth function has its classical derivatives as weak derivatives. -/
theorem weakDeriv_smooth {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin 2) :
    HasWeakDeriv univ (e j) f (fun x => fderiv ℝ f x (e j)) :=
  hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    (hf.of_le (m := 1) (by simp)).contDiffOn (e j)

/-- If the derivatives of `f_n` are Cauchy sequences in `L²` and `f_n → W []` in `L²`, they
converge to the weak jet `W` of the limit. -/
theorem HC.tendsto_jet {N M : ℕ} {f : ℕ → Plane → ℂ} {g : Plane → ℂ}
    {W : List (Fin 2) → Plane → ℂ} (hf : HC N f) (hW : IsWeakJet M g W)
    (hg : MemLp g 2 volume)
    (h0 : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 volume) atTop (𝓝 0)) :
    ∀ J : List (Fin 2), J.length ≤ N → J.length ≤ M → MemLp (W J) 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => iterD e J (f n) x - W J x) 2 volume) atTop (𝓝 0) := by
  intro J
  induction J with
  | nil => intro _ _; rw [hW.nil]; exact ⟨hg, h0⟩
  | cons j J ih =>
    intro hN hM
    rw [List.length_cons] at hN hM
    obtain ⟨hJ, hJt⟩ := ih (by omega) (by omega)
    obtain ⟨h, hh, hht⟩ := (hf.l2c (j :: J) hN).exists_limit
    have hsm : ∀ n, ContDiff ℝ ∞ (iterD e J (f n)) := fun n => contDiff_iterD (hf.smooth n) J
    have hd : HasWeakDeriv univ (e j) (W J) h :=
      hasWeakDeriv_of_tendsto (fun n => weakDeriv_smooth (hsm n) j) hJ hh hJt hht
        (fun n => (hsm n).continuous.aestronglyMeasurable)
        (fun n => (((hsm n).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable)
    have hae : h =ᵐ[volume] W (j :: J) := by
      have := hd.ae_unique isOpen_univ (hW.cons j J (by omega))
      rwa [Measure.restrict_univ] at this
    refine ⟨hh.ae_eq hae, hht.congr fun n => eLpNorm_congr_ae ?_⟩
    filter_upwards [hae] with x hx
    rw [hx]

/-! ### The norms `H^m` of the terms -/

/-- `hNorm` is bounded by the bounds of the derivatives. -/
theorem hNorm_le_of {m : ℕ} {g : Plane → ℂ} {B : ℝ≥0∞}
    (h : ∀ J : List (Fin 2), J.length ≤ m → eLpNorm (iterD e J g) 2 volume ≤ B) :
    hNorm m g ≤ (∑ n ∈ Finset.range (m + 1), (2 ^ n : ℕ)) * B := by
  rw [hNorm, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun J _ => h _ ?_).trans_eq (by simp)
  rw [List.length_ofFn]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)

/-- All derivatives of order at most `m` of a sequence in `H^m` are eventually close. -/
theorem HC.eventually_le {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC m f) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ p ≥ n₀, ∀ J : List (Fin 2), J.length ≤ m →
      eLpNorm (iterD e J (fun x => f n x - f p x)) 2 volume ≤ δ := by
  have hev : ∀ k ∈ Finset.range (m + 1), ∀ᶠ q : ℕ × ℕ in atTop, ∀ J : Fin k → Fin 2,
      eLpNorm (fun x => iterD e (List.ofFn J) (f q.1) x - iterD e (List.ofFn J) (f q.2) x) 2
        volume ≤ δ := by
    intro k hk
    refine eventually_all.2 fun J => ?_
    have hJ : (List.ofFn J).length ≤ m := by
      rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    obtain ⟨n₀, hn₀⟩ := (hf.l2c _ hJ).cauchy δ hδ
    exact eventually_atTop.2 ⟨(n₀, n₀), fun q hq => hn₀ _ hq.1 _ hq.2⟩
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((Finset.eventually_all _).2 hev)
  refine ⟨max q₀.1 q₀.2, fun n hn p hp J hJ => ?_⟩
  have h := hq₀ (n, p) ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hp⟩ J.length
    (Finset.mem_range.2 (by omega)) J.get
  rw [List.ofFn_get] at h
  have he : (fun x => f n x - f p x) = fun x => f n x + -f p x := by
    funext x; rw [sub_eq_add_neg]
  have hn' : iterD e J (fun x => -f p x) = fun x => -iterD e J (f p) x := by
    have := iterD_clm_comp e (-ContinuousLinearMap.id ℝ ℂ) (hf.smooth p) J
    simpa using this
  rw [he, iterD_fun_add (f := f n) (g := fun x => -f p x) (hf.smooth n) (hf.smooth p).neg, hn']
  simpa only [← sub_eq_add_neg] using h

/-- A sequence in `H^m` is a Cauchy sequence for `hNorm m`. -/
theorem HC.hNorm_cauchy {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC m f) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∀ p ≥ n₀, hNorm m (fun x => f n x - f p x) ≤ ε := by
  set C : ℝ≥0 := ∑ n ∈ Finset.range (m + 1), (2 ^ n : ℕ) with hC
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_le C hε
  obtain ⟨n₀, hn₀⟩ := hf.eventually_le hδ
  refine ⟨n₀, fun n hn p hp => (hNorm_le_of (hn₀ n hn p hp)).trans ?_⟩
  have h : ((∑ n ∈ Finset.range (m + 1), (2 ^ n : ℕ) : ℕ) : ℝ≥0∞) = (C : ℝ≥0∞) := by
    rw [hC]; push_cast; rfl
  rw [h, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.2 hδε

/-- A sequence in `H^m` is bounded for `hNorm m`. -/
theorem HC.hNorm_bdd {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC m f) :
    ∃ B : ℝ≥0, ∀ n, hNorm m (f n) ≤ B := by
  have h : ∀ (k : ℕ) (J : Fin k → Fin 2), ∃ B : ℝ≥0, k ≤ m →
      ∀ n, eLpNorm (iterD e (List.ofFn J) (f n)) 2 volume ≤ B := fun k J => by
    by_cases hk : k ≤ m
    · obtain ⟨B, hB⟩ := (hf.l2c (List.ofFn J) (by simpa using hk)).bdd
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using h
  refine ⟨∑ k ∈ Finset.range (m + 1), ∑ J, B k J, fun n => ?_⟩
  rw [hNorm, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_le_sum fun J _ => hB k J (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) n

/-! ### Real functions -/

/-- The derivatives of a real function and of its complexification have the same norms. -/
theorem eLpNorm_iterD_ofReal {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (J : List (Fin 2))
    (p : ℝ≥0∞) : eLpNorm (iterD e J fun x => (g x : ℂ)) p volume =
      eLpNorm (iterD e J g) p volume := by
  have h := iterD_clm_comp e Complex.ofRealCLM hg J
  simp only [Complex.ofRealCLM_apply] at h
  rw [h]
  exact SobolevScalar.eLpNorm_complex_ofReal
    (contDiff_iterD hg J).continuous.aestronglyMeasurable p

/-- `hNorm` of a real function and of its complexification agree. -/
theorem hNorm_ofReal {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    hNorm m (fun x => (g x : ℂ)) = hNorm m g :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => eLpNorm_iterD_ofReal hg _ _

/-! ### Mollification of a weak jet -/

/-- `ρ_n ⋆ g`. -/
@[expose] noncomputable def smo (n : ℕ) (g : Plane → ℂ) : Plane → ℂ := mollify (LinEvo.mrho n) g

/-- Mollifications of `L²` functions belong to `H^∞`. -/
theorem hinf_smo (n : ℕ) {g : Plane → ℂ} (hg : MemLp g 2 volume) : Hinf (smo n g) := by
  have h : smo n g = mollify (LinEvo.mrho n) (hg.toLp g) := LinEvo.conv_congr hg.coeFn_toLp.symm
  rw [h]
  exact LinEvo.hinf_conv (LinEvo.kernel_mrho n) _

/-- `ρ_n ⋆ g → g` in `L²`. -/
theorem tendsto_smo {g : Plane → ℂ} (hg : MemLp g 2 volume) :
    Tendsto (fun n => eLpNorm (fun x => smo n g x - g x) 2 volume) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_two_mollify_sub (b := LinEvo.mbump) ?_ hg
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Mollification is linear on `L²`. -/
theorem smo_sub (n : ℕ) {f g : Plane → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x : Plane) : smo n (fun y => f y - g y) x = smo n f x - smo n g x := by
  have hk := LinEvo.kernel_mrho n
  unfold smo mollify
  simp only [smul_sub]
  exact integral_sub (hk.integrable_mul (hf.locallyIntegrable one_le_two) x)
    (hk.integrable_mul (hg.locallyIntegrable one_le_two) x)

/-- Derivatives of mollifications of a weak jet. -/
theorem iterD_smo {N : ℕ} {g : Plane → ℂ} {W : List (Fin 2) → Plane → ℂ} (hW : IsWeakJet N g W)
    (n : ℕ) : ∀ J : List (Fin 2), J.length ≤ N → iterD e J (smo n g) = smo n (W J) := by
  intro J
  induction J with
  | nil => intro _; rw [hW.nil]; rfl
  | cons j J ih =>
    intro hJ
    rw [List.length_cons] at hJ
    funext x
    rw [iterD_cons, ih (by omega)]
    have hk := LinEvo.kernel_mrho n
    exact fderiv_mollify_apply_e hk.smooth hk.compact
      (hasWeakPartial_iff.2 (hW.cons j J (by omega))) x

/-- A function with a weak jet of order `N` in `L²` is the limit of its mollifications in
`H^N`. -/
theorem hc_smo {N : ℕ} {g : Plane → ℂ} {W : List (Fin 2) → Plane → ℂ} (hW : IsWeakJet N g W)
    (hmem : ∀ J : List (Fin 2), J.length ≤ N → MemLp (W J) 2 volume) :
    HC N (fun n => smo n g) := by
  have hg : MemLp g 2 volume := hW.nil ▸ hmem [] (Nat.zero_le _)
  refine ⟨fun n => (hinf_smo n hg).1, fun J hJ => ?_⟩
  simp only [fun n => iterD_smo hW n J hJ]
  exact L2C.of_tendsto (fun n => (hinf_smo n (hmem J hJ)).2 []) (tendsto_smo (hmem J hJ))

/-! ### Products on compact sets -/

/-- Products of sequences which converge in `L²(K)` converge in `L¹(K)`. -/
theorem tendsto_lintegral_mul {F G : ℕ → Plane → ℂ} {f g : Plane → ℂ} {K : Set Plane}
    (hf : MemLp f 2 (volume.restrict K)) (hg : MemLp g 2 (volume.restrict K))
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict K)) (hG : ∀ n, MemLp (G n) 2 (volume.restrict K))
    (h1 : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => G n x - g x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in K, ‖F n x * G n x - f x * g x‖ₑ) atTop (𝓝 0) := by
  have hle : ∀ (u w : Plane → ℂ), AEStronglyMeasurable u (volume.restrict K) →
      AEStronglyMeasurable w (volume.restrict K) → ∫⁻ x in K, ‖u x * w x‖ₑ ≤
        eLpNorm u 2 (volume.restrict K) * eLpNorm w 2 (volume.restrict K) := by
    intro u w hu hw
    have hm : AEStronglyMeasurable (fun x => u x * w x) (volume.restrict K) := hu.mul hw
    rw [← eLpNorm_one_eq_lintegral_eNorm hm]
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hu hw
    exact h
  have hres : ∀ u : Plane → ℂ, eLpNorm u 2 (volume.restrict K) ≤ eLpNorm u 2 volume :=
    fun u => eLpNorm_mono_measure _ Measure.restrict_le_self
  have hGb : ∀ᶠ n in atTop, eLpNorm (G n) 2 (volume.restrict K) ≤
      1 + eLpNorm g 2 (volume.restrict K) := by
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 1 one_pos] with n hn
    have he : G n = (fun x => G n x - g x) + g := by funext x; simp
    conv_lhs => rw [he]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add ((hres _).trans hn) le_rfl)
  have hlim : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume *
      (1 + eLpNorm g 2 (volume.restrict K)) + eLpNorm f 2 (volume.restrict K) *
      eLpNorm (fun x => G n x - g x) 2 volume) atTop (𝓝 0) := by
    have a := ENNReal.Tendsto.mul_const (b := 1 + eLpNorm g 2 (volume.restrict K)) h1
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hg.eLpNorm_ne_top⟩))
    have b := ENNReal.Tendsto.const_mul (a := eLpNorm f 2 (volume.restrict K)) h2
      (Or.inr hf.eLpNorm_ne_top)
    simpa using a.add b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (hGb.mono fun n hn => ?_)
  have hFm := (hF n).aestronglyMeasurable
  have hGm := (hG n).aestronglyMeasurable
  have hfm := hf.aestronglyMeasurable
  have hgm := hg.aestronglyMeasurable
  have he : ∀ x, ‖F n x * G n x - f x * g x‖ₑ ≤
      ‖(F n x - f x) * G n x‖ₑ + ‖f x * (G n x - g x)‖ₑ := fun x => by
    refine le_of_eq_of_le (congrArg _ ?_) (eNorm_add_le _ _)
    ring
  have hm1 : AEStronglyMeasurable (fun x => (F n x - f x) * G n x) (volume.restrict K) :=
    (hFm.sub hfm).mul hGm
  refine (lintegral_mono he).trans ?_
  rw [lintegral_add_left' hm1.eNorm]
  refine add_le_add ((hle _ _ (hFm.sub hfm) hGm).trans (mul_le_mul' (hres _) hn))
    ((hle _ _ hfm (hGm.sub hgm)).trans (mul_le_mul' le_rfl (hres _)))

end Magnetic.FiniteOrder
