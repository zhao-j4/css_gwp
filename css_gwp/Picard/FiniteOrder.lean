module

public import css_gwp.Picard.FiniteOrder.Jet
public import css_gwp.Picard.FiniteOrder.Bound
public import css_gwp.Picard.ApproxData
import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Magnetic.Covariant.IterD

/-!
# Limits of smooth solutions (Appendix C, proof of Theorem C.1)

`isAffineSolution_of_limit`: smooth affine solutions of (CSS-DT) which are bounded in `H^N`,
`N ≥ 6`, and Cauchy in `L²`, uniformly in `t`, and whose data converge in `L²` to `X`, converge to a
solution in `𝔖^N([0, T])` with data `X`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-! ### The limit is a solution in `𝔖^N` -/

/-- A bound on the slab for a function of `x` gives the constant sequence in `SC`. -/
private theorem sc_background {T : ℝ} {g : Plane → ℂ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ J : List (Fin 2), ∃ B : ℝ≥0, ∀ x, ‖iterD e J g x‖ₑ ≤ B) (m : ℕ) :
    SC T m fun _ z => g z.2 := by
  have hs : ContDiffOn ℝ ∞ (fun z : HPlane => g z.2) (slab T) :=
    (hg.comp contDiff_snd).contDiffOn
  refine SC.of_words fun J _ => ?_
  have he : ∀ z ∈ slab T, iterD ex J (fun w : HPlane => g w.2) z = iterD e J g z.2 := by
    rintro ⟨t, x⟩ hz
    exact (congrFun (iterD_slice_slab hs hz.1 J) x).symm
  obtain ⟨B, hB⟩ := hb J
  refine ⟨fun _ => contDiffOn_iterD (isOpen_slab_picard T) hs ex J, ⟨B, fun _ z hz => ?_⟩,
    Metric.uniformCauchySeqOn_iff.2 fun ε hε => ⟨0, fun _ _ _ _ _ _ => by simpa using hε⟩⟩
  have h := hB z.2
  rw [← he z hz] at h
  exact_mod_cast h

/-- The background plus a uniformly convergent sequence: `φ_n = φ̊ + u_n` lies in `SC`. -/
private theorem sc_add_background {T : ℝ} {g : Plane → ℂ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ J : List (Fin 2), ∃ B : ℝ≥0, ∀ x, ‖iterD e J g x‖ₑ ≤ B) {m : ℕ}
    {f u : ℕ → HPlane → ℂ} (hu : SC T m u) (he : ∀ n z, u n z = f n z - g z.2) : SC T m f := by
  refine (hu.add (sc_background hg hb m)).congr fun n z _ => ?_
  simp only [he, sub_add_cancel]

/-- All derivatives of the background field are bounded. -/
private theorem bound_iterD_background {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    (J : List (Fin 2)) : ∃ B : ℝ≥0, ∀ x, ‖iterD e J X₀.φ x‖ₑ ≤ B := by
  have h1 : eLpNorm (iterD e J X₀.φ) ⊤ volume ≤ gradNorm J.length ⊤ X₀.φ := by
    have h2 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
      eLpNorm (iterD e (List.ofFn K) X₀.φ) ⊤ volume) (fun _ _ => zero_le)
      (Finset.mem_univ J.get)
    simp only [List.ofFn_get] at h2
    exact h2
  exact bound_of_top (contDiff_iterD hX₀.smooth_φ J).continuous
    (h1.trans_lt (hX₀.gradNorm_φ _)).ne

/-- A sequence of `H^∞` slices which is Cauchy in `L²`, uniformly in `t`, converges in `L²` to
its pointwise limit. -/
private theorem tendsto_eLpNorm_slice {T : ℝ} {f : ℕ → HPlane → ℂ} {w : Plane → ℂ} {t : ℝ}
    (ht : t ∈ Ioo 0 T) (hf : ∀ n, Hinf fun x => f n (t, x))
    (hpt : ∀ x, Tendsto (fun n => f n (t, x)) atTop (𝓝 (w x)))
    (hc : ∀ (ε : ℝ≥0), 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => f n (t, x) - f m (t, x)) 2 volume ≤ ε) :
    MemLp w 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => f n (t, x) - w x) 2 volume) atTop (𝓝 0) := by
  have hL : L2C fun n x => f n (t, x) :=
    ⟨fun n => (hf n).2 [], fun ε hε => by
      obtain ⟨n₀, hn₀⟩ := hc ε hε
      exact ⟨n₀, fun n hn m hm => hn₀ n hn m hm t ht⟩⟩
  obtain ⟨h, hh, hht⟩ := hL.exists_limit
  have hae : h =ᵐ[volume] w := by
    obtain ⟨s, hs, h1⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2)
      (f := fun n x => f n (t, x)) (g := h) two_ne_zero hht).exists_seq_tendsto_ae
    filter_upwards [h1] with x hx
    exact tendsto_nhds_unique hx ((hpt x).comp hs.tendsto_atTop)
  refine ⟨hh.ae_eq hae, hht.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [hae] with x hx
  rw [hx]

/-- The initial data are attained by the limit: if `f_n → w` in `L²` at every `t ∈ (0, T)`, the
`f_n` are Cauchy uniformly in `t`, and their data `g_n = f_n(0)` converge to `g'`, then
`w(t) → g'` in `L²` as `t → 0`. -/
private theorem tendsto_initial_of_limit {T : ℝ} (hT : 0 < T) {f : ℕ → HPlane → ℂ}
    {w : ℝ → Plane → ℂ} {g : ℕ → Plane → ℂ} {g' : Plane → ℂ}
    (hf : ∀ n, HinfPath T (f n)) (h0 : ∀ n x, f n (0, x) = g n x)
    (hw : ∀ t ∈ Ioo 0 T, Tendsto (fun n => eLpNorm (fun x => f n (t, x) - w t x) 2 volume)
      atTop (𝓝 0))
    (hc : ∀ (ε : ℝ≥0), 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => f n (t, x) - f m (t, x)) 2 volume ≤ ε)
    (hg : Tendsto (fun n => eLpNorm (fun x => g n x - g' x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => w t x - g' x) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (ENNReal.div_pos hε.ne' (ENNReal.ofNat_ne_top (n := 3)))
  have hδ0 : 0 < δ := by simpa using hδ
  obtain ⟨n₀, hn₀⟩ := hc δ hδ0
  obtain ⟨n, hn1, hn2⟩ := ((ENNReal.tendsto_nhds_zero.1 hg δ hδ).and
    (eventually_ge_atTop n₀)).exists
  obtain ⟨M', hM'⟩ := (hf n).eLpNorm_sub_le hT
  -- `f_n` is Lipschitz in time with values in `L²`
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), (M' : ℝ≥0∞) * ENNReal.ofReal |t - 0| ≤ δ := by
    have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal |t - 0|) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ => ENNReal.ofReal |t - 0| :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using h3.tendsto 0
    have h1 := ENNReal.Tendsto.const_mul (a := (M' : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h1
    exact (ENNReal.tendsto_nhds_zero.1 h1 δ hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, Ioo_mem_nhdsGT hT] with t ht htI
  -- the three terms `w - f_n`, `f_n - g_n`, `g_n - g'`
  have hA : eLpNorm (fun x => f n (t, x) - w t x) 2 volume ≤ δ := by
    have h1 : ∀ᶠ m in atTop, eLpNorm (fun x => f n (t, x) - w t x) 2 volume ≤
        δ + eLpNorm (fun x => f m (t, x) - w t x) 2 volume := by
      filter_upwards [eventually_ge_atTop n₀] with m hm
      have h2 : (fun x => f n (t, x) - w t x) =
          (fun x => f n (t, x) - f m (t, x)) + fun x => f m (t, x) - w t x := by
        funext x; simp
      rw [h2]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add (hn₀ n hn2 m hm t htI) le_rfl)
    have h3 := (tendsto_const_nhds (x := (δ : ℝ≥0∞))).add (hw t htI)
    rw [add_zero] at h3
    exact ge_of_tendsto h3 h1
  have hA' : eLpNorm (fun x => w t x - f n (t, x)) 2 volume ≤ δ := by
    have h2 : (fun x => w t x - f n (t, x)) = -fun x => f n (t, x) - w t x := by
      funext x; simp
    rwa [h2, eLpNorm_neg]
  have hB : eLpNorm (fun x => f n (t, x) - g n x) 2 volume ≤ δ := by
    have h1 := hM' 0 (left_mem_Icc.2 hT.le) t (Ioo_subset_Icc_self htI)
    simp only [h0] at h1
    exact h1.trans ht
  have h1 : (fun x => w t x - g' x) = ((fun x => w t x - f n (t, x)) +
      fun x => f n (t, x) - g n x) + fun x => g n x - g' x := by
    funext x; simp
  rw [h1]
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add (eLpNorm_add_le one_le_two) le_rfl).trans ?_
  refine (add_le_add (add_le_add hA' hB) hn1).trans ?_
  refine (add_le_add (add_le_add hδε.le hδε.le) hδε.le).trans_eq ?_
  rw [ENNReal.add_thirds]

/-- The initial data of the potential: the previous lemma applied to the differences with the
background `c`, for real valued functions. -/
private theorem tendsto_initial_real {T : ℝ} (hT : 0 < T) {a : ℕ → HPlane → ℝ} {b : HPlane → ℝ}
    {aI : ℕ → Plane → ℝ} {aX c : Plane → ℝ}
    (hp : ∀ n, HinfPath T fun z => ((a n z - c z.2 : ℝ) : ℂ)) (h0 : ∀ n x, a n (0, x) = aI n x)
    (hw : ∀ t ∈ Ioo 0 T, Tendsto (fun n => eLpNorm (fun x =>
      ((a n (t, x) - c x : ℝ) : ℂ) - ((b (t, x) - c x : ℝ) : ℂ)) 2 volume) atTop (𝓝 0))
    (hc : ∀ (ε : ℝ≥0), 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => ((a n (t, x) - c x : ℝ) : ℂ) - ((a m (t, x) - c x : ℝ) : ℂ)) 2
        volume ≤ ε)
    (hI : ∀ n, AEStronglyMeasurable (fun x => aI n x - aX x) volume)
    (hIX : Tendsto (fun n => eLpNorm (fun x => aI n x - aX x) 2 volume) atTop (𝓝 0))
    (hb : ∀ t ∈ Ioo 0 T, AEStronglyMeasurable (fun x => b (t, x) - aX x) volume) :
    Tendsto (fun t => eLpNorm (fun x => b (t, x) - aX x) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_initial_of_limit hT
    (w := fun t x => ((b (t, x) - c x : ℝ) : ℂ))
    (g := fun n x => ((aI n x - c x : ℝ) : ℂ)) (g' := fun x => ((aX x - c x : ℝ) : ℂ)) hp
    (fun n x => by simp only [h0]) hw hc (hIX.congr fun n => by
      have h1 : (fun x => ((aI n x - c x : ℝ) : ℂ) - ((aX x - c x : ℝ) : ℂ)) =
          fun x => ((aI n x - aX x : ℝ) : ℂ) := by
        funext x; push_cast; ring
      rw [h1, SobolevScalar.eLpNorm_complex_ofReal (hI n)])
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have h1 : (fun x => ((b (t, x) - c x : ℝ) : ℂ) - ((aX x - c x : ℝ) : ℂ)) =
      fun x => ((b (t, x) - aX x : ℝ) : ℂ) := by
    funext x; push_cast; ring
  rw [h1, SobolevScalar.eLpNorm_complex_ofReal (hb t ht)]

/-- A real valued `L²` limit of functions bounded in `H^N` has a weak jet with the same bound. -/
private theorem exists_weakJet_real_of_limit {N : ℕ} {f : ℕ → Plane → ℂ} {w : Plane → ℝ}
    (B : ℝ≥0) (hf : ∀ n, Hinf (f n))
    (hB : ∀ n (J : List (Fin 2)), J.length ≤ N → eLpNorm (iterD e J (f n)) 2 volume ≤ B)
    (hw : MemLp (fun x => (w x : ℂ)) 2 volume)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - (w x : ℂ)) 2 volume) atTop (𝓝 0)) :
    ∃ V : List (Fin 2) → Plane → ℝ, IsWeakJet N w V ∧
      sobNorm V N ≤ (∑ n ∈ Finset.range (N + 1), (2 ^ n : ℕ)) * (B : ℝ≥0∞) := by
  obtain ⟨V, hV, hVn⟩ := exists_weakJet_of_limit B hf hB hw hlim
  refine ⟨fun J x => Complex.reCLM (V J x),
    ⟨?_, fun j J hJ => (hV.cons j J hJ).clm_comp _⟩, ?_⟩
  · funext x
    rw [hV.nil]
    simp
  refine le_trans (Finset.sum_le_sum fun n hn' => Finset.sum_le_sum fun J _ => ?_) hVn
  have hm : AEStronglyMeasurable (V (List.ofFn J)) volume := by
    have hJ : (List.ofFn J).length ≤ N := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn')
    rcases eq_or_ne (List.ofFn J) [] with h0 | h0
    · rw [h0, hV.nil]
      exact hw.aestronglyMeasurable
    · obtain ⟨j, L, hL⟩ := List.exists_cons_of_ne_nil h0
      rw [hL] at hJ ⊢
      have := (hV.cons j L (by simpa using hJ)).2.1.aestronglyMeasurable
      rwa [Measure.restrict_univ] at this
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := 1)
    (Complex.reCLM.continuous.comp_aestronglyMeasurable hm)
    (Eventually.of_forall fun x => ?_) 2).trans (by rw [ENNReal.coe_one, one_mul])
  rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

/-- The differences `a_n - å` of the potentials are Cauchy in `L²`, uniformly in `t`. -/
private theorem cauchy_potential_sub {T : ℝ} {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    {a : ℕ → Pot} {φ : ℕ → HPlane → ℂ} (hpath : ∀ n, IsAffinePath T X₀ (a n) (φ n))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      ∑ k, eLpNorm (fun x => (a n).at t k x - (a m).at t k x) 2 volume +
        eLpNorm (fun x => sl (φ n) t x - sl (φ m) t x) 2 volume ≤ ε)
    (k : Fin 2) (ε : ℝ≥0) (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => ((a n k (t, x) - X₀.a k x : ℝ) : ℂ) -
        ((a m k (t, x) - X₀.a k x : ℝ) : ℂ)) 2 volume ≤ ε := by
  obtain ⟨n₀, hn₀⟩ := hcauchy ε hε
  refine ⟨n₀, fun n hn m hm t ht => ?_⟩
  have h1 : (fun x => ((a n k (t, x) - X₀.a k x : ℝ) : ℂ) -
      ((a m k (t, x) - X₀.a k x : ℝ) : ℂ)) =
      fun x => (((a n).at t k x - (a m).at t k x : ℝ) : ℂ) := by
    funext x
    simp only [Pot.at]
    push_cast
    ring
  have hc : ∀ n, Continuous ((a n).at t k) := fun n => by
    have h := ((((hpath n).a k).slice (lt_trans ht.1 ht.2) t
      (Ioo_subset_Icc_self ht)).1.continuous).add (hX₀.smooth_a k).continuous
    exact h.congr fun x => by simp [Pot.at]
  rw [h1, SobolevScalar.eLpNorm_complex_ofReal (u := fun x => (a n).at t k x - (a m).at t k x)
    ((hc n).sub (hc m)).aestronglyMeasurable 2]
  refine le_trans ?_ (hn₀ n hn m hm t ht)
  exact le_trans (Finset.single_le_sum (f := fun k =>
    eLpNorm (fun x => (a n).at t k x - (a m).at t k x) 2 volume) (fun _ _ => zero_le)
    (Finset.mem_univ k)) le_self_add

/-- Smooth affine solutions of (CSS-DT) which are bounded in `H^N`, `N ≥ 6`, and Cauchy in `L²`,
uniformly in `t`, and whose data converge in `L²`, converge to a solution in `𝔖^N([0, T])`. -/
theorem isAffineSolution_of_limit {N : ℕ} (hN : 6 ≤ N) {lam T : ℝ} (hT : 0 < T)
    {X₀ X : FEConfig} (hX₀ : IsBackground X₀) {aI : ℕ → Fin 2 → Plane → ℝ} {φI : ℕ → Plane → ℂ}
    {a : ℕ → Pot} {φ : ℕ → HPlane → ℂ} (hpath : ∀ n, IsAffinePath T X₀ (a n) (φ n))
    (heq : ∀ n, ∀ z ∈ slab T, SolvesCSSDT lam (a n) (φ n) z)
    (hinit_a : ∀ n k x, a n k (0, x) = aI n k x) (hinit_φ : ∀ n x, φ n (0, x) = φI n x)
    (M : ℝ≥0) (hM : ∀ n, ∀ t ∈ Icc 0 T, ∑ k, hNorm N (fun x => (a n).at t k x - X₀.a k x) +
      hNorm N (fun x => sl (φ n) t x - X₀.φ x) ≤ M)
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      ∑ k, eLpNorm (fun x => (a n).at t k x - (a m).at t k x) 2 volume +
        eLpNorm (fun x => sl (φ n) t x - sl (φ m) t x) 2 volume ≤ ε)
    (hX : Tendsto (fun n => ∑ k, eLpNorm (fun x => aI n k x - X.a k x) 2 volume +
      eLpNorm (fun x => φI n x - X.φ x) 2 volume) atTop (𝓝 0)) :
    ∃ (b : Pot) (ψ : HPlane → ℂ), IsAffineSolution N lam T X₀ X b ψ := by
  -- Step 1: the differences with the background are bounded in `H^N` and Cauchy in `L²`
  have hsub : slab T ⊆ Icc (0 : ℝ) T ×ˢ (univ : Set Plane) :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  set v : Fin 2 → ℕ → HPlane → ℂ := fun k n z => ((a n k z - X₀.a k z.2 : ℝ) : ℂ) with hv
  set u : ℕ → HPlane → ℂ := fun n z => φ n z - X₀.φ z.2 with hu
  have hvp : ∀ k n, HinfPath T (v k n) := fun k n => ((hpath n).a k).clm Complex.ofRealCLM
  have hup : ∀ n, HinfPath T (u n) := fun n => (hpath n).φ
  have hvr : ∀ k n, ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ fun x => a n k (t, x) - X₀.a k x :=
    fun k n t ht => (((hpath n).a k).slice hT t ht).1
  have hus : ∀ n, ∀ t ∈ Icc 0 T, Hinf fun x => u n (t, x) := fun n t ht => (hup n).slice hT t ht
  have hvs : ∀ k n, ∀ t ∈ Icc 0 T, Hinf fun x => v k n (t, x) := fun k n t ht =>
    (hvp k n).slice hT t ht
  have hvB : ∀ k n, ∀ t ∈ Icc 0 T, hNorm N (fun x => v k n (t, x)) ≤ M := by
    intro k n t ht
    change hNorm N (fun x => ((a n k (t, x) - X₀.a k x : ℝ) : ℂ)) ≤ M
    rw [hNorm_ofReal (hvr k n t ht)]
    refine le_trans ?_ (hM n t ht)
    exact le_trans (Finset.single_le_sum
      (f := fun k => hNorm N (fun x => (a n).at t k x - X₀.a k x)) (fun _ _ => zero_le)
      (Finset.mem_univ k)) le_self_add
  have huB : ∀ n, ∀ t ∈ Icc 0 T, hNorm N (fun x => u n (t, x)) ≤ M := fun n t ht =>
    le_trans le_add_self (hM n t ht)
  have hun : ∀ n m t, (fun x => u n (t, x) - u m (t, x)) =
      fun x => sl (φ n) t x - sl (φ m) t x := fun n m t => by
    funext x
    exact sub_sub_sub_cancel_right _ _ _
  have hvc : ∀ k (ε : ℝ≥0), 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => v k n (t, x) - v k m (t, x)) 2 volume ≤ ε :=
    cauchy_potential_sub hX₀ hpath hcauchy
  have huc : ∀ (ε : ℝ≥0), 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => u n (t, x) - u m (t, x)) 2 volume ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hcauchy ε hε
    refine ⟨n₀, fun n hn m hm t ht => ?_⟩
    rw [hun]
    exact le_trans le_add_self (hn₀ n hn m hm t ht)
  -- Step 2: uniform convergence of the derivatives, and the limit solution
  have hsv : ∀ k, SC T 4 (v k) := fun k => sc_of_paths hN (hvp k) M
    (fun n t ht => hvB k n t (Ioo_subset_Icc_self ht)) (hvc k)
  have hsu : SC T 4 u := sc_of_paths hN hup M
    (fun n t ht => huB n t (Ioo_subset_Icc_self ht)) huc
  have hA : ∀ k, SC T 4 fun n z => (a n k z : ℂ) := by
    intro k
    refine sc_add_background (g := fun x => (X₀.a k x : ℂ))
      (Complex.ofRealCLM.contDiff.comp (hX₀.smooth_a k))
      (bound_of_gradNorm (hX₀.smooth_a k) (fun n => hX₀.gradNorm_a.1 n k)) (hsv k) fun n z => ?_
    simp only [hv, Complex.ofReal_sub]
  have hP : SC T 4 φ :=
    sc_add_background hX₀.smooth_φ (bound_iterD_background hX₀) hsu fun _ _ => rfl
  have hsm : ∀ n k, ContDiffOn ℝ ∞ (a n k) (slab T) := fun n k => by
    have h := (((hpath n).a k).1.mono hsub).add
      ((hX₀.smooth_a k).comp contDiff_snd).contDiffOn
    exact h.congr fun z _ => by simp
  have hsmφ : ∀ n, ContDiffOn ℝ ∞ (φ n) (slab T) := fun n => by
    have h := ((hpath n).φ.1.mono hsub).add (hX₀.smooth_φ.comp contDiff_snd).contDiffOn
    exact h.congr fun z _ => by simp
  obtain ⟨b, ψ, hbs, hψs, hsol, hlim⟩ := exists_limit_solution hsm hsmφ heq hA hP
  -- Step 3: convergence of the time slices to those of the limit, pointwise and in `L²`
  have hva : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x, Tendsto (fun n => v k n (t, x)) atTop
      (𝓝 ((b k (t, x) - X₀.a k x : ℝ) : ℂ)) := by
    intro k t ht x
    have h := ((hlim (t, x) ⟨ht, mem_univ x⟩).1 k).sub_const (X₀.a k x : ℂ)
    rw [← Complex.ofReal_sub] at h
    exact h.congr fun n => by simp only [hv, Complex.ofReal_sub]
  have hua : ∀ t ∈ Ioo 0 T, ∀ x, Tendsto (fun n => u n (t, x)) atTop
      (𝓝 (ψ (t, x) - X₀.φ x)) := fun t ht x =>
    ((hlim (t, x) ⟨ht, mem_univ x⟩).2).sub_const _
  have hXa : ∀ k, Tendsto (fun n => eLpNorm (fun x => aI n k x - X.a k x) 2 volume) atTop
      (𝓝 0) := fun k =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX (fun _ => zero_le)
      fun n => le_trans (Finset.single_le_sum
        (f := fun k => eLpNorm (fun x => aI n k x - X.a k x) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ k)) le_self_add
  have hXφ : Tendsto (fun n => eLpNorm (fun x => φI n x - X.φ x) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX (fun _ => zero_le)
      fun _ => le_add_self
  have hVlim := fun k t (ht : t ∈ Ioo 0 T) => tendsto_eLpNorm_slice (f := v k) ht
    (fun n => hvs k n t (Ioo_subset_Icc_self ht)) (hva k t ht) (hvc k)
  have hUlim := fun t (ht : t ∈ Ioo 0 T) => tendsto_eLpNorm_slice (f := u) ht
    (fun n => hus n t (Ioo_subset_Icc_self ht)) (hua t ht) huc
  set c : ℝ≥0∞ := (∑ n ∈ Finset.range (N + 1), (2 ^ n : ℕ)) * (M : ℝ≥0∞) with hc
  have hcfin : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  refine ⟨b, ψ, ⟨hbs, hψs, hsol, fun k => ?_, ?_, ⟨c, hcfin, fun t ht => ⟨fun k => ?_, ?_⟩⟩⟩⟩
  -- Step 4: the data of the potential
  · have haI : ∀ n, Continuous (aI n k) := fun n => by
      have h := (hvr k n 0 (left_mem_Icc.2 hT.le)).continuous.add (hX₀.smooth_a k).continuous
      exact h.congr fun x => by simp [hinit_a]
    refine tendsto_initial_real hT (c := X₀.a k) (hvp k) (fun n => hinit_a n k)
      (fun t ht => (hVlim k t ht).2) (hvc k)
      (fun n => (haI n).aestronglyMeasurable.sub (X.memLp_a k).aestronglyMeasurable) (hXa k)
      fun t ht => ?_
    have h1 : Continuous fun x => b k (t, x) :=
      (hbs k).continuousOn.comp_continuous (by fun_prop) fun x => ⟨ht, mem_univ x⟩
    exact h1.aestronglyMeasurable.sub (X.memLp_a k).aestronglyMeasurable
  -- Step 5: the data of the scalar field
  · have h' := tendsto_initial_of_limit hT (w := fun t x => ψ (t, x) - X₀.φ x)
      (g := fun n x => φI n x - X₀.φ x) (g' := fun x => X.φ x - X₀.φ x) hup
      (fun n x => by simp only [hu, hinit_φ]) (fun t ht => (hUlim t ht).2) huc
      (hXφ.congr fun n => by
        congr 1
        funext x
        exact (sub_sub_sub_cancel_right _ _ _).symm)
    refine h'.congr fun t => ?_
    congr 1
    funext x
    exact sub_sub_sub_cancel_right _ _ _
  -- Step 6: the bounds in `H^N`
  · exact exists_weakJet_real_of_limit M (fun n => hvs k n t (Ioo_subset_Icc_self ht))
      (fun n J hJ => (le_hNorm J hJ).trans (hvB k n t (Ioo_subset_Icc_self ht)))
      (hVlim k t ht).1 (hVlim k t ht).2
  · exact exists_weakJet_of_limit M (fun n => hus n t (Ioo_subset_Icc_self ht))
      (fun n J hJ => (le_hNorm J hJ).trans (huB n t (Ioo_subset_Icc_self ht)))
      (hUlim t ht).1 (hUlim t ht).2

end Magnetic.FiniteOrder
