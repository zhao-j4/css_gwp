module

public import css_gwp.Magnetic.Heat.Initial
public import css_gwp.Magnetic.Heat.HeatBounds
public import css_gwp.Caloric.GradientSmoothing.Tools

/-!
# Tools for the existence theorem of the covariant heat equation

* `Split K f`: `|f| ≤ h₄ + h₂` with `‖h₄‖₄, ‖h₂‖₂ ≤ K`.
* Minkowski's integral inequality for `[0, ∞]`-valued functions, and the contraction property of
  the positive heat operator.
* Strong continuity of the heat flow at `0` in `L⁴`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

/-! ### Sums of an `L⁴` and an `L²` function -/

/-- `|f| ≤ h₄ + h₂` almost everywhere with `‖h₄‖₄ ≤ K` and `‖h₂‖₂ ≤ K`. -/
@[expose] def Split {E : Type*} [ENorm E] (K : ℝ≥0∞) (f : Plane → E) : Prop :=
  ∃ h4 h2 : Plane → ℝ≥0∞, AEMeasurable h4 volume ∧ AEMeasurable h2 volume ∧
    (∀ᵐ x, ‖f x‖ₑ ≤ h4 x + h2 x) ∧ eLpNorm h4 4 volume ≤ K ∧ eLpNorm h2 2 volume ≤ K

section Split

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {K K' : ℝ≥0∞} {f : Plane → E} {g : Plane → F}

/-- Monotonicity of `Split` in the constant. -/
theorem Split.mono (h : Split K f) (hK : K ≤ K') : Split K' f := by
  obtain ⟨h4, h2, m4, m2, hb, n4, n2⟩ := h
  exact ⟨h4, h2, m4, m2, hb, n4.trans hK, n2.trans hK⟩

/-- `Split` for a function dominated by the sum of two split functions. -/
theorem Split.of_le {u : Plane → G} (hf : Split K f) (hg : Split K' g)
    (h : ∀ᵐ x, ‖u x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ) : Split (K + K') u := by
  obtain ⟨h4, h2, m4, m2, hb, n4, n2⟩ := hf
  obtain ⟨k4, k2, l4, l2, kb, o4, o2⟩ := hg
  refine ⟨h4 + k4, h2 + k2, m4.add l4, m2.add l2, ?_, ?_, ?_⟩
  · filter_upwards [h, hb, kb] with x hx hy hz
    exact (hx.trans (add_le_add hy hz)).trans_eq (by simp only [Pi.add_apply]; ring)
  · exact (eLpNorm_add_le (by norm_num)).trans (add_le_add n4 o4)
  · exact (eLpNorm_add_le one_le_two).trans (add_le_add n2 o2)

/-- `Split` of a sum. -/
theorem Split.add {g : Plane → E} (hf : Split K f) (hg : Split K' g) :
    Split (K + K') fun x => f x + g x :=
  hf.of_le hg (Eventually.of_forall fun _ => eNorm_add_le _ _)

/-- `Split` of a difference. -/
theorem Split.sub {g : Plane → E} (hf : Split K f) (hg : Split K' g) :
    Split (K + K') fun x => f x - g x :=
  hf.of_le hg (Eventually.of_forall fun _ => eNorm_sub_le)

end Split

/-! ### `[0, ∞]`-valued functions -/

/-- The `L^p` norm of a `[0, ∞]`-valued function. -/
theorem eLpNorm_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ≥0∞}
    (hh : AEMeasurable h μ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    eLpNorm h p μ = (∫⁻ x, h x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hh.aestronglyMeasurable]
  simp only [eNorm_eq_self]

/-- `‖e^{tΔ} h‖_p ≤ ‖h‖_p` for nonnegative `h` and `1 ≤ p < ∞`. -/
theorem eLpNorm_heatL_le {t : ℝ} (ht : 0 < t) {h : Plane → ℝ≥0∞} (hh : AEMeasurable h volume)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    eLpNorm (heatL t h) p volume ≤ eLpNorm h p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  rw [eLpNorm_ennreal (aemeasurable_heatL t hh) hp0 hp, eLpNorm_ennreal hh hp0 hp]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine (lintegral_mono fun x => rpow_heatL_le ht hh hr x).trans_eq ?_
  exact lintegral_heatL ht (hh.pow_const _)

/-- **Minkowski's integral inequality** for `[0, ∞]`-valued functions. -/
theorem eLpNorm_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SFinite ν] {G : β → α → ℝ≥0∞}
    (hG : AEMeasurable (Function.uncurry G) (ν.prod μ)) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) :
    eLpNorm (fun x => ∫⁻ r, G r x ∂ν) p μ ≤ ∫⁻ r, eLpNorm (G r) p μ ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set q := p.toReal with hq
  have hq1 : 1 < q := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hq0 : 0 < q := one_pos.trans hq1
  set F : α → ℝ≥0∞ := fun x => ∫⁻ r, G r x ∂ν with hF
  have hswap : AEMeasurable (Function.uncurry fun x r => G r x) (μ.prod ν) := hG.prod_swap
  have hFm : AEMeasurable F μ := hswap.lintegral_prod_right'
  have hGm : ∀ᵐ r ∂ν, AEMeasurable (G r) μ := hG.aestronglyMeasurable.prodMk_left.mono
    fun r hr => hr.aemeasurable
  set I := ∫⁻ r, eLpNorm (G r) p μ ∂ν with hI
  rw [eLpNorm_ennreal hFm hp0 hp, ← hq]
  have hc : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq1
  -- truncations
  set w : ℕ → α → ℝ≥0∞ := fun n => (spanningSets μ n).indicator fun x => min (F x) n with hw
  have hwm : ∀ n, AEMeasurable (w n) μ := fun n =>
    (hFm.min aemeasurable_const).indicator (measurableSet_spanningSets μ n)
  have hwF : ∀ n x, w n x ≤ F x := fun n x =>
    indicator_le (fun y _ => min_le_left _ _) x
  have hfin : ∀ n, (∫⁻ x, w n x ^ q ∂μ) ≠ ⊤ := by
    intro n
    have h1 : ∀ x, w n x ^ q ≤ (spanningSets μ n).indicator (fun _ => (n : ℝ≥0∞) ^ q) x := by
      intro x
      by_cases hx : x ∈ spanningSets μ n
      · simp only [hw, indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hq0.le
      · simp only [hw, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq0, le_refl]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
    rw [lintegral_indicator_const (measurableSet_spanningSets μ n)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp))
      (measure_spanningSets_lt_top μ n).ne
  have key : ∀ n, (∫⁻ x, w n x ^ q ∂μ) ^ (1 / q) ≤ I := by
    intro n
    set J := ∫⁻ x, w n x ^ q ∂μ with hJ
    have h1 : J ≤ J ^ (1 / q.conjExponent) * I := by
      have hpow : ∀ x, w n x ^ q ≤ ∫⁻ r, w n x ^ (q - 1) * G r x ∂ν := by
        intro x
        have e : w n x ^ q = w n x ^ (q - 1) * w n x := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
        have htop : w n x ^ (q - 1) ≠ ⊤ := by
          refine ENNReal.rpow_ne_top_of_nonneg (by linarith) ?_
          refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ?_
          exact indicator_le (fun y _ => min_le_right _ _) x
        rw [e, lintegral_const_mul' _ _ htop]
        exact mul_le_mul_right (hwF n x) _
      have hwG : AEMeasurable (Function.uncurry fun x r => w n x ^ (q - 1) * G r x) (μ.prod ν) :=
        ((hwm n).pow_const _).comp_fst.mul hswap
      calc J ≤ ∫⁻ x, ∫⁻ r, w n x ^ (q - 1) * G r x ∂ν ∂μ := lintegral_mono hpow
        _ = ∫⁻ r, ∫⁻ x, w n x ^ (q - 1) * G r x ∂μ ∂ν := lintegral_lintegral_swap hwG
        _ ≤ ∫⁻ r, J ^ (1 / q.conjExponent) * eLpNorm (G r) p μ ∂ν := by
          refine lintegral_mono_ae (hGm.mono fun r hr => ?_)
          refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc.symm ((hwm n).pow_const _) hr).trans_eq ?_
          rw [eLpNorm_ennreal hr hp0 hp, ← hq]
          congr 2
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.rpow_mul, hc.sub_one_mul_conj]
        _ = J ^ (1 / q.conjExponent) * I := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
            (div_nonneg zero_le_one hc.symm.nonneg) (hfin n))]
    rcases eq_or_ne J 0 with hJ0 | hJ0
    · rw [hJ0, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    have hJt : J ≠ ⊤ := hfin n
    have hsplit : J = J ^ (1 / q.conjExponent) * J ^ (1 / q) := by
      rw [← ENNReal.rpow_add _ _ hJ0 hJt]
      have : 1 / q.conjExponent + 1 / q = 1 := by
        have := hc.inv_add_inv_eq_one
        rw [one_div, one_div, add_comm]
        exact this
      rw [this, ENNReal.rpow_one]
    have hc0 : J ^ (1 / q.conjExponent) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hJ0) hJt).ne'
    have hct : J ^ (1 / q.conjExponent) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hc.symm.nonneg) hJt
    refine (ENNReal.mul_le_mul_iff_right hc0 hct).1 ?_
    rw [← hsplit]
    exact h1
  have hmono : ∀ x, Monotone fun n => w n x ^ q := by
    intro x m n hmn
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    by_cases hx : x ∈ spanningSets μ m
    · have hx' := monotone_spanningSets μ hmn hx
      simp only [hw, indicator_of_mem hx, indicator_of_mem hx']
      exact min_le_min_left _ (Nat.cast_le.2 hmn)
    · simp only [hw, indicator_of_notMem hx, zero_le]
  have hsup : ∀ x, ⨆ n, w n x ^ q = F x ^ q := by
    intro x
    have h1 : Tendsto (fun n : ℕ => min (F x) (n : ℝ≥0∞)) atTop (𝓝 (F x)) := by
      have := (tendsto_const_nhds (x := F x) (f := atTop)).min ENNReal.tendsto_nat_nhds_top
      rwa [min_top_right] at this
    have h2 : Tendsto (fun n => w n x) atTop (𝓝 (F x)) := by
      refine h1.congr' ?_
      have hx : x ∈ ⋃ i, spanningSets μ i := by rw [iUnion_spanningSets]; trivial
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop m] with n hn
      simp only [hw, indicator_of_mem (monotone_spanningSets μ hn hm)]
    exact iSup_eq_of_tendsto (hmono x) (h2.ennrpow_const q)
  have hlim : ∫⁻ x, F x ^ q ∂μ = ⨆ n, ∫⁻ x, w n x ^ q ∂μ := by
    simp only [← hsup]
    exact lintegral_iSup' (fun n => (hwm n).pow_const _) (Eventually.of_forall hmono)
  have h3 : ∫⁻ x, F x ^ q ∂μ ≤ I ^ q := by
    rw [hlim]
    refine iSup_le fun n => ?_
    have := ENNReal.rpow_le_rpow (key n) hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at this
  refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-! ### Interpolation and strong continuity in `L⁴` -/

/-- A uniformly bounded family which tends to `0` in `L^q`, `q ≤ 4`, tends to `0` in `L⁴`. -/
theorem tendsto_eLpNorm_four_of_bound {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} {h : ι → α → ℂ} {M : ℝ≥0∞} (hM : M ≠ ⊤) {q : ℕ} (hq : q ≤ 4)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (h i) μ) (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖h i x‖ₑ ≤ M)
    (ht : Tendsto (fun i => ∫⁻ x, ‖h i x‖ₑ ^ q ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (h i) 4 μ) l (𝓝 0) := by
  have h1 : Tendsto (fun i => (M ^ (4 - q) * ∫⁻ x, ‖h i x‖ₑ ^ q ∂μ) ^ (1 / 4 : ℝ)) l (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := M ^ (4 - q)) ht (Or.inr (ENNReal.pow_ne_top hM))
    rw [mul_zero] at h2
    have h3 := h2.ennrpow_const (1 / 4 : ℝ)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm, hb] with i him hib
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) him, ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hM)]
  refine lintegral_mono_ae (hib.mono fun x hx => ?_)
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  conv_lhs => rw [show 4 = (4 - q) + q by omega, pow_add]
  exact mul_le_mul_left (pow_le_pow_left₀ zero_le hx _) _

/-- **Strong continuity of the heat flow at `0` in `L⁴`**. -/
theorem tendsto_eLpNorm_heat_sub_four {f : Plane → ℂ} (hf : MemLp f 4 volume) :
    Tendsto (fun s : ℝ => eLpNorm (heat s f - f) 4 volume) (𝓝[>] 0) (𝓝 0) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hcc : ∀ g : Plane → ℂ, Continuous g → HasCompactSupport g →
      Tendsto (fun s : ℝ => eLpNorm (heat s g - g) 4 volume) (𝓝[>] 0) (𝓝 0) := by
    intro g hg hgc
    obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
    have hg2 : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
    have htop : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
    have hGm : ∀ s : ℝ, 0 < s → AEStronglyMeasurable (heat s g - g) volume := fun s hs =>
      (continuous_heat (heatAdm_of_memLp one_le_two hg2) hs).aestronglyMeasurable.sub
        hg2.aestronglyMeasurable
    refine tendsto_eLpNorm_four_of_bound (M := ENNReal.ofReal M + ENNReal.ofReal M)
      (by simp) (q := 2) (by norm_num)
      (eventually_nhdsWithin_of_forall fun s hs => hGm s hs)
      (eventually_nhdsWithin_of_forall fun s hs => Eventually.of_forall fun x => ?_) ?_
    · have hb : ∀ᵐ y, ‖g y‖ₑ ≤ ENNReal.ofReal M := Eventually.of_forall fun y => by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM y)
      refine eNorm_sub_le.trans (add_le_add ?_ ?_)
      · exact (enorm_heat_le s (le_of_lt hs) g x).trans (heatL_le_of_ae_le hs hb x)
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
    · have h2 := (tendsto_eLpNorm_heat_sub hg2).ennrpow_const (2 : ℝ)
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
      refine h2.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hGm s hs),
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
      norm_num
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨g, hgc, hfg, hg, hg4⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top h3
  have h := ENNReal.tendsto_nhds_zero.1 (hcc g hg hgc) (ε / 3) (pos_iff_ne_zero.2 h3)
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs0
  have hfgm : MemLp (f - g) 4 volume := hf.sub hg4
  have hadm : HeatAdm f := heatAdm_of_memLp h14 hf
  have hadmg : HeatAdm g := heatAdm_of_memLp h14 hg4
  have hsplit : heat s f - f = heat s (f - g) + ((heat s g - g) + (g - f)) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, heat_sub hadm hadmg hs0]
    ring
  calc eLpNorm (heat s f - f) 4 volume
      ≤ eLpNorm (heat s (f - g)) 4 volume +
          (eLpNorm (heat s g - g) 4 volume + eLpNorm (g - f) 4 volume) := by
        rw [hsplit]
        exact (eLpNorm_add_le h14).trans (add_le_add le_rfl (eLpNorm_add_le h14))
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine add_le_add ((eLpNorm_heat_le_self (F := ℂ) hfgm.aestronglyMeasurable hs0
          h14).trans hfg) (add_le_add hs ?_)
        rwa [eLpNorm_sub_comm]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end Magnetic.Existence
