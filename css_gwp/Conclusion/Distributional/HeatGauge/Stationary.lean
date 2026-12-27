module

public import css_gwp.Conclusion.Distributional.HeatGauge.Jet
import css_gwp.Magnetic.Analysis.SobolevH1
import css_gwp.Magnetic.Analysis.WeakPartial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The heat equation for the gauge function: the stationary part of the source

For `v ∈ L²` the integral `∫₀^t e^{rΔ}v dr` is continuous in `t` with values in `H²`, and its
Laplacian is `e^{tΔ}v - v`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public section

namespace Magnetic.HeatGaugeAux

/-! ### Jets -/

/-- The words of length at most two. -/
abbrev Idx := Unit ⊕ Fin 2 ⊕ Fin 2 × Fin 2

def word : Idx → List (Fin 2) :=
  Sum.elim (fun _ => []) (Sum.elim (fun k => [k]) fun p => [p.1, p.2])

abbrev i0 : Idx := .inl ()
abbrev i1 (k : Fin 2) : Idx := .inr (.inl k)
abbrev i2 (j k : Fin 2) : Idx := .inr (.inr (j, k))

noncomputable abbrev W := Idx → L2

/-- `v ↦ (∂_J e^{τΔ} v)_{|J| ≤ 2}`. -/
noncomputable def jet (τ : ℝ) : L2 →L[ℝ] W :=
  ContinuousLinearMap.pi fun i => op (word i) τ

/-- The Laplacian of a jet. -/
noncomputable def lapJet : W →L[ℝ] L2 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => L2) (i2 0 0)
    + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => L2) (i2 1 1)

lemma lapJet_apply (w : W) : lapJet w = w (i2 0 0) + w (i2 1 1) := rfl

lemma lapJet_jet (τ : ℝ) (v : L2) : lapJet (jet τ v) = lapOp τ v := (lapOp_apply τ v).symm

lemma continuousOn_jet :
    ContinuousOn (fun p : ℝ × L2 => jet p.1 p.2) (Ioi 0 ×ˢ univ) :=
  continuousOn_pi.2 fun i => continuousOn_op (word i)

lemma continuousOn_jet_left (v : L2) : ContinuousOn (fun τ => jet τ v) (Ioi 0) :=
  ContinuousOn.comp (g := fun p : ℝ × L2 => jet p.1 p.2) (f := fun τ => (τ, v)) continuousOn_jet
    (continuous_id.prodMk continuous_const).continuousOn fun _ hτ => ⟨hτ, mem_univ _⟩

/-! ### Compatible jets -/

/-- The entries of the jet are the weak derivatives of each other. -/
def Compat (w : W) : Prop :=
  (∀ k : Fin 2, HasWeakDeriv univ (e k) (w i0) (w (i1 k))) ∧
    ∀ j k : Fin 2, HasWeakDeriv univ (e j) (w (i1 k)) (w (i2 j k))

lemma weak_iff (v : Plane) (a b : L2) :
    HasWeakDeriv univ v a b ↔ ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ (h1 : MemLp (fun x => fderiv ℝ ψ x v) 2 volume) (h2 : MemLp ψ 2 volume),
        inner ℝ (h1.toLp _) a + inner ℝ (h2.toLp _) b = 0 := by
  have key : ∀ (φ : Plane → ℝ) (hφ : MemLp φ 2 volume) (c : L2),
      inner ℝ (hφ.toLp φ) c = ∫ x, φ x • c x := by
    intro φ hφ c
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (hφ.coeFn_toLp.mono fun x hx => ?_)
    simp [hx, mul_comm]
  constructor
  · intro h ψ hψ hc h1 h2
    rw [key, key, h.2.2 ψ hψ hc (subset_univ _)]
    ring
  · intro h
    refine ⟨((Lp.memLp a).locallyIntegrable one_le_two).locallyIntegrableOn _,
      ((Lp.memLp b).locallyIntegrable one_le_two).locallyIntegrableOn _, fun ψ hψ hc _ => ?_⟩
    have h1 : MemLp (fun x => fderiv ℝ ψ x v) 2 volume :=
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ v)
    have h2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
    have := h ψ hψ hc h1 h2
    rw [key, key] at this
    exact eq_neg_of_add_eq_zero_left this

noncomputable def pairing (φ ψ : L2) (a b : Idx) : W →L[ℝ] ℝ :=
  (innerSL ℝ φ).comp (ContinuousLinearMap.proj (R := ℝ) a)
    + (innerSL ℝ ψ).comp (ContinuousLinearMap.proj (R := ℝ) b)

/-- A closed linear condition: the compatible jets. -/
lemma compat_of_pairing {w : W}
    (h : ∀ (φ ψ : L2) (a b : Idx), (∀ w' : W, Compat w' → pairing φ ψ a b w' = 0) →
      pairing φ ψ a b w = 0) : Compat w := by
  refine ⟨fun k => (weak_iff _ _ _).2 fun ψ hψ hc h1 h2 => ?_,
    fun j k => (weak_iff _ _ _).2 fun ψ hψ hc h1 h2 => ?_⟩
  · exact h (h1.toLp _) (h2.toLp _) i0 (i1 k) fun w' hw' =>
      (weak_iff _ _ _).1 (hw'.1 k) ψ hψ hc h1 h2
  · exact h (h1.toLp _) (h2.toLp _) (i1 k) (i2 j k) fun w' hw' =>
      (weak_iff _ _ _).1 (hw'.2 j k) ψ hψ hc h1 h2

lemma compat_jet {τ : ℝ} (hτ : 0 < τ) (v : L2) : Compat (jet τ v) :=
  ⟨fun k => hasWeakDeriv_op hτ v [] k, fun j k => hasWeakDeriv_op hτ v [k] j⟩

lemma compat_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → W}
    (hg : ∀ᵐ x ∂μ, Compat (g x)) : Compat (∫ x, g x ∂μ) := by
  by_cases hi : Integrable g μ
  · refine compat_of_pairing fun φ ψ a b h => ?_
    rw [← (pairing φ ψ a b).integral_comp_comm hi]
    exact integral_eq_zero_of_ae (hg.mono fun x hx => h _ hx)
  · rw [integral_undef hi]
    refine compat_of_pairing fun φ ψ a b _ => map_zero _

lemma compat_lim {g : ℕ → W} {w : W} (hg : ∀ n, Compat (g n))
    (h : Tendsto g atTop (𝓝 w)) : Compat w := by
  refine compat_of_pairing fun φ ψ a b h' => ?_
  refine tendsto_nhds_unique (((pairing φ ψ a b).continuous.tendsto w).comp h) ?_
  exact tendsto_const_nhds.congr fun n => (h' _ (hg n)).symm

lemma compat_add {w w' : W} (h : Compat w) (h' : Compat w') : Compat (w + w') := by
  refine compat_of_pairing fun φ ψ a b h'' => ?_
  rw [map_add, h'' _ h, h'' _ h', add_zero]

lemma compat_zero : Compat 0 :=
  compat_of_pairing fun _ _ _ _ _ => map_zero _

/-! ### `∫₀^b Δ e^{τΔ} v dτ = e^{bΔ} v - v` -/

noncomputable def del (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma del_pos (n : ℕ) : 0 < del n := Nat.one_div_pos_of_nat

lemma tendsto_del : Tendsto del atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma del_anti {n m : ℕ} (h : n ≤ m) : del m ≤ del n := Nat.one_div_le_one_div h

lemma continuous_P_left (v : L2) : Continuous fun τ => P τ v :=
  continuous_P.comp (continuous_id.prodMk continuous_const)

lemma integral_lap_zero {b : ℝ} (hb : 0 ≤ b) (v : L2)
    (hi : IntervalIntegrable (fun τ => lapOp τ v) volume 0 b) :
    ∫ τ in (0 : ℝ)..b, lapOp τ v = P b v - v := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [intervalIntegral.integral_same, P_zero, sub_self]
  have hmem : Tendsto del atTop (𝓝[uIcc 0 b] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_del, ?_⟩
    filter_upwards [tendsto_del.eventually_lt_const hb] with n hn
    rw [uIcc_of_le hb.le]
    exact ⟨(del_pos n).le, hn.le⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have h0 : Tendsto (fun n => ∫ τ in (0 : ℝ)..del n, lapOp τ v) atTop (𝓝 0) := by
    have := (hc 0 left_mem_uIcc).tendsto.comp hmem
    rwa [intervalIntegral.integral_same] at this
  have h1 : Tendsto (fun n => (∫ τ in (0 : ℝ)..b, lapOp τ v) - ∫ τ in (0 : ℝ)..del n, lapOp τ v)
      atTop (𝓝 (∫ τ in (0 : ℝ)..b, lapOp τ v)) := by
    simpa using tendsto_const_nhds.sub h0
  have h2 : Tendsto (fun n => P b v - P (del n) v) atTop (𝓝 (P b v - v)) := by
    have := ((continuous_P_left v).tendsto 0).comp tendsto_del
    rw [P_zero] at this
    exact tendsto_const_nhds.sub this
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [tendsto_del.eventually_lt_const hb] with n hn
  have hmid : del n ∈ uIcc 0 b := by
    rw [uIcc_of_le hb.le]
    exact ⟨(del_pos n).le, hn.le⟩
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid))
    (hi.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc))
  rw [← h3, add_sub_cancel_left, integral_lapOp (del_pos n) hn.le, P_of_pos hb,
    P_of_pos (del_pos n)]

/-! ### The part of the source which does not depend on time -/

lemma intervalIntegrable_jet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : L2) :
    IntervalIntegrable (fun τ => jet τ v) volume a b :=
  ((continuousOn_jet_left v).mono (show uIcc a b ⊆ Ioi 0 from fun τ hτ => by
    exact lt_of_lt_of_le (lt_min ha hb) hτ.1)).intervalIntegrable

noncomputable def Fn (v : L2) (n : ℕ) (t : ℝ) : W :=
  ∫ τ in del n..max (del n) t, jet τ v

lemma integral_jet_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : L2) (i : Idx) :
    (∫ τ in a..b, jet τ v) i = ∫ τ in a..b, op (word i) τ v :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => L2) i).intervalIntegral_comp_comm
    (intervalIntegrable_jet ha hb v)).symm

lemma integral_first_le : ∃ C : ℝ≥0, ∀ (v : L2) (k : Fin 2) (a b : ℝ), 0 < a → a ≤ b →
    ‖∫ τ in a..b, op [k] τ v‖ ≤ C * Real.sqrt b * ‖v‖ := by
  obtain ⟨C, hC⟩ := op_norm_le 1
  refine ⟨2 * C, fun v k a b ha hab => ?_⟩
  have hi : IntervalIntegrable (fun τ : ℝ => (C : ℝ) * τ ^ (-(1 / 2 : ℝ)) * ‖v‖) volume a b :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).mul_const _
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun τ hτ => ?_) hi).trans ?_
  · have := hC [k] rfl τ (ha.trans hτ.1) v
    rwa [Nat.cast_one] at this
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  have h1 : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [h1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h2 : (Real.sqrt b - Real.sqrt a) / (1 / 2) ≤ 2 * Real.sqrt b := by
    have := Real.sqrt_nonneg a
    linarith
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc (C : ℝ) * ((Real.sqrt b - Real.sqrt a) / (1 / 2)) ≤ C * (2 * Real.sqrt b) :=
        mul_le_mul_of_nonneg_left h2 C.2
    _ = 2 * C * Real.sqrt b := by ring

lemma integral_second_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : L2) (j k : Fin 2) :
    ‖∫ τ in a..b, op [j, k] τ v‖ ≤ ‖P b v - v‖ + ‖P a v - v‖ := by
  have ha2 : 0 < a / 2 := by positivity
  have hsub : ∀ τ ∈ uIcc a b, 0 < τ - a / 2 := by
    intro τ hτ
    rw [uIcc_of_le hab] at hτ
    linarith [hτ.1]
  have hUi : IntervalIntegrable (fun τ => P (τ - a / 2) v) volume a b :=
    ((continuous_P_left v).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  set U := ∫ τ in a..b, P (τ - a / 2) v with hU
  have h1 : ∀ J : List (Fin 2), ∫ τ in a..b, op J τ v = op J (a / 2) U := by
    intro J
    rw [hU, ← (op J (a / 2)).intervalIntegral_comp_comm hUi]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    simp only [P_of_pos (hsub τ hτ)]
    rw [← op_add J ha2 (hsub τ hτ), add_sub_cancel]
  have h2 : lapOp (a / 2) U = ∫ τ in a..b, lapOp τ v := by
    rw [hU, ← (lapOp (a / 2)).intervalIntegral_comp_comm hUi]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    simp only [lapOp_apply]
    rw [P_of_pos (hsub τ hτ), ← op_add _ ha2 (hsub τ hτ), ← op_add _ ha2 (hsub τ hτ),
      add_sub_cancel]
  rw [h1]
  refine (norm_op_two_le ha2 U j k).trans ?_
  rw [h2, integral_lapOp ha hab, ← P_of_pos (ha.trans_le hab), ← P_of_pos ha]
  have := norm_sub_le_norm_sub_add_norm_sub (P b v) v (P a v)
  rwa [norm_sub_rev v (P a v)] at this

lemma Fn_sub (v : L2) {n m : ℕ} (h : n ≤ m) (t : ℝ) :
    Fn v m t - Fn v n t = ∫ τ in del m..max (del m) (min t (del n)), jet τ v := by
  have hm := del_pos m
  have hn := del_pos n
  have hmn := del_anti h
  set b := max (del m) (min t (del n)) with hb
  have hb0 : 0 < b := lt_max_of_lt_left hm
  have h3 : ∫ τ in b..max (del m) t, jet τ v = Fn v n t := by
    unfold Fn
    rcases le_total (del n) t with ht | ht
    · rw [hb, min_eq_right ht, max_eq_right hmn, max_eq_right (hmn.trans ht), max_eq_right ht]
    · rw [hb, min_eq_left ht, max_eq_left ht, intervalIntegral.integral_same,
        intervalIntegral.integral_same]
  unfold Fn at h3 ⊢
  rw [← h3, sub_eq_iff_eq_add, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_jet hm hb0 v)
    (intervalIntegrable_jet hb0 (lt_max_of_lt_left hm) v)]

lemma uniformCauchy_Fn (v : L2) : UniformCauchySeqOn (Fn v) atTop univ := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨C, hC⟩ := integral_first_le
  have hP : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖P τ v - v‖ < ε / 8 := by
    have := Metric.tendsto_nhds.1 (tendsto_P_zero v) (ε / 8) (by positivity)
    simpa only [dist_eq_norm] using this
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hP
  have h1 : ∀ᶠ n in atTop, del n < r := tendsto_del.eventually_lt_const hr
  have h2 : ∀ᶠ n in atTop, del n * ‖v‖ < ε / 4 := by
    have := tendsto_del.mul_const ‖v‖
    rw [zero_mul] at this
    exact this.eventually_lt_const (by positivity)
  have h3 : ∀ᶠ n in atTop, C * Real.sqrt (del n) * ‖v‖ < ε / 4 := by
    have := ((tendsto_del.sqrt).const_mul (C : ℝ)).mul_const ‖v‖
    rw [Real.sqrt_zero, mul_zero, zero_mul] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  have main : ∀ n m, N ≤ n → n ≤ m → ∀ t, ‖Fn v m t - Fn v n t‖ ≤ ε / 2 := by
    intro n m hNn hnm t
    obtain ⟨hn1, hn2, hn3⟩ := hN n hNn
    rw [Fn_sub v hnm]
    have hm := del_pos m
    set a := del m with ha
    set b := max (del m) (min t (del n)) with hb
    have hab : a ≤ b := le_max_left _ _
    have hbn : b ≤ del n := max_le (del_anti hnm) (min_le_right _ _)
    have han : a ≤ del n := hab.trans hbn
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [integral_jet_apply hm (hm.trans_le hab)]
    rcases i with _ | k | ⟨j, k⟩
    · change ‖∫ τ in a..b, op [] τ v‖ ≤ ε / 2
      have hle : ‖∫ τ in a..b, op [] τ v‖ ≤ ‖v‖ * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => op_nil_norm_le τ v
      rw [abs_of_nonneg (sub_nonneg.2 hab)] at hle
      have : ‖v‖ * (b - a) ≤ del n * ‖v‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ a from hm.le]) (norm_nonneg _)
      linarith
    · change ‖∫ τ in a..b, op [k] τ v‖ ≤ ε / 2
      have hle := hC v k a b hm hab
      have : (C : ℝ) * Real.sqrt b * ‖v‖ ≤ C * Real.sqrt (del n) * ‖v‖ := by
        gcongr
      linarith
    · change ‖∫ τ in a..b, op [j, k] τ v‖ ≤ ε / 2
      have hsm : ∀ τ, 0 < τ → τ ≤ del n → ‖P τ v - v‖ < ε / 8 := by
        intro τ h0 h4
        refine hr' ?_
        rw [Real.dist_eq, sub_zero, abs_of_pos h0]
        exact h4.trans_lt hn1
      have hle := integral_second_le hm hab v j k
      have e1 := hsm b (hm.trans_le hab) hbn
      have e2 := hsm a hm han
      linarith
  refine ⟨N, fun m hm n hn t _ => ?_⟩
  rw [dist_eq_norm]
  rcases le_total n m with h | h
  · exact (main n m hn h t).trans_lt (by linarith)
  · rw [norm_sub_rev]
    exact (main m n hm h t).trans_lt (by linarith)

noncomputable def Fl (v : L2) (t : ℝ) : W := limUnder atTop fun n => Fn v n t

lemma tendsto_Fn (v : L2) (t : ℝ) : Tendsto (fun n => Fn v n t) atTop (𝓝 (Fl v t)) :=
  tendsto_nhds_limUnder
    (cauchySeq_tendsto_of_complete ((uniformCauchy_Fn v).cauchySeq (mem_univ t)))

lemma continuous_Fn (v : L2) (n : ℕ) : Continuous (Fn v n) := by
  set g : ℝ → W := fun τ => jet (max τ (del n)) v with hg
  have hgc : Continuous g :=
    (continuousOn_jet_left v).comp_continuous (continuous_id.max continuous_const)
      fun τ => lt_max_of_lt_right (del_pos n)
  have h : Fn v n = fun t => ∫ τ in del n..max (del n) t, g τ := by
    funext t
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (le_max_left _ _)] at hτ
    simp only [hg, max_eq_left hτ.1]
  rw [h]
  exact (intervalIntegral.continuous_primitive (fun a b => hgc.intervalIntegrable a b)
    (del n)).comp (continuous_const.max continuous_id)

lemma continuous_Fl (v : L2) : Continuous (Fl v) := by
  have h : TendstoUniformlyOn (Fn v) (Fl v) atTop univ :=
    (uniformCauchy_Fn v).tendstoUniformlyOn_of_tendsto fun t _ => tendsto_Fn v t
  exact continuousOn_univ.1 (h.continuousOn
    (Eventually.of_forall fun n => (continuous_Fn v n).continuousOn).frequently)

lemma Fl_zero (v : L2) : Fl v 0 = 0 := by
  refine tendsto_nhds_unique (tendsto_Fn v 0) (tendsto_const_nhds.congr fun n => ?_)
  rw [Fn, max_eq_left (del_pos n).le, intervalIntegral.integral_same]

lemma compat_Fl (v : L2) (t : ℝ) : Compat (Fl v t) := by
  refine compat_lim (fun n => ?_) (tendsto_Fn v t)
  rw [Fn, intervalIntegral.integral_of_le (le_max_left _ _)]
  refine compat_integral ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact compat_jet ((del_pos n).trans hτ.1) v

lemma Fl_i0 (v : L2) {t : ℝ} (ht : 0 ≤ t) : Fl v t i0 = ∫ r in (0 : ℝ)..t, P r v := by
  refine tendsto_nhds_unique (((continuous_apply i0).tendsto _).comp (tendsto_Fn v t)) ?_
  have hpr : Continuous fun a : ℝ => ∫ r in (0 : ℝ)..a, P r v :=
    intervalIntegral.continuous_primitive
      (fun a b => (continuous_P_left v).intervalIntegrable a b) 0
  have hmax : Tendsto (fun n => max (del n) t) atTop (𝓝 t) := by
    have := tendsto_del.max (tendsto_const_nhds (x := t))
    rwa [max_eq_right ht] at this
  have h := ((hpr.tendsto t).comp hmax).sub ((hpr.tendsto 0).comp tendsto_del)
  rw [intervalIntegral.integral_same, sub_zero] at h
  refine h.congr fun n => ?_
  have hn := del_pos n
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Fn,
    integral_jet_apply hn (lt_max_of_lt_left hn),
    intervalIntegral.integral_interval_sub_left
      ((continuous_P_left v).intervalIntegrable _ _)
      ((continuous_P_left v).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le (le_max_left _ _)] at hτ
  exact P_of_pos (hn.trans_le hτ.1) v

lemma lapJet_Fl (v : L2) {t : ℝ} (ht : 0 ≤ t) : lapJet (Fl v t) = P t v - v := by
  refine tendsto_nhds_unique ((lapJet.continuous.tendsto _).comp (tendsto_Fn v t)) ?_
  have hmax : Tendsto (fun n => max (del n) t) atTop (𝓝 t) := by
    have := tendsto_del.max (tendsto_const_nhds (x := t))
    rwa [max_eq_right ht] at this
  have h := (((continuous_P_left v).tendsto t).comp hmax).sub
    (((continuous_P_left v).tendsto 0).comp tendsto_del)
  rw [P_zero] at h
  refine h.congr fun n => ?_
  have hn := del_pos n
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Fn,
    ← lapJet.intervalIntegral_comp_comm (intervalIntegrable_jet hn (lt_max_of_lt_left hn) v),
    P_of_pos (lt_max_of_lt_left hn), P_of_pos hn]
  simp only [lapJet_jet]
  exact (integral_lapOp hn (le_max_left _ _) v).symm

end Magnetic.HeatGaugeAux
