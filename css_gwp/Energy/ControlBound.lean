module

public import css_gwp.Energy.Defs
public import css_gwp.Gauge.Defs
import css_gwp.Energy.Envelope
import css_gwp.Energy.Shift
import css_gwp.Energy.Control
import css_gwp.Energy.Propagation
import css_gwp.Energy.Strichartz
import css_gwp.Strichartz.Gronwall.Control
import css_gwp.Tension.Main.Envelopes

/-!
# Section 9: the control parameter bound with a uniform time

The bound (9.1) on a time interval whose length depends only on `lam`, `ε`, `S` and `‖G‖_∞`,
obtained by a continuity argument in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The pair `(4, 4)` is Strichartz admissible. -/
private theorem isAdmissible_four_four : IsAdmissible 4 4 where
  two_le_left := by norm_num
  two_le_right := by norm_num
  scaling := by
    rw [ENNReal.div_add_div_same, show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  not_endpoint := fun h => by simp at h

/-- A choice of a short time for the right side of the `L⁴` estimate. -/
private theorem exists_short_time {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ r, 0 < r → r ≤ τ → r * a + b * r ^ (1 / 2 : ℝ) ≤ δ := by
  set q : ℝ := min 1 (δ / (a + b + 1)) with hq
  have hq0 : 0 < q := lt_min one_pos (div_pos hδ (by positivity))
  have hq1 : q ≤ 1 := min_le_left _ _
  have hqD : q * (a + b + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨q ^ 2, by positivity, pow_le_one₀ hq0.le hq1, fun r hr hrq => ?_⟩
  have h1 : r ≤ q := hrq.trans (by nlinarith only [hq0, hq1])
  have h2 : r ^ (1 / 2 : ℝ) ≤ q := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hrq).trans_eq (Real.sqrt_sq hq0.le)
  calc r * a + b * r ^ (1 / 2 : ℝ) ≤ q * a + b * q :=
        add_le_add (mul_le_mul_of_nonneg_right h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ ≤ q * (a + b + 1) := by nlinarith only [hq0]
    _ ≤ δ := hqD

/-- A continuity argument: if the integral of a bounded function over `(0, r)` is at most `ε / 2`
whenever it is at most `ε`, then it is at most `ε / 2` for `r = T`. -/
private theorem lintegral_le_half_of_bootstrap {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {f c : ℝ → ℝ≥0∞} {M : ℝ≥0} (hc : Measurable c) (hf : ∀ t ∈ Ioo 0 T, c t = f t ∧ c t ≤ M)
    (hboot : ∀ r, 0 < r → r ≤ T → ∫⁻ t in Ioo 0 r, f t ≤ ENNReal.ofReal ε →
      ∫⁻ t in Ioo 0 r, f t ≤ ENNReal.ofReal (ε / 2)) :
    ∫⁻ t in Ioo 0 T, f t ≤ ENNReal.ofReal (ε / 2) := by
  set g : ℝ → ℝ := fun t => (min (c t) M).toReal with hg
  have hgm : Measurable g := (hc.min measurable_const).ennreal_toReal
  have hg0 : ∀ t, 0 ≤ g t := fun t => ENNReal.toReal_nonneg
  have hgM : ∀ t, ‖g t‖ ≤ (M : ℝ) := fun t => by
    rw [Real.norm_of_nonneg (hg0 t)]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => by
    refine (intervalIntegrable_const (c := (M : ℝ))).mono_fun' hgm.aestronglyMeasurable ?_
    exact Eventually.of_forall hgM
  set G : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, g t with hG
  have hGc : Continuous G := intervalIntegral.continuous_primitive hgi 0
  have key : ∀ r, 0 < r → r ≤ T → ∫⁻ t in Ioo 0 r, f t = ENNReal.ofReal (G r) := by
    intro r hr hrT
    have h1 : ∫⁻ t in Ioo 0 r, f t = ∫⁻ t in Ioo 0 r, ENNReal.ofReal (g t) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      obtain ⟨he, hle⟩ := hf t ⟨ht.1, ht.2.trans_le hrT⟩
      rw [hg]
      simp only [min_eq_left hle]
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle), he]
    have hint : IntegrableOn g (Ioo 0 r) volume :=
      ((hgi 0 r).1).mono_set Ioo_subset_Ioc_self
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg0), hG]
    simp only
    rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  have hstep : ∀ r, 0 < r → r ≤ T → G r ≤ ε → G r ≤ ε / 2 := by
    intro r hr hrT h
    have h2 := hboot r hr hrT ((key r hr hrT).trans_le (ENNReal.ofReal_le_ofReal h))
    rw [key r hr hrT] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have hGT : G T ≤ ε := by
    by_contra hlt
    have hG0 : G 0 = 0 := intervalIntegral.integral_same
    obtain ⟨r, hr, hGr⟩ := intermediate_value_Icc hT.le hGc.continuousOn
      (show ε ∈ Icc (G 0) (G T) from ⟨hG0.symm ▸ hε.le, (not_le.1 hlt).le⟩)
    have hr0 : 0 < r := by
      refine hr.1.lt_of_ne fun h => ?_
      rw [← h, hG0] at hGr
      exact hε.ne hGr
    have := hstep r hr0 hr.2 hGr.le
    rw [hGr] at this
    linarith only [this, hε]
  rw [key T hT le_rfl]
  exact ENNReal.ofReal_le_ofReal (hstep T hT le_rfl hGT)

/-- The control parameter bound (9.1), with a time which does not depend on an envelope. -/
theorem control_bound {lam : ℝ} (hlam : 0 < lam) {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) (M : ℝ) :
    ∃ Ts : ℝ, 0 < Ts ∧ ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
    0 < T → T ≤ Ts → IsSmoothDP lam T S A φ X →
    eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M →
    ∀ s ∈ Icc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε := by
  obtain ⟨K₀, hK₀⟩ := exists_isPathEnvelope
  obtain ⟨ε₀, hε₀, hprop⟩ := envelope_propagates hlam K₀
  obtain ⟨C₁, hC₁⟩ := strichartz_of_envelope hlam hS K₀ 1 isAdmissible_four_four
  obtain ⟨C₂, hC₂⟩ := control_of_strichartz hlam hS K₀ C₁
  set ε₁ : ℝ := min (min ε ε₀) 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hε hε₀) one_pos
  have hε₁ε : ε₁ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁ε₀ : ε₁ ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have ha : 0 ≤ M' + S⁻¹ := add_nonneg hM'0 (inv_nonneg.2 hS.le)
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_short_time (half_pos hε₁0) ha C₂.coe_nonneg
  refine ⟨τ, hτ0, fun T A φ X hT hTτ h hG s hs => ?_⟩
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  -- the improvement on an interval `(0, r)`
  have hboot : ∀ r, 0 < r → r ≤ T →
      ∫⁻ t in Ioo 0 r, cSharp S X φ t 0 ≤ ENNReal.ofReal ε₁ →
      ∫⁻ t in Ioo 0 r, cSharp S X φ t 0 ≤ ENNReal.ofReal (ε₁ / 2) := by
    intro r hr hrT hint
    have hr' := h.mono_time hr hrT
    have hrτ : r ≤ τ := hrT.trans hTτ
    have hr1 : r ≤ 1 := hrτ.trans hτ1
    obtain ⟨c, hc⟩ := hK₀ lam r S A φ X 0 hlam hr hS hr' ⟨le_rfl, hr.le⟩
    have hall : ∀ s ∈ Ioc 0 S, ∫⁻ t in Ioo 0 r, cSharp S X φ t s ≤ ENNReal.ofReal ε₁ := by
      intro s hs
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) hint
      exact hr'.cSharp_le_zero hlam hr hS (Ioo_subset_Icc_self ht) (Ioc_subset_Icc_self hs)
    have hweak : IsWeakEnvelope K₀ lam S (X 0 0) (A.slice 0) (dslice φ 0) c :=
      ⟨hc.toIsEnvelope, hc.low_ge⟩
    have henv := hprop r S A φ X c hr hS hr' hweak
      fun s hs => (hall s hs).trans (ENNReal.ofReal_le_ofReal hε₁ε₀)
    have hstr := hC₁ r A φ X c hr hr1 hr' henv
      fun s hs => (hall s hs).trans (ENNReal.ofReal_le_one.2 hε₁1)
    have he : ((4 : ℝ≥0∞)⁻¹).toReal / 2 - 1 / 2 = (1 / 8 - 1 / 2 : ℝ) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    rw [he] at hstr
    have hmain := hC₂ r M' A φ X c hr hr1 hM'0 hr'
      (hG.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hc hstr
    refine hmain.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₂.coe_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg hr.le ha)
        (mul_nonneg C₂.coe_nonneg (Real.rpow_nonneg hr.le _))]
    exact ENNReal.ofReal_le_ofReal (hτ r hr hrτ)
  obtain ⟨c, B, hcm, hc⟩ := h.exists_cSharp_majorant hT hS h0S
  have hfin := lintegral_le_half_of_bootstrap hT hε₁0 hcm hc hboot
  have hle : ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ∫⁻ t in Ioo 0 T, cSharp S X φ t 0 :=
    setLIntegral_mono' measurableSet_Ioo fun t ht =>
      h.cSharp_le_zero hlam hT hS (Ioo_subset_Icc_self ht) hs
  exact hle.trans (hfin.trans (ENNReal.ofReal_le_ofReal ((half_le_self hε₁0.le).trans hε₁ε)))

end Magnetic
