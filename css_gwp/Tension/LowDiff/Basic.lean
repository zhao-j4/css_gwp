module

public import css_gwp.Tension.HighDiff.Slice
public import css_gwp.Tension.Defs
import css_gwp.Caloric.GradientSmoothing.Tools

/-!
# Tools for the difference of the lower order terms

The Beta-type integral `∫₀^s (s-r)^{-a} r^{-b} dr ≤ C s^{1-a-b}`, and the `L^{4/3}_x` estimate of
the difference of the lower order sources at a fixed heat-time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private lemma lintegral_rpow_sub_Ioo {a t s : ℝ} (ha : a < 1) (hts : t ≤ s) :
    ∫⁻ r in Ioo t s, ENNReal.ofReal ((s - r) ^ (-a)) =
      ENNReal.ofReal ((s - t) ^ (1 - a) / (1 - a)) := by
  have hint : IntervalIntegrable (fun r : ℝ => (s - r) ^ (-a)) volume t s := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s - t)
      (r := -a) (by linarith)).comp_sub_left s
    simpa using h.symm
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hts).1 hint)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
      Real.rpow_nonneg (sub_nonneg.2 hr.2.le) _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hts,
    intervalIntegral.integral_comp_sub_left (fun r => r ^ (-a)) s, sub_self,
    integral_rpow (Or.inl (by linarith))]
  rw [show -a + 1 = 1 - a by ring, Real.zero_rpow (by linarith : 1 - a ≠ 0), sub_zero]

/-- The Beta-type bound `∫₀^s (s-r)^{-a} r^{-b} dr ≤ C s^{1-a-b}` for `0 ≤ a, b < 1`. -/
theorem lintegral_sub_rpow_mul_rpow_le {a b s : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b)
    (hb : b < 1) (hs : 0 < s) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-a) * r ^ (-b)) ≤
      ENNReal.ofReal ((s / 2) ^ (1 - a - b) * ((1 - a)⁻¹ + (1 - b)⁻¹)) := by
  have h2 : 0 < s / 2 := by positivity
  have hsplit : Ioo 0 s ⊆ Ioo 0 (s / 2) ∪ Ico (s / 2) s := fun r hr => by
    rcases lt_or_ge r (s / 2) with h | h
    · exact Or.inl ⟨hr.1, h⟩
    · exact Or.inr ⟨h, hr.2⟩
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
  have h1 : ∫⁻ r in Ioo 0 (s / 2), ENNReal.ofReal ((s - r) ^ (-a) * r ^ (-b)) ≤
      ENNReal.ofReal ((s / 2) ^ (-a)) * ENNReal.ofReal ((s / 2) ^ (1 - b) / (1 - b)) := by
    rw [← lintegral_Ioo_rpow_neg h2.le hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hr.2]) _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact Real.rpow_le_rpow_of_nonpos h2 (by linarith [hr.2]) (by linarith)
  have h3 : ∫⁻ r in Ico (s / 2) s, ENNReal.ofReal ((s - r) ^ (-a) * r ^ (-b)) ≤
      ENNReal.ofReal ((s / 2) ^ (-b)) * ENNReal.ofReal ((s / 2) ^ (1 - a) / (1 - a)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
    have h := lintegral_rpow_sub_Ioo (s := s) (t := s / 2) ha (by linarith)
    rw [show s - s / 2 = s / 2 by ring] at h
    rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hr.1]) _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact Real.rpow_le_rpow_of_nonpos h2 hr.1.le (by linarith)
  refine (add_le_add h1 h3).trans (le_of_eq ?_)
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have e1 : (s / 2) ^ (-a) * (s / 2) ^ (1 - b) = (s / 2) ^ (1 - a - b) := by
    rw [← Real.rpow_add h2]; congr 1; ring
  have e2 : (s / 2) ^ (-b) * (s / 2) ^ (1 - a) = (s / 2) ^ (1 - a - b) := by
    rw [← Real.rpow_add h2]; congr 1; ring
  rw [mul_div_assoc', mul_div_assoc', e1, e2]
  ring

/-- Hölder's inequality for the norms of two functions. -/
private lemma holderN {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {f : Plane → α} {g : Plane → β} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (p q t : ℝ≥0∞) [ENNReal.HolderTriple p q t] :
    eLpNorm (fun x => ‖f x‖ * ‖g x‖) t volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  rw [← eLpNorm_norm f hf, ← eLpNorm_norm g hg]
  exact eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := t) (μ := (volume : Measure Plane))
    hf.norm hg.norm

private lemma holder2443 : ENNReal.HolderTriple 2 4 (4 / 3) := ⟨by
  have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [ENNReal.inv_div (by simp) (by simp), ← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.2 ⟨h2, h4⟩) (ENNReal.div_ne_top (by simp) (by simp)),
    ENNReal.toReal_add h2 h4, ENNReal.toReal_div]
  norm_num⟩

private lemma holder4243 : ENNReal.HolderTriple 4 2 (4 / 3) :=
  have := holder2443
  ENNReal.HolderTriple.symm

private lemma holderTop43 : ENNReal.HolderTriple ⊤ (4 / 3) (4 / 3) := ⟨by simp⟩

private lemma holderTop4 : ENNReal.HolderTriple ⊤ 4 4 := ⟨by simp⟩

private lemma mid_bound {δ F D : Plane → ℂ} (hδ : AEStronglyMeasurable δ volume)
    (hF : AEStronglyMeasurable F volume) (hD : AEStronglyMeasurable D volume)
    {B M M2 N : ℝ≥0∞} (hB : eLpNorm F 4 volume ≤ B) (hM : eLpNorm D ⊤ volume ≤ M)
    (hM2 : eLpNorm D 2 volume ≤ M2) (hN : normL2Linf δ ≤ N) (hfin : B * (M + M2) ≠ ⊤) :
    eLpNorm (fun x => ‖δ x‖ * (‖F x‖ * ‖D x‖)) (4 / 3) volume ≤ N * (B * (M + M2)) := by
  have := holder2443
  have := holder4243
  have := holderTop43
  have := holderTop4
  set W : Plane → ℝ := fun x => ‖F x‖ * ‖D x‖ with hW
  have hWm : AEStronglyMeasurable W volume := hF.norm.mul hD.norm
  have hW4 : eLpNorm W 4 volume ≤ B * M := by
    have h := holderN hD hF ⊤ 4 4
    rw [mul_comm B M]
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul' hM hB))
    exact congrArg (fun f => eLpNorm f 4 volume) (funext fun x => mul_comm _ _)
  have hW43 : eLpNorm W (4 / 3) volume ≤ B * M2 :=
    (holderN hF hD 4 2 (4 / 3)).trans (mul_le_mul' hB hM2)
  have key : ∀ g : Plane → ℂ, AEStronglyMeasurable g volume →
      eLpNorm (fun x => ‖δ x‖ * W x) (4 / 3) volume ≤
        eLpNorm g 2 volume * (B * M) + eLpNorm (fun x => δ x - g x) ⊤ volume * (B * M2) := by
    intro g hg
    have h1 : eLpNorm (fun x => ‖g x‖ * ‖W x‖) (4 / 3) volume ≤ eLpNorm g 2 volume * (B * M) :=
      (holderN hg hWm 2 4 (4 / 3)).trans (mul_le_mul' le_rfl hW4)
    have h2 : eLpNorm (fun x => ‖δ x - g x‖ * ‖W x‖) (4 / 3) volume ≤
        eLpNorm (fun x => δ x - g x) ⊤ volume * (B * M2) :=
      (holderN (hδ.sub hg) hWm ⊤ (4 / 3) (4 / 3)).trans (mul_le_mul' le_rfl hW43)
    refine le_trans ?_ (add_le_add h1 h2)
    refine le_trans (eLpNorm_mono_ae_real (g := (fun x => ‖g x‖ * ‖W x‖) +
      fun x => ‖δ x - g x‖ * ‖W x‖) (hδ.norm.mul hWm) (Eventually.of_forall fun x => ?_))
      (eLpNorm_add_le (by
        rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num))
    have hWx : 0 ≤ W x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hWx), Pi.add_apply,
      Real.norm_of_nonneg hWx, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub' _ _) hWx
  have main : eLpNorm (fun x => ‖δ x‖ * W x) (4 / 3) volume ≤
      normL2Linf δ * (B * (M + M2)) := by
    by_cases h0 : B * (M + M2) = 0
    · have h01 : B * M = 0 :=
        le_antisymm (h0 ▸ mul_le_mul' le_rfl le_self_add) zero_le
      have h02 : B * M2 = 0 :=
        le_antisymm (h0 ▸ mul_le_mul' le_rfl le_add_self) zero_le
      have h := key 0 aestronglyMeasurable_zero
      rw [h01, h02, mul_zero, mul_zero, add_zero] at h
      exact h.trans zero_le
    unfold normL2Linf
    rw [ENNReal.iInf_mul_of_ne h0 hfin]
    refine le_iInf fun g => ?_
    by_cases hg : AEStronglyMeasurable g volume
    · refine (key g hg).trans ?_
      rw [add_mul]
      exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_self_add))
        (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self))
    · rw [eLpNorm_of_not_aestronglyMeasurable hg, top_add, ENNReal.top_mul h0]
      exact le_top
  exact main.trans (mul_le_mul' hN le_rfl)

/-- The `L^{4/3}_x` bound for `δ(F φ 𝐃φ) = δF φ 𝐃φ + F' δφ 𝐃φ + F' φ' δ𝐃φ`. -/
theorem eLpNorm_low_term_le {δF F' : Plane → ℂ} {δφ φ φ' D D' : Plane → ℂ}
    (hδF : AEStronglyMeasurable δF volume) (hF' : AEStronglyMeasurable F' volume)
    (hδφ : AEStronglyMeasurable δφ volume) (hφ : AEStronglyMeasurable φ volume)
    (hφ' : AEStronglyMeasurable φ' volume) (hD : AEStronglyMeasurable D volume)
    (hD' : AEStronglyMeasurable D' volume) {a b c B N M M2 b' G : ℝ≥0∞}
    (ha : eLpNorm δF 2 volume ≤ a) (hb : eLpNorm φ ⊤ volume ≤ b)
    (hc : eLpNorm D 4 volume ≤ c) (hB : eLpNorm F' 4 volume ≤ B) (hN : normL2Linf δφ ≤ N)
    (hM : eLpNorm D ⊤ volume ≤ M) (hM2 : eLpNorm D 2 volume ≤ M2)
    (hb' : eLpNorm φ' ⊤ volume ≤ b') (hG : eLpNorm (fun x => D x - D' x) 2 volume ≤ G)
    (hfin : B * (M + M2) ≠ ⊤) :
    eLpNorm (fun x => ‖δF x‖ * (‖φ x‖ * ‖D x‖) + ‖δφ x‖ * (‖F' x‖ * ‖D x‖) +
        ‖F' x‖ * (‖φ' x‖ * ‖D x - D' x‖)) (4 / 3) volume ≤
      a * (b * c) + N * (B * (M + M2)) + B * (b' * G) := by
  have := holder2443
  have := holder4243
  have := holderTop4
  have h43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num
  have h2' : ENNReal.HolderTriple ⊤ 2 2 := ⟨by simp⟩
  have t1 : eLpNorm (fun x => ‖δF x‖ * (‖φ x‖ * ‖D x‖)) (4 / 3) volume ≤ a * (b * c) := by
    have hw : eLpNorm (fun x => ‖φ x‖ * ‖D x‖) 4 volume ≤ b * c :=
      (holderN hφ hD ⊤ 4 4).trans (mul_le_mul' hb hc)
    have h := holderN (f := δF) (g := fun x => ‖φ x‖ * ‖D x‖) hδF (hφ.norm.mul hD.norm)
      2 4 (4 / 3)
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul' ha hw))
    refine congrArg (fun f => eLpNorm f (4 / 3) volume) (funext fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg (φ x)) (norm_nonneg (D x)))]
  have t2 := mid_bound hδφ hF' hD hB hM hM2 hN hfin
  have t3 : eLpNorm (fun x => ‖F' x‖ * (‖φ' x‖ * ‖D x - D' x‖)) (4 / 3) volume ≤
      B * (b' * G) := by
    have hw : eLpNorm (fun x => ‖φ' x‖ * ‖D x - D' x‖) 2 volume ≤ b' * G :=
      (holderN (g := fun x => D x - D' x) hφ' (hD.sub hD') ⊤ 2 2).trans (mul_le_mul' hb' hG)
    have h := holderN (f := F') (g := fun x => ‖φ' x‖ * ‖D x - D' x‖) hF'
      (hφ'.norm.mul (hD.sub hD').norm) 4 2 (4 / 3)
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul' hB hw))
    refine congrArg (fun f => eLpNorm f (4 / 3) volume) (funext fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg (φ' x)) (norm_nonneg (D x - D' x)))]
  refine (eLpNorm_add_le h43).trans (add_le_add ((eLpNorm_add_le h43).trans
    (add_le_add t1 t2)) t3)

end Magnetic
