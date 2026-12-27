module

public import css_gwp.Configurations.Defs
public import css_gwp.Magnetic.Analysis.SobolevH1
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Helpers for the Lipschitz bounds of Appendix B

The two ingredients of (B.3)-(B.8) are the Ladyzhenskaya inequality `‖f‖₄ ≤ C ‖f‖_{H¹}` for a
weak jet of order one, and Hölder's inequality `‖g w‖₂ ≤ ‖g‖_{L⁴ + L^∞} (‖w‖₄ + ‖w‖₂)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace Lipschitz

/-- Hölder exponents `1/4 + 1/4 = 1/2`. -/
instance holderTriple_four_four : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [this, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two,
      mul_one]⟩

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}
  {V W : List (Fin 2) → Plane → F}

omit [NormedSpace ℝ F] in
/-- `‖∇^{(0)} f‖_{L^p} = ‖V []‖_{L^p}`. -/
lemma wordNorm_zero (V : List (Fin 2) → Plane → F) (p : ℝ≥0∞) :
    wordNorm V 0 p = eLpNorm (V []) p volume := by
  simp [wordNorm]

omit [NormedSpace ℝ F] in
/-- The norm of the gradient of a jet. -/
lemma wordNorm_one (V : List (Fin 2) → Plane → F) (p : ℝ≥0∞) :
    wordNorm V 1 p = eLpNorm (V [0]) p volume + eLpNorm (V [1]) p volume := by
  have h := (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp
    (fun J : Fin 1 → Fin 2 => eLpNorm (V (List.ofFn J)) p volume)
  rw [wordNorm, ← h, Fin.sum_univ_two]
  simp

omit [NormedSpace ℝ F] in
/-- The `H¹` norm of a jet. -/
lemma sobNorm_one (V : List (Fin 2) → Plane → F) :
    sobNorm V 1 = eLpNorm (V []) 2 volume +
      (eLpNorm (V [0]) 2 volume + eLpNorm (V [1]) 2 volume) := by
  rw [sobNorm, Finset.sum_range_succ, Finset.sum_range_one, wordNorm_zero, wordNorm_one]

/-- `‖f‖₂ ≤ ‖f‖_{H¹}`. -/
lemma nil_le_sobNorm (h : IsWeakJet 1 f V) : eLpNorm f 2 volume ≤ sobNorm V 1 := by
  rw [sobNorm_one, h.nil]
  exact le_self_add

omit [NormedSpace ℝ F] in
/-- `‖∂_j f‖₂ ≤ ‖f‖_{H¹}`. -/
lemma single_le_sobNorm (V : List (Fin 2) → Plane → F) (j : Fin 2) :
    eLpNorm (V [j]) 2 volume ≤ sobNorm V 1 := by
  rw [sobNorm_one]
  refine le_trans ?_ le_add_self
  fin_cases j
  · exact le_self_add
  · exact le_add_self

/-- `V [j]` is the weak derivative `∂_j f` of a jet of order one. -/
lemma weakDeriv (h : IsWeakJet 1 f V) (j : Fin 2) : HasWeakDeriv univ (e j) f (V [j]) := by
  have := h.cons j [] (by simp)
  rwa [h.nil] at this

/-- A function with a jet of order one is a.e. measurable. -/
lemma aesm (h : IsWeakJet 1 f V) : AEStronglyMeasurable f volume :=
  (locallyIntegrableOn_univ.1 (weakDeriv h 0).1).aestronglyMeasurable

/-- The difference of two jets of order one. -/
lemma sub (h : IsWeakJet 1 f V) (h' : IsWeakJet 1 g W) :
    IsWeakJet 1 (fun x => f x - g x) (fun J x => V J x - W J x) :=
  ⟨by simp only [h.nil, h'.nil], fun j J hJ => (h.cons j J hJ).sub (h'.cons j J hJ)⟩

end Jets

/-- Ladyzhenskaya for a weak jet of order one of a complex function. -/
lemma ladyzhenskaya_jet : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (f : Plane → ℂ) (V : List (Fin 2) → Plane → ℂ),
    IsWeakJet 1 f V → eLpNorm f 4 volume ≤ C * sobNorm V 1 := by
  obtain ⟨C, hC⟩ := ladyzhenskaya_H1
  refine ⟨max C 1, le_max_right _ _, fun f V h => ?_⟩
  set C0 : ℝ≥0 := max C 1 with hC0
  have h1 : 1 ≤ C0 := le_max_right _ _
  by_cases hS : sobNorm V 1 = ⊤
  · rw [hS, ENNReal.mul_top (by exact_mod_cast (zero_lt_one.trans_le h1).ne')]
    exact le_top
  have hlt : ∀ a, a ≤ sobNorm V 1 → a < ⊤ := fun a ha => ha.trans_lt (lt_top_iff_ne_top.2 hS)
  have hf : MemLp f 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hlt _ (nil_le_sobNorm h))
  have hg : ∀ j, MemLp (V [j]) 2 volume := fun j =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hlt _ (single_le_sobNorm V j))
  have key := hC f (fun j => V [j]) hf hg fun j => hasWeakPartial_iff.2 (weakDeriv h j)
  have hgr : eLpNorm (fun x => ‖V [0] x‖ + ‖V [1] x‖) 2 volume ≤ sobNorm V 1 := by
    refine le_trans (eLpNorm_add_le (f := fun x => ‖V [0] x‖) (g := fun x => ‖V [1] x‖)
      one_le_two) ?_
    rw [eLpNorm_norm _ (hg 0).aestronglyMeasurable, eLpNorm_norm _ (hg 1).aestronglyMeasurable,
      sobNorm_one]
    exact le_add_self
  have hsq : eLpNorm f 4 volume ^ 2 ≤ (C0 * sobNorm V 1) ^ 2 := by
    refine key.trans (le_trans (mul_le_mul' (mul_le_mul' le_rfl (nil_le_sobNorm h)) hgr) ?_)
    have hC2 : (C : ℝ≥0∞) ≤ (C0 : ℝ≥0∞) ^ 2 := by
      have : C ≤ C0 ^ 2 := (le_max_left _ _).trans (le_self_pow h1 two_ne_zero)
      exact_mod_cast this
    calc (C : ℝ≥0∞) * sobNorm V 1 * sobNorm V 1 = C * sobNorm V 1 ^ 2 := by ring
      _ ≤ (C0 : ℝ≥0∞) ^ 2 * sobNorm V 1 ^ 2 := mul_le_mul' hC2 le_rfl
      _ = (C0 * sobNorm V 1) ^ 2 := by ring
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

/-- Ladyzhenskaya for a weak jet of order one of a real function. -/
lemma ladyzhenskaya_jet_real : ∃ C : ℝ≥0, 1 ≤ C ∧
    ∀ (f : Plane → ℝ) (V : List (Fin 2) → Plane → ℝ),
    IsWeakJet 1 f V → eLpNorm f 4 volume ≤ C * sobNorm V 1 := by
  obtain ⟨C, h1, hC⟩ := ladyzhenskaya_jet
  refine ⟨C, h1, fun f V h => ?_⟩
  set W : List (Fin 2) → Plane → ℂ := fun J x => (V J x : ℂ) with hW
  have hj : IsWeakJet 1 (fun x => (f x : ℂ)) W :=
    ⟨by simp only [hW, h.nil], fun j J hJ =>
      HasWeakDeriv.clm_comp Complex.ofRealCLM (h.cons j J hJ)⟩
  have hn : ∀ (J : List (Fin 2)), (J = [] ∨ ∃ j, J = [j]) → ∀ p,
      eLpNorm (W J) p volume = eLpNorm (V J) p volume := by
    intro J hJ p
    have hm : AEStronglyMeasurable (V J) volume := by
      rcases hJ with rfl | ⟨j, rfl⟩
      · rw [h.nil]; exact aesm h
      · exact (locallyIntegrableOn_univ.1 (weakDeriv h j).2.1).aestronglyMeasurable
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
      (Eventually.of_forall fun x => Complex.norm_real _)
  have hS : sobNorm W 1 = sobNorm V 1 := by
    rw [sobNorm_one, sobNorm_one, hn [] (Or.inl rfl), hn [0] (Or.inr ⟨0, rfl⟩),
      hn [1] (Or.inr ⟨1, rfl⟩)]
  have h4 : eLpNorm (fun x => (f x : ℂ)) 4 volume = eLpNorm f 4 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable (aesm h)) (aesm h)
      (Eventually.of_forall fun x => Complex.norm_real _)
  rw [← h4, ← hS]
  exact hC _ W hj

/-- If `‖f‖_{L⁴ + L^∞} = 0` then `f = 0` almost everywhere. -/
lemma ae_zero_of_normSum {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (h : normSum 4 ⊤ f = 0) : f =ᵐ[volume] 0 := by
  have key : ∀ δ : ℝ≥0, 0 < δ → volume {x | (δ : ℝ≥0∞) + δ ≤ ‖f x‖ₑ} = 0 := by
    intro δ hδ
    have hle : ∀ t : ℝ≥0, 0 < t → t < δ →
        (δ : ℝ≥0∞) ^ 4 * volume {x | (δ : ℝ≥0∞) + δ ≤ ‖f x‖ₑ} ≤ (t : ℝ≥0∞) ^ 4 := by
      intro t ht htδ
      have : normSum 4 ⊤ f < t := by rw [h]; exact_mod_cast ht
      obtain ⟨g, hg⟩ := iInf_lt_iff.1 this
      have hg4 : eLpNorm g 4 volume ≤ t := le_self_add.trans hg.le
      have hinf : eLpNorm (fun x => f x - g x) ⊤ volume < δ :=
        (le_add_self.trans_lt hg).trans (by exact_mod_cast htδ)
      have hm := aestronglyMeasurable_of_eLpNorm_lt_top (hinf.trans ENNReal.coe_lt_top)
      rw [eLpNorm_exponent_top hm] at hinf
      have hae : ∀ᵐ x, ‖f x - g x‖ₑ < δ := by
        filter_upwards [eNorm_ae_le_eLpNormEssSup (fun x => f x - g x) volume] with x hx
        exact hx.trans_lt hinf
      have hsub : volume {x | (δ : ℝ≥0∞) + δ ≤ ‖f x‖ₑ} ≤ volume {x | (δ : ℝ≥0∞) ≤ ‖g x‖ₑ} := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with x hx hfx
        refine le_of_not_gt fun (hgx : ‖g x‖ₑ < δ) => ?_
        have h1 : ‖f x‖ₑ ≤ ‖g x‖ₑ + ‖f x - g x‖ₑ := by
          have := eNorm_add_le (g x) (f x - g x)
          rwa [add_sub_cancel] at this
        exact absurd (hfx.trans h1) (not_le.2 (ENNReal.add_lt_add hgx hx))
      have hc := mul_meas_ge_le_pow_eLpNorm' (μ := volume) (p := 4) (f := g) (by norm_num)
        (by norm_num) (δ : ℝ≥0∞)
      have h4 : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at hc
      exact (mul_le_mul' le_rfl hsub).trans (hc.trans (pow_le_pow_left' hg4 4))
    have h0 : (δ : ℝ≥0∞) ^ 4 * volume {x | (δ : ℝ≥0∞) + δ ≤ ‖f x‖ₑ} = 0 := by
      have hlim : Tendsto (fun n : ℕ => ((δ / (n + 2) : ℝ≥0) : ℝ≥0∞) ^ 4) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (δ / (n + 2) : ℝ≥0)) atTop (𝓝 0) := by
          have := (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat δ)
          simpa using this
        have h2 := ENNReal.Tendsto.pow (n := 4) (ENNReal.tendsto_coe.2 h1)
        simpa using h2
      refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
      refine hle _ (div_pos hδ (by positivity)) (div_lt_self hδ ?_)
      exact_mod_cast (by omega : 1 < n + 2)
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by exact_mod_cast hδ.ne'))
  have : ∀ᵐ x, ∀ n : ℕ, ¬ (((1 / (n + 1) : ℝ≥0)) : ℝ≥0∞) + ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞)
      ≤ ‖f x‖ₑ := by
    refine ae_all_iff.2 fun n => ?_
    rw [ae_iff]
    simpa only [not_not] using key (1 / (n + 1)) (by positivity)
  filter_upwards [this] with x hx
  refine not_not.1 fun h0 => ?_
  have hpos : 0 < ‖f x‖₊ := by simpa using h0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ≥0) (half_pos hpos)
  refine hx n ?_
  have h2 : (1 / (n + 1) : ℝ≥0) + 1 / (n + 1) ≤ ‖f x‖₊ :=
    (add_le_add hn.le hn.le).trans_eq (add_halves _)
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_add]
  exact ENNReal.coe_le_coe.2 h2

/-- Hölder: `‖|f| |w|‖₂ ≤ ‖f‖_{L⁴ + L^∞} a` if `‖w‖₄, ‖w‖₂ ≤ a`. -/
lemma mul_le_normSum {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : Plane → F} {w : Plane → G} {a : ℝ≥0∞} (hf : AEStronglyMeasurable f volume)
    (hw : AEStronglyMeasurable w volume) (h4 : eLpNorm w 4 volume ≤ a)
    (h2 : eLpNorm w 2 volume ≤ a) :
    eLpNorm (fun x => ‖f x‖ * ‖w x‖) 2 volume ≤ normSum 4 ⊤ f * a := by
  have zero_of : f =ᵐ[volume] 0 ∨ w =ᵐ[volume] 0 →
      eLpNorm (fun x => ‖f x‖ * ‖w x‖) 2 volume = 0 := by
    intro h
    have : (fun x => ‖f x‖ * ‖w x‖) =ᵐ[volume] (0 : Plane → ℝ) := by
      rcases h with h | h <;> filter_upwards [h] with x hx <;> simp [hx]
    rw [eLpNorm_congr_ae this, eLpNorm_zero]
  have split : ∀ g : Plane → F, eLpNorm g 4 volume + eLpNorm (fun x => f x - g x) ⊤ volume < ⊤ →
      eLpNorm (fun x => ‖f x‖ * ‖w x‖) 2 volume ≤
        (eLpNorm g 4 volume + eLpNorm (fun x => f x - g x) ⊤ volume) * a := by
    intro g hg
    have hgm := aestronglyMeasurable_of_eLpNorm_lt_top (le_self_add.trans_lt hg)
    have hdm := aestronglyMeasurable_of_eLpNorm_lt_top (le_add_self.trans_lt hg)
    have hm1 : AEStronglyMeasurable (fun x => ‖g x‖ * ‖w x‖) volume := hgm.norm.mul hw.norm
    have hm2 : AEStronglyMeasurable (fun x => ‖f x - g x‖ * ‖w x‖) volume :=
      hdm.norm.mul hw.norm
    have hle : eLpNorm (fun x => ‖f x‖ * ‖w x‖) 2 volume ≤
        eLpNorm (fun x => ‖g x‖ * ‖w x‖ + ‖f x - g x‖ * ‖w x‖) 2 volume := by
      refine eLpNorm_mono (hf.norm.mul hw.norm) fun x => ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using norm_add_le (g x) (f x - g x)
    refine hle.trans ((eLpNorm_add_le (f := fun x => ‖g x‖ * ‖w x‖)
      (g := fun x => ‖f x - g x‖ * ‖w x‖) one_le_two).trans ?_)
    rw [add_mul]
    refine add_le_add ?_ ?_
    · refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hgm.norm hw.norm).trans ?_
      rw [eLpNorm_norm _ hgm, eLpNorm_norm _ hw]
      exact mul_le_mul' le_rfl h4
    · refine (eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2) hdm.norm hw.norm).trans ?_
      rw [eLpNorm_norm _ hdm, eLpNorm_norm _ hw]
      exact mul_le_mul' le_rfl h2
  by_cases ha0 : a = 0
  · rw [zero_of (Or.inr ((eLpNorm_eq_zero_iff two_ne_zero).1 (nonpos_iff_eq_zero.1 (ha0 ▸ h2))))]
    exact bot_le
  by_cases hat : a = ⊤
  · by_cases hN : normSum 4 ⊤ f = 0
    · rw [zero_of (Or.inl (ae_zero_of_normSum hN))]
      exact bot_le
    · rw [hat, ENNReal.mul_top hN]
      exact le_top
  rw [normSum, ENNReal.iInf_mul_of_ne ha0 hat]
  refine le_iInf fun g => ?_
  by_cases hg : eLpNorm g 4 volume + eLpNorm (fun x => f x - g x) ⊤ volume < ⊤
  · exact split g hg
  · rw [not_lt_top_iff.1 hg, ENNReal.top_mul ha0]
    exact le_top

/-- Hölder `L⁴ · L⁴ ⊂ L²` for the pointwise product of norms. -/
lemma mul_le_L4 {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : Plane → F} {w : Plane → G} (hf : AEStronglyMeasurable f volume)
    (hw : AEStronglyMeasurable w volume) :
    eLpNorm (fun x => ‖f x‖ * ‖w x‖) 2 volume ≤ eLpNorm f 4 volume * eLpNorm w 4 volume := by
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf.norm hw.norm).trans ?_
  rw [eLpNorm_norm _ hf, eLpNorm_norm _ hw]

/-- `‖|Φ|² - |Ψ|²‖₂ ≤ ‖|Φ| |Φ - Ψ|‖₂ + ‖|Ψ| |Φ - Ψ|‖₂`. -/
lemma charge_split {Φ Ψ w : Plane → ℂ} (hΦ : AEStronglyMeasurable Φ volume)
    (hΨ : AEStronglyMeasurable Ψ volume) (hw : ∀ x, w x = Φ x - Ψ x) :
    eLpNorm (fun x => ‖Φ x‖ ^ 2 - ‖Ψ x‖ ^ 2) 2 volume ≤
      eLpNorm (fun x => ‖Φ x‖ * ‖w x‖) 2 volume +
        eLpNorm (fun x => ‖Ψ x‖ * ‖w x‖) 2 volume := by
  have hwm : AEStronglyMeasurable w volume := by
    rw [funext hw]; exact hΦ.sub hΨ
  have hm1 : AEStronglyMeasurable (fun x => ‖Φ x‖ * ‖w x‖) volume := hΦ.norm.mul hwm.norm
  have hm2 : AEStronglyMeasurable (fun x => ‖Ψ x‖ * ‖w x‖) volume := hΨ.norm.mul hwm.norm
  have hm : AEStronglyMeasurable (fun x => ‖Φ x‖ ^ 2 - ‖Ψ x‖ ^ 2) volume :=
    (hΦ.norm.pow 2).sub (hΨ.norm.pow 2)
  refine le_trans (eLpNorm_mono hm fun x => ?_) (eLpNorm_add_le (f := fun x => ‖Φ x‖ * ‖w x‖)
    (g := fun x => ‖Ψ x‖ * ‖w x‖) one_le_two)
  have h0 : 0 ≤ ‖Φ x‖ * ‖w x‖ + ‖Ψ x‖ * ‖w x‖ := by positivity
  rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_of_nonneg h0, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖Φ x‖ + ‖Ψ x‖), ← add_mul, hw]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

/-- `‖Ψ₁ - i X - i Y‖₂ ≤ ‖Ψ₁‖₂ + ‖X‖₂ + ‖Y‖₂`. -/
lemma three_le {U U' Z X Y : Plane → ℂ}
    (hX : AEStronglyMeasurable X volume) (hY : AEStronglyMeasurable Y volume)
    (h : (fun x => U x - U' x) =ᵐ[volume] fun x => Z x - Complex.I * X x - Complex.I * Y x) :
    eLpNorm (fun x => U x - U' x) 2 volume ≤
      eLpNorm Z 2 volume + eLpNorm X 2 volume + eLpNorm Y 2 volume := by
  have hI : ∀ Q : Plane → ℂ, AEStronglyMeasurable Q volume →
      eLpNorm (fun x => Complex.I * Q x) 2 volume = eLpNorm Q 2 volume := fun Q hQ =>
    eLpNorm_congr_norm_ae (hQ.const_mul _) hQ (Eventually.of_forall fun x => by simp)
  rw [eLpNorm_congr_ae h, ← hI X hX, ← hI Y hY]
  refine (eLpNorm_sub_le (f := fun x => Z x - Complex.I * X x)
    (g := fun x => Complex.I * Y x) one_le_two).trans
    (add_le_add (eLpNorm_sub_le (f := Z) (g := fun x => Complex.I * X x) one_le_two) le_rfl)

/-- The difference of two weak covariant derivatives, by uniqueness of weak derivatives. -/
lemma covD_diff {a b : Fin 2 → Plane → ℝ} {Φ Ψ UΦ UΨ Zj : Plane → ℂ} {j : Fin 2}
    (h1 : HasWeakCovD univ (conn a) (e j) Φ UΦ) (h2 : HasWeakCovD univ (conn b) (e j) Ψ UΨ)
    (hZ : HasWeakDeriv univ (e j) (fun x => Φ x - Ψ x) Zj) :
    (fun x => UΦ x - UΨ x) =ᵐ[volume] fun x =>
      Zj x - Complex.I * (((a j x - b j x : ℝ) : ℂ) * Φ x) -
        Complex.I * ((b j x : ℂ) * (Φ x - Ψ x)) := by
  have hc : ∀ (c : Fin 2 → Plane → ℝ) (x : Plane), conn c x (e j) = c j x := by
    intro c x
    fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
  have h := (h1.2.sub h2.2).ae_unique isOpen_univ hZ
  rw [Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  simp only [hc] at hx
  push_cast
  linear_combination hx

/-- Measurability of a real function times a complex one. -/
lemma aesm_ofReal_mul {c : Plane → ℝ} {f : Plane → ℂ} (hc : AEStronglyMeasurable c volume)
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x => (c x : ℂ) * f x) volume :=
  (Complex.continuous_ofReal.comp_aestronglyMeasurable hc).mul hf

/-- `‖c f‖₂ = ‖|f| |c|‖₂`. -/
lemma norm_ofReal_mul {c : Plane → ℝ} {f : Plane → ℂ} (hc : AEStronglyMeasurable c volume)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => (c x : ℂ) * f x) 2 volume =
      eLpNorm (fun x => ‖f x‖ * ‖c x‖) 2 volume :=
  eLpNorm_congr_norm_ae (aesm_ofReal_mul hc hf) (hf.norm.mul hc.norm)
    (Eventually.of_forall fun x => by simp [mul_comm])

/-- The final arithmetic of (B.7) and (B.8). -/
lemma arith {K : ℝ≥0∞} (hK : 1 ≤ K) (N B S T : ℝ≥0∞) :
    T + T + K * N * S + K * B * T ≤ 2 * K * (1 + N + B) * (S + T) := by
  have h2 : K ≤ 2 * K := le_mul_of_one_le_left' one_le_two
  have hT : T + T ≤ 2 * K * T := by
    rw [← two_mul]
    exact mul_le_mul' (le_mul_of_one_le_right' hK) le_rfl
  have hN : K * N * S ≤ 2 * K * N * S := mul_le_mul' (mul_le_mul' h2 le_rfl) le_rfl
  have hB : K * B * T ≤ 2 * K * B * T := mul_le_mul' (mul_le_mul' h2 le_rfl) le_rfl
  refine (add_le_add (add_le_add hT hN) hB).trans ?_
  calc 2 * K * T + 2 * K * N * S + 2 * K * B * T
      ≤ 2 * K * T + 2 * K * N * S + 2 * K * B * T + 2 * K * (S + N * T + B * S) := le_self_add
    _ = 2 * K * (1 + N + B) * (S + T) := by ring

end Lipschitz

end Magnetic
