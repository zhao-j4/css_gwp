module

public import css_gwp.Caloric.Defs
import css_gwp.Caloric.LowHigh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frequency envelopes

The least envelope `maxEnv S f`, the `L²_{ds/s}` bound for the envelope of `√f` and the abstract
bootstrap argument with envelopes.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The kernel `min ((r/s)^a) ((s/r)^a)` -/

private lemma min_rpow_eq_exp {a s r : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r) :
    min ((r / s) ^ a) ((s / r) ^ a) = Real.exp (-(a * |Real.log r - Real.log s|)) := by
  rw [Real.rpow_def_of_pos (div_pos hr hs), Real.rpow_def_of_pos (div_pos hs hr),
    Real.log_div hr.ne' hs.ne', Real.log_div hs.ne' hr.ne', ← Real.exp_monotone.map_min]
  congr 1
  rcases le_total (Real.log s) (Real.log r) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right (by nlinarith only [h, ha])]
    ring
  · rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left (by nlinarith only [h, ha])]
    ring

private lemma max_rpow_eq_exp {a s r : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r) :
    max ((r / s) ^ a) ((s / r) ^ a) = Real.exp (a * |Real.log r - Real.log s|) := by
  rw [Real.rpow_def_of_pos (div_pos hr hs), Real.rpow_def_of_pos (div_pos hs hr),
    Real.log_div hr.ne' hs.ne', Real.log_div hs.ne' hr.ne', ← Real.exp_monotone.map_max]
  congr 1
  rcases le_total (Real.log s) (Real.log r) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (by nlinarith only [h, ha])]
    ring
  · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (by nlinarith only [h, ha])]
    ring

/-- `K(s, r) ≤ m(s, s') K(s', r)`. -/
private lemma min_rpow_le_max_mul_min {a s s' r : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hs' : 0 < s')
    (hr : 0 < r) :
    min ((r / s) ^ a) ((s / r) ^ a) ≤
      max ((s' / s) ^ a) ((s / s') ^ a) * min ((r / s') ^ a) ((s' / r) ^ a) := by
  rw [min_rpow_eq_exp ha hs hr, min_rpow_eq_exp ha hs' hr, max_rpow_eq_exp ha hs hs',
    ← Real.exp_add, Real.exp_le_exp]
  have h := abs_sub_le (Real.log r) (Real.log s) (Real.log s')
  rw [abs_sub_comm (Real.log s) (Real.log s')] at h
  nlinarith only [mul_le_mul_of_nonneg_left h ha]

/-- `K(s, r) m(r, s) = 1`. -/
private lemma min_rpow_mul_max {a s r : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r) :
    min ((r / s) ^ a) ((s / r) ^ a) * max ((s / r) ^ a) ((r / s) ^ a) = 1 := by
  rw [min_rpow_eq_exp ha hs hr, max_comm, max_rpow_eq_exp ha hs hr, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero]

/-- A slowly varying function satisfies `K(s, r) g(r) ≤ g(s)`. -/
private lemma SlowlyVarying.kernel_mul_le {S : ℝ} {g : ℝ → ℝ≥0∞} (hg : SlowlyVarying S g)
    {s r : ℝ} (hs : s ∈ Ioc 0 S) (hr : r ∈ Ioc 0 S) :
    ENNReal.ofReal (min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ))) * g r ≤ g s := by
  have ha : (0 : ℝ) ≤ 1 / 1000 := by norm_num
  have hK : 0 ≤ min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ)) :=
    le_min (Real.rpow_nonneg (div_pos hr.1 hs.1).le _)
      (Real.rpow_nonneg (div_pos hs.1 hr.1).le _)
  refine (mul_le_mul' le_rfl (hg r hr s hs)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hK, min_rpow_mul_max ha hs.1 hr.1, ENNReal.ofReal_one,
    one_mul]

private lemma le_maxEnv {S : ℝ} {f : ℝ → ℝ≥0∞} {s : ℝ} (hs : s ∈ Ioc 0 S) : f s ≤ maxEnv S f s := by
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 S) =>
    ENNReal.ofReal (min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ))) * f r) s hs)
  rw [div_self hs.1.ne', Real.one_rpow, min_self, ENNReal.ofReal_one, one_mul]

/-- `maxEnv S f` is the least envelope of `f`, if `f` has an envelope at all. -/
theorem isEnvelope_maxEnv {S : ℝ} {f c : ℝ → ℝ≥0∞} (hc : IsEnvelope S c f) :
    IsEnvelope S (maxEnv S f) f ∧ ∀ s ∈ Ioc 0 S, maxEnv S f s ≤ c s := by
  have hleast : ∀ s ∈ Ioc 0 S, maxEnv S f s ≤ c s := fun s hs =>
    iSup₂_le fun r hr =>
      (mul_le_mul' le_rfl (hc.under r hr)).trans (hc.slow.kernel_mul_le hs hr)
  refine ⟨⟨fun s hs => ne_top_of_le_ne_top (hc.finite s hs) (hleast s hs), ?_,
    fun s hs => le_maxEnv hs⟩, hleast⟩
  intro s hs s' hs'
  refine iSup₂_le fun r hr => ?_
  have ha : (0 : ℝ) ≤ 1 / 1000 := by norm_num
  have hm : 0 ≤ max ((s' / s) ^ (1 / 1000 : ℝ)) ((s / s') ^ (1 / 1000 : ℝ)) :=
    le_max_of_le_left (Real.rpow_nonneg (div_pos hs'.1 hs.1).le _)
  calc ENNReal.ofReal (min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ))) * f r
      ≤ ENNReal.ofReal (max ((s' / s) ^ (1 / 1000 : ℝ)) ((s / s') ^ (1 / 1000 : ℝ))) *
          (ENNReal.ofReal (min ((r / s') ^ (1 / 1000 : ℝ)) ((s' / r) ^ (1 / 1000 : ℝ))) *
            f r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hm]
        gcongr
        exact min_rpow_le_max_mul_min ha hs.1 hs'.1 hr.1
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 S) =>
          ENNReal.ofReal (min ((r / s') ^ (1 / 1000 : ℝ)) ((s' / r) ^ (1 / 1000 : ℝ))) * f r) r hr

/-- Abstract bootstrap argument (`lem:abs-env-boot`), with explicit constant. `f` must have an envelope. -/
theorem envelope_bootstrap {S : ℝ} {f g : ℝ → ℝ≥0∞} {K ε : ℝ≥0} (hε : ε < 1)
    (hf : ∃ c, IsEnvelope S c f) (hg : SlowlyVarying S g)
    (h : ∀ c, IsEnvelope S c f → ∀ s ∈ Ioc 0 S, f s ≤ K * g s + ε * c s) :
    ∀ s ∈ Ioc 0 S, f s ≤ (K / (1 - ε) : ℝ≥0) * g s := by
  intro s hs
  obtain ⟨c₀, hc₀⟩ := hf
  have henv := (isEnvelope_maxEnv hc₀).1
  set c := maxEnv S f with hc
  have hcs : c s ≤ K * g s + ε * c s := by
    refine iSup₂_le fun r hr => ?_
    refine (mul_le_mul' le_rfl (h c henv r hr)).trans ?_
    rw [mul_add, mul_left_comm, mul_left_comm _ (ε : ℝ≥0∞)]
    exact add_le_add (mul_le_mul' le_rfl (hg.kernel_mul_le hs hr))
      (mul_le_mul' le_rfl (henv.slow.kernel_mul_le hs hr))
  have hfin : c s ≠ ⊤ := henv.finite s hs
  have h1 : ((1 - ε : ℝ≥0) : ℝ≥0∞) * c s ≤ K * g s := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.sub_mul fun _ _ => hfin, one_mul]
    exact tsub_le_iff_right.2 hcs
  have hne : (1 - ε : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hε).ne'
  refine (henv.under s hs).trans ?_
  rw [ENNReal.coe_div hne, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hne)) (Or.inl ENNReal.coe_ne_top),
    mul_comm]
  exact h1

/-! ### The `L²_{ds/s}` bound for the envelope of `√f` -/

/-- `∫ ds/s = ∞` near `0`. -/
private lemma lintegral_Ioo_inv {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal s⁻¹ = ⊤ := by
  by_contra h
  have h1 : IntegrableOn (fun s : ℝ => s⁻¹) (Ioo 0 t) := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => inv_nonneg.2 hs.1.le)]
    exact Ne.lt_top h
  have h2 : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo 0 t) := by
    simpa only [Real.rpow_neg_one] using h1
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).1 h2)

/-- `∫ (s/S)^b ds/s` over `(0, S)` is at most `1/b`. -/
private lemma lintegral_rpow_div_le {b S : ℝ} (hb : 0 < b) (hS : 0 < S) :
    ∫⁻ s in Ioo 0 S, ENNReal.ofReal ((s / S) ^ b) * ENNReal.ofReal s⁻¹ ≤ ENNReal.ofReal b⁻¹ := by
  have h : ∫⁻ s in Ioo 0 S, ENNReal.ofReal ((s / S) ^ b) * ENNReal.ofReal s⁻¹ =
      ∫⁻ s in Ioo 0 S, ENNReal.ofReal (S ^ b)⁻¹ * ENNReal.ofReal (s ^ (b - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h1 : 0 ≤ (s / S) ^ b := Real.rpow_nonneg (div_pos hs.1 hS).le _
    have h2 : 0 ≤ (S ^ b)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hS.le _)
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, Real.div_rpow hs.1.le hS.le,
      Real.rpow_sub_one hs.1.ne']
    congr 1
    ring
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow_sub_one hb hS.le,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg hS.le _))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := (Real.rpow_pos_of_pos hS b).ne'
  field_simp

/-- `∫ (σ/s)^b ds/s` over `(σ, ∞)` is at most `1/b`. -/
private lemma lintegral_Ioi_rpow_div {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    ∫⁻ s in Ioi σ, ENNReal.ofReal ((σ / s) ^ b) * ENNReal.ofReal s⁻¹ = ENNReal.ofReal b⁻¹ := by
  have h : ∫⁻ s in Ioi σ, ENNReal.ofReal ((σ / s) ^ b) * ENNReal.ofReal s⁻¹ =
      ∫⁻ s in Ioi σ, ENNReal.ofReal (σ ^ b) * ENNReal.ofReal (s ^ (-b - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hσ.trans hs
    have h1 : 0 ≤ (σ / s) ^ b := Real.rpow_nonneg (div_pos hσ hs0).le _
    have h2 : 0 ≤ σ ^ b := Real.rpow_nonneg hσ.le _
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, Real.div_rpow hσ.le hs0.le,
      Real.rpow_sub_one hs0.ne', Real.rpow_neg hs0.le]
    congr 1
    ring
  have hlt : -b - 1 < -1 := by linarith
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hσ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        Real.rpow_nonneg (hσ.trans hs).le _),
    integral_Ioi_rpow_of_lt hlt hσ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hσ.le _)]
  congr 1
  rw [show -b - 1 + 1 = -b by ring, Real.rpow_neg hσ.le]
  have := (Real.rpow_pos_of_pos hσ b).ne'
  field_simp

/-- The kernel `min ((σ/s)^b) ((s/σ)^b)` has `L¹_{ds/s}` norm at most `2/b`. -/
private lemma lintegral_min_rpow_le {b σ S : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    ∫⁻ s in Ioo 0 S, ENNReal.ofReal (min ((σ / s) ^ b) ((s / σ) ^ b)) * ENNReal.ofReal s⁻¹ ≤
      ENNReal.ofReal b⁻¹ + ENNReal.ofReal b⁻¹ := by
  set F : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (min ((σ / s) ^ b) ((s / σ) ^ b)) * ENNReal.ofReal s⁻¹ with hF
  have hsub : Ioo 0 S ⊆ Ioo 0 σ ∪ Ici σ := fun x hx => by
    rcases lt_or_ge x σ with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr h
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le F _ _).trans (add_le_add ?_ ?_))
  · refine le_trans (setLIntegral_mono' measurableSet_Ioo fun s _ => ?_)
      (lintegral_rpow_div_le hb hσ)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl
  · rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_Ioi_rpow_div hb hσ]
    refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl

/-- The core of the `L²_{ds/s}` bound: the pointwise estimate of `K(s, r)^2 f(r)` by a quantity
that does not depend on `r`. -/
private lemma kernel_mul_le_majorant {b S s r : ℝ} {f f' : ℝ → ℝ} (hb : 0 < b)
    (hf0 : ∀ s ∈ Ioc 0 S, 0 ≤ f s) (hfc : ContinuousOn f (Ioc 0 S))
    (hfd : ∀ s ∈ Ioo 0 S, HasDerivAt f (f' s) s) (hf' : IntegrableOn f' (Ioo 0 S))
    (hI : ∫⁻ s in Ioo 0 S, ENNReal.ofReal (f s) * ENNReal.ofReal s⁻¹ ≠ ⊤)
    (hs : s ∈ Ioo 0 S) (hr : r ∈ Ioc 0 S) :
    ENNReal.ofReal (min ((r / s) ^ b) ((s / r) ^ b) * f r) ≤
      (∫⁻ σ in Ioo 0 S, ENNReal.ofReal (min ((σ / s) ^ b) ((s / σ) ^ b)) *
        (ENNReal.ofReal b * (ENNReal.ofReal (f σ) * ENNReal.ofReal σ⁻¹) + ‖f' σ‖ₑ)) +
      ENNReal.ofReal ((s / S) ^ b) * ENNReal.ofReal (f S) := by
  have hS : 0 < S := hs.1.trans hs.2
  set H : ℝ → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal b * (ENNReal.ofReal (f σ) * ENNReal.ofReal σ⁻¹) + ‖f' σ‖ₑ with hH
  -- the derivative of `(σ/s)^c f σ` for an exponent `c = ± b`
  have key : ∀ (c u v : ℝ), |c| = b → 0 < u → u ≤ v → v ≤ S →
      ENNReal.ofReal |(v / s) ^ c * f v - (u / s) ^ c * f u| ≤
        ∫⁻ σ in Ioo u v, ENNReal.ofReal ((σ / s) ^ c) * H σ := by
    intro c u v hc hu huv hvS
    set g : ℝ → ℝ := fun σ => (σ / s) ^ c * f σ
    set g' : ℝ → ℝ := fun σ => (σ / s) ^ c * (c * (f σ * σ⁻¹) + f' σ)
    have hsub : Icc u v ⊆ Ioc 0 S := fun x hx => ⟨hu.trans_le hx.1, hx.2.trans hvS⟩
    have hwc : ContinuousOn (fun σ : ℝ => (σ / s) ^ c) (Icc u v) :=
      (continuousOn_id.div_const s).rpow_const fun x hx =>
        Or.inl (div_pos (hsub hx).1 hs.1).ne'
    have hgc : ContinuousOn g (Icc u v) := hwc.mul (hfc.mono hsub)
    have hgd : ∀ σ ∈ Ioo u v, HasDerivAt g (g' σ) σ := by
      intro σ hσ
      have hσ0 : 0 < σ := hu.trans hσ.1
      have h1 := ((hasDerivAt_id σ).div_const s).rpow_const (p := c)
        (Or.inl (div_pos hσ0 hs.1).ne')
      refine (h1.mul (hfd σ ⟨hσ0, hσ.2.trans_le hvS⟩)).congr_deriv ?_
      simp only [g', id]
      rw [Real.rpow_sub_one (div_pos hσ0 hs.1).ne']
      have := hs.1.ne'
      have := hσ0.ne'
      field_simp
    have hf'int : IntegrableOn f' (Ioo u v) :=
      hf'.mono_set (Ioo_subset_Ioo hu.le hvS)
    have hg'int : IntegrableOn g' (Ioo u v) := by
      have h1 : IntegrableOn (fun σ => (σ / s) ^ c * (c * (f σ * σ⁻¹))) (Ioo u v) := by
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
        exact hwc.mul (continuousOn_const.mul ((hfc.mono hsub).mul
          (continuousOn_id.inv₀ fun x hx => (hsub hx).1.ne')))
      have h2 : IntegrableOn (fun σ => (σ / s) ^ c * f' σ) (Ioo u v) := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
        refine Integrable.bdd_mul (c := M) hf'int ?_ ?_
        · exact (hwc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
        · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
            hM x (Ioo_subset_Icc_self hx)
      refine (h1.add h2).congr (Eventually.of_forall fun σ => ?_)
      simp only [g', Pi.add_apply]
      ring
    have hint : IntervalIntegrable g' volume u v :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).2 hg'int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hgc hgd hint
    change ENNReal.ofReal |g v - g u| ≤ _
    rw [← hftc, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
      ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      (setLIntegral_mono' measurableSet_Ioo fun σ hσ => ?_)
    have hσ0 : 0 < σ := hu.trans hσ.1
    have hw : 0 ≤ (σ / s) ^ c := Real.rpow_nonneg (div_pos hσ0 hs.1).le _
    have hfσ : 0 ≤ f σ := hf0 σ ⟨hσ0, hσ.2.le.trans hvS⟩
    simp only [g', hH]
    rw [eNorm_mul, Real.eNorm_of_nonneg hw]
    refine mul_le_mul' le_rfl ((eNorm_add_le _ _).trans (add_le_add (le_of_eq ?_) le_rfl))
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs c, hc,
      Real.eNorm_of_nonneg (mul_nonneg hfσ (inv_nonneg.2 hσ0.le)), ENNReal.ofReal_mul hfσ]
  have hfr : 0 ≤ f r := hf0 r hr
  rcases le_total r s with hrs | hsr
  · -- `r ≤ s`: integrate from `0`
    refine le_add_right ?_
    have hmin : min ((r / s) ^ b) ((s / r) ^ b) ≤ (r / s) ^ b := min_le_left _ _
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmin hfr)).trans ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hsmall : ∃ u ∈ Ioo 0 r, f u ≤ ε := by
      by_contra hcon
      simp only [not_exists, not_and, not_le] at hcon
      refine hI (top_le_iff.1 ?_)
      calc (⊤ : ℝ≥0∞) = ∫⁻ σ in Ioo 0 r, (ε : ℝ≥0∞) * ENNReal.ofReal σ⁻¹ := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_Ioo_inv hr.1,
              ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε.ne')]
        _ ≤ ∫⁻ σ in Ioo 0 r, ENNReal.ofReal (f σ) * ENNReal.ofReal σ⁻¹ := by
            refine setLIntegral_mono' measurableSet_Ioo fun σ hσ => mul_le_mul' ?_ le_rfl
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (hcon σ hσ).le
        _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_right hr.2)
    obtain ⟨u, hu, hfu⟩ := hsmall
    have hfu0 : 0 ≤ f u := hf0 u ⟨hu.1, hu.2.le.trans hr.2⟩
    have hwu : (u / s) ^ b ≤ 1 :=
      Real.rpow_le_one (div_pos hu.1 hs.1).le ((div_le_one hs.1).2 (hu.2.le.trans hrs)) hb.le
    have h1 : (r / s) ^ b * f r ≤ |(r / s) ^ b * f r - (u / s) ^ b * f u| + ε := by
      have h2 : (u / s) ^ b * f u ≤ ε := (mul_le_of_le_one_left hfu0 hwu).trans hfu
      have h3 := le_abs_self ((r / s) ^ b * f r - (u / s) ^ b * f u)
      linarith only [h2, h3]
    refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_coe_nnreal]
    refine add_le_add ((key b u r (abs_of_pos hb) hu.1 hu.2.le hr.2).trans ?_) le_rfl
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun σ hσ => ?_)
      (lintegral_mono_set (Ioo_subset_Ioo hu.1.le (hrs.trans hs.2.le)))
    have hσ0 : 0 < σ := hu.1.trans hσ.1
    have hσs : σ ≤ s := hσ.2.le.trans hrs
    have hmin' : min ((σ / s) ^ b) ((s / σ) ^ b) = (σ / s) ^ b := by
      refine min_eq_left (Real.rpow_le_rpow (div_pos hσ0 hs.1).le ?_ hb.le)
      exact ((div_le_one hs.1).2 hσs).trans ((one_le_div hσ0).2 hσs)
    rw [hmin']
  · -- `s ≤ r`: integrate up to `S`
    have hmin : min ((r / s) ^ b) ((s / r) ^ b) ≤ (r / s) ^ (-b) := by
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [Real.rpow_neg (div_pos hr.1 hs.1).le, ← Real.inv_rpow (div_pos hr.1 hs.1).le, inv_div]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmin hfr)).trans ?_
    have hSS : (S / s) ^ (-b) = (s / S) ^ b := by
      rw [Real.rpow_neg (div_pos hS hs.1).le, ← Real.inv_rpow (div_pos hS hs.1).le, inv_div]
    have h1 : (r / s) ^ (-b) * f r ≤
        |(S / s) ^ (-b) * f S - (r / s) ^ (-b) * f r| + (s / S) ^ b * f S := by
      rw [hSS]
      have h3 := neg_le_abs ((s / S) ^ b * f S - (r / s) ^ (-b) * f r)
      linarith only [h3]
    refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hs.1 hS).le _)]
    refine add_le_add ((key (-b) r S (by rw [abs_neg, abs_of_pos hb]) hr.1 hr.2 le_rfl).trans ?_)
      le_rfl
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun σ hσ => ?_)
      (lintegral_mono_set (Ioo_subset_Ioo_left hr.1.le))
    have hσ0 : 0 < σ := hr.1.trans hσ.1
    have hsσ : s ≤ σ := hsr.trans hσ.1.le
    have hmin' : min ((σ / s) ^ b) ((s / σ) ^ b) = (σ / s) ^ (-b) := by
      rw [Real.rpow_neg (div_pos hσ0 hs.1).le, ← Real.inv_rpow (div_pos hσ0 hs.1).le, inv_div]
      refine min_eq_right (Real.rpow_le_rpow (div_pos hs.1 hσ0).le ?_ hb.le)
      exact ((div_le_one hσ0).2 hsσ).trans ((one_le_div hs.1).2 hsσ)
    rw [hmin']

/-- The value at the endpoint is controlled by the two integrals. -/
private lemma ofReal_endpoint_le {S : ℝ} {f f' : ℝ → ℝ} (hS : 0 < S)
    (hfc : ContinuousOn f (Ioc 0 S))
    (hfd : ∀ s ∈ Ioo 0 S, HasDerivAt f (f' s) s) (hf' : IntegrableOn f' (Ioo 0 S)) :
    ENNReal.ofReal (f S) ≤
      2 * (∫⁻ s in Ioo 0 S, ENNReal.ofReal (f s) * ENNReal.ofReal s⁻¹) +
        ∫⁻ s in Ioo 0 S, ‖f' s‖ₑ := by
  set I := ∫⁻ s in Ioo 0 S, ENNReal.ofReal (f s) * ENNReal.ofReal s⁻¹ with hI
  set J := ∫⁻ s in Ioo 0 S, ‖f' s‖ₑ with hJ
  have hhalf : 0 < S / 2 := half_pos hS
  have hpt : ∀ σ ∈ Ioo (S / 2) S, ENNReal.ofReal (f S) ≤ ENNReal.ofReal (f σ) + J := by
    intro σ hσ
    have hσ0 : 0 < σ := hhalf.trans hσ.1
    have hsub : Icc σ S ⊆ Ioc 0 S := fun x hx => ⟨hσ0.trans_le hx.1, hx.2⟩
    have hint : IntervalIntegrable f' volume σ S :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hσ.2.le).2
        (hf'.mono_set (Ioo_subset_Ioo_left hσ0.le))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ.2.le (hfc.mono hsub)
      (fun x hx => hfd x ⟨hσ0.trans hx.1, hx.2⟩) hint
    have h1 : f S ≤ f σ + |∫ x in σ..S, f' x| := by
      have := le_abs_self (∫ x in σ..S, f' x)
      rw [hftc] at this ⊢
      linarith only [this]
    refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans
      (add_le_add le_rfl ?_))
    rw [intervalIntegral.integral_of_le hσ.2.le, integral_Ioc_eq_integral_Ioo,
      ← Real.eNorm_eq_ofReal_abs]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono_set (Ioo_subset_Ioo_left hσ0.le))
  have hvol : volume (Ioo (S / 2) S) = ENNReal.ofReal (S / 2) := by
    rw [Real.volume_Ioo, sub_half]
  have h1 : ENNReal.ofReal (f S) * ENNReal.ofReal (S / 2) ≤
      (2 * I + J) * ENNReal.ofReal (S / 2) := by
    have h2 : ∫⁻ σ in Ioo (S / 2) S, ENNReal.ofReal (f σ) ≤ ENNReal.ofReal S * I := by
      rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun σ hσ => ?_)
        (lintegral_mono_set (Ioo_subset_Ioo_left hhalf.le))
      have hσ0 : 0 < σ := hhalf.trans hσ.1
      rw [mul_left_comm, ← ENNReal.ofReal_mul hS.le]
      refine le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 ?_)
      rw [← div_eq_mul_inv]
      exact (one_le_div hσ0).2 hσ.2.le
    calc ENNReal.ofReal (f S) * ENNReal.ofReal (S / 2)
        = ∫⁻ _ in Ioo (S / 2) S, ENNReal.ofReal (f S) := by rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ σ in Ioo (S / 2) S, (ENNReal.ofReal (f σ) + J) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = (∫⁻ σ in Ioo (S / 2) S, ENNReal.ofReal (f σ)) + J * ENNReal.ofReal (S / 2) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol]
      _ ≤ ENNReal.ofReal S * I + J * ENNReal.ofReal (S / 2) := add_le_add h2 le_rfl
      _ = (2 * I + J) * ENNReal.ofReal (S / 2) := by
          have : ENNReal.ofReal S = 2 * ENNReal.ofReal (S / 2) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
            congr 1
            ring
          rw [this]
          ring
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hhalf).ne'
    ENNReal.ofReal_ne_top).1 h1

/-- Abstract `L²_{ds/s}` bound for the envelope of `√f`: it is controlled by
`∫₀^S f ds/s + ∫₀^S |s f'| ds/s` (`lem:abs-env-dyadic`). -/
theorem maxEnv_L2_bound : ∃ C : ℝ≥0, ∀ (S : ℝ) (f f' : ℝ → ℝ), 0 < S → (∀ s ∈ Ioc 0 S, 0 ≤ f s) →
    ContinuousOn f (Ioc 0 S) → (∀ s ∈ Ioo 0 S, HasDerivAt f (f' s) s) →
    ∫⁻ s in Ioo 0 S, maxEnv S (fun r => ENNReal.ofReal (√(f r))) s ^ 2 * ENNReal.ofReal s⁻¹ ≤
      C * ((∫⁻ s in Ioo 0 S, ENNReal.ofReal (f s) * ENNReal.ofReal s⁻¹) +
        ∫⁻ s in Ioo 0 S, ‖s * f' s‖ₑ * ENNReal.ofReal s⁻¹) := by
  refine ⟨1500, fun S f f' hS hf0 hfc hfd => ?_⟩
  set I := ∫⁻ s in Ioo 0 S, ENNReal.ofReal (f s) * ENNReal.ofReal s⁻¹ with hI
  have hJeq : ∫⁻ s in Ioo 0 S, ‖s * f' s‖ₑ * ENNReal.ofReal s⁻¹ = ∫⁻ s in Ioo 0 S, ‖f' s‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [eNorm_mul, Real.eNorm_of_nonneg hs.1.le, mul_right_comm,
      ← ENNReal.ofReal_mul hs.1.le, mul_inv_cancel₀ hs.1.ne', ENNReal.ofReal_one, one_mul]
  rw [hJeq]
  set J := ∫⁻ s in Ioo 0 S, ‖f' s‖ₑ with hJ
  by_cases htop : I + J = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  obtain ⟨hItop, hJtop⟩ := ENNReal.add_ne_top.1 htop
  have hf'm : AEStronglyMeasurable f' (volume.restrict (Ioo 0 S)) :=
    (measurable_deriv f).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (hfd s hs).deriv)
  have hf' : IntegrableOn f' (Ioo 0 S) := ⟨hf'm, Ne.lt_top hJtop⟩
  set b : ℝ := 1 / 500 with hb
  have hb0 : 0 < b := by norm_num [hb]
  set H : ℝ → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal b * (ENNReal.ofReal (f σ) * ENNReal.ofReal σ⁻¹) + ‖f' σ‖ₑ with hH
  set k : ℝ → ℝ → ℝ≥0∞ := fun s σ => ENNReal.ofReal (min ((σ / s) ^ b) ((s / σ) ^ b)) with hk
  set B : ℝ → ℝ≥0∞ := fun s =>
    (∫⁻ σ in Ioo 0 S, k s σ * H σ) + ENNReal.ofReal ((s / S) ^ b) * ENNReal.ofReal (f S) with hB
  have hpt : ∀ s ∈ Ioo 0 S, maxEnv S (fun r => ENNReal.ofReal (√(f r))) s ^ 2 ≤ B s := by
    intro s hs
    have h1 : maxEnv S (fun r => ENNReal.ofReal (√(f r))) s ≤ B s ^ ((2 : ℕ) : ℝ)⁻¹ := by
      refine iSup₂_le fun r hr => ?_
      rw [← ENNReal.pow_le_pow_left_iff (two_ne_zero), ENNReal.rpow_inv_natCast_pow two_ne_zero _]
      have hx : 0 ≤ (r / s) ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (div_pos hr.1 hs.1).le _
      have hy : 0 ≤ (s / r) ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (div_pos hs.1 hr.1).le _
      have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 1000 : ℝ)) ^ 2 = x ^ b := fun x hx => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        congr 1
        norm_num [hb]
      have hmin : min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ)) ^ 2 =
          min ((r / s) ^ b) ((s / r) ^ b) := by
        rw [← hsq _ (div_pos hr.1 hs.1).le, ← hsq _ (div_pos hs.1 hr.1).le]
        exact (pow_left_monotoneOn (n := 2)).map_min hx hy
      rw [← ENNReal.ofReal_mul (le_min hx hy), ← ENNReal.ofReal_pow
        (mul_nonneg (le_min hx hy) (Real.sqrt_nonneg _)), mul_pow, hmin,
        Real.sq_sqrt (hf0 r hr)]
      exact kernel_mul_le_majorant hb0 hf0 hfc hfd hf' hItop hs hr
    refine (pow_le_pow_left' h1 2).trans_eq ?_
    exact ENNReal.rpow_inv_natCast_pow two_ne_zero _
  -- integrate the majorant
  have hfm : AEMeasurable f (volume.restrict (Ioo 0 S)) :=
    (hfc.mono Ioo_subset_Ioc_self).aemeasurable measurableSet_Ioo
  have hHm : AEMeasurable H (volume.restrict (Ioo 0 S)) :=
    ((hfm.ennreal_ofReal.mul (by fun_prop)).const_mul _).add hf'm.eNorm
  have hkm : Measurable (Function.uncurry k) := by
    simp only [hk, Function.uncurry_def]
    fun_prop
  have hwm : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹ := by fun_prop
  have hprod : AEMeasurable (Function.uncurry fun s σ => k s σ * H σ * ENNReal.ofReal s⁻¹)
      ((volume.restrict (Ioo 0 S)).prod (volume.restrict (Ioo 0 S))) :=
    (hkm.aemeasurable.mul (hHm.comp_snd)).mul (hwm.comp measurable_fst).aemeasurable
  have hsplit : ∫⁻ s in Ioo 0 S, B s * ENNReal.ofReal s⁻¹ =
      (∫⁻ s in Ioo 0 S, ∫⁻ σ in Ioo 0 S, k s σ * H σ * ENNReal.ofReal s⁻¹) +
        (∫⁻ s in Ioo 0 S, ENNReal.ofReal ((s / S) ^ b) * ENNReal.ofReal s⁻¹) *
          ENNReal.ofReal (f S) := by
    have h1 : ∀ s, B s * ENNReal.ofReal s⁻¹ =
        (∫⁻ σ in Ioo 0 S, k s σ * H σ * ENNReal.ofReal s⁻¹) +
          ENNReal.ofReal ((s / S) ^ b) * ENNReal.ofReal s⁻¹ * ENNReal.ofReal (f S) := by
      intro s
      simp only [hB]
      rw [add_mul, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_right_comm
        (ENNReal.ofReal ((s / S) ^ b))]
    simp_rw [h1]
    rw [lintegral_add_right _ (by fun_prop), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hswap : ∫⁻ s in Ioo 0 S, ∫⁻ σ in Ioo 0 S, k s σ * H σ * ENNReal.ofReal s⁻¹ ≤
      (ENNReal.ofReal b⁻¹ + ENNReal.ofReal b⁻¹) * ∫⁻ σ in Ioo 0 S, H σ := by
    rw [lintegral_lintegral_swap hprod, ← lintegral_const_mul' _ _
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)]
    refine setLIntegral_mono' measurableSet_Ioo fun σ hσ => ?_
    have h1 : ∀ s, k s σ * H σ * ENNReal.ofReal s⁻¹ = k s σ * ENNReal.ofReal s⁻¹ * H σ :=
      fun s => mul_right_comm _ _ _
    have h2 : Measurable fun s => k s σ * ENNReal.ofReal s⁻¹ :=
      (hkm.comp measurable_prodMk_right).mul hwm
    simp_rw [h1]
    rw [lintegral_mul_const _ h2]
    exact mul_le_mul' (lintegral_min_rpow_le hb0 hσ.1) le_rfl
  have hHint : ∫⁻ σ in Ioo 0 S, H σ = ENNReal.ofReal b * I + J := by
    simp only [hH]
    rw [lintegral_add_right' _ hf'm.eNorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs =>
    mul_le_mul' (hpt s hs) le_rfl).trans ?_
  rw [hsplit]
  refine (add_le_add hswap (mul_le_mul' (lintegral_rpow_div_le hb0 hS)
    (ofReal_endpoint_le hS hfc hfd hf'))).trans ?_
  rw [hHint]
  have hbinv : ENNReal.ofReal b⁻¹ = 500 := by
    rw [show b⁻¹ = ((500 : ℕ) : ℝ) by norm_num [hb], ENNReal.ofReal_natCast]
    norm_num
  have hbb : (500 : ℝ≥0∞) * ENNReal.ofReal b = 1 := by
    rw [← hbinv, ← ENNReal.ofReal_mul (inv_nonneg.2 hb0.le), inv_mul_cancel₀ hb0.ne',
      ENNReal.ofReal_one]
  rw [hbinv]
  calc (500 + 500 : ℝ≥0∞) * (ENNReal.ofReal b * I + J) + 500 * (2 * I + J)
      = 2 * (500 * ENNReal.ofReal b) * I + 1000 * I + 1500 * J := by ring
    _ = 1002 * I + 1500 * J := by
        rw [hbb]
        ring
    _ ≤ 1500 * I + 1500 * J := by
        gcongr
        norm_num
    _ = ((1500 : ℝ≥0) : ℝ≥0∞) * (I + J) := by
        rw [ENNReal.coe_ofNat, mul_add]

end Magnetic
