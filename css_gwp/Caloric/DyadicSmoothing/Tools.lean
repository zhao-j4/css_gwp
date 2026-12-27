module

public import css_gwp.Caloric.SmoothExt
public import css_gwp.Caloric.GaussTension.Duhamel
public import css_gwp.Caloric.Energy
public import css_gwp.Caloric.GradientSmoothing
public import css_gwp.Caloric.ScalarBounds
public import css_gwp.Caloric.HigherEnergy.Slices
public import css_gwp.Magnetic.BilinearInterpolation
public import css_gwp.Magnetic.Parabolic.DiffTerms
public import css_gwp.Magnetic.Analysis.CovJet
public import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.DuhamelMinkowski

/-!
# Dyadic smoothing: tools and the Gauss tension field envelope bound

A slightly longer extension, facts on frequency envelopes, an `L⁴` interpolation inequality for
time slices, Minkowski's inequality for Duhamel integrals, and `eq:gauss-env`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat HigherEnergyAux

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-- The condition `𝔈(S)` is open: an extension to `[0, S]` is an extension to a longer interval. -/
theorem IsSmoothExt.exists_longer {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) :
    ∃ S', S < S' ∧ IsSmoothExt lam S' X A φ := by
  have hS := (h.basic hlam).1
  obtain ⟨T, hT, hf⟩ := h.flow
  have hc : ContinuousAt (fun S' : ℝ => ENNReal.ofReal ((1 / 2) / S')) S :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id hS.ne')
  have h1 : ∀ᶠ S' in 𝓝 S, 1 + X.higgsEnergy lam + ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 <
      ENNReal.ofReal ((1 / 2) / S') := hc.eventually (eventually_gt_nhds h.mem)
  have h2 : ∀ᶠ S' in 𝓝[>] S, S < S' ∧ S' < T ∧ 1 + X.higgsEnergy lam +
      ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 < ENNReal.ofReal ((1 / 2) / S') := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hT),
      mem_nhdsWithin_of_mem_nhds h1] with S' a b c
    exact ⟨a, b, c⟩
  obtain ⟨S', a, b, c⟩ := h2.exists
  exact ⟨S', a, c, T, b, hf⟩

/-! ### Envelopes -/

/-- An envelope grows at most like `(t/r)^{1/1000}` towards smaller times. -/
theorem IsEnvelope.le_of_le {S : ℝ} {c f : ℝ → ℝ≥0∞} (hc : IsEnvelope S c f) {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ S) :
    c r ≤ ENNReal.ofReal ((t / r) ^ (1 / 1000 : ℝ)) * c t := by
  have h := hc.slow r ⟨hr, hrt.trans ht⟩ t ⟨hr.trans_le hrt, ht⟩
  have h1 : (r / t) ^ (1 / 1000 : ℝ) ≤ (t / r) ^ (1 / 1000 : ℝ) := by
    have ht0 : 0 < t := hr.trans_le hrt
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    exact ((div_le_one ht0).2 hrt).trans ((one_le_div hr).2 hrt)
  rwa [max_eq_left h1] at h

/-- An envelope is comparable on dyadic intervals. -/
theorem IsEnvelope.le_two_mul {S : ℝ} {c f : ℝ → ℝ≥0∞} (hc : IsEnvelope S c f) {r t : ℝ}
    (ht0 : 0 < t) (hr : t / 4 ≤ r) (hrt : r ≤ t) (ht : t ≤ S) : c r ≤ 2 * c t := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  refine (hc.le_of_le hr0 hrt ht).trans (mul_le_mul_left ?_ _)
  have h1 : (t / r) ^ (1 / 1000 : ℝ) ≤ 2 := by
    have h2 : t / r ≤ 4 := by
      rw [div_le_iff₀ hr0]; linarith
    refine (Real.rpow_le_rpow (by positivity) h2 (by norm_num)).trans ?_
    have h3 : (4 : ℝ) ^ (1 / 1000 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h3.trans_eq h4
  simpa using ENNReal.ofReal_le_ofReal h1

private lemma le_rpow_add_sq (a b : ℝ≥0∞) : a ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
  have h : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc a = (a ^ 2) ^ (1 / 2 : ℝ) := h.symm
    _ ≤ _ := ENNReal.rpow_le_rpow le_self_add (by norm_num)

/-- The covariant Hessian part of the energy profile. -/
theorem parNorm_two_le_rootProfile (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (s : ℝ) :
    parNorm A (-(1 / 2)) 2 2 φ s ≤ rootProfile X A φ s := by
  rw [rootProfile, energyProfile, add_comm]
  exact le_rpow_add_sq _ _

/-- The Gauss tension part of the energy profile. -/
theorem gradNorm_two_le_rootProfile (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (s : ℝ) :
    ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * gradNorm 2 2 (heat s X.G) ≤ rootProfile X A φ s := by
  rw [rootProfile, energyProfile]
  exact le_rpow_add_sq _ _

/-! ### Powers -/

/-- Division by a positive power in `[0, ∞]`. -/
theorem le_ofReal_rpow_mul {r p : ℝ} (hr : 0 < r) {a b : ℝ≥0∞}
    (h : ENNReal.ofReal (r ^ p) * a ≤ b) : a ≤ ENNReal.ofReal (r ^ (-p)) * b := by
  have h1 : ENNReal.ofReal (r ^ (-p)) * ENNReal.ofReal (r ^ p) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc a = ENNReal.ofReal (r ^ (-p)) * (ENNReal.ofReal (r ^ p) * a) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := mul_le_mul_right h _

/-- Product of powers in `[0, ∞]`. -/
theorem ofReal_rpow_mul_rpow {r : ℝ} (hr : 0 < r) (p q : ℝ) :
    ENNReal.ofReal (r ^ p) * ENNReal.ofReal (r ^ q) = ENNReal.ofReal (r ^ (p + q)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]

/-! ### Time slices -/

/-- `‖𝐃^{(m+2)}φ(r)‖₂` in terms of the weighted norm. -/
theorem wn_le_parNorm (A : HConn) (φ : HPlane → ℂ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    wn A φ (m + 2) r ≤
      ENNReal.ofReal (r ^ (-(((m : ℝ) + 1) / 2))) * parNorm A (-(1 / 2)) (m + 2) 2 φ r := by
  refine le_ofReal_rpow_mul hr (le_of_eq ?_)
  rw [parNorm, wn]
  congr 3
  push_cast
  ring

/-- **`L⁴` interpolation** for a time slice of a smooth section. -/
theorem exists_eLpNorm_four_le : ∃ C : ℝ≥0, ∀ (T : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (U : HPlane → ℂ) (r : ℝ) (a b : ℝ≥0∞), ContDiffOn ℝ ∞ A (slab T) → ContDiffOn ℝ ∞ U (slab T) →
    r ∈ Ioo 0 T → a ≠ ⊤ → b ≠ ⊤ → eLpNorm (fun x : Plane => U (r, x)) 2 volume ≤ a →
    (∀ k, eLpNorm (fun x : Plane => covD A (ex k) U (r, x)) 2 volume ≤ b) →
    eLpNorm (fun x : Plane => U (r, x)) 4 volume ≤ (C * (a * b)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := bilinear_interpolation
  refine ⟨4 * C, fun T A U r a b hA hU hr ha hb hUa hUb => ?_⟩
  set V : Plane → ℂ := fun x => U (r, x) with hV
  set DV : Fin 2 → Plane → ℂ := fun k x => covD A (ex k) U (r, x) with hDV
  have hVs : ContDiff ℝ ∞ V := contDiff_slice hU hr
  have hAs : ContDiff ℝ ∞ (sliceA A r) := contDiff_sliceA hA hr
  have hVm : MemLp V 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hUa.trans_lt ha.lt_top)
  have hjet : IsCovJet (sliceA A r) 1 V (fun J => iterCovD (sliceA A r) e J V) :=
    isCovJet_of_contDiff hAs hVs 1
  have hw : ∀ k, HasWeakCovD univ (sliceA A r) (e k) V (DV k) := by
    intro k
    have h1 := hjet.cons k [] (by simp)
    have h2 : iterCovD (sliceA A r) e [k] V = DV k := by
      funext x
      exact (iterCovD_slice hA hU hr [k] x).symm
    simp only [h2] at h1
    exact h1
  have h := hC 1 (sliceA A r) (sliceA A r) V V DV DV one_pos hVm hVm hw hw
  simp only [Real.one_rpow, Complex.ofReal_one, one_mul] at h
  have hsq : eLpNorm (fun x => V x * V x) 2 volume = eLpNorm V 4 volume ^ 2 := by
    have h1 := eLpNorm_norm_rpow (p := 2) (μ := volume) V hVs.continuous.aestronglyMeasurable (q := 2) two_pos
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
      rw [ENNReal.ofReal_ofNat]; norm_num
    rw [h2, ENNReal.rpow_two] at h1
    rw [← h1]
    refine eLpNorm_congr_norm_ae
      (hVs.continuous.mul hVs.continuous).aestronglyMeasurable
      (hVs.continuous.norm.rpow_const fun _ => Or.inr zero_le_two).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), sq]
  have hD : ∑ k, eLpNorm (DV k) 2 volume ≤ 2 * b := by
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hUb 0) (hUb 1)
  have h3 : eLpNorm V 4 volume ^ 2 ≤ (4 * C : ℝ≥0) * (a * b) := by
    rw [← hsq]
    refine h.trans ((mul_le_mul_right (add_le_add (mul_le_mul' hD hUa)
      (mul_le_mul' hUa hD)) _).trans_eq ?_)
    push_cast
    ring
  have h4 : (eLpNorm V 4 volume ^ 2) ^ (1 / 2 : ℝ) = eLpNorm V 4 volume := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← h4]
  exact ENNReal.rpow_le_rpow h3 (by norm_num)

/-- Hölder's inequality `L⁴ × L⁴ → L²` for continuous functions. -/
theorem eLpNorm_mul_le_four {f g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f 4 volume * eLpNorm g 4 volume := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [h, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩
  exact holder_mul hf hg 4 4

/-- Minkowski's inequality for a function which is pointwise a Duhamel integral. -/
theorem eLpNorm_duhamel_slice_le {s : ℝ} (hs : s ∈ Ioo 0 S) {N : HPlane → ℂ}
    (hN : ContinuousOn N (slab S)) (hd : Continuous fun x => duhamel N (s, x)) :
    eLpNorm (fun x => duhamel N (s, x)) 2 volume ≤
      ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => N (r, x)) 2 volume :=
  eLpNorm_le_lintegral_of_eq_duhamel hs hN hd fun _ => rfl

/-- **Gauss tension field envelope bound** (paper: `eq:gauss-env`). -/
theorem gauss_envelope : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ)
    (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < lam → IsSmoothExt lam S X A φ →
    IsEnvelope S c (rootProfile X A φ) → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * eLpNorm (fun x : Plane =>
        duhamel (fun w => ((∑ j, ‖covD A (ex j) φ w‖ ^ 2 : ℝ) : ℂ)) (s, x)) 2 volume ≤
      C * (∑ j, eLpNorm (X.Dφ j) 2 volume) * c s := by
  obtain ⟨CI, hCI⟩ := exists_eLpNorm_four_le
  obtain ⟨CD, hCD⟩ := covD_slice_le 2 le_rfl
  refine ⟨6 * CI * CD, fun lam S X A φ c s hlam h hc hs => ?_⟩
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨hS', -, hF, -, -⟩ := h'.basic hlam
  have hf : IsCaloricFlow S' X A φ := h'.toFlow
  have hs0 : 0 < s := hs.1
  have hsS' : s ∈ Ioo 0 S' := ⟨hs0, hs.2.trans_lt hSS'⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDt : D ≠ ⊤ := X.dNorm_ne_top
  have hct : c s ≠ ⊤ := hc.finite s hs
  change ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) *
    eLpNorm (fun x : Plane => duhamel (gaussSource A φ) (s, x)) 2 volume ≤ _
  set K : ℝ≥0∞ := (2 * CI * CD) * D * c s with hK
  have hsrc : ∀ r ∈ Ioo 0 s, eLpNorm (fun x : Plane => gaussSource A φ (r, x)) 2 volume ≤
      K * ENNReal.ofReal (s ^ (1 / 1000 : ℝ)) *
        ENNReal.ofReal (r ^ (-(501 / 1000 : ℝ))) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hrS : r ≤ S := hr.2.le.trans hs.2
    have hrS' : r ∈ Ioo 0 S' := ⟨hr0, hrS.trans_lt hSS'⟩
    set a : ℝ≥0∞ := CD * D with ha
    set b : ℝ≥0∞ := ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * c r with hb
    have hat : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hDt
    have hbt : b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hc.finite r ⟨hr0, hrS⟩)
    have h1 : ∀ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume ≤ a := by
      intro j
      have := hCD S' X A φ hS' hf hF r hrS' j
      rwa [show (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = 0 by simp, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul] at this
    have h2 : wn A φ 2 r ≤ b := by
      have h3 := wn_le_parNorm A φ 0 hr0
      rw [show (-((((0 : ℕ) : ℝ) + 1) / 2) : ℝ) = -(1 / 2) by simp] at h3
      exact h3.trans (mul_le_mul_right ((parNorm_two_le_rootProfile X A φ r).trans
        (hc.under r ⟨hr0, hrS⟩)) _)
    have h4 : ∀ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 4 volume ≤
        (CI * (a * b)) ^ (1 / 2 : ℝ) := by
      intro j
      refine hCI S' A _ r a b hf.ym.smooth (contDiffOn_covD_flow hf j) hrS' hat hbt (h1 j)
        fun k => ?_
      exact (le_wn (A := A) (φ := φ) (m := 2) (s := r) (L := [k, j]) rfl).trans h2
    have hcj : ∀ j : Fin 2, Continuous fun x => covD A (ex j) φ (r, x) := fun j =>
      continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow hf j).continuousOn hrS'
    have h5 : ∀ j : Fin 2,
        eLpNorm (fun x => ((‖covD A (ex j) φ (r, x)‖ ^ 2 : ℝ) : ℂ)) 2 volume ≤ CI * (a * b) := by
      intro j
      have h6 : eLpNorm (fun x => ((‖covD A (ex j) φ (r, x)‖ ^ 2 : ℝ) : ℂ)) 2 volume =
          eLpNorm (fun x => covD A (ex j) φ (r, x) * covD A (ex j) φ (r, x)) 2 volume := by
        refine eLpNorm_congr_norm_ae
          (Complex.continuous_ofReal.comp ((hcj j).norm.pow 2)).aestronglyMeasurable
          ((hcj j).mul (hcj j)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, sq]
      rw [h6]
      refine (eLpNorm_mul_le_four (hcj j) (hcj j)).trans
        ((mul_le_mul' (h4 j) (h4 j)).trans_eq ?_)
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have h7 : eLpNorm (fun x : Plane => gaussSource A φ (r, x)) 2 volume ≤
        2 * (CI * (a * b)) := by
      have e : (fun x : Plane => gaussSource A φ (r, x)) =
          (fun x => ((‖covD A (ex 0) φ (r, x)‖ ^ 2 : ℝ) : ℂ)) +
            fun x => ((‖covD A (ex 1) φ (r, x)‖ ^ 2 : ℝ) : ℂ) := by
        funext x
        simp [gaussSource, Fin.sum_univ_two]
      rw [e, two_mul]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add (h5 0) (h5 1))
    have h8 : c r ≤ ENNReal.ofReal (s ^ (1 / 1000 : ℝ)) * ENNReal.ofReal (r ^ (-(1 / 1000 : ℝ))) *
        c s := by
      refine (hc.le_of_le hr0 hr.2.le hs.2).trans_eq ?_
      rw [Real.div_rpow hs0.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
    have h9 : ENNReal.ofReal (r ^ (-(501 / 1000 : ℝ))) =
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (r ^ (-(1 / 1000 : ℝ))) := by
      rw [ofReal_rpow_mul_rpow hr0]
      norm_num
    calc eLpNorm (fun x : Plane => gaussSource A φ (r, x)) 2 volume
        ≤ 2 * (CI * (a * (ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
            (ENNReal.ofReal (s ^ (1 / 1000 : ℝ)) * ENNReal.ofReal (r ^ (-(1 / 1000 : ℝ))) *
              c s)))) := h7.trans (by rw [hb]; gcongr)
      _ = _ := by
          rw [h9, ha, hK]; ring
  have hint : ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => gaussSource A φ (r, x)) 2 volume ≤
      K * ENNReal.ofReal (3 * s ^ (1 / 2 : ℝ)) := by
    refine (setLIntegral_mono' measurableSet_Ioo hsrc).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      ENNReal.coe_ne_top) ENNReal.coe_ne_top) hDt) hct) ENNReal.ofReal_ne_top),
      lintegral_Ioo_rpow_neg hs0.le (by norm_num : (501 / 1000 : ℝ) < 1), mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : s ^ (1 / 1000 : ℝ) * s ^ (1 - 501 / 1000 : ℝ) = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hs0]; norm_num
    rw [← mul_div_assoc, h1, div_le_iff₀ (by norm_num)]
    have : 0 ≤ s ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs0.le _
    linarith
  have hmin := eLpNorm_duhamel_slice_le hsS' (contDiffOn_gaussSource hf).continuousOn
    (continuous_slice_of_continuousOn_slab (continuousOn_duhamel_gaussSource hS' hf hF) hsS')
  refine (mul_le_mul_right (hmin.trans hint) _).trans_eq ?_
  have h1 : ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (3 * s ^ (1 / 2 : ℝ)) = 3 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), mul_left_comm, ← Real.rpow_add hs0,
      neg_add_cancel, Real.rpow_zero, mul_one, ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * (K * ENNReal.ofReal (3 * s ^ (1 / 2 : ℝ)))
      = (ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (3 * s ^ (1 / 2 : ℝ))) * K := by
        ring
    _ = ((6 * CI * CD : ℝ≥0) : ℝ≥0∞) * D * c s := by
        rw [h1, hK]; push_cast; ring

end Magnetic
