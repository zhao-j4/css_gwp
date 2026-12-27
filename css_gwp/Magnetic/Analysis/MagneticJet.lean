module

public import css_gwp.Magnetic.Analysis.WeakDeriv
public import css_gwp.Magnetic.Analysis.SobolevScalar
import css_gwp.Magnetic.Diamagnetic
import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak covariant calculus in `L^p(ℝ²)`

The tools behind the fixed-time magnetic interpolation inequalities (paper, §2.3): the covariant
product rule, the vanishing of the integral of an integrable weak derivative, the Sobolev
inequalities for `|W|` through the diamagnetic inequality, and the log-convexity
`‖𝐃_v W‖₂² ≤ ‖W‖₂ ‖𝐃_v 𝐃_v W‖₂`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A function with finite `L^p` norm belongs to `L^p`. -/
lemma memLp_of_eLpNorm_lt_top' {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} {p : ℝ≥0∞} (hp : p ≠ 0) (h : eLpNorm f p μ < ⊤) : MemLp f p μ :=
  (memLp_iff_eLpNorm_of_ne_zero hp).2 h

/-- The product of two `L⁴` functions is in `L²`, in norms. -/
lemma memLp_norm_mul_norm_44 {α F G : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure α} {f : α → F} {g : α → G} (hf : MemLp f 4 μ)
    (hg : MemLp g 4 μ) : MemLp (fun x => ‖f x‖ * ‖g x‖) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  exact hf.norm.mul (r := 2) hg.norm

/-- The product of two `L²` functions is integrable, in norms. -/
lemma integrable_norm_mul_norm_22 {α F G : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure α} {f : α → F} {g : α → G} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => ‖f x‖ * ‖g x‖) μ :=
  hf.norm.integrable_mul hg.norm

/-- **Covariant product rule** (h1): `∂_v (conj U V) = conj (𝐃_v U) V + conj U (𝐃_v V)`. -/
theorem covariant_product_rule {A : Plane → Plane →L[ℝ] ℝ} {v : Plane} {U DU V DV : Plane → ℂ}
    (hA : MemLpLoc (fun x => A x v) 2) (hU : HasWeakCovD univ A v U DU)
    (hV : HasWeakCovD univ A v V DV) (hU4 : MemLpLoc U 4) (hV4 : MemLpLoc V 4)
    (hDU : MemLpLoc DU 2) (hDV : MemLpLoc DV 2) :
    HasWeakDeriv univ v (fun x => conj (U x) * V x)
      (fun x => conj (DU x) * V x + conj (U x) * DV x) := by
  set conjL : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap with hconjL
  have hcU := hU.2.clm_comp conjL
  have hcU' : HasWeakDeriv univ v (fun x => conj (U x))
      (fun x => conj (DU x + Complex.I * (A x v : ℂ) * U x)) := hcU
  have key : ∀ K : Set Plane, IsCompact K →
      IntegrableOn (fun x => ‖conj (U x)‖ * ‖V x‖) K ∧
      IntegrableOn (fun x => ‖conj (DU x + Complex.I * (A x v : ℂ) * U x)‖ * ‖V x‖) K ∧
      IntegrableOn (fun x => ‖conj (U x)‖ * ‖DV x + Complex.I * (A x v : ℂ) * V x‖) K := by
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have h24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
    have u4 := hU4 K hK
    have v4 := hV4 K hK
    have u2 : MemLp U 2 (volume.restrict K) := u4.mono_exponent h24
    have v2 : MemLp V 2 (volume.restrict K) := v4.mono_exponent h24
    have du := hDU K hK
    have dv := hDV K hK
    have a2 := hA K hK
    have uv := memLp_norm_mul_norm_44 u4 v4
    have auv : Integrable (fun x => ‖A x v‖ * ‖‖U x‖ * ‖V x‖‖) (volume.restrict K) :=
      integrable_norm_mul_norm_22 a2 uv
    have hUV : Integrable (fun x => ‖U x‖ * ‖V x‖) (volume.restrict K) :=
      integrable_norm_mul_norm_22 u2 v2
    have hsimp : ∀ x, ‖A x v‖ * ‖‖U x‖ * ‖V x‖‖ = ‖A x v‖ * (‖U x‖ * ‖V x‖) := fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ ‖U x‖ * ‖V x‖ by positivity)]
    have hI : ∀ x (z : ℂ), ‖Complex.I * (A x v : ℂ) * z‖ = ‖A x v‖ * ‖z‖ := fun x z => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    have hAm : AEStronglyMeasurable (fun x => (A x v : ℂ)) (volume.restrict K) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable a2.aestronglyMeasurable
    refine ⟨?_, ?_, ?_⟩
    · exact hUV.congr (Eventually.of_forall fun x => by simp only [Complex.norm_conj])
    · have hm : AEStronglyMeasurable (fun x =>
          ‖conj (DU x + Complex.I * (A x v : ℂ) * U x)‖ * ‖V x‖) (volume.restrict K) :=
        ((Complex.continuous_conj.comp_aestronglyMeasurable (du.aestronglyMeasurable.add
          ((aestronglyMeasurable_const.mul hAm).mul u2.aestronglyMeasurable))).norm).mul
          v2.aestronglyMeasurable.norm
      refine ((integrable_norm_mul_norm_22 du v2).add auv).mono' hm (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), Complex.norm_conj, Pi.add_apply, hsimp]
      have := norm_add_le (DU x) (Complex.I * (A x v : ℂ) * U x)
      rw [hI] at this
      exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans_eq (by ring)
    · have hm : AEStronglyMeasurable (fun x =>
          ‖conj (U x)‖ * ‖DV x + Complex.I * (A x v : ℂ) * V x‖) (volume.restrict K) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable u2.aestronglyMeasurable).norm.mul
          (dv.aestronglyMeasurable.add
            ((aestronglyMeasurable_const.mul hAm).mul v2.aestronglyMeasurable)).norm
      refine ((integrable_norm_mul_norm_22 u2 dv).add auv).mono' hm (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), Complex.norm_conj, Pi.add_apply, hsimp]
      have := norm_add_le (DV x) (Complex.I * (A x v : ℂ) * V x)
      rw [hI] at this
      exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans_eq (by ring)
  have loc : ∀ f : Plane → ℝ, (∀ K : Set Plane, IsCompact K → IntegrableOn f K) →
      LocallyIntegrableOn f univ := fun f hf =>
    (locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).2 fun K _ hK => hf K hK
  have h := HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hcU' hV.2
    (loc _ fun K hK => (key K hK).1) (loc _ fun K hK => (key K hK).2.1)
    (loc _ fun K hK => (key K hK).2.2)
  refine h.congr_right MeasurableSet.univ fun x _ => ?_
  change conj (DU x + Complex.I * (A x v : ℂ) * U x) * V x +
    conj (U x) * (DV x + Complex.I * (A x v : ℂ) * V x) = _
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- (h2) The integral of an integrable weak derivative of an integrable function vanishes. -/
theorem integral_eq_zero_of_hasWeakDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : Fin 2} {f g : Plane → F} (h : HasWeakDeriv univ (e j) f g) (hf : Integrable f)
    (hg : Integrable g) : ∫ x, g x = 0 := by
  obtain ⟨χ, C, hC0, hχ⟩ := exists_spaceCutoff
  have h1 : Tendsto (fun n => ∫ x, χ n x • g x) atTop (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun n => (hχ n).1.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      hg.norm (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_smul, Real.norm_of_nonneg ((hχ n).2.2.1 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2.2.1 x)
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : ‖x‖ ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [(hχ n).2.2.2.2.1 x this, one_smul]
  have h2 : Tendsto (fun n => ∫ x, χ n x • g x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => C * (1 / ((n : ℝ) + 1)) * ∫ x, ‖f x‖)
      (fun n => ?_) ?_
    · have hw := h.2.2 (χ n) (hχ n).1 (hχ n).2.1 (subset_univ _)
      rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at hw
      rw [hw, norm_neg, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_one_div]
      exact mul_le_mul_of_nonneg_right ((hχ n).2.2.2.2.2.1 j x) (norm_nonneg _)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).mul_const (∫ x, ‖f x‖)
  exact tendsto_nhds_unique h1 h2

/-- The diamagnetic inequality for `L²` fields: `|W|` has `L^q` weak derivatives bounded by
those of `W`. -/
theorem exists_weakDeriv_norm {A : Plane → Plane →L[ℝ] ℝ} {W : Plane → ℂ}
    {DW : Fin 2 → Plane → ℂ} (hW : ∀ k, HasWeakCovD univ A (e k) W (DW k)) :
    ∃ g : Fin 2 → Plane → ℝ, (∀ k, HasWeakDeriv univ (e k) (fun x => ‖W x‖) (g k)) ∧
      (∀ k x, ‖g k x‖ ≤ ‖DW k x‖) ∧ (∀ k, AEStronglyMeasurable (g k) volume) := by
  refine ⟨fun k x => (conj (W x) * DW k x).re / ‖W x‖,
    fun k => (diamagnetic isOpen_univ (hW k)).1,
    fun k x => (diamagnetic isOpen_univ (hW k)).2 x, fun k => ?_⟩
  have h := (diamagnetic isOpen_univ (hW k)).1.2.1.aestronglyMeasurable
  rwa [Measure.restrict_univ] at h

/-- (h3) **Magnetic Gagliardo–Nirenberg** for one field and its first covariant derivatives. -/
theorem gn_covariant {p : ℝ} (hp : 2 ≤ p) : ∃ C : ℝ≥0,
    ∀ (A : Plane → Plane →L[ℝ] ℝ) (W : Plane → ℂ) (DW : Fin 2 → Plane → ℂ),
      (∀ k, HasWeakCovD univ A (e k) W (DW k)) → MemLp W 2 → (∀ k, MemLp (DW k) 2) →
      eLpNorm W (ENNReal.ofReal p) volume ≤
        C * eLpNorm W 2 volume ^ (2 / p) * (∑ k, eLpNorm (DW k) 2 volume) ^ (1 - 2 / p) := by
  obtain ⟨C, hC⟩ := gn_scalar hp
  refine ⟨C, fun A W DW hW h2 hD => ?_⟩
  obtain ⟨g, hg, hle, hm⟩ := exists_weakDeriv_norm hW
  have hg2 : ∀ k, MemLp (g k) 2 volume := fun k =>
    (hD k).of_le (hm k) (Eventually.of_forall fun x => hle k x)
  have h := hC (fun x => ‖W x‖) g h2.norm hg hg2
  rw [eLpNorm_norm _ h2.aestronglyMeasurable, eLpNorm_norm _ h2.aestronglyMeasurable] at h
  refine h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ ?_) _)
  · exact Finset.sum_le_sum fun k _ => eLpNorm_mono (hm k) (hle k)
  · have : 2 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
    linarith

/-- An `L²` field with `L²` covariant derivatives belongs to `L⁴`. -/
theorem memLp_four_of_covariant {A : Plane → Plane →L[ℝ] ℝ} {W : Plane → ℂ}
    {DW : Fin 2 → Plane → ℂ} (hW : ∀ k, HasWeakCovD univ A (e k) W (DW k)) (h2 : MemLp W 2)
    (hD : ∀ k, MemLp (DW k) 2) : MemLp W 4 := by
  obtain ⟨C, hC⟩ := gn_covariant (p := 4) (by norm_num)
  refine memLp_of_eLpNorm_lt_top' (by norm_num) ?_
  have h := hC A W DW hW h2 hD
  rw [show ENNReal.ofReal 4 = 4 by norm_num] at h
  refine h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2.eLpNorm_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_))
  exact (ENNReal.sum_lt_top.2 fun k _ => (hD k).eLpNorm_lt_top).ne

/-- A global `L^p` function is locally `L^p`. -/
lemma memLpLoc_of_memLp {F : Type*} [NormedAddCommGroup F] {f : Plane → F} {p : ℝ≥0∞}
    (h : MemLp f p) : MemLpLoc f p := fun _ _ => h.restrict _

/-- A component of a locally square integrable connection is locally square integrable. -/
lemma memLpLoc_apply {A : Plane → Plane →L[ℝ] ℝ} (hA : MemLpLoc A 2) (v : Plane) :
    MemLpLoc (fun x => A x v) 2 := fun K hK =>
  (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' (hA K hK)

/-- (h4) **Log-convexity**: `‖𝐃_k W‖₂² ≤ ‖W‖₂ ‖𝐃_k 𝐃_k W‖₂`. -/
theorem eLpNorm_covD_sq_le {A : Plane → Plane →L[ℝ] ℝ} (hA : MemLpLoc A 2) {k : Fin 2}
    {W : Plane → ℂ} {DW : Fin 2 → Plane → ℂ} {DDW : Fin 2 → Plane → ℂ}
    (hW : ∀ l, HasWeakCovD univ A (e l) W (DW l))
    (hDW : ∀ l, HasWeakCovD univ A (e l) (DW k) (DDW l))
    (h0 : MemLp W 2) (h1 : ∀ l, MemLp (DW l) 2) (h2 : ∀ l, MemLp (DDW l) 2) :
    eLpNorm (DW k) 2 volume ^ 2 ≤ eLpNorm W 2 volume * eLpNorm (DDW k) 2 volume := by
  have w4 : MemLp W 4 := memLp_four_of_covariant hW h0 h1
  have d4 : MemLp (DW k) 4 := memLp_four_of_covariant hDW (h1 k) h2
  have hp := covariant_product_rule (memLpLoc_apply hA (e k)) (hW k) (hDW k)
    (memLpLoc_of_memLp w4) (memLpLoc_of_memLp d4) (memLpLoc_of_memLp (h1 k))
    (memLpLoc_of_memLp (h2 k))
  have hf : Integrable (fun x => conj (W x) * DW k x) :=
    h0.star.integrable_mul (h1 k)
  have hs : Integrable (fun x => conj (DW k x) * DW k x) := (h1 k).star.integrable_mul (h1 k)
  have ht : Integrable (fun x => conj (W x) * DDW k x) := h0.star.integrable_mul (h2 k)
  have hz := integral_eq_zero_of_hasWeakDeriv hp hf (hs.add ht)
  rw [integral_add hs ht, add_eq_zero_iff_eq_neg] at hz
  have e1 : ∫ x, conj (DW k x) * DW k x = ((∫ x, ‖DW k x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [RCLike.conj_mul, Complex.ofReal_pow]; rfl)
  have e2 : eLpNorm (DW k) 2 volume ^ 2 = ENNReal.ofReal (∫ x, ‖DW k x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal ((h1 k).integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun x => by positivity)]
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := DW k) (p := 2) two_ne_zero
      (h1 k).aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at this
    rw [this]
    exact lintegral_congr fun x => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e3 : ENNReal.ofReal (∫ x, ‖DW k x‖ ^ 2) = ‖∫ x, conj (W x) * DDW k x‖ₑ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hz
    simp only [norm_neg, e1, Complex.norm_real] at h
    rw [Real.norm_of_nonneg (integral_nonneg fun x => by positivity)] at h
    rw [h, ofReal_norm]
  rw [e2, e3]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    h0.aestronglyMeasurable.eNorm (h2 k).aestronglyMeasurable.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      h0.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (h2 k).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
  rw [Pi.mul_apply, eNorm_mul, RCLike.eNorm_conj]

end Magnetic
