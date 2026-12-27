module

public import css_gwp.Magnetic.Defs
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Tools for the smoothing estimates of Section 3.1

A Leibniz rule for `𝐃_J (f U)` with a real factor `f`, linearity of `𝐃_J`, the splitting of words
at the last letter, and some elementary integrals in heat-time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Leibniz rule for iterated covariant derivatives -/

/-- All ways of distributing the letters of a word between two factors. -/
@[expose] def wordSplits {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | j :: J => (wordSplits J).flatMap fun ab => [(j :: ab.1, ab.2), (ab.1, j :: ab.2)]

/-- The lengths of the two parts add up to the length of the word. -/
theorem length_of_mem_wordSplits {ι : Type*} :
    ∀ (J : List ι), ∀ ab ∈ wordSplits J, ab.1.length + ab.2.length = J.length
  | [], ab, h => by
      simp only [wordSplits, List.mem_singleton] at h
      subst h; rfl
  | j :: J, ab, h => by
      simp only [wordSplits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨cd, hcd, rfl | rfl⟩ := h <;>
        · have := length_of_mem_wordSplits J cd hcd
          simp only [List.length_cons]
          omega

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
  {A : E → E →L[ℝ] ℝ} {ι : Type*} {d : ι → E}

theorem covD_list_map_sum {β : Type*} (g : β → E → ℂ) (v : E) {x : E} :
    ∀ L : List β, (∀ b ∈ L, DifferentiableAt ℝ (g b) x) →
      DifferentiableAt ℝ (fun y => (L.map fun b => g b y).sum) x ∧
      covD A v (fun y => (L.map fun b => g b y).sum) x = (L.map fun b => covD A v (g b) x).sum
  | [], _ => by
      simp [covD_apply]
  | b :: L, h => by
      have hb := h b (List.mem_cons_self ..)
      have hL := covD_list_map_sum g v L fun c hc => h c (List.mem_cons_of_mem _ hc)
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        exact hb.add hL.1
      · simp only [List.map_cons, List.sum_cons]
        rw [covD_add hb hL.1, hL.2]

theorem sum_map_wordSplits_cons_eq (j : ι) (J : List ι) (T : List ι × List ι → ℂ) :
    ((wordSplits (j :: J)).map T).sum =
      ((wordSplits J).map fun ab => T (j :: ab.1, ab.2) + T (ab.1, j :: ab.2)).sum := by
  rw [wordSplits]
  induction wordSplits J with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, add_zero, ih]

/-- **Leibniz rule** `𝐃_J (f U) = Σ ∂_a f 𝐃_b U` over the splittings `(a, b)` of `J`. -/
theorem iterCovD_ofReal_mul (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {f : E → ℝ} {U : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hU : ContDiffOn ℝ ∞ U Ω) (J : List ι) :
    EqOn (iterCovD A d J (fun z => (f z : ℂ) * U z))
      (fun z => ((wordSplits J).map fun ab =>
        ((iterD d ab.1 f z : ℝ) : ℂ) * iterCovD A d ab.2 U z).sum) Ω := by
  induction J with
  | nil => intro x _; simp [wordSplits, iterCovD]
  | cons j J ih =>
    intro x hx
    have hxn := hΩ.mem_nhds hx
    have hda : ∀ a : List ι, DifferentiableAt ℝ (iterD d a f) x := fun a =>
      ((contDiffOn_iterD hΩ hf d a).contDiffAt hxn).differentiableAt (by simp)
    have hdb : ∀ b : List ι, DifferentiableAt ℝ (iterCovD A d b U) x := fun b =>
      ((contDiffOn_iterCovD hΩ hA hU d b).contDiffAt hxn).differentiableAt (by simp)
    change covD A (d j) (iterCovD A d J fun z => (f z : ℂ) * U z) x = _
    rw [covD_congr_of_eventuallyEq (ih.eventuallyEq_of_mem hxn),
      (covD_list_map_sum (fun (ab : List ι × List ι) z => ((iterD d ab.1 f z : ℝ) : ℂ) *
          iterCovD A d ab.2 U z)
        (d j) (wordSplits J)
        fun ab _ => (differentiableAt_ofReal (hda ab.1)).mul (hdb ab.2)).2]
    dsimp only
    rw [sum_map_wordSplits_cons_eq]
    congr 1
    refine List.map_congr_left fun ab _ => ?_
    rw [covD_ofReal_mul (hda ab.1) (hdb ab.2)]
    rfl

/-- `𝐃_J (c Σ_l g_l) = c Σ_l 𝐃_J g_l` for a constant `c`. -/
theorem iterCovD_const_mul_sum {κ : Type*} [Fintype κ] (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (c : ℂ) {g : κ → E → ℂ} (hg : ∀ l, ContDiffOn ℝ ∞ (g l) Ω) (J : List ι) :
    EqOn (iterCovD A d J (fun z => c * ∑ l, g l z))
      (fun z => c * ∑ l, iterCovD A d J (g l) z) Ω := by
  induction J with
  | nil => intro x _; rfl
  | cons j J ih =>
    intro x hx
    have hxn := hΩ.mem_nhds hx
    have hd : ∀ l, DifferentiableAt ℝ (iterCovD A d J (g l)) x := fun l =>
      ((contDiffOn_iterCovD hΩ hA (hg l) d J).contDiffAt hxn).differentiableAt (by simp)
    change covD A (d j) (iterCovD A d J fun z => c * ∑ l, g l z) x = _
    rw [covD_congr_of_eventuallyEq (ih.eventuallyEq_of_mem hxn),
      covD_const_mul c (.fun_sum fun l _ => hd l), covD_sum _ (fun l _ => hd l)]
    rfl

end

/-! ### Splitting off the last letter of a word -/

/-- A sum over words of length `n + 1`, split according to the last letter. -/
theorem sum_words_snoc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Fin 2) → M) :
    ∑ J : Fin (n + 1) → Fin 2, f (List.ofFn J) =
      ∑ j : Fin 2, ∑ K : Fin n → Fin 2, f (List.ofFn K ++ [j]) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2) (fun J => f (List.ofFn J)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun K _ => ?_
  congr 1
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snocEquiv]

/-- `s^α (s^{1/2} 𝐃)^{(n+1)} U` in terms of `(s^{1/2} 𝐃)^{(n)} 𝐃_j U`. -/
theorem parNorm_succ_eq_sum_covD (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (n : ℕ) (p : ℝ≥0∞)
    (U : HPlane → ℂ) (s : ℝ) :
    parNorm A α (n + 1) p U s = ∑ j, parNorm A (α + 1 / 2) n p (covD A (ex j) U) s := by
  unfold parNorm
  rw [sum_words_snoc n (fun J => eLpNorm (fun x => iterCovD A ex J U (s, x)) p volume),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · congr 2
    push_cast
    ring
  · refine Finset.sum_congr rfl fun K _ => ?_
    simp only [iterCovD_append]
    rfl

/-! ### Elementary integrals in heat-time -/

/-- `∫₀^s r^{-a} dr = s^{1-a} / (1-a)` for `a < 1`. -/
theorem lintegral_Ioo_rpow_neg {s a : ℝ} (hs : 0 ≤ s) (ha : a < 1) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal (r ^ (-a)) = ENNReal.ofReal (s ^ (1 - a) / (1 - a)) := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ (-a)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h : ∫ r in Ioo 0 s, r ^ (-a) = s ^ (1 - a) / (1 - a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
      integral_rpow (Or.inl (by linarith)), neg_add_eq_sub,
      Real.zero_rpow (by linarith : (1 : ℝ) - a ≠ 0), sub_zero]
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · exact hi.1.mono_set Ioo_subset_Ioc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => Real.rpow_nonneg hr.1.le _

/-- The Beta type bound `∫₀^s (s-r)^{-a} r^{-1/2} dr ≤ 8 s^{1/2-a}` for `0 ≤ a ≤ 1/2`. -/
theorem lintegral_Ioo_beta_le {s a : ℝ} (hs : 0 < s) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-a) * r ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal (8 * s ^ (1 / 2 - a)) := by
  set c₁ : ℝ := (s / 2) ^ (-a) with hc₁
  set c₂ : ℝ := (s / 2) ^ (-(1 / 2) : ℝ) with hc₂
  have h1 : ∀ r ∈ Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-a) * r ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) +
        ENNReal.ofReal c₂ * ENNReal.ofReal ((s - r) ^ (-a)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hsr : 0 < s - r := sub_pos.2 hr.2
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total r (s / 2) with h | h
    · have : (s - r) ^ (-a) ≤ c₁ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h2 : 0 ≤ c₂ * (s - r) ^ (-a) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hr0.le (-(1 / 2)))]
    · have : r ^ (-(1 / 2) : ℝ) ≤ c₂ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
      have h2 : 0 ≤ c₁ * r ^ (-(1 / 2) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hsr.le (-a))]
  have h3 : ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-a)) =
      ∫⁻ r in Ioo 0 s, ENNReal.ofReal (r ^ (-a)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft s).measurableEmbedding (fun r => ENNReal.ofReal (r ^ (-a))) (Ioo 0 s)
    rwa [show (fun x : ℝ => s - x) ⁻¹' Ioo 0 s = Ioo 0 s by
      rw [preimage_const_sub_Ioo, sub_self, sub_zero]] at this
  refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), h3, lintegral_Ioo_rpow_neg hs.le (by norm_num),
    lintegral_Ioo_rpow_neg hs.le (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (div_nonneg (by positivity) (by norm_num)))
      (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have htwo : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → (s / 2) ^ (-b) ≤ 3 / 2 * s ^ (-b) := by
    intro b hb0 hb
    rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  have e1 : s ^ (-a) * s ^ (1 - 1 / 2 : ℝ) = s ^ (1 / 2 - a) := by
    rw [← Real.rpow_add hs]; ring_nf
  have e2 : s ^ (-(1 / 2) : ℝ) * s ^ (1 - a) = s ^ (1 / 2 - a) := by
    rw [← Real.rpow_add hs]; ring_nf
  have t1 : c₁ * (s ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2)) ≤ 3 * s ^ (1 / 2 - a) := by
    have := mul_le_mul_of_nonneg_right (htwo a ha0 ha) (Real.rpow_nonneg hs.le (1 - 1 / 2))
    rw [mul_assoc, e1] at this
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this ⊢
    rw [hc₁]
    linarith
  have t2 : c₂ * (s ^ (1 - a) / (1 - a)) ≤ 3 * s ^ (1 / 2 - a) := by
    have h4 : s ^ (1 - a) / (1 - a) ≤ 2 * s ^ (1 - a) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.rpow_nonneg hs.le (1 - a)]
    have h5 := mul_le_mul (htwo (1 / 2) (by norm_num) le_rfl) h4
      (div_nonneg (by positivity) (by linarith)) (by positivity)
    refine h5.trans_eq ?_
    rw [← e2]; ring
  linarith [Real.rpow_nonneg hs.le (1 / 2 - a)]

/-- `∫₀^S (s^{1/2})² ds/s = S`. -/
theorem lintegral_Ioo_sqrt_sq (S : ℝ) :
    ∫⁻ s in Ioo 0 S, ENNReal.ofReal (√s) ^ (2 : ℝ) * ENNReal.ofReal s⁻¹ = ENNReal.ofReal S := by
  have h : ∀ s ∈ Ioo 0 S, ENNReal.ofReal (√s) ^ (2 : ℝ) * ENNReal.ofReal s⁻¹ = 1 := by
    intro s hs
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_two, Real.sq_sqrt hs.1.le,
      mul_inv_cancel₀ hs.1.ne', ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo h]
  simp

/-- `‖s^{1/2}‖_{L²_{ds/s}(0,S)} = S^{1/2}`. -/
theorem scaleNorm_two_sqrt {S : ℝ} (hS : 0 ≤ S) :
    scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (√s)) = ENNReal.ofReal (√S) := by
  have hm : AEMeasurable (fun s : ℝ => ENNReal.ofReal (√s)) (volume.restrict (Ioo 0 S)) := by
    fun_prop
  rw [scaleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (hm.mono_ac (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable,
    lintegral_heatMeasure (by simp only [eNorm_eq_self]; fun_prop)]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  rw [lintegral_Ioo_sqrt_sq S, ENNReal.ofReal_rpow_of_nonneg hS (by norm_num),
    ← Real.sqrt_eq_rpow]

/-- Cauchy–Schwarz: `∫₀^S s^{1/2} g ds/s ≤ S^{1/2} ‖g‖_{L²_{ds/s}(0,S)}`. -/
theorem lintegral_sqrt_mul_le {S : ℝ} (hS : 0 ≤ S) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioo 0 S))) :
    ∫⁻ s in Ioo 0 S, ENNReal.ofReal (√s) * g s * ENNReal.ofReal s⁻¹ ≤
      ENNReal.ofReal (√S) * scaleNorm (Ioo 0 S) 2 g := by
  have hg' : AEMeasurable g (heatMeasure (Ioo 0 S)) :=
    hg.mono_ac (heatMeasure_absolutelyContinuous _)
  have hm : AEMeasurable (fun s : ℝ => ENNReal.ofReal (√s)) (heatMeasure (Ioo 0 S)) := by
    fun_prop
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (heatMeasure (Ioo 0 S))
    Real.HolderConjugate.two_two hm hg'
  rw [← scaleNorm_two_sqrt hS]
  simp only [scaleNorm]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg'.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  refine le_of_eq_of_le ?_ h
  rw [lintegral_heatMeasure (g := (fun s => ENNReal.ofReal (√s)) * g) (by fun_prop)]
  rfl

end Magnetic
