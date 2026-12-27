module

public import css_gwp.Magnetic.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import css_gwp.Magnetic.Analysis.MagneticJet

/-!
# Auxiliary tools for the magnetic interpolation inequalities

Finite log-convex sequences in `[0, ∞]`, bookkeeping for words of covariant derivatives,
the elementary interpolation `‖f‖_p ≤ ‖f‖₂^{2/p} ‖f‖_∞^{1-2/p}`, and a `C¹` truncation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Log-convex sequences -/

/-- A finite log-convex sequence `a₀, …, aₙ` in `[0, ∞]` satisfies
`a_j ≤ a₀^{1-j/n} aₙ^{j/n}`. -/
lemma le_of_logConvex {a : ℕ → ℝ≥0∞} {n j : ℕ} (hj : j ≤ n) (hfin : ∀ i ≤ n, a i < ⊤)
    (h : ∀ i, i + 2 ≤ n → a (i + 1) ^ 2 ≤ a i * a (i + 2)) :
    a j ≤ a 0 ^ (1 - (j : ℝ) / n) * a n ^ ((j : ℝ) / n) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  rcases hj.eq_or_lt with rfl | hjn
  · have : (j : ℝ) ≠ 0 := by exact_mod_cast hj0.ne'
    simp [div_self this]
  rcases eq_or_ne (a j) 0 with haj | haj
  · simp [haj]
  have step : ∀ i, i + 2 ≤ n → a (i + 1) ≠ 0 → a i ≠ 0 ∧ a (i + 2) ≠ 0 := by
    intro i hi h0
    have h1 : a i * a (i + 2) ≠ 0 := fun hz => by
      have := h i hi
      rw [hz, nonpos_iff_eq_zero] at this
      exact h0 (eq_zero_of_pow_eq_zero this)
    exact mul_ne_zero_iff.1 h1
  have up : ∀ k, j ≤ k → k ≤ n → a k ≠ 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => haj
    | succ k hk ih =>
      intro hkn
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      exact (step i (by omega) (ih (by omega))).2
  have down : ∀ k, k ≤ j → a k ≠ 0 := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact haj
    | of_succ k hk ih => exact (step k (by omega) ih).1
  have pos : ∀ i ≤ n, 0 < (a i).toReal := fun i hi => by
    refine ENNReal.toReal_pos ?_ (hfin i hi).ne
    rcases le_total i j with hij | hij
    · exact down i hij
    · exact up i hij hi
  set b : ℕ → ℝ := fun i => Real.log (a i).toReal with hb
  set d : ℕ → ℝ := fun i => b (i + 1) - b i with hd
  have hd1 : ∀ i, i + 2 ≤ n → d i ≤ d (i + 1) := by
    intro i hi
    have p0 := pos i (by omega)
    have p1 := pos (i + 1) (by omega)
    have p2 := pos (i + 2) hi
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top (hfin i (by omega)) (hfin _ hi)).ne (h i hi)
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at h1
    have h2 := Real.log_le_log (pow_pos p1 2) h1
    rw [Real.log_pow, Real.log_mul p0.ne' p2.ne', Nat.cast_ofNat] at h2
    simp only [hd, hb, add_assoc, one_add_one_eq_two]
    linarith only [h2]
  have hmono : ∀ i k, i ≤ k → k + 1 ≤ n → d i ≤ d k := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hk => (ih (by omega)).trans (hd1 k (by omega))
  have h1 : b j - b 0 ≤ j * d j := by
    rw [← Finset.sum_range_sub b j]
    refine (Finset.sum_le_card_nsmul (Finset.range j) _ (d j) fun i hi => ?_).trans_eq (by simp)
    exact hmono i j (Finset.mem_range.1 hi).le (by omega)
  have h2 : ((n : ℝ) - j) * d j ≤ b n - b j := by
    rw [← Finset.sum_Ico_sub b hj]
    refine le_trans (le_of_eq ?_)
      (Finset.card_nsmul_le_sum (Finset.Ico j n) _ (d j) fun i hi => ?_)
    · rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hj]
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      exact hmono j i hi1 (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hj0.trans hjn
  have key : b j ≤ b 0 * (1 - (j : ℝ) / n) + b n * ((j : ℝ) / n) := by
    have e : b 0 * (1 - (j : ℝ) / n) + b n * ((j : ℝ) / n) =
        (b 0 * ((n : ℝ) - j) + b n * j) / n := by field_simp
    rw [e, le_div_iff₀ hn0]
    have hnj : (0 : ℝ) ≤ (n : ℝ) - j := by
      have : (j : ℝ) ≤ n := by exact_mod_cast hj
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hnj
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) j)
    nlinarith only [h3, h4]
  have p0 := pos 0 (Nat.zero_le _)
  have pn := pos n le_rfl
  have pj := pos j hj
  rw [← ENNReal.ofReal_toReal (hfin j hj).ne, ← ENNReal.ofReal_toReal (hfin 0 (Nat.zero_le _)).ne,
    ← ENNReal.ofReal_toReal (hfin n le_rfl).ne, ENNReal.ofReal_rpow_of_pos p0,
    ENNReal.ofReal_rpow_of_pos pn, ← ENNReal.ofReal_mul (Real.rpow_nonneg p0.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_def_of_pos p0, Real.rpow_def_of_pos pn, ← Real.exp_add]
  conv_lhs => rw [← Real.exp_log pj]
  exact Real.exp_le_exp.2 key

/-- The norm of one word is at most the jet norm of its length. -/
lemma eLpNorm_le_jetNorm (U : List (Fin 2) → Plane → ℂ) (L : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (U L) p volume ≤ jetNorm U L.length p := by
  have h := Finset.single_le_sum (f := fun J : Fin L.length → Fin 2 =>
    eLpNorm (U (List.ofFn J)) p volume) (fun _ _ => zero_le) (Finset.mem_univ L.get)
  rw [List.ofFn_get] at h
  exact h

/-- A word of length `m` is in `L^p` if the `m`-th jet norm is finite. -/
lemma memLp_of_jetNorm {U : List (Fin 2) → Plane → ℂ} {L : List (Fin 2)} {m : ℕ}
    {p : ℝ≥0∞} (hp : p ≠ 0) (hL : L.length = m) (h : jetNorm U m p < ⊤) : MemLp (U L) p := by
  subst hL
  exact memLp_of_eLpNorm_lt_top' hp ((eLpNorm_le_jetNorm U L p).trans_lt h)

/-- Splitting words of length `m + n`. -/
lemma sum_jetNorm_append (U : List (Fin 2) → Plane → ℂ) (m n : ℕ) (p : ℝ≥0∞) :
    ∑ J : Fin n → Fin 2, jetNorm (fun J' => U (J' ++ List.ofFn J)) m p = jetNorm U (m + n) p := by
  unfold jetNorm
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n) _ _ fun q => ?_
  change _ = eLpNorm (U (List.ofFn (Fin.append q.1 q.2))) p volume
  rw [List.ofFn_fin_append]

/-- `‖f‖_p ≤ ‖f‖₂^{2/p} ‖f‖_∞^{1-2/p}` for `2 ≤ p ≤ ∞`, with `θ = 1/p`. -/
lemma eLpNorm_le_two_top {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞}
    (hp : 2 ≤ p) : eLpNorm f p volume ≤
      eLpNorm f 2 volume ^ (2 * (p⁻¹).toReal) * eLpNorm f ⊤ volume ^ (1 - 2 * (p⁻¹).toReal) := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · simp
  have hp0 : p ≠ 0 := (lt_of_lt_of_le two_pos hp).ne'
  set r := p.toReal with hr
  have hr2 : 2 ≤ r := by
    have := ENNReal.toReal_mono hptop hp
    rwa [ENNReal.toReal_ofNat] at this
  have hr0 : 0 < r := by linarith
  set M := eLpNorm f ⊤ volume with hM
  have hb : ∀ᵐ x, ‖f x‖ₑ ≤ M := by
    rw [hM, eLpNorm_exponent_top hf]
    exact ae_le_eLpNormEssSup
  have e2 : eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
      ENNReal.toReal_ofNat]
  have h1 : ∫⁻ x, ‖f x‖ₑ ^ r ≤ M ^ (r - 2) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul'' _ (hf.eNorm.pow_const _)]
    refine lintegral_mono_ae ?_
    filter_upwards [hb] with x hx
    calc ‖f x‖ₑ ^ r = ‖f x‖ₑ ^ (r - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]
      _ ≤ M ^ (r - 2) * ‖f x‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hx (by linarith)) _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf, ← hr, ENNReal.toReal_inv, ← hr, e2]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm]
  congr 2
  · field_simp
  · field_simp

/-- A `C¹` truncation: it vanishes below `2`, is the identity above `3`, has a bounded
derivative, and is bounded by `|1 - t²|` on `[0, ∞)`. -/
lemma exists_truncation : ∃ (ρ : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ ContDiff ℝ 1 ρ ∧
    (∀ t, ‖fderiv ℝ ρ t‖ ≤ K) ∧ (∀ t, 0 ≤ t → ‖ρ t‖ ≤ ‖1 - t ^ 2‖) ∧ ∀ t, 3 ≤ t → ρ t = t := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hsupp : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition x = 0 := by
    intro x hx
    rcases not_and_or.1 hx with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq, deriv_const]
  obtain ⟨K, hK⟩ := (hs.continuous_deriv le_rfl).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc hsupp)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨fun t => t * Real.smoothTransition (t - 2), 1 + 3 * K, by positivity,
    contDiff_id.mul (hs.comp (contDiff_id.sub contDiff_const)), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hd : HasDerivAt (fun t => t * Real.smoothTransition (t - 2))
        (1 * Real.smoothTransition (t - 2) + t * deriv Real.smoothTransition (t - 2)) t :=
      (hasDerivAt_id t).mul
        (((hs.differentiable one_ne_zero) (t - 2)).hasDerivAt.comp_sub_const t 2)
    rw [← norm_deriv_eq_norm_fderiv, hd.deriv, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · by_cases h : t - 2 ∈ Icc (0 : ℝ) 1
      · have h1 : ‖t‖ ≤ 3 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [h.1, h.2]
        rw [norm_mul]
        exact mul_le_mul h1 (hK _) (norm_nonneg _) (by norm_num)
      · rw [hsupp _ h, mul_zero, norm_zero]
        positivity
  · change ‖t * Real.smoothTransition (t - 2)‖ ≤ _
    rcases le_or_gt t 2 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, norm_zero]
      exact norm_nonneg _
    have h1 : t ≤ t ^ 2 - 1 := by nlinarith only [h]
    rw [Real.norm_of_nonneg (mul_nonneg ht (Real.smoothTransition.nonneg _)), Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg (ht.trans h1)]
    exact (mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)).trans h1
  · change t * Real.smoothTransition (t - 2) = t
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

end Magnetic
