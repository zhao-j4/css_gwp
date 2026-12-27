module

public import css_gwp.Difference.Defs
import css_gwp.Difference.Transport
import css_gwp.Difference.Distance
import css_gwp.Difference.Scalar.Potential
import css_gwp.Difference.Scalar.Differences
import css_gwp.Difference.Scalar.Sup
import css_gwp.Difference.Scalar.Ends
import css_gwp.Gauge.Bounds.Common
import css_gwp.Gauge.Differences.Basic
import css_gwp.Tension.Main.Differences

/-!
# Section 10: propagation of `δφ(S)` in `L^∞`

Proposition 10.6, (10.12). The transport equation at `s = S` gives
`∂_tδφ = i(δ𝐃^j𝐃_jφ + (lam/2) δ((1 - |φ|²)φ) - δCSS)`, and the right side is bounded in `L^∞`.

## Main statements

* `scalar_diff`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open GaugeDiff

/-- A continuous function is bounded everywhere by its essential supremum. -/
private theorem eNorm_le_eLpNorm_top {f : Plane → ℂ} (hf : Continuous f) (x : Plane) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  set M := eLpNormEssSup f volume with hM
  by_contra h
  have ho : IsOpen {y | M < ‖f y‖ₑ} := isOpen_lt continuous_const hf.eNorm
  have h0 : volume {y | M < ‖f y‖ₑ} = 0 := by
    have : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ M := ENNReal.ae_le_essSup fun y => ‖f y‖ₑ
    simpa only [ae_iff, not_le] using this
  have := (ho.measure_eq_zero_iff volume).1 h0
  exact (this ▸ (not_le.1 h) : x ∈ (∅ : Set Plane))

/-- The Lipschitz bound for `a ↦ (1 - |a|²)a` on a ball. -/
private theorem norm_pot_sub_le {a b : ℂ} {Φ : ℝ} (ha : ‖a‖ ≤ Φ) (hb : ‖b‖ ≤ Φ) :
    ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * a - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤
      (1 + 3 * Φ ^ 2) * ‖a - b‖ := by
  have hΦ : 0 ≤ Φ := (norm_nonneg a).trans ha
  have e : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * a - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * b =
      (a - b) - (((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b) := by
    push_cast
    ring
  have h1 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * Φ * ‖a - b‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le a b) (abs_nonneg _) (by positivity)
  have h2 : ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b)‖ ≤ Φ ^ 2 * ‖a - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg a) ha 2) (norm_nonneg _)
  have h3 : ‖((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤ 2 * Φ * ‖a - b‖ * Φ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul h1 hb (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add h2 h3))).trans_eq ?_
  ring

/-- The bound for the right side of the transport equation for `δφ(S)`. -/
private theorem exists_transport_rhs_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ)
    (hN : 2 ≤ N) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ)
    (x : Plane), IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    ‖Complex.I * (∑ j, covDiff A A' φ φ' S [j, j] (t, x) +
        (lam / 2 : ℂ) * (((1 - ‖dslice φ t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ t S x -
          ((1 - ‖dslice φ' t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ' t S x) -
        (schrSlice lam A φ t S x - schrSlice lam A' φ' t S x))‖ₑ ≤
      C * ENNReal.ofReal (1 + t) * ENNReal.ofReal (Real.log (S / s₀)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S (X t 0) (X' t 0) (A.slice t)
          (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨Kp, hKp⟩ := exists_eLpNorm_four_pot_le hlam hS
  obtain ⟨Cd, hCd⟩ := exists_planeNormDiff_end_le hlam hS N M hN
  obtain ⟨Cs, hCs⟩ := exists_eLpNorm_top_iterCovD_sub_le
  obtain ⟨Ci, hCi⟩ := exists_eLpNorm_iterCovD_interp_le
  obtain ⟨Be, hBe⟩ := exists_eLpNorm_iterCovD_end_le hlam hS
  obtain ⟨Bc, hBc⟩ := exists_eLpNorm_iterCovD_schr_end_le hlam hS
  obtain ⟨Kφ, hKφ⟩ := exists_eLpNorm_dslice_S_top_le hlam hS
  obtain ⟨Csd, hCsd⟩ := schr_diff hlam hS N M
  set W : ℝ≥0∞ := ∑ n ∈ Finset.range 3, (ENNReal.ofReal (S ^ ((n : ℝ) / 2)))⁻¹ with hW
  have hWt : W ≠ ⊤ := ENNReal.sum_ne_top.2 fun n _ =>
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hS _)).ne'
  set B1 : ℝ≥0∞ := Ci * 32 * Be with hB1
  set B2 : ℝ≥0∞ := Ci * 32 * Bc with hB2
  set K1 : ℝ≥0∞ := Cs * (Cd + 2 * B1) with hK1
  set K2 : ℝ≥0∞ := Cs * (W * Csd * (1 + 2 * Kp) + 2 * B2) with hK2
  set KP : ℝ≥0∞ := ENNReal.ofReal (lam / 2 * (1 + 3 * (Kφ : ℝ) ^ 2)) with hKP
  set Kw : ℝ≥0∞ := 2 * K1 + KP + K2 with hKw
  have hKwt : Kw ≠ ⊤ := by
    simp only [hKw, hK1, hK2, hKP, hB1, hB2]
    finiteness
  refine ⟨Kw.toNNReal, fun T A A' φ φ' X X' t s₀ x h h' hA hA' hdiv hdiv' ht hs₀ hsS => ?_⟩
  rw [ENNReal.coe_toNNReal hKwt]
  have hT : 0 < T := ht.1.trans ht.2
  have htI := Ioo_subset_Icc_self ht
  set d := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hd
  have hlog : 1 ≤ Real.log (S / s₀) := by
    have h1 : Real.exp 1 ≤ S / s₀ := by
      rw [le_div_iff₀ hs₀]
      have h3 : Real.exp 1 ≤ 1000 := by
        have := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
        rw [abs_le, abs_one] at this
        linarith [this.2]
      have h2 : Real.exp 1 * s₀ ≤ 1000 * s₀ := mul_le_mul_of_nonneg_right h3 hs₀.le
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  set L := ENNReal.ofReal (Real.log (S / s₀)) with hL
  set τ := ENNReal.ofReal (1 + t) with hτ
  set ρ := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hρ
  have hL1 : 1 ≤ L := ENNReal.one_le_ofReal.2 hlog
  have hτ1 : 1 ≤ τ := ENNReal.one_le_ofReal.2 (by linarith [ht.1])
  set E : ℝ≥0∞ := τ * L * (ρ + d) with hE
  have hdE : d ≤ E := le_add_self.trans
    (le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le hτ1 hL1))
  obtain ⟨ha, hu⟩ := h.contDiff_slices_end hS ht
  obtain ⟨ha', hu'⟩ := h'.contDiff_slices_end hS ht
  have hc := h.contDiff_schrSlice_end hS ht
  have hc' := h'.contDiff_schrSlice_end hS ht
  -- the difference of the potentials
  have hα : ∑ k, eLpNorm (fun y => A.slice t S y (e k) - A'.slice t S y (e k)) 4 volume ≤
      2 * E := by
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add
      ((eLpNorm_four_le_distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t)
        (dslice φ t) (dslice φ' t) 0).trans hdE)
      ((eLpNorm_four_le_distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t)
        (dslice φ t) (dslice φ' t) 1).trans hdE)
  -- the second derivatives of `φ`
  have h1 : ∀ j : Fin 2, ‖covDiff A A' φ φ' S [j, j] (t, x)‖ₑ ≤ K1 * E := by
    intro j
    have hB : ∀ J : List (Fin 2), 2 ≤ J.length → J.length ≤ 3 → ∀ p : ℝ≥0∞, 2 ≤ p →
        eLpNorm (iterCovD (A'.slice t S) e J (dslice φ' t S)) p volume ≤ B1 := by
      intro J hJ2 hJ3 p hp
      refine (hCi _ _ ha' hu' J.length p Be hp (fun I hI hI' => ?_) J rfl).trans ?_
      · refine hBe T A' φ' X' t h' ht I ?_ (by omega)
        rintro rfl
        simp only [List.length_nil] at hI
        omega
      · rw [hB1]
        refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
        calc (2 : ℝ≥0∞) ^ J.length * 4 ≤ 2 ^ 3 * 4 :=
              mul_le_mul' (pow_le_pow_right₀ one_le_two hJ3) le_rfl
          _ = 32 := by norm_num
    have key := hCs _ _ _ _ ha ha' hu hu' [j, j] (Cd * E) B1 (2 * E) (fun K hK => ?_)
      (fun K hK => hB _ (by simp) (by simpa using by omega) 4 (by norm_num))
      (hB _ le_rfl (by norm_num) ⊤ le_top) hα
    · have hcont : Continuous fun y => iterCovD (A.slice t S) e [j, j] (dslice φ t S) y -
          iterCovD (A'.slice t S) e [j, j] (dslice φ' t S) y :=
        (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hu.contDiffOn e
            [j, j])).continuous.sub
          (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha'.contDiffOn hu'.contDiffOn e
            [j, j])).continuous
      refine (eNorm_le_eLpNorm_top hcont x).trans (key.trans_eq ?_)
      rw [hK1]
      ring
    · set I := K ++ [j, j] with hI
      have hlen : I.length = (K.length + 1) + 1 := by simp [hI]
      have hn : K.length + 1 ≤ 3 := by omega
      have h2 := hCd T A A' φ φ' X X' t s₀ h h' hA hA' hdiv hdiv' ht hs₀ hsS _ hn
      refine le_trans ?_ (h2.trans_eq ?_)
      · obtain ⟨F, hF⟩ : ∃ F : Fin (K.length + 1 + 1) → Fin 2, List.ofFn F = I := by
          rw [← hlen]
          exact ⟨I.get, List.ofFn_get I⟩
        unfold planeNormDiff
        refine le_trans (le_of_eq (by rw [hF])) (Finset.single_le_sum
          (f := fun F : Fin (K.length + 1 + 1) → Fin 2 => eLpNorm (fun y =>
            iterCovD (A.slice t S) e (List.ofFn F) (dslice φ t S) y -
              iterCovD (A'.slice t S) e (List.ofFn F) (dslice φ' t S) y) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ F))
      · rw [hE]
        ring
  -- the Schrödinger tension field
  have h2 : ‖schrSlice lam A φ t S x - schrSlice lam A' φ' t S x‖ₑ ≤ K2 * E := by
    have hβ : (1 : ℝ≥0∞) + ∑ k, (eLpNorm ((X t 0).a k) 4 volume +
        eLpNorm ((X' t 0).a k) 4 volume) ≤ (1 + 2 * Kp) * τ := by
      have h0 : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
      have e1 : ∀ k, (X t 0).a k = A.pot t 0 k := fun k => h.slice_a t htI 0 h0 k
      have e2 : ∀ k, (X' t 0).a k = A'.pot t 0 k := fun k => h'.slice_a t htI 0 h0 k
      simp only [e1, e2]
      rw [Finset.sum_add_distrib, add_mul, one_mul]
      refine add_le_add hτ1 ((add_le_add (hKp T A φ X t 0 h hA hdiv ht h0)
        (hKp T A' φ' X' t 0 h' hA' hdiv' ht h0)).trans_eq ?_)
      rw [← hτ]
      ring
    set R : ℝ≥0∞ := Csd * (1 + 2 * Kp) * E with hR
    have hsd : ∀ n : ℕ, n ≤ 2 → ENNReal.ofReal (S ^ ((n : ℝ) / 2)) *
        planeNormDiff (A.slice t S) (A'.slice t S) n 2 (schrSlice lam A φ t S)
          (schrSlice lam A' φ' t S) ≤ R := by
      intro n hn
      have h3 := hCsd T A A' φ φ' X X' t s₀ n h h' hA.caloric hA'.caloric ht hs₀ hsS (by omega)
      have h4 := (le_supNorm (g := pathNormDiff (A.slice t) (A'.slice t) 0 n 2
        (schrSlice lam A φ t) (schrSlice lam A' φ' t)) (I := Ioc 0 S)
        (right_mem_Ioc.2 hS)).trans (le_self_add.trans h3)
      unfold pathNormDiff at h4
      rw [zero_add] at h4
      refine h4.trans ?_
      have hsq : ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) ≤ L :=
        ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le hlog
          (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hβ) hsq) le_rfl).trans_eq ?_
      rw [hR, hE]
      ring
    have hB : ∀ J : List (Fin 2), J.length ≤ 1 → ∀ p : ℝ≥0∞, 2 ≤ p →
        eLpNorm (iterCovD (A'.slice t S) e J (schrSlice lam A' φ' t S)) p volume ≤ B2 := by
      intro J hJ p hp
      refine (hCi _ _ ha' hc' J.length p Bc hp (fun I _ hI' => ?_) J rfl).trans ?_
      · exact hBc T A' φ' X' t h' ht I (by omega)
      · rw [hB2]
        refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
        calc (2 : ℝ≥0∞) ^ J.length * 4 ≤ 2 ^ 3 * 4 :=
              mul_le_mul' (pow_le_pow_right₀ one_le_two (by omega)) le_rfl
          _ = 32 := by norm_num
    have key := hCs _ _ _ _ ha ha' hc hc' [] (W * R) B2 (2 * E) (fun K hK => ?_)
      (fun K hK => hB _ (by simpa using hK) 4 (by norm_num))
      (hB _ (by simp) ⊤ le_top) hα
    · have hcont : Continuous fun y => schrSlice lam A φ t S y - schrSlice lam A' φ' t S y :=
        hc.continuous.sub hc'.continuous
      refine (eNorm_le_eLpNorm_top hcont x).trans (key.trans_eq ?_)
      rw [hK2, hR]
      ring
    · rw [List.append_nil]
      set n := K.length with hn
      have h3 : planeNormDiff (A.slice t S) (A'.slice t S) n 2 (schrSlice lam A φ t S)
          (schrSlice lam A' φ' t S) ≤ (ENNReal.ofReal (S ^ ((n : ℝ) / 2)))⁻¹ * R := by
        refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (hsd n hK))
        rw [← mul_assoc, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hS _)).ne' ENNReal.ofReal_ne_top, one_mul]
      refine le_trans ?_ (h3.trans (mul_le_mul' (Finset.single_le_sum
        (f := fun n : ℕ => (ENNReal.ofReal (S ^ ((n : ℝ) / 2)))⁻¹) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega : n < 3))) le_rfl))
      obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin 2, List.ofFn F = K := ⟨K.get, List.ofFn_get K⟩
      unfold planeNormDiff
      refine le_trans (le_of_eq (by rw [hF])) (Finset.single_le_sum
        (f := fun F : Fin n → Fin 2 => eLpNorm (fun y =>
          iterCovD (A.slice t S) e (List.ofFn F) (schrSlice lam A φ t S) y -
            iterCovD (A'.slice t S) e (List.ofFn F) (schrSlice lam A' φ' t S) y) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ F))
  -- the potential term
  have h3 : ‖(lam / 2 : ℂ) * (((1 - ‖dslice φ t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ t S x -
      ((1 - ‖dslice φ' t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ' t S x)‖ₑ ≤ KP * E := by
    have hbd : ∀ {P : DConn} {χ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
        IsSmoothDP lam T S P χ Y → ContDiff ℝ ∞ (dslice χ t S) → ‖dslice χ t S x‖ ≤ Kφ := by
      intro P χ Y hP hχ
      have h4 := (eNorm_le_eLpNorm_top hχ.continuous x).trans (hKφ T P χ Y t hT hP htI)
      rwa [← ofReal_norm, ENNReal.ofReal_le_coe] at h4
    have hw : ‖dslice φ t S x - dslice φ' t S x‖ₑ ≤ d := by
      refine (eNorm_le_eLpNorm_top (f := fun y => dslice φ t S y - dslice φ' t S y)
        (hu.continuous.sub hu'.continuous) x).trans ?_
      rw [hd]
      unfold distPathE0
      exact le_add_self
    have h4 := norm_pot_sub_le (hbd h hu) (hbd h' hu')
    have h5 : ‖(lam / 2 : ℂ) * (((1 - ‖dslice φ t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ t S x -
          ((1 - ‖dslice φ' t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ' t S x)‖ ≤
        (lam / 2 * (1 + 3 * (Kφ : ℝ) ^ 2)) * ‖dslice φ t S x - dslice φ' t S x‖ := by
      rw [norm_mul, mul_assoc]
      have e : ‖(lam / 2 : ℂ)‖ = lam / 2 := by
        rw [show (lam / 2 : ℂ) = ((lam / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [e]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h5).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm, ← hKP]
    exact mul_le_mul' le_rfl (hw.trans hdE)
  -- the sum
  rw [eNorm_mul, show ‖Complex.I‖ₑ = 1 by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one], one_mul]
  refine eNorm_sub_le.trans ((add_le_add (eNorm_add_le _ _) le_rfl).trans ?_)
  have hsum : ‖∑ j, covDiff A A' φ φ' S [j, j] (t, x)‖ₑ ≤ 2 * K1 * E := by
    rw [Fin.sum_univ_two]
    refine (eNorm_add_le _ _).trans ((add_le_add (h1 0) (h1 1)).trans_eq ?_)
    ring
  refine (add_le_add (add_le_add hsum h3) h2).trans_eq ?_
  have e : Kw * τ * L * (ρ + d) = Kw * E := by
    rw [hE]
    ring
  rw [e, hKw]
  ring

/-- **Proposition 10.6, (10.12)** (`eq:Linfty-diff`), propagation of `δφ(S)` in `L^∞`. -/
theorem scalar_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N M : ℕ} (hM : 1 ≤ M)
    (hN : 2 ≤ N) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (t s₀ : ℝ) (x : Plane),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    DifferentiableAt ℝ (fun r => ‖dslice φ r S x - dslice φ' r S x‖ ^ 2) t ∧
      ENNReal.ofReal |deriv (fun r => ‖dslice φ r S x - dslice φ' r S x‖ ^ 2) t| ≤
        C * ENNReal.ofReal (1 + t) * ENNReal.ofReal (Real.log (S / s₀)) *
          (ENNReal.ofReal s₀ + sqDistE0 N M S X X' A A' φ φ' t) := by
  -- only the orders `≤ 2` of the low-frequency part are used
  have _ := hM
  obtain ⟨Cw, hCw⟩ := exists_transport_rhs_le hlam hS N M hN
  obtain ⟨C0, h0⟩ := distPathE0_sq_le N M
  set K : ℝ≥0 := C0 + 1 with hK
  refine ⟨2 * Cw * (K + 1) + 1, fun T A A' φ φ' X X' t s₀ x h h' hA hA' hdiv hdiv' ht hs₀ hsS => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI := Ioo_subset_Icc_self ht
  have hd := scalar_transport h h' hS hA hA' ht x
  have hw := hCw T A A' φ φ' X X' t s₀ x h h' hA hA' hdiv hdiv' ht hs₀ hsS
  set w' := Complex.I * (∑ j, covDiff A A' φ φ' S [j, j] (t, x) +
    (lam / 2 : ℂ) * (((1 - ‖dslice φ t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ t S x -
      ((1 - ‖dslice φ' t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ' t S x) -
    (schrSlice lam A φ t S x - schrSlice lam A' φ' t S x)) with hw'
  have hn := hd.norm_sq
  refine ⟨hn.differentiableAt, ?_⟩
  have hlog : 0 < Real.log (S / s₀) := Real.log_pos ((one_lt_div hs₀).2 (by linarith))
  set L := ENNReal.ofReal (Real.log (S / s₀)) with hL
  set τ := ENNReal.ofReal (1 + t) with hτ
  set Q := sqDistE0 N M S X X' A A' φ φ' t with hQ
  rcases eq_or_ne Q ⊤ with hQt | hQt
  · have h1 : ((2 * Cw * (K + 1) + 1 : ℝ≥0) : ℝ≥0∞) * τ * L ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simp) (ENNReal.ofReal_pos.2 (by linarith [ht.1])).ne')
        (ENNReal.ofReal_pos.2 hlog).ne'
    rw [hQt, add_top, ENNReal.mul_top h1]
    exact le_top
  set d := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hdd
  set D : ℝ≥0∞ := Q ^ (1 / 2 : ℝ) with hD
  have hD2 : D ^ 2 = Q := by
    rw [hD, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hdD : d ≤ K * D := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, hD2]
    refine (h0 lam T S A A' φ φ' X X' t hT hS h h' htI).trans (mul_le_mul' ?_ le_rfl)
    have : C0 ≤ K ^ 2 := by
      rw [hK]
      exact le_self_add.trans (le_self_pow₀ le_add_self two_ne_zero)
    exact_mod_cast this
  have hwD : ‖dslice φ t S x - dslice φ' t S x‖ₑ ≤ D := by
    have hc : Continuous fun y => dslice φ t S y - dslice φ' t S y :=
      (h.contDiff_slices_end hS ht).2.continuous.sub (h'.contDiff_slices_end hS ht).2.continuous
    refine (eNorm_le_eLpNorm_top (f := fun y => dslice φ t S y - dslice φ' t S y) hc x).trans ?_
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [hD2, hQ]
    unfold sqDistE0
    exact le_add_self
  set ρ := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hρ
  have hρ2 : ρ ^ 2 = ENNReal.ofReal s₀ := by
    rw [hρ, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs₀.le]
    norm_num
  have hprod : (ρ + d) * D ≤ (K + 1 : ℝ≥0) * (ρ ^ 2 + D ^ 2) := by
    have h1 : ρ * D ≤ ρ ^ 2 + D ^ 2 := by
      rcases le_total ρ D with hle | hle
      · refine le_trans ?_ le_add_self
        rw [sq]
        exact mul_le_mul' hle le_rfl
      · refine le_trans ?_ le_self_add
        rw [sq]
        exact mul_le_mul' le_rfl hle
    have h2 : d * D ≤ K * (ρ ^ 2 + D ^ 2) := by
      refine (mul_le_mul' hdD le_rfl).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul' le_rfl le_add_self
    rw [add_mul]
    refine (add_le_add h1 h2).trans_eq ?_
    push_cast
    ring
  have habs : ENNReal.ofReal |deriv (fun r => ‖dslice φ r S x - dslice φ' r S x‖ ^ 2) t| ≤
      2 * (‖dslice φ t S x - dslice φ' t S x‖ₑ * ‖w'‖ₑ) := by
    rw [hn.deriv, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
  refine habs.trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' hwD hw)).trans ?_
  rw [← hρ2, ← hD2]
  have e : 2 * (D * (Cw * τ * L * (ρ + d))) = 2 * Cw * τ * L * ((ρ + d) * D) := by ring
  rw [e]
  refine (mul_le_mul' le_rfl hprod).trans ?_
  have e2 : 2 * (Cw : ℝ≥0∞) * τ * L * ((K + 1 : ℝ≥0) * (ρ ^ 2 + D ^ 2)) =
      (2 * Cw * (K + 1) : ℝ≥0) * τ * L * (ρ ^ 2 + D ^ 2) := by
    push_cast
    ring
  rw [e2]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl) le_rfl)
    le_rfl

end Magnetic
