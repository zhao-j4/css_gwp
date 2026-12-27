module

public import css_gwp.Caloric.PicardStep
public import css_gwp.Caloric.LinearSolution.Series
import css_gwp.Magnetic.Heat.Smoothing

/-!
# The linear covariant heat equation with data in `L^p`

For divergence free `a ∈ L⁴` the equation `(∂_s - 𝐃^ℓ𝐃_ℓ) U = 0` with `A = e^{sΔ} a` and data
`u₀ ∈ L^p` is solved by Picard iteration: `U = ∑ n, U n` with `U 0 = e^{sΔ} u₀` and `U (n+1)` the
Duhamel integral of the lower order terms of `U n`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open LinearSeries

private theorem picardNorm_zero_le {S μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) (p : ℝ≥0∞) (U : HPlane → ℂ) :
    picardNorm S 0 k p U ≤ ENNReal.ofReal (Real.exp (μ * S)) * picardNorm S μ k p U := by
  refine supNorm_le fun s hs => ?_
  simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  refine le_trans ?_ (mul_le_mul' le_rfl (le_supNorm hs))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
  have := mul_le_mul_of_nonneg_left hs.2.le hμ
  linarith

/-- The heat extension of `u₀` as a function on heat-time × space. -/
private noncomputable def freeSol (u₀ : Plane → ℂ) (z : HPlane) : ℂ := heat z.1 u₀ z.2

private theorem contDiffOn_freeSol {p : ℝ≥0∞} (hp : 1 ≤ p) {u₀ : Plane → ℂ}
    (h₀ : MemLp u₀ p volume) : ContDiffOn ℝ ∞ (freeSol u₀) halfSpace :=
  Heat.contDiffOn_heat (Heat.heatAdm_of_memLp hp h₀)

private theorem fderiv_es_freeSol {p : ℝ≥0∞} (hp : 1 ≤ p) {u₀ : Plane → ℂ}
    (h₀ : MemLp u₀ p volume) {z : HPlane} (hz : z ∈ halfSpace) :
    fderiv ℝ (freeSol u₀) z es = lap ex (freeSol u₀) z := by
  obtain ⟨s, x⟩ := z
  have hs : 0 < s := mem_halfSpace.1 hz
  have hsm := contDiffOn_freeSol hp h₀
  have h1 : HasDerivAt (fun t : ℝ => freeSol u₀ (t, x)) (fderiv ℝ (freeSol u₀) (s, x) es) s := by
    have h := (differentiableAt_of_halfSpace hsm hz).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x)
    exact h.hasDerivAt
  have h2 := Heat.hasDerivAt_heat_time (Heat.heatAdm_of_memLp hp h₀) hs x
  refine (h1.unique h2).trans ?_
  unfold lap
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (iterD_slice (S := s + 1) (hsm.mono (halfSpace_slab _)) ⟨hs, lt_add_one s⟩ [j, j] x).symm

private theorem picardNorm_freeSol {p : ℝ≥0∞} (hp : 1 ≤ p) {u₀ : Plane → ℂ}
    (h₀ : MemLp u₀ p volume) (S : ℝ) (k : ℕ) : picardNorm S 0 k p (freeSol u₀) < ⊤ := by
  have h : ∀ m : ℕ, ∃ C : ℝ≥0, ∀ s ∈ Ioo 0 S,
      parNorm 0 0 m p (freeSol u₀) s ≤ C * eLpNorm u₀ p volume := by
    intro m
    obtain ⟨C, hC⟩ := Heat.eLpNorm_iterD_heat_le (F := ℂ) m
    refine ⟨2 ^ m * C, fun s hs => ?_⟩
    have hs0 : 0 < s := hs.1
    have hterm : ∀ J : Fin m → Fin 2,
        eLpNorm (fun x : Plane => iterCovD 0 ex (List.ofFn J) (freeSol u₀) (s, x)) p volume ≤
          C * ENNReal.ofReal (s ^ (-(m : ℝ) / 2)) * eLpNorm u₀ p volume := by
      intro J
      have he : (fun x : Plane => iterCovD 0 ex (List.ofFn J) (freeSol u₀) (s, x)) =
          iterD e (List.ofFn J) (heat s u₀) := by
        funext x
        rw [iterCovD_zero]
        exact iterD_slice (S := s + 1) ((contDiffOn_freeSol hp h₀).mono (halfSpace_slab _))
          ⟨hs0, lt_add_one s⟩ _ x
      rw [he]
      have h := hC (List.ofFn J) List.length_ofFn p p u₀ s hp le_rfl h₀ hs0
      rwa [sub_self, neg_zero, zero_sub, ← neg_div] at h
    have h1 : ENNReal.ofReal (s ^ ((0 : ℝ) + m / 2)) * ENNReal.ofReal (s ^ (-(m : ℝ) / 2))
        = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs0, zero_add, neg_div,
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    unfold parNorm
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun J _ => hterm J)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    calc _ = (ENNReal.ofReal (s ^ ((0 : ℝ) + m / 2)) * ENNReal.ofReal (s ^ (-(m : ℝ) / 2))) *
          (2 ^ m * C * eLpNorm u₀ p volume) := by push_cast; ring
      _ = _ := by rw [h1, one_mul]; push_cast; rfl
  choose C hC using h
  have hfin : (∑ m ∈ Finset.range (k + 1), (C m : ℝ≥0∞) * eLpNorm u₀ p volume) < ⊤ :=
    ENNReal.sum_lt_top.2 fun m _ => ENNReal.mul_lt_top ENNReal.coe_lt_top h₀.eLpNorm_lt_top
  refine lt_of_le_of_lt (supNorm_le fun s hs => ?_) hfin
  simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  exact Finset.sum_le_sum fun m _ => hC m s hs

/-- **Solution of the linear covariant heat equation with data in `L^p`** (linear part of the
existence lemma of Section 3): a smooth solution of `(∂_s - 𝐃^ℓ𝐃_ℓ) U = 0` on `s > 0` with finite
iteration norms, which differs from `e^{sΔ} u₀` by `O(s^{1/4})` in `L^p`. -/
theorem exists_linear_solution {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLp (a k) 4 volume)
    (hdiv : HasWeakDiv a 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {u₀ : Plane → ℂ} (h₀ : MemLp u₀ p volume) :
    ∃ U : HPlane → ℂ, ContDiffOn ℝ ∞ U (Ioi 0 ×ˢ univ) ∧
      (∀ z : HPlane, 0 < z.1 → parOp (heatConn a) U z = 0) ∧
      (∀ S, 0 < S → ∀ k, picardNorm S 0 k p U < ⊤) ∧
      ∀ S, 0 < S → ∃ C : ℝ≥0, ∀ s ∈ Ioo 0 S,
        eLpNorm (fun x => U (s, x) - heat s u₀ x) p volume ≤
          C * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) := by
  set V : ℕ → HPlane → ℂ := fun n =>
    Nat.rec (freeSol u₀) (fun _ W => duhamel (picardSource (heatConn a) W)) n with hV
  have hV0 : V 0 = freeSol u₀ := rfl
  have hVs : ∀ n, V (n + 1) = duhamel (picardSource (heatConn a) (V n)) := fun _ => rfl
  have hreg : ∀ n, ContDiffOn ℝ ∞ (V n) halfSpace ∧
      ∀ S, 0 < S → ∀ k, picardNorm S 0 k p (V n) < ⊤ := by
    intro n
    induction n with
    | zero => exact ⟨contDiffOn_freeSol hp h₀, fun S _ k => picardNorm_freeSol hp h₀ S k⟩
    | succ n ih =>
      rw [hVs]
      refine ⟨fun z hz => ?_, fun S hS k => ?_⟩
      · have hz0 : 0 < z.1 := mem_halfSpace.1 hz
        have hS : 0 < z.1 + 1 := by linarith
        have h := ((picard_step ha hdiv hS hp).1 (V n) (ih.1.mono (halfSpace_slab _))
          (ih.2 _ hS)).1
        have hzs : z ∈ slab (z.1 + 1) := ⟨⟨hz0, lt_add_one _⟩, mem_univ _⟩
        exact (h.contDiffAt ((isOpen_slab _).mem_nhds hzs)).contDiffWithinAt
      · obtain ⟨C, hC⟩ := (picard_step ha hdiv hS hp).2.1 k
        have h := hC (V n) 1 le_rfl (ih.1.mono (halfSpace_slab _)) (ih.2 S hS)
        refine lt_of_le_of_lt (picardNorm_zero_le zero_le_one k p _) ?_
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt h ?_)
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
          ((picardNorm_le_zero zero_le_one k).trans_lt (ih.2 S hS k))
  have hsm := fun n => (hreg n).1
  have hstep : ∀ n, ∀ z ∈ halfSpace, fderiv ℝ (V (n + 1)) z es =
      lap ex (V (n + 1)) z + picardSource (heatConn a) (V n) z := by
    intro n z hz
    have hz0 : 0 < z.1 := mem_halfSpace.1 hz
    have hS : 0 < z.1 + 1 := by linarith
    have h := ((picard_step ha hdiv hS hp).1 (V n) ((hsm n).mono (halfSpace_slab _))
      ((hreg n).2 _ hS)).2 z ⟨⟨hz0, lt_add_one _⟩, mem_univ _⟩
    rw [hVs, ← h]
    ring
  have hgeo : ∀ S, 0 < S → ∀ k, ∃ A : ℝ≥0, ∀ n, picardNorm S 0 k p (V n) ≤ A * 2⁻¹ ^ n := by
    intro S hS k
    obtain ⟨C, hC⟩ := (picard_step ha hdiv hS hp).2.1 k
    set μ : ℝ := max 1 ((2 * (C : ℝ)) ^ 4) with hμ
    have hμ1 : 1 ≤ μ := le_max_left _ _
    have hμ0 : 0 ≤ μ := zero_le_one.trans hμ1
    have hsmall : (C : ℝ≥0∞) * ENNReal.ofReal (μ ^ (-(1 / 4) : ℝ)) ≤ 2⁻¹ := by
      have h1 : (C : ℝ) * μ ^ (-(1 / 4) : ℝ) ≤ 2⁻¹ := by
        have h2 : 2 * (C : ℝ) ≤ μ ^ (1 / 4 : ℝ) := by
          have h3 : ((2 * (C : ℝ)) ^ 4) ^ (1 / 4 : ℝ) = 2 * (C : ℝ) := by
            have := Real.pow_rpow_inv_natCast (x := 2 * (C : ℝ)) (n := 4) (by positivity)
              (by norm_num)
            simpa [one_div] using this
          rw [← h3]
          exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by norm_num)
        have h4 : 0 < μ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hμ1) _
        rw [Real.rpow_neg hμ0, ← div_eq_mul_inv, div_le_iff₀ h4]
        linarith
      have h5 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [h5, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h1
    have hn : ∀ n, picardNorm S μ k p (V n) ≤ picardNorm S μ k p (V 0) * 2⁻¹ ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ n ih =>
        rw [hVs]
        refine (hC (V n) μ hμ1 ((hsm n).mono (halfSpace_slab _)) ((hreg n).2 S hS)).trans ?_
        refine (mul_le_mul' hsmall ih).trans (le_of_eq ?_)
        rw [pow_succ]
        ring
    set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (μ * S)) * picardNorm S 0 k p (V 0) with hB
    have hBt : B ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hreg 0).2 S hS k)).ne
    refine ⟨B.toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal hBt, hB, mul_assoc]
    refine (picardNorm_zero_le hμ0 k p _).trans (mul_le_mul' le_rfl ((hn n).trans ?_))
    exact mul_le_mul' (picardNorm_le_zero hμ0 k) le_rfl
  obtain ⟨hU, hpar, hfin, hsum⟩ := series_solution ha hdiv hp hsm
    (fun z hz => fderiv_es_freeSol hp h₀ hz) hstep hgeo
  refine ⟨fun z => ∑' n, V n z, hU, fun z hz => hpar z (mem_halfSpace.2 hz), hfin, fun S hS => ?_⟩
  obtain ⟨C, hC⟩ := (picard_step ha hdiv hS hp).2.2
  obtain ⟨A, hA⟩ := hgeo S hS 1
  refine ⟨C * A * 2, fun s hs => ?_⟩
  have hs0 : 0 < s := hs.1
  have hz : ∀ x : Plane, ((s, x) : HPlane) ∈ halfSpace := fun x => mem_halfSpace.2 hs0
  have he : (fun x : Plane => (∑' n, V n (s, x)) - heat s u₀ x) =
      fun x => ∑' n, V (n + 1) (s, x) := by
    funext x
    rw [(hsum _ (hz x)).tsum_eq_zero_add]
    change heat s u₀ x + _ - heat s u₀ x = _
    ring
  rw [he]
  refine (eLpNorm_tsum_le_tsum hp
    (fun n => (contDiff_slice_halfSpace (hsm (n + 1)) hs0).continuous.aestronglyMeasurable)
    (fun x => (summable_nat_add_iff (f := fun n => V n (s, x)) 1).2 (hsum _ (hz x)))).trans ?_
  have hterm : ∀ n, eLpNorm (fun x : Plane => V (n + 1) (s, x)) p volume ≤
      (C * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * A) * 2⁻¹ ^ n := by
    intro n
    rw [mul_assoc _ (A : ℝ≥0∞), hVs]
    exact (hC (V n) ((hsm n).mono (halfSpace_slab _)) ((hreg n).2 S hS) s hs).trans
      (mul_le_mul' le_rfl (hA n))
  refine (tsum_le_tsum fun n => hterm n).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  push_cast
  ring

end Magnetic
