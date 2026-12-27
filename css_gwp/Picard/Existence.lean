module

public import css_gwp.Picard.Existence.Cauchy
public import css_gwp.Picard.SmoothSolution.Bounds
public import css_gwp.Picard.SmoothClass
public import css_gwp.Picard.SmoothSolution

/-!
# Theorem C.1: existence of smooth solutions

Theorem C.1 of Appendix C (`picard_existence`) and the local existence statement of Theorem 4.2
(`smooth_local_existence`): approximate the data by smooth data, solve, and pass to the limit with
the difference estimate, which is absorbed for small times.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open FiniteOrder

/-- **Theorem C.1** (Appendix C): solutions of (CSS-DT) for affine data of finite order, on a time
interval which depends only on the covariant energy of order `3`; data of all orders give smooth
solutions of (CSS) in DeTurck gauge. -/
theorem picard_existence (lam : ℝ) : ∃ T : ℝ → ℝ, (∀ E, 0 < T E) ∧
    (∀ (N : ℕ) (E : ℝ) (X₀ X : FEConfig), 6 ≤ N → IsBackground X₀ → IsAffineData N X₀ X →
      HasEnergyLe 3 X (ENNReal.ofReal E) →
      ∃ (a : Pot) (φ : HPlane → ℂ), IsAffineSolution N lam (T E) X₀ X a φ) ∧
    ∀ (E : ℝ) (X₀ X : FEConfig), IsBackground X₀ → (∀ N, IsAffineData N X₀ X) →
      HasEnergyLe 3 X (ENNReal.ofReal E) →
      ∃ (a : Pot) (φ : HPlane → ℂ) (Y : ℝ → FEConfig),
        (∀ N, IsAffineSolution N lam (T E) X₀ X a φ) ∧
          IsSmoothSolution lam (T E) (dtConn a) φ Y ∧ (Y 0).Equiv X := by
  obtain ⟨T₁, hT₁, hsol⟩ := exists_smooth_solution lam
  obtain ⟨T₂, hT₂, C, hdiff⟩ := diff_estimate lam
  set E' : ℝ → ℝ := fun E => max E 0 + 1 with hE'
  have hE'0 : ∀ E, 0 < E' E := fun E => by
    have := le_max_right E 0
    simp only [hE']; linarith
  set T : ℝ → ℝ := fun E =>
    min (min (T₁ (E' E)) (T₂ (E' E))) (1 / (2 * ((C (E' E) : ℝ) + 1))) with hTd
  have hT0 : ∀ E, 0 < T E := fun E => by
    refine lt_min (lt_min (hT₁ _) (hT₂ _)) (div_pos one_pos ?_)
    positivity
  have hTC : ∀ E, ENNReal.ofReal (T E) * C (E' E) ≤ 2⁻¹ := fun E => by
    have h1 : T E * (C (E' E) : ℝ) ≤ 1 / 2 := by
      have h2 : T E ≤ 1 / (2 * ((C (E' E) : ℝ) + 1)) := min_le_right _ _
      refine (mul_le_mul_of_nonneg_right h2 (C (E' E)).coe_nonneg).trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    have h3 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul (hT0 E).le, ENNReal.ofReal_coe_nnreal] at h3
    refine h3.trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ⟨T, hT0, fun N E X₀ X hN hX₀ hX hE => ?_, fun E X₀ X hX₀ hX hE => ?_⟩
  · obtain ⟨aI, φI, M, hI, hen, hM, hlim, happ⟩ :=
      exists_approx_data (le_trans (by norm_num) hN) hX₀ hX hE
    have h1 : T E ≤ T₁ (E' E) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : T E ≤ T₂ (E' E) := (min_le_left _ _).trans (min_le_right _ _)
    choose a φ hpath heq hia hiφ hmag using fun n =>
      hsol (E' E) (T E) X₀ (aI n) (φI n) (hE'0 E) (hT0 E) h1 hX₀ (hI n) (hen n)
    obtain ⟨CN, hCN⟩ := solution_bounds N (le_trans (by norm_num) hN) lam X₀ hX₀ (E' E) (T E)
      (hE'0 E) (hT0 E)
    have hbd : ∀ n, ∀ t ∈ Icc 0 (T E), ∑ k, hNorm N (fun x => (a n).at t k x - X₀.a k x) +
        hNorm N (fun x => sl (φ n) t x - X₀.φ x) ≤ CN M := fun n =>
      hCN M (aI n) (φI n) (a n) (φ n) (hI n) (hpath n) (heq n) (hia n) (hiφ n) (hen n) (hmag n)
        (hM n)
    have hmono : ∀ f : Plane → ℝ, hNorm 2 f ≤ hNorm N f := fun f =>
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hmonoc : ∀ f : Plane → ℂ, hNorm 2 f ≤ hNorm N f := fun f =>
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hcauchy := cauchy_solutions (lam := lam) (C := C (E' E)) hX₀ (hT0 E) (hTC E)
      hI hpath heq hia hiφ
      (fun D D₀ n m adf acf bdf bcf hs hs' hp hp' hclose hdata hD =>
        hdiff (E' E) (T E) D D₀ X₀ (aI n) (aI m) (φI n) (φI m) (a n) adf acf (a m) bdf bcf (φ n)
          (φ n) (φ m) (φ m) (hE'0 E) (hT0 E) h2 hs hs' hp hp' (hen n) (hen m) (hmag n) (hmag m)
          hclose hdata hD)
      (CN M + M)
      (fun n t ht => by
        refine le_trans (add_le_add (Finset.sum_le_sum fun k _ => hmono _) (hmonoc _)) ?_
        refine (hbd n t ht).trans ?_
        rw [ENNReal.coe_add]
        exact le_self_add)
      (fun n => by
        refine le_trans (add_le_add (Finset.sum_le_sum fun k _ => hmono _) (hmonoc _)) ?_
        rw [ENNReal.coe_add]
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (hM n)
        rw [add_assoc]
        exact le_add_self)
      happ
    exact isAffineSolution_of_limit hN (hT0 E) hX₀ hpath heq hia hiφ (CN M) hbd hcauchy hlim
  · have hE₁ : ENNReal.ofReal E ≤ ENNReal.ofReal (E' E) :=
      ENNReal.ofReal_le_ofReal (le_trans (le_max_left E 0) (le_add_of_nonneg_right zero_le_one))
    obtain ⟨aI, φI, hI, haae, hφae, hen⟩ := exists_smooth_datum hX₀ hX hE
    obtain ⟨a, φ, hpath, heq, hia, hiφ, -⟩ := hsol (E' E) (T E) X₀ aI φI (hE'0 E) (hT0 E)
      ((min_le_left _ _).trans (min_le_left _ _)) hX₀ hI (hen.trans hE₁)
    obtain ⟨Y, hY⟩ := isSmoothSolution_of_path (hT0 E) hX₀ hpath heq
    have ha0 : ∀ k, X.a k =ᵐ[volume] fun x => a k (0, x) := fun k => by
      filter_upwards [haae k] with x hx
      rw [hx, hia]
    have hφ0 : X.φ =ᵐ[volume] fun x => φ (0, x) := by
      filter_upwards [hφae] with x hx
      rw [hx, hiφ]
    refine ⟨a, φ, Y, fun N => isAffineSolution_of_path (hT0 E) hX₀ hpath heq ha0 hφ0 N, hY,
      fun k => ?_, ?_⟩
    · have h0 : (0 : ℝ) ∈ Icc 0 (T E) := ⟨le_rfl, (hT0 E).le⟩
      rw [hY.slice_a 0 h0 k]
      have h1 : (fun x => dtConn a (0, x) (ex k)) = fun x => a k (0, x) := by
        funext x
        change sdiv a (0, x) * (ex k).1 + spConn a (0, x) (ex k) = _
        rw [spConn_ex]
        simp [ex]
      rw [h1]
      exact (ha0 k).symm
    · have h0 : (0 : ℝ) ∈ Icc 0 (T E) := ⟨le_rfl, (hT0 E).le⟩
      rw [hY.slice_φ 0 h0]
      exact hφ0.symm

/-- The local existence statement of Theorem 4.2 (`thm:smooth-LWP`), whose proof Theorem C.1
completes: smooth configurations in Coulomb gauge are the initial data of smooth solutions of (CSS)
in DeTurck gauge, on a time interval which depends only on the covariant energy of order `3`. -/
theorem smooth_local_existence (lam : ℝ) : ∃ T : ℝ → ℝ, (∀ E, 0 < T E) ∧
    ∀ (E : ℝ) (X : FEConfig), IsSmoothConfig X → X.IsCoulomb → HasEnergyLe 3 X (ENNReal.ofReal E) →
      ∃ (a : Pot) (φ : HPlane → ℂ) (Y : ℝ → FEConfig),
        IsSmoothSolution lam (T E) (dtConn a) φ Y ∧ (Y 0).Equiv X := by
  obtain ⟨T, hT, -, h⟩ := picard_existence lam
  refine ⟨T, hT, fun E X hX hC hE => ?_⟩
  obtain ⟨X₀, hX₀, hdata⟩ := exists_background hX hC
  obtain ⟨a, φ, Y, -, hY, h0⟩ := h E X₀ X hX₀ hdata hE
  exact ⟨a, φ, Y, hY, h0⟩

end Magnetic
