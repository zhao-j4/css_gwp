module

public import css_gwp.Picard.Iterates.Difference
public import css_gwp.Picard.EnergyBound
public import css_gwp.Picard.Contraction

/-!
# The Picard iterates (Appendix C)

`picard_iterates`: the three properties of the iterates listed at the beginning of Appendix C.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Iterates

/-- The three properties of the Picard iterates listed at the beginning of Appendix C, for smooth
data: uniform magnetic energy bounds, uniform affine bounds of every order, and convergence. The
time `T₀ E` depends only on the covariant energy of order `3` of the data. -/
theorem picard_iterates (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ), 0 < E → 0 < T →
      T ≤ T₀ E → IsBackground X₀ → IsAffineDatum X₀ aI φI →
      covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      ∃ (adf acf : ℕ → Pot) (φ : ℕ → HPlane → ℂ),
        (∀ k z, hat (adf 0) (acf 0) k z = aI k z.2) ∧ (∀ z, φ 0 z = φI z.2) ∧
        (∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1)) (acf (n + 1))
          (φ (n + 1))) ∧
        (∀ n, ∀ t ∈ Icc 0 T,
          magEnergy 3 ((hat (adf n) (acf n)).at t) (sl (φ n) t) ≤ ENNReal.ofReal (2 * E)) ∧
        (∀ N, ∃ M : ℝ≥0, ∀ n, ∀ t ∈ Icc 0 T,
          ∑ k, hNorm N (fun x => (hat (adf n) (acf n)).at t k x - X₀.a k x) +
            hNorm N (fun x => sl (φ n) t x - X₀.φ x) ≤ M) ∧
        ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Icc 0 T,
          affDist (hat (adf n) (acf n)) (hat (adf m) (acf m)) (φ n) (φ m) t ≤ ε := by
  obtain ⟨T1, hT1, hen1⟩ := iterate_energy 3 le_rfl lam
  obtain ⟨T2, hT2, C, hC⟩ := iterate_contract_cov lam
  refine ⟨fun E => min (T1 E) (min (T2 E) (1 / (2 * ((C E : ℝ) + 1)))),
    fun E => lt_min (hT1 E) (lt_min (hT2 E) (by positivity)),
    fun E T X₀ aI φI hE hT hTT hX hI hcov => ?_⟩
  have hTT1 : T ≤ T1 E := hTT.trans (min_le_left _ _)
  have hTT2 : T ≤ T2 E := hTT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTC : T ≤ 1 / (2 * ((C E : ℝ) + 1)) :=
    hTT.trans ((min_le_right _ _).trans (min_le_right _ _))
  set s := states hT hX hI lam with hs
  set adf : ℕ → Pot := fun n => (s n).adf with hadf
  set acf : ℕ → Pot := fun n => (s n).acf with hacf
  set φ : ℕ → HPlane → ℂ := fun n => (s n).φ with hφ
  have hstep : ∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1))
      (acf (n + 1)) (φ (n + 1)) := states_step hT hX hI lam
  have h0a : ∀ k z, hat (adf 0) (acf 0) k z = aI k z.2 := fun _ _ => add_zero _
  have h0φ : ∀ z, φ 0 z = φI z.2 := fun _ => rfl
  have hen : ∀ n, ∀ t ∈ Icc 0 T,
      magEnergy 3 ((hat (adf n) (acf n)).at t) (sl (φ n) t) ≤ ENNReal.ofReal (2 * E) := by
    intro n
    induction n with
    | zero =>
      intro t _
      have e1 : (hat (adf 0) (acf 0)).at t = aI := by
        funext k x
        exact h0a k (t, x)
      have e2 : sl (φ 0) t = φI := rfl
      rw [e1, e2]
      exact ((Growth.magEnergy_le_covEnergy 3 aI (hI.contDiff_φ hX).continuous).trans hcov).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    | succ n ih => exact hen1 E T X₀ aI φI _ _ _ _ _ hE hTT1 (hstep n) hcov ih
  have hbounds := uniform_bounds hT hE hX hI h0a h0φ hstep hcov hen
  refine ⟨adf, acf, φ, h0a, h0φ, hstep, hen, hbounds, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hbounds 3
  obtain ⟨Ba, Bφ, hb⟩ := exists_bounded hT hX
    (a := fun n => hat (adf n) (acf n)) (φ := φ) (fun n => (s n).path) hen hK
  have hV : ∀ n, SolvesPrev T (hat (adf (n + 1)) (acf (n + 1))) (φ (n + 1)) := by
    intro n
    exact ⟨fun z => sdiv (hat (adf (n + 1)) (acf (n + 1))) z + higgsV lam (φ n) z,
      fun z hz => (hstep n).iterate.schrodinger z hz⟩
  refine cauchy_affDist hT hX hb hV (fun n m D hD v v' t ht => ?_) ε hε
  have h := hC E T D X₀ aI φI _ _ _ _ _ _ _ _ _ _ hE hTT2 (hstep (n + 1)) (hstep (m + 1)) v v'
    hcov (hen (n + 1)) (hen (m + 1)) hD t ht
  refine h.trans ?_
  have h1 : ENNReal.ofReal T * C E ≤ 2⁻¹ := by
    have h2 : T * C E ≤ 2⁻¹ := by
      rw [le_div_iff₀ (by positivity)] at hTC
      have : 0 ≤ (C E : ℝ) := NNReal.coe_nonneg _
      nlinarith
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hT.le,
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal h2
  rw [div_eq_mul_inv, mul_comm D]
  exact mul_le_mul' h1 le_rfl

end Magnetic
