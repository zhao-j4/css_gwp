module

public import css_gwp.Picard.Iterates.Energy
public import css_gwp.Picard.ScalarBounds

/-!
# Affine bounds of the Picard iterates (Appendix C)

The affine bounds of order `N` of an iterate follow from the magnetic energy bounds of order `N`,
by `conn_affine_soft` and `scalar_affine_soft`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace Iterates

variable {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}

/-- The affine bounds of order `N` of an iterate, from the magnetic energies of order `N`. -/
theorem affine_of_energy (N : ℕ) (hN : 3 ≤ N) (lam S : ℝ) : ∃ C : ℝ≥0 → ℝ≥0,
    ∀ (M : ℝ≥0) (T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < T → T ≤ S →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → covEnergy N (conn aI) φI ≤ M →
      covEnergy (N + 2) (conn X₀.a) X₀.φ + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M →
      hNorm N (fun x => φI x - X₀.φ x) ≤ M →
      (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ M) →
      (∀ t ∈ Icc 0 T, magEnergy N ((hat adf acf).at t) (sl ψ t) ≤ M) →
      ∀ t ∈ Icc 0 T, ∑ k, hNorm N (fun x => (hat adf acf).at t k x - X₀.a k x) +
        hNorm N (fun x => sl ψ t x - X₀.φ x) ≤ C M := by
  obtain ⟨C1, h1⟩ := conn_affine_soft N hN lam S
  obtain ⟨C2, h2⟩ := scalar_affine_soft N hN lam S
  refine ⟨fun M => C1 M + C2 M * (1 + M),
    fun M T X₀ aI φI a adf acf φ ψ hT hTS h hG hdata hu hp hn t ht => ?_⟩
  have hdata' : covEnergy N (conn X₀.a) X₀.φ +
      ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M :=
    le_trans (add_le_add (AffineBounds.covEnergy_mono (by omega) _ _) le_rfl) hdata
  have e1 := (h1 M T X₀ aI φI a adf acf φ ψ hT hTS h hG hdata' hp).1 t ht
  have e2 := h2 M T X₀ aI φI a adf acf φ ψ hT hTS h hG hdata hp hn t ht
  rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
  exact add_le_add e1 (e2.trans (mul_le_mul' le_rfl (add_le_add le_rfl hu)))

/-- A bound for all the norms of the data of order `N` which enter the affine bounds. -/
theorem exists_data_bound (hX : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI) (N : ℕ) :
    ∃ M : ℝ≥0, covEnergy N (conn aI) φI ≤ M ∧
      covEnergy (N + 2) (conn X₀.a) X₀.φ + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M ∧
      hNorm N (fun x => φI x - X₀.φ x) ≤ M := by
  have h1 := (covEnergy_lt_top hX hI N).ne
  have h2 : covEnergy (N + 2) (conn X₀.a) X₀.φ +
      ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≠ ⊤ :=
    (ENNReal.add_lt_top.2 ⟨covEnergy_lt_top hX datum_self (N + 2),
      ENNReal.sum_lt_top.2 fun k _ => hNorm_lt_top (hI.a k) N⟩).ne
  have h3 := (hNorm_lt_top hI.φ N).ne
  refine ⟨(covEnergy N (conn aI) φI).toNNReal + (covEnergy (N + 2) (conn X₀.a) X₀.φ +
    ∑ k, hNorm N (fun x => aI k x - X₀.a k x)).toNNReal +
    (hNorm N (fun x => φI x - X₀.φ x)).toNNReal, ?_, ?_, ?_⟩
  all_goals rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_toNNReal h1,
    ENNReal.coe_toNNReal h2, ENNReal.coe_toNNReal h3]
  · exact le_add_right le_self_add
  · exact le_add_right le_add_self
  · exact le_add_self

/-- The `H^m` norm is monotone in `m`. -/
theorem hNorm_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ} (h : m ≤ n)
    (f : Plane → F) : hNorm m f ≤ hNorm n f :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

end Iterates

end Magnetic
