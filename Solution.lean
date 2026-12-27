module

public import css_gwp

/-!
# Proof of the statement in `Challenge.lean`

The proof is put together in `css_gwp/Conclusion/Main.lean`, for the definitions of the library in the
namespace `Magnetic`. This file transfers it to the definitions of `Challenge.lean`: a configuration
is the same data in both, and all notions in the theorem agree.

The last theorem gives the result the name it has in `Challenge.lean`. `lake comparator` checks that
its statement and all definitions it uses agree with `Challenge.lean`, and that only the permitted
axioms are used.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace css_gwp_solution

open css_gwp_challenge

/-! ### Comparison with the definitions of the library -/

/-- A configuration in the sense of `Challenge.lean`, as an element of the library's type. -/
private def toLib (X : FEConfig) : Magnetic.FEConfig where
  a := X.a
  φ := X.φ
  da := X.da
  Dφ := X.Dφ
  dG := X.dG
  weak_da := X.weak_da
  weak_Dφ := X.weak_Dφ
  weak_dG := X.weak_dG
  memLp_a := X.memLp_a
  memLp_da := X.memLp_da
  memLp_Dφ := X.memLp_Dφ
  memLp_charge := X.memLp_charge
  memLp_G := X.memLp_G
  memLp_dG := X.memLp_dG

/-- The inverse of `toLib`. -/
private def ofLib (X : Magnetic.FEConfig) : FEConfig where
  a := X.a
  φ := X.φ
  da := X.da
  Dφ := X.Dφ
  dG := X.dG
  weak_da := X.weak_da
  weak_Dφ := X.weak_Dφ
  weak_dG := X.weak_dG
  memLp_a := X.memLp_a
  memLp_da := X.memLp_da
  memLp_Dφ := X.memLp_Dφ
  memLp_charge := X.memLp_charge
  memLp_G := X.memLp_G
  memLp_dG := X.memLp_dG

private theorem edist_toLib (X Y : FEConfig) : edist (toLib X) (toLib Y) = edist X Y := rfl

private theorem isometry_toLib : Isometry toLib := edist_toLib

/-- The two notions of solution agree. -/
private theorem isSolutionDT_iff {lam : ℝ} {I : Set ℝ} {X : ℝ → FEConfig} :
    Magnetic.IsSolutionDT lam I (fun t => toLib (X t)) ↔ IsSolutionDT lam I X :=
  ⟨fun h => ⟨isometry_toLib.comp_continuousOn_iff.1 h.continuousOn, h.schrodinger, h.heat⟩,
    fun h => ⟨isometry_toLib.comp_continuousOn_iff.2 h.continuousOn, h.schrodinger, h.heat⟩⟩

private theorem higgsEnergy_toLib (lam : ℝ) (X : FEConfig) :
    (toLib X).higgsEnergy lam = X.higgsEnergy lam := by
  unfold Magnetic.FEConfig.higgsEnergy FEConfig.higgsEnergy
  rfl

private theorem degree_toLib (X : FEConfig) : (toLib X).degree = X.degree := by
  unfold Magnetic.FEConfig.degree FEConfig.degree
  rfl

/-- **Theorem 1.2** (`thm:gwp`), global well-posedness of (CSS-DT) in the space of finite-energy
configurations, for data in Coulomb gauge. -/
theorem global_wellposedness {lam : ℝ} (hlam : 0 < lam) :
    -- existence
    (∀ X₀ : FEConfig, X₀.IsCoulomb →
      ∃ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X ∧ (X 0).Equiv X₀) ∧
    -- unconditional uniqueness
    (∀ X X' : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → IsSolutionDT lam (Ici 0) X' →
      (X 0).IsCoulomb → (X 0).Equiv (X' 0) → ∀ t ≥ 0, (X t).Equiv (X' t)) ∧
    -- continuity of the data-to-solution map `S : 𝔈_df → C_t([0, T] → 𝔈)`
    (∀ S : FEConfig → ℝ → FEConfig,
      (∀ X₀ : FEConfig, X₀.IsCoulomb → IsSolutionDT lam (Ici 0) (S X₀) ∧ (S X₀ 0).Equiv X₀) →
      ∀ T > 0, ∀ X₀ : FEConfig, X₀.IsCoulomb →
        TendstoUniformlyOn S (S X₀) (𝓝[{Y | Y.IsCoulomb}] X₀) (Icc 0 T)) ∧
    -- conservation of the abelian Higgs energy and of the topological degree
    (∀ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → (X 0).IsCoulomb → ∀ t ≥ 0,
      (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧ (X t).degree = (X 0).degree) := by
  obtain ⟨h1, h2, h3, h4⟩ := Magnetic.global_wellposedness_main hlam
  refine ⟨fun X₀ hc => ?_, fun X X' h h' hc h0 => ?_, fun S hS T hT X₀ hc => ?_, fun X h hc => ?_⟩
  · obtain ⟨X, hX, h0⟩ := h1 (toLib X₀) hc
    exact ⟨fun t => ofLib (X t), isSolutionDT_iff.1 hX, h0⟩
  · exact h2 _ _ (isSolutionDT_iff.2 h) (isSolutionDT_iff.2 h') hc h0
  · have key := h3 (fun Y t => toLib (S (ofLib Y) t))
      (fun Y hY => ⟨isSolutionDT_iff.2 (hS (ofLib Y) hY).1, (hS (ofLib Y) hY).2⟩) T hT (toLib X₀) hc
    have lim : Tendsto toLib (𝓝[{Y | Y.IsCoulomb}] X₀) (𝓝[{Y | Y.IsCoulomb}] toLib X₀) :=
      isometry_toLib.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ hY => hY
    rw [EMetric.tendstoUniformlyOn_iff] at key ⊢
    exact fun ε hε => lim.eventually (key ε hε)
  · simpa only [higgsEnergy_toLib, degree_toLib] using h4 _ (isSolutionDT_iff.2 h) hc

end css_gwp_solution

open css_gwp_challenge in
/-- The theorem of `Challenge.lean`, under its name there. `lake comparator` looks for this name. -/
theorem css_gwp_challenge.global_wellposedness {lam : ℝ} (hlam : 0 < lam) :
    -- existence
    (∀ X₀ : FEConfig, X₀.IsCoulomb →
      ∃ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X ∧ (X 0).Equiv X₀) ∧
    -- unconditional uniqueness
    (∀ X X' : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → IsSolutionDT lam (Ici 0) X' →
      (X 0).IsCoulomb → (X 0).Equiv (X' 0) → ∀ t ≥ 0, (X t).Equiv (X' t)) ∧
    -- continuity of the data-to-solution map `S : 𝔈_df → C_t([0, T] → 𝔈)`
    (∀ S : FEConfig → ℝ → FEConfig,
      (∀ X₀ : FEConfig, X₀.IsCoulomb → IsSolutionDT lam (Ici 0) (S X₀) ∧ (S X₀ 0).Equiv X₀) →
      ∀ T > 0, ∀ X₀ : FEConfig, X₀.IsCoulomb →
        TendstoUniformlyOn S (S X₀) (𝓝[{Y | Y.IsCoulomb}] X₀) (Icc 0 T)) ∧
    -- conservation of the abelian Higgs energy and of the topological degree
    (∀ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → (X 0).IsCoulomb → ∀ t ≥ 0,
      (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧ (X t).degree = (X 0).degree) :=
  css_gwp_solution.global_wellposedness hlam
