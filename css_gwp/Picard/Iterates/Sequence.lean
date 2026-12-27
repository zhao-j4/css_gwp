module

public import css_gwp.Picard.Iterates.Affine
public import css_gwp.Picard.ExistsIterate
public import css_gwp.Picard.Growth

/-!
# The sequence of Picard iterates and its uniform bounds (Appendix C)

The iterates are defined by recursion with `exists_iterate`. Their magnetic energies of every order
are bounded uniformly along the iteration by `magEnergy_growth` and Grönwall, and this gives uniform
affine bounds of every order.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace Iterates

variable {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {lam T : ℝ}

/-! ### The sequence of iterates -/

/-- A possible input of the iteration map. -/
structure State (T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) where
  adf : Pot
  acf : Pot
  φ : HPlane → ℂ
  path : IsAffinePath T X₀ (hat adf acf) φ
  prev : IsPrev T aI φI (hat adf acf) φ

/-- The data, constant in time. -/
@[expose] noncomputable def State.init (hI : IsAffineDatum X₀ aI φI) : State T X₀ aI φI where
  adf := fun k z => aI k z.2
  acf := fun _ _ => 0
  φ := fun z => φI z.2
  path := by
    have h : hat (fun k z => aI k z.2) (fun _ _ => 0) = fun k (z : HPlane) => aI k z.2 := by
      funext k z
      exact add_zero _
    rw [h]
    exact hI.path T
  prev := Or.inr ⟨fun _ _ => add_zero _, fun _ => rfl⟩

/-- The iteration can always be continued. -/
theorem exists_next (hT : 0 < T) (hX : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI)
    (lam : ℝ) (s : State T X₀ aI φI) : ∃ s' : State T X₀ aI φI,
      IterationStep lam T X₀ aI φI (hat s.adf s.acf) s.φ s'.adf s'.acf s'.φ := by
  obtain ⟨adf, acf, ψ, h⟩ := exists_iterate (lam := lam) hT hX hI s.path s.prev
  refine ⟨⟨adf, acf, ψ, h.path_hat, Or.inl ⟨⟨fun z => sdiv (hat adf acf) z + higgsV lam s.φ z,
    fun z hz => h.iterate.schrodinger z hz⟩, h.iterate.init_ψ⟩⟩, h⟩

/-- The Picard iterates. -/
@[expose] noncomputable def states (hT : 0 < T) (hX : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI)
    (lam : ℝ) : ℕ → State T X₀ aI φI
  | 0 => State.init hI
  | n + 1 => Classical.choose (exists_next hT hX hI lam (states hT hX hI lam n))

/-- Consecutive states are related by one iteration step. -/
theorem states_step (hT : 0 < T) (hX : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI)
    (lam : ℝ) (n : ℕ) :
    IterationStep lam T X₀ aI φI
      (hat (states hT hX hI lam n).adf (states hT hX hI lam n).acf) (states hT hX hI lam n).φ
      (states hT hX hI lam (n + 1)).adf (states hT hX hI lam (n + 1)).acf
      (states hT hX hI lam (n + 1)).φ :=
  Classical.choose_spec (exists_next hT hX hI lam (states hT hX hI lam n))

/-! ### Uniform bounds -/

section Sequence

variable {a : ℕ → Pot} {φ : ℕ → HPlane → ℂ} {adf acf : ℕ → Pot}

/-- Affine bounds of every order, uniformly along the iteration. -/
theorem uniform_bounds (hT : 0 < T) {E : ℝ} (hE : 0 < E) (hX : IsBackground X₀)
    (hI : IsAffineDatum X₀ aI φI) (h0a : ∀ k z, hat (adf 0) (acf 0) k z = aI k z.2)
    (h0φ : ∀ z, φ 0 z = φI z.2)
    (hstep : ∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1))
      (acf (n + 1)) (φ (n + 1)))
    (hcov : covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E)
    (hen : ∀ n, ∀ t ∈ Icc 0 T,
      magEnergy 3 ((hat (adf n) (acf n)).at t) (sl (φ n) t) ≤ ENNReal.ofReal (2 * E))
    (N : ℕ) : ∃ M : ℝ≥0, ∀ n, ∀ t ∈ Icc 0 T,
      ∑ k, hNorm N (fun x => (hat (adf n) (acf n)).at t k x - X₀.a k x) +
        hNorm N (fun x => sl (φ n) t x - X₀.φ x) ≤ M := by
  set N' : ℕ := max N 3 with hN'
  have hN3 : 3 ≤ N' := le_max_right _ _
  have hNN : N ≤ N' := le_max_left _ _
  obtain ⟨M0, hG, hdata, hu⟩ := exists_data_bound hX hI N'
  obtain ⟨Cg, hg⟩ := magEnergy_growth N' hN3 lam
  obtain ⟨C1, h1⟩ := affine_of_energy N' hN3 lam T
  set c : ℝ := (Cg E : ℝ) with hc
  have hc1 : 0 ≤ c := NNReal.coe_nonneg _
  set c0 : ℝ := (covEnergy N' (conn aI) φI).toReal with hc0
  have hc00 : 0 ≤ c0 := ENNReal.toReal_nonneg
  set A : ℝ := 2 * (c0 + c * c0 * T) with hA
  have hA0 : 0 ≤ A := by positivity
  have hbound : ∀ n, ∀ t ∈ Icc 0 T, Growth.en (hat (adf n) (acf n)) (φ n) N' t ≤
      A * Real.exp ((4 * c + 4) * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h0 : magEnergy N' ((hat (adf 0) (acf 0)).at t) (sl (φ 0) t) ≤
          covEnergy N' (conn aI) φI := by
        have e1 : (hat (adf 0) (acf 0)).at t = aI := by
          funext k x
          exact h0a k (t, x)
        have e2 : sl (φ 0) t = φI := funext fun x => h0φ (t, x)
        rw [e1, e2]
        exact Growth.magEnergy_le_covEnergy N' aI (hI.contDiff_φ hX).continuous
      rw [Growth.magEnergy_eq hT hX (hstep 0).path N' ht] at h0
      have h2 : Growth.en (hat (adf 0) (acf 0)) (φ 0) N' t ≤ c0 := by
        have := ENNReal.toReal_mono (covEnergy_lt_top hX hI N').ne h0
        rwa [ENNReal.toReal_ofReal (Growth.en_nonneg _ _ _ _)] at this
      have h3 : c0 ≤ A := by
        have : 0 ≤ c * c0 * T := by positivity
        linarith
      exact (h2.trans h3).trans (le_mul_of_one_le_right hA0
        (Real.one_le_exp (mul_nonneg (by positivity) ht.1)))
    | succ n ih =>
      have hg' := hg E T X₀ aI φI _ (adf (n + 1)) (acf (n + 1)) (φ n) (φ (n + 1)) hE hT
        (hstep n) hcov (hen n) (hen (n + 1))
      exact gronwall_step hT.le hc1 hc00 le_rfl
        (Growth.continuousOn_en hT hX (hstep n).path_hat N')
        (Growth.continuousOn_en hT hX (hstep n).path N') ih (en_growth hT (hstep n) hg')
  set B : ℝ≥0 := (A * Real.exp ((4 * c + 4) * T)).toNNReal with hB
  set M1 : ℝ≥0 := M0 + B with hM1
  have hM01 : (M0 : ℝ≥0∞) ≤ M1 := ENNReal.coe_le_coe.2 le_self_add
  have henN : ∀ n, ∀ t ∈ Icc 0 T,
      magEnergy N' ((hat (adf n) (acf n)).at t) (sl (φ n) t) ≤ M1 := by
    intro n t ht
    rw [Growth.magEnergy_eq hT hX (hstep n).path N' ht]
    refine le_trans ?_ (ENNReal.coe_le_coe.2 (le_add_self : B ≤ M1))
    refine ENNReal.ofReal_le_ofReal ((hbound n t ht).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))) hA0
  refine ⟨C1 M1 + (M0 + M0), fun n t ht => ?_⟩
  refine le_trans (add_le_add (Finset.sum_le_sum fun k _ => hNorm_mono hNN _)
    (hNorm_mono hNN _)) ?_
  cases n with
  | zero =>
    have e1 : ∀ k, (fun x => (hat (adf 0) (acf 0)).at t k x - X₀.a k x) =
        fun x => aI k x - X₀.a k x := fun k => by
      funext x
      rw [show (hat (adf 0) (acf 0)).at t k x = aI k x from h0a k (t, x)]
    have e2 : (fun x => sl (φ 0) t x - X₀.φ x) = fun x => φI x - X₀.φ x := by
      funext x
      rw [show sl (φ 0) t x = φI x from h0φ (t, x)]
    simp only [e1, e2]
    refine le_trans (add_le_add (le_add_self.trans hdata) hu) ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact le_add_self
  | succ n =>
    have h := h1 M1 T X₀ aI φI _ (adf (n + 1)) (acf (n + 1)) (φ n) (φ (n + 1)) hT le_rfl
      (hstep n) (hG.trans hM01) (hdata.trans hM01) (hu.trans hM01) (henN n) (henN (n + 1)) t ht
    exact h.trans (ENNReal.coe_le_coe.2 le_self_add)

end Sequence

end Iterates

end Magnetic
