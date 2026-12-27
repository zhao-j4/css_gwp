module

public import css_gwp.Magnetic.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Basic
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.YangMillsHeatFlow
import css_gwp.Magnetic.DifferenceIdentities
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Set.Finite.List

/-!
# The commuted parabolic equation

If `(𝐃_s - 𝐃^ℓ𝐃_ℓ) U = N` and `A` solves the Yang–Mills heat flow, then
`(𝐃_s - 𝐃^ℓ𝐃_ℓ) 𝐃_J U = Σ c(a, b) ∂_a F₁₂ 𝐃_b U + 𝐃_J N`, where the sum runs over words `a, b` with
`|a| + |b| = |J|`, `b ≠ []`, and the numbers `c(a, b)` depend on `J` only.

## Main statements

* `parOp_iterCovD`: the commuted equation (Par_n).
* `parOp_iterCovD_diff`: the commuted equation (δPar_n) for the difference of two solutions.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Pairs of words `(a, b)`: `a` for the derivatives of `F₁₂`, `b` for those of `U`. -/
private abbrev Words := List (Fin 2) × List (Fin 2)

/-- The coefficients of the commuted equation. The step from `J` to `j :: J` distributes `𝐃_j` over
the products and adds the commutator `-2i F_{jl} 𝐃_l 𝐃_J`, `l ≠ j`. -/
private noncomputable def parCoeff : List (Fin 2) → Words →₀ ℂ
  | [] => 0
  | j :: J => (parCoeff J).mapDomain (fun ab => (j :: ab.1, ab.2)) +
      (parCoeff J).mapDomain (fun ab => (ab.1, j :: ab.2)) +
      Finsupp.single ([], (1 - j) :: J) (if j = 0 then -2 * Complex.I else 2 * Complex.I)

private theorem parCoeff_ne_zero (J : List (Fin 2)) :
    ∀ ab ∈ (parCoeff J).support, ab.1.length + ab.2.length = J.length ∧ ab.2 ≠ [] := by
  classical
  induction J with
  | nil => simp [parCoeff]
  | cons j J ih =>
    intro ab hab
    rcases Finset.mem_union.1 (Finsupp.support_add hab) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · obtain ⟨ab', h', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
        have := ih ab' h'
        refine ⟨?_, this.2⟩
        simp only [List.length_cons]
        omega
      · obtain ⟨ab', h', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
        have := ih ab' h'
        refine ⟨?_, by simp⟩
        simp only [List.length_cons]
        omega
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      simp

/-- A sum over all pairs of words with coefficients supported on `|a| + |b| = n` is finite. -/
theorem finite_support_words {n : ℕ} {c : List (Fin 2) → List (Fin 2) → ℂ}
    (hc : ∀ a b, c a b ≠ 0 → a.length + b.length = n ∧ b ≠ [])
    (t : List (Fin 2) × List (Fin 2) → ℂ) :
    (Function.support fun ab : List (Fin 2) × List (Fin 2) => c ab.1 ab.2 * t ab).Finite := by
  refine ((List.finite_length_le (Fin 2) n).prod (List.finite_length_le (Fin 2) n)).subset ?_
  intro ab hab
  have h := (hc ab.1 ab.2 (left_ne_zero_of_mul hab)).1
  exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩

variable {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}

private theorem slab_mem_nhds' {z : HPlane} (hz : z ∈ slab S) : slab S ∈ 𝓝 z :=
  (isOpen_Ioo.prod isOpen_univ).mem_nhds hz

/-- One step: `(𝐃_s - 𝐃^ℓ𝐃_ℓ) 𝐃_j W = 𝐃_j (𝐃_s - 𝐃^ℓ𝐃_ℓ) W ∓ 2i F₁₂ 𝐃_l W`, `l ≠ j`. -/
private theorem parOp_covD (hA : IsYMHeatFlow S A) {W : HPlane → ℂ}
    (hW : ContDiffOn ℝ ∞ W (slab S)) {z : HPlane} (hz : z ∈ slab S) (j : Fin 2) :
    parOp A (covD A (ex j) W) z = covD A (ex j) (parOp A W) z +
      (if j = 0 then -2 * Complex.I else 2 * Complex.I) *
        ((magField A z : ℂ) * covD A (ex (1 - j)) W z) := by
  have h := parOp_commutator hA hW hz j
  rw [Fin.sum_univ_two] at h
  fin_cases j
  · simp only [Fin.zero_eta, curv_self, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      zero_add] at h
    simp only [Fin.zero_eta, ite_true, sub_zero, magField]
    linear_combination -h
  · have h10 : curv A (ex 1) (ex 0) z = -curv A (ex 0) (ex 1) z := by
      rw [curv_antisymm A (ex 1) (ex 0)]
    simp only [Fin.mk_one, curv_self, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      add_zero, h10, Complex.ofReal_neg] at h
    simp only [Fin.mk_one, one_ne_zero, ite_false, sub_self, magField]
    linear_combination -h

/-- The commuted equation with the explicit coefficients, as a finite sum. -/
private theorem parOp_iterCovD_aux (hA : IsYMHeatFlow S A) {U N : HPlane → ℂ}
    (hU : ContDiffOn ℝ ∞ U (slab S)) (hN : ∀ z ∈ slab S, parOp A U z = N z) (J : List (Fin 2)) :
    ∀ z ∈ slab S, parOp A (iterCovD A ex J U) z =
      ((parCoeff J).sum fun ab r =>
        r * (((iterD ex ab.1 (magField A) z : ℝ) : ℂ) * iterCovD A ex ab.2 U z)) +
          iterCovD A ex J N z := by
  have hΩ : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hF := contDiffOn_magField hΩ hA.smooth
  have hN' : ContDiffOn ℝ ∞ N (slab S) :=
    (contDiffOn_parOp hΩ hA.smooth hU).congr fun z hz => (hN z hz).symm
  induction J with
  | nil =>
    intro z hz
    simpa [parCoeff] using hN z hz
  | cons j J ih =>
    intro z hz
    have dF : ∀ a, DifferentiableAt ℝ (iterD ex a (magField A)) z := fun a =>
      ((contDiffOn_iterD hΩ hF ex a).contDiffAt (slab_mem_nhds' hz)).differentiableAt (by simp)
    have dU : ∀ b, DifferentiableAt ℝ (iterCovD A ex b U) z := fun b =>
      ((contDiffOn_iterCovD hΩ hA.smooth hU ex b).contDiffAt
        (slab_mem_nhds' hz)).differentiableAt (by simp)
    have dN : DifferentiableAt ℝ (iterCovD A ex J N) z :=
      ((contDiffOn_iterCovD hΩ hA.smooth hN' ex J).contDiffAt
        (slab_mem_nhds' hz)).differentiableAt (by simp)
    have dt : ∀ ab : Words, DifferentiableAt ℝ (fun y =>
        ((iterD ex ab.1 (magField A) y : ℝ) : ℂ) * iterCovD A ex ab.2 U y) z := fun ab =>
      (differentiableAt_ofReal (dF ab.1)).fun_mul (dU ab.2)
    have h1 : covD A (ex j) (parOp A (iterCovD A ex J U)) z =
        covD A (ex j) (fun y => (∑ ab ∈ (parCoeff J).support, parCoeff J ab *
          (((iterD ex ab.1 (magField A) y : ℝ) : ℂ) * iterCovD A ex ab.2 U y)) +
            iterCovD A ex J N y) z :=
      covD_congr hΩ ih (ex j) hz
    have h2 : ∀ ab : Words, covD A (ex j) (fun y =>
        ((iterD ex ab.1 (magField A) y : ℝ) : ℂ) * iterCovD A ex ab.2 U y) z =
        ((iterD ex (j :: ab.1) (magField A) z : ℝ) : ℂ) * iterCovD A ex ab.2 U z +
          ((iterD ex ab.1 (magField A) z : ℝ) : ℂ) * iterCovD A ex (j :: ab.2) U z := fun ab =>
      covD_ofReal_mul (dF ab.1) (dU ab.2) (ex j)
    rw [iterCovD_cons, parOp_covD hA (contDiffOn_iterCovD hΩ hA.smooth hU ex J) hz j, h1,
      covD_add (DifferentiableAt.fun_sum fun ab _ => (dt ab).const_mul _) dN,
      covD_sum _ (fun ab _ => (dt ab).const_mul _)]
    simp only [covD_const_mul _ (dt _), h2]
    rw [parCoeff, Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_mapDomain_index (by simp) (by intros; ring),
      Finsupp.sum_mapDomain_index (by simp) (by intros; ring),
      Finsupp.sum_single_index (by simp)]
    simp only [mul_add, Finset.sum_add_distrib, Finsupp.sum, iterD_nil, iterCovD_cons]
    ring

/-- The commuted equation (Par_n) (paper: `eq:abstract-heat-eq-n`): if `(𝐃_s - 𝐃^ℓ𝐃_ℓ) U = N`, then
`(𝐃_s - 𝐃^ℓ𝐃_ℓ) 𝐃_J U = Σ c(a, b) ∂_a F₁₂ 𝐃_b U + 𝐃_J N`, with `|a| + |b| = |J|` and `b ≠ []`. -/
theorem parOp_iterCovD (J : List (Fin 2)) : ∃ c : List (Fin 2) → List (Fin 2) → ℂ,
    (∀ a b, c a b ≠ 0 → a.length + b.length = J.length ∧ b ≠ []) ∧
    ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (U N : HPlane → ℂ), IsYMHeatFlow S A →
      ContDiffOn ℝ ∞ U (slab S) → (∀ z ∈ slab S, parOp A U z = N z) → ∀ z ∈ slab S,
      parOp A (iterCovD A ex J U) z =
        (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
          ((iterD ex ab.1 (magField A) z : ℝ) : ℂ) * iterCovD A ex ab.2 U z) + iterCovD A ex J N z := by
  refine ⟨fun a b => parCoeff J (a, b), fun a b h =>
    parCoeff_ne_zero J (a, b) (Finsupp.mem_support_iff.2 h), ?_⟩
  intro S A U N hA hU hN z hz
  rw [parOp_iterCovD_aux hA hU hN J z hz, finsum_eq_sum_of_support_subset (s := (parCoeff J).support)]
  · simp only [Finsupp.sum, mul_assoc]
  · intro ab hab
    exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hab))

/-- The commuted difference equation (δPar_n) (paper: `eq:abstract-heat-diff`): the equation for
`δ𝐃_J U = 𝐃_J U - 𝐃'_J U'` in caloric gauge, with the coefficients `c` of the commuted equation. -/
theorem parOp_iterCovD_diff (J : List (Fin 2)) : ∃ c : List (Fin 2) → List (Fin 2) → ℂ,
    (∀ a b, c a b ≠ 0 → a.length + b.length = J.length ∧ b ≠ []) ∧
    ∀ (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ) (U U' N N' : HPlane → ℂ), IsYMHeatFlow S A →
      IsYMHeatFlow S A' → IsCaloric S A → IsCaloric S A' →
      ContDiffOn ℝ ∞ U (slab S) → ContDiffOn ℝ ∞ U' (slab S) → (∀ z ∈ slab S, parOp A U z = N z) →
      (∀ z ∈ slab S, parOp A' U' z = N' z) → ∀ z ∈ slab S,
      parOp A (fun w => iterCovD A ex J U w - iterCovD A' ex J U' w) z =
        (-2 * Complex.I * ∑ l, ((A z (ex l) - A' z (ex l) : ℝ) : ℂ) *
              covD A' (ex l) (iterCovD A' ex J U') z
            - Complex.I * ((∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) z (ex l) : ℝ) : ℂ) *
              iterCovD A' ex J U' z
            - ((∑ l, (A z (ex l) - A' z (ex l)) ^ 2 : ℝ) : ℂ) * iterCovD A' ex J U' z)
        + (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
            ((iterD ex ab.1 (magField A) z - iterD ex ab.1 (magField A') z : ℝ) : ℂ) *
              iterCovD A' ex ab.2 U' z)
        + (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
            ((iterD ex ab.1 (magField A) z : ℝ) : ℂ) *
              (iterCovD A ex ab.2 U z - iterCovD A' ex ab.2 U' z))
        + (iterCovD A ex J N z - iterCovD A' ex J N' z) := by
  obtain ⟨c, hc, hpar⟩ := parOp_iterCovD J
  refine ⟨c, hc, ?_⟩
  intro S A A' U U' N N' hA hA' hcal hcal' hU hU' hN hN' z hz
  have hΩ : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hV := (contDiffOn_iterCovD hΩ hA.smooth hU ex J).contDiffAt (slab_mem_nhds' hz)
  have hV' := (contDiffOn_iterCovD hΩ hA'.smooth hU' ex J).contDiffAt (slab_mem_nhds' hz)
  have hA1 : DifferentiableAt ℝ A z :=
    (hA.smooth.contDiffAt (slab_mem_nhds' hz)).differentiableAt (by simp)
  have hA1' : DifferentiableAt ℝ A' z :=
    (hA'.smooth.contDiffAt (slab_mem_nhds' hz)).differentiableAt (by simp)
  have e1 := hpar S A U N hA hU hN z hz
  have e2 := hpar S A' U' N' hA' hU' hN' z hz
  have e3 := diff_covLap_commutator hA1 hA1' (hV.of_le (by simp)) (hV'.of_le (by simp)) ex
  have e4 : covD A es (iterCovD A' ex J U') z = covD A' es (iterCovD A' ex J U') z := by
    rw [covD_apply, covD_apply, hcal z hz, hcal' z hz]
  have e5 : covD A es (fun w => iterCovD A ex J U w - iterCovD A' ex J U' w) z =
      covD A es (iterCovD A ex J U) z - covD A' es (iterCovD A' ex J U') z := by
    rw [covD_sub (hV.differentiableAt (by simp)) (hV'.differentiableAt (by simp)), e4]
  have e6 : (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
        ((iterD ex ab.1 (magField A) z : ℝ) : ℂ) * iterCovD A ex ab.2 U z) -
      (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
        ((iterD ex ab.1 (magField A') z : ℝ) : ℂ) * iterCovD A' ex ab.2 U' z) =
      (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
            ((iterD ex ab.1 (magField A) z - iterD ex ab.1 (magField A') z : ℝ) : ℂ) *
              iterCovD A' ex ab.2 U' z)
        + (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
            ((iterD ex ab.1 (magField A) z : ℝ) : ℂ) *
              (iterCovD A ex ab.2 U z - iterCovD A' ex ab.2 U' z)) := by
    simp only [mul_assoc]
    rw [← finsum_sub_distrib (finite_support_words hc _) (finite_support_words hc _),
      ← finsum_add_distrib (finite_support_words hc _) (finite_support_words hc _)]
    refine finsum_congr fun ab => ?_
    push_cast
    ring
  rw [parOp_apply] at e1 e2 ⊢
  rw [e5]
  linear_combination e1 - e2 + e3 + e6

end Magnetic
