module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Parabolic.Commuted
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.CovariantIdentities
import css_gwp.Magnetic.YangMillsHeatFlow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Algebra for the higher-order energy estimates

* `parOp_zero_iterD`: `∂_J` commutes with the heat operator `∂_s - Δ`.
* `iterD_sum_conj_mul`: the Leibniz rule for `∂_J ∑_k conj Φ_k Φ_k`, with covariant derivatives in
  the two factors.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The zero connection solves the Yang–Mills heat flow. -/
theorem isYMHeatFlow_zero (S : ℝ) : IsYMHeatFlow S (0 : HPlane → HPlane →L[ℝ] ℝ) := by
  have h : ∀ v w : HPlane, curv (0 : HPlane → HPlane →L[ℝ] ℝ) v w = 0 := by
    intro v w
    funext x
    simp [curv_apply]
  refine ⟨contDiffOn_const, fun z _ j => ?_⟩
  simp [h]

private theorem iterD_zero_fun (J : List (Fin 2)) :
    iterD ex J (0 : HPlane → ℝ) = 0 := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterD_cons, ih]
    simp

/-- `(∂_s - Δ) ∂_J U = ∂_J (∂_s - Δ) U` on the slab. -/
theorem parOp_zero_iterD {S : ℝ} {U N : HPlane → ℂ} (hU : ContDiffOn ℝ ∞ U (slab S))
    (hN : ∀ z ∈ slab S, parOp 0 U z = N z) (J : List (Fin 2)) :
    ∀ z ∈ slab S, parOp 0 (iterD ex J U) z = iterD ex J N z := by
  intro z hz
  obtain ⟨c, -, hc⟩ := parOp_iterCovD J
  have h := hc S 0 U N (isYMHeatFlow_zero S) hU hN z hz
  have hF : magField (0 : HPlane → HPlane →L[ℝ] ℝ) = 0 := by
    funext x
    simp [magField, curv_apply]
  rw [iterCovD_zero, iterCovD_zero] at h
  rw [h]
  simp [hF, iterD_zero_fun]

/-- For a real function, `∂_s - Δ` as `parOp` with the zero connection. -/
theorem parOp_zero_ofReal {S : ℝ} {f : HPlane → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S)) {z : HPlane}
    (hz : z ∈ slab S) :
    parOp 0 (fun w => (f w : ℂ)) z = ((fderiv ℝ f z es - lap ex f z : ℝ) : ℂ) := by
  have hΩ := isOpen_slab S
  have hd : ∀ {g : HPlane → ℝ}, ContDiffOn ℝ ∞ g (slab S) → ∀ w ∈ slab S,
      DifferentiableAt ℝ g w := fun hg w hw =>
    (hg.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have h0 : ∀ (v : HPlane) (Φ : HPlane → ℂ),
      covD (0 : HPlane → HPlane →L[ℝ] ℝ) v Φ = fun w => fderiv ℝ Φ w v := by
    intro v Φ
    funext w
    simp [covD_apply]
  have h2 : ∀ j : Fin 2, fderiv ℝ (fun w => fderiv ℝ (fun y => (f y : ℂ)) w (ex j)) z (ex j) =
      ((fderiv ℝ (fun w => fderiv ℝ f w (ex j)) z (ex j) : ℝ) : ℂ) := by
    intro j
    have h1 : (fun w => fderiv ℝ (fun y => (f y : ℂ)) w (ex j)) =ᶠ[𝓝 z]
        fun w => ((fderiv ℝ f w (ex j) : ℝ) : ℂ) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact fderiv_ofReal (hd hf w hw) (ex j)
    rw [h1.fderiv_eq, fderiv_ofReal (hd (contDiffOn_fderiv_apply hΩ hf (ex j)) z hz)]
  rw [parOp_apply]
  simp only [covLap, h0, h2, fderiv_ofReal (hd hf z hz), lap]
  push_cast
  ring

/-- The Leibniz rule for `∂_J ∑_k conj Φ_k Φ_k`: the derivatives are distributed over the two
factors, and become covariant derivatives there. The index set depends on `J` only. -/
theorem iterD_sum_conj_mul (J : List (Fin 2)) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → List (Fin 2)),
      (∀ i, (a i).length + (b i).length = J.length) ∧
      ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (Φ : Fin 2 → HPlane → ℂ),
        ContDiffOn ℝ ∞ A (slab S) → (∀ k, ContDiffOn ℝ ∞ (Φ k) (slab S)) → ∀ z ∈ slab S,
        iterD ex J (fun w => ∑ k, conj (Φ k w) * Φ k w) z =
          ∑ k, ∑ i, conj (iterCovD A ex (a i) (Φ k) z) * iterCovD A ex (b i) (Φ k) z := by
  induction J with
  | nil =>
    exact ⟨Unit, inferInstance, fun _ => [], fun _ => [], fun _ => rfl, fun S A Φ _ _ z _ => by simp⟩
  | cons j J ih =>
    obtain ⟨ι, hι, a, b, hab, h⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun i => j :: a i) a,
      Sum.elim b (fun i => j :: b i), ?_, ?_⟩
    · rintro (i | i) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, List.length_cons, ← hab i] <;> omega
    intro S A Φ hA hΦ z hz
    have hΩ := isOpen_slab S
    have hd : ∀ k (c : List (Fin 2)), DifferentiableAt ℝ (iterCovD A ex c (Φ k)) z := fun k c =>
      ((contDiffOn_iterCovD hΩ hA (hΦ k) ex c).contDiffAt (hΩ.mem_nhds hz)).differentiableAt
        (by simp)
    have hdt : ∀ k (i : ι), DifferentiableAt ℝ
        (fun w => conj (iterCovD A ex (a i) (Φ k) w) * iterCovD A ex (b i) (Φ k) w) z := fun k i =>
      ((hd k (a i)).star).fun_mul (hd k (b i))
    have he : iterD ex J (fun w => ∑ k, conj (Φ k w) * Φ k w) =ᶠ[𝓝 z] fun w =>
        ∑ k, ∑ i, conj (iterCovD A ex (a i) (Φ k) w) * iterCovD A ex (b i) (Φ k) w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact h S A Φ hA hΦ w hw
    rw [iterD_cons]
    change fderiv ℝ (iterD ex J fun w => ∑ k, conj (Φ k w) * Φ k w) z (ex j) = _
    rw [he.fderiv_eq,
      fderiv_fun_sum (fun k _ => DifferentiableAt.fun_sum fun i _ => hdt k i), _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_fun_sum (fun i _ => hdt k i), _root_.sum_apply, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covD_product_rule (A := A) (hd k (a i)) (hd k (b i))]
    rfl

end Magnetic
