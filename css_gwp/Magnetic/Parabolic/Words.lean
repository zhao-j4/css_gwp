module

public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Sums over words in the parabolic norms

The norm of order `n + 1` is the sum, over the words `J` of length `n`, of the norms of order one of
`𝐃_J U`; the norm of order `n` is the sum over `J` of the norms of order zero of `𝐃_J U`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The norm of order zero is the weighted `L^p` norm of the slice. -/
theorem parNorm_order_zero (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (p : ℝ≥0∞) (U : HPlane → ℂ)
    (s : ℝ) : parNorm A α 0 p U s = ENNReal.ofReal (s ^ α) * eLpNorm (fun x => U (s, x)) p volume := by
  simp [parNorm]

/-- `‖(s^{1/2}𝐃)^{(n)} U‖ = ∑_{|J| = n} ‖s^{n/2} 𝐃_J U‖`. -/
theorem parNorm_eq_sum_order_zero (A : HPlane → HPlane →L[ℝ] ℝ) (n : ℕ) (p : ℝ≥0∞)
    (U : HPlane → ℂ) (s : ℝ) :
    parNorm A 0 n p U s =
      ∑ J : Fin n → Fin 2, parNorm A (n / 2) 0 p (iterCovD A ex (List.ofFn J) U) s := by
  simp only [parNorm_order_zero]
  rw [parNorm, zero_add, Finset.mul_sum]

/-- `‖(s^{1/2}𝐃)^{(n+1)} U‖ = ∑_{|J| = n} ‖s^{n/2} (s^{1/2}𝐃) 𝐃_J U‖`. -/
theorem parNorm_succ_eq_sum_order_one (A : HPlane → HPlane →L[ℝ] ℝ) (n : ℕ) (p : ℝ≥0∞)
    (U : HPlane → ℂ) (s : ℝ) :
    parNorm A 0 (n + 1) p U s =
      ∑ J : Fin n → Fin 2, parNorm A (n / 2) 1 p (iterCovD A ex (List.ofFn J) U) s := by
  have h1 : ∀ J : Fin n → Fin 2,
      parNorm A (n / 2) 1 p (iterCovD A ex (List.ofFn J) U) s =
        ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) / 2)) *
          ∑ l : Fin 2, eLpNorm (fun x => iterCovD A ex
            (List.ofFn (Fin.cons l J : Fin (n + 1) → Fin 2)) U (s, x)) p volume := by
    intro J
    have hexp : (n : ℝ) / 2 + ((1 : ℕ) : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) / 2 := by
      push_cast; ring
    rw [parNorm, hexp]
    congr 1
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun L => ?_
    have hL : List.ofFn L = [Equiv.funUnique (Fin 1) (Fin 2) L] := by
      simp [List.ofFn_succ]
    rw [hL, List.ofFn_cons]
    rfl
  simp only [h1]
  rw [parNorm, zero_add, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2)
    (fun q => eLpNorm (fun x => iterCovD A ex
      (List.ofFn (Fin.cons q.1 q.2 : Fin (n + 1) → Fin 2)) U (s, x)) p volume)
    (fun K => eLpNorm (fun x => iterCovD A ex (List.ofFn K) U (s, x)) p volume)
    fun _ => rfl).symm

/-- A single word of the norm of order `n`. -/
theorem eLpNorm_iterCovD_le_parNorm (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (p : ℝ≥0∞)
    (U : HPlane → ℂ) (s : ℝ) (a : List (Fin 2)) :
    ENNReal.ofReal (s ^ (α + (a.length : ℝ) / 2)) *
        eLpNorm (fun x => iterCovD A ex a U (s, x)) p volume ≤
      parNorm A α a.length p U s := by
  have h := Finset.single_le_sum (s := Finset.univ) (a := a.get)
    (f := fun J : Fin a.length → Fin 2 =>
      eLpNorm (fun x => iterCovD A ex (List.ofFn J) U (s, x)) p volume)
    (fun _ _ => zero_le) (Finset.mem_univ _)
  simp only [List.ofFn_get] at h
  rw [parNorm]
  gcongr

end Magnetic
