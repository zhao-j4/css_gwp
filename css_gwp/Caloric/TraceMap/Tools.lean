module

public import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.HigherEnergy.Slices
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarData
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.Orthogonality
import css_gwp.Magnetic.Parabolic.DiffConnection
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tools for the caloric trace estimate at `s = 0`

Spatial covariant derivatives of time-dependent multiples, injections of words, and the bounds
for `δA(s)` in `L⁴` and `δF̄` in `L²` in terms of the data.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Elementary tools -/

/-- A real factor depending on the heat-time only commutes with the spatial covariant
derivatives. -/
theorem covD_ofReal_time_mul (A : HConn) {V : HPlane → ℂ} {g : ℝ → ℝ} {z : HPlane}
    (hg : DifferentiableAt ℝ g z.1) (hV : DifferentiableAt ℝ V z) (l : Fin 2) :
    covD A (ex l) (fun w => (g w.1 : ℂ) * V w) z = (g z.1 : ℂ) * covD A (ex l) V z := by
  have h1 : HasFDerivAt (fun w : HPlane => (g w.1 : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ Plane))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hg.hasFDerivAt.comp z hasFDerivAt_fst)
  have h2 := h1.mul hV.hasFDerivAt
  have h3 : fderiv ℝ (fun w => (g w.1 : ℂ) * V w) z (ex l) =
      (g z.1 : ℂ) * fderiv ℝ V z (ex l) := by
    rw [show (fun w => (g w.1 : ℂ) * V w) = (fun w : HPlane => (g w.1 : ℂ)) * V from rfl,
      h2.fderiv]
    simp [ex]
  simp only [covD, h3]
  ring

/-- Words of length four contain the words `[m, l, l, j]`. -/
theorem sum_words_four_le (j : Fin 2) (N : List (Fin 2) → ℝ≥0∞) :
    ∑ m : Fin 2, ∑ l : Fin 2, N [m, l, l, j] ≤ ∑ J : Fin 4 → Fin 2, N (List.ofFn J) := by
  have h4 : ∑ J : Fin 4 → Fin 2, N (List.ofFn J) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      ∑ d : Fin 2, N [a, b, c, d] := by
    rw [sum_word_cons 3 N]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_word_cons 2 (fun L => N (a :: L))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_word_cons 1 (fun L => N (a :: b :: L))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_word_cons 0 (fun L => N (a :: b :: c :: L))]
    simp
  rw [h4]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun c => ∑ d : Fin 2, N [m, l, c, d])
    (fun _ _ => zero_le) (Finset.mem_univ l))
  exact Finset.single_le_sum (f := fun d => N [m, l, l, d]) (fun _ _ => zero_le)
    (Finset.mem_univ j)

/-- Words of length three contain the words `[l, l, j]`. -/
theorem sum_words_three_le (j : Fin 2) (N : List (Fin 2) → ℝ≥0∞) :
    ∑ l : Fin 2, N [l, l, j] ≤ ∑ J : Fin 3 → Fin 2, N (List.ofFn J) := by
  have h3 : ∑ J : Fin 3 → Fin 2, N (List.ofFn J) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      N [a, b, c] := by
    rw [sum_word_cons 2 N]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_word_cons 1 (fun L => N (a :: L))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_word_cons 0 (fun L => N (a :: b :: L))]
    simp
  rw [h3]
  refine Finset.sum_le_sum fun l _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ c : Fin 2, N [l, b, c])
    (fun _ _ => zero_le) (Finset.mem_univ l))
  exact Finset.single_le_sum (f := fun c => N [l, l, c]) (fun _ _ => zero_le) (Finset.mem_univ j)

/-- `∫₀^S r^{-7/8} dr ≤ 8 S^{1/8}`, and `log^{1/2}(S/r) ≤ 2 (S/r)^{1/8}`. -/
theorem sqrt_log_le {r S : ℝ} (hr : 0 < r) (hrS : r ≤ S) :
    Real.log (S / r) ^ (1 / 2 : ℝ) ≤ 2 * S ^ (1 / 8 : ℝ) * r ^ (-(1 / 8) : ℝ) := by
  have hS : 0 < S := hr.trans_le hrS
  have hx : 0 < S / r := div_pos hS hr
  have h1 := Real.log_le_rpow_div hx.le (ε := 1 / 4) (by norm_num)
  have h0 : 0 ≤ Real.log (S / r) := Real.log_nonneg ((one_le_div hr).2 hrS)
  have h2 : Real.log (S / r) ^ (1 / 2 : ℝ) ≤ (4 * (S / r) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow h0 (h1.trans_eq (by ring)) (by norm_num)
  refine h2.trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    Real.div_rpow hS.le hr.le, Real.rpow_neg hr.le]
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4, show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num]
  ring

/-- `‖δA(s)‖₄ ≤ K ‖δĀ‖_{L⁴ ∩ Ḣ¹}` for `0 < s < S < 1`, and `‖δF̄‖₂ ≤ ‖δĀ‖_{L⁴ ∩ Ḣ¹}`. -/
theorem conn_diff_four_le : ∃ K : ℝ≥0, ∀ (S : ℝ) (X X' : FEConfig) (A A' : HConn)
    (φ φ' : HPlane → ℂ), 0 < S → S < 1 → IsCaloricFlow S X A φ → IsCaloricFlow S X' A' φ' →
    ∀ s ∈ Ioo 0 S, ∀ k,
      eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) 4 volume ≤
        K * distA X X' := by
  obtain ⟨C, hC⟩ := diff_connection_bounds
  refine ⟨1 + C, fun S X X' A A' φ φ' hS hS1 h h' s hs k => ?_⟩
  obtain ⟨h1, h2⟩ := hC S A A' X.F X'.F X.a X'.a (fun j k x => X.da j k x - X'.da j k x) hS
    h.ym h'.ym h.caloric h'.caloric h.mag h'.mag X.memLp_F X'.memLp_F h.trace_a h'.trace_a
    (fun j k => (X.weak_da j k).sub (X'.weak_da j k))
  have hF : eLpNorm (fun x => X.F x - X'.F x) 2 volume ≤ distA X X' := h1.trans le_add_self
  have ha : eLpNorm (fun x => X.a k x - X'.a k x) 4 volume ≤ distA X X' :=
    (Finset.single_le_sum (f := fun k => eLpNorm (fun x => X.a k x - X'.a k x) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_self_add
  have hs1 : ENNReal.ofReal (s ^ (1 / 4 : ℝ)) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (Real.rpow_le_one hs.1.le (hs.2.trans hS1).le (by norm_num))
  refine ((h2 s hs).1 k).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  exact add_le_add ha (mul_le_mul' (mul_le_of_le_one_right' hs1) hF)

/-- `‖δF̄‖₂ ≤ ‖δĀ‖_{L⁴ ∩ Ḣ¹}`. -/
theorem eLpNorm_F_sub_le (X X' : FEConfig) :
    eLpNorm (fun x => X.F x - X'.F x) 2 volume ≤ distA X X' := by
  have he : (fun x => X.F x - X'.F x) =
      (fun x => X.da 0 1 x - X'.da 0 1 x) - fun x => X.da 1 0 x - X'.da 1 0 x := by
    funext x
    simp only [FEConfig.F, Pi.sub_apply]
    ring
  rw [he]
  refine (eLpNorm_sub_le one_le_two).trans (le_trans ?_ le_add_self)
  simp only [Fin.sum_univ_two]
  exact add_le_add (le_add_self) (le_self_add)

end Magnetic
