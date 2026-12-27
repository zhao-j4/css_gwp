module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Linear ordinary differential equations in Banach spaces (auxiliary file for `LinearEvolution`)

Global existence on `[0, T]` for `h' = B(t) h + r(t)`, `h(0) = 0`, with `B` bounded and continuous,
and Grönwall's inequality in differential form.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

public section

namespace Magnetic.LinEvo

/-- **Grönwall**: `y' ≤ C y + D` on `[0, T]` implies `y(t) ≤ (y(0) + D t) e^{Ct}`. -/
lemma le_gronwall_of_hasDerivWithinAt {T C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hle : ∀ t ∈ Icc 0 T, y' t ≤ C * y t + D) {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t ≤ (y 0 + D * t) * Real.exp (C * t) := by
  set φ : ℝ → ℝ := fun s => y s * Real.exp (-(C * s)) - D * s with hφ
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ
      ((y' s - C * y s) * Real.exp (-(C * s)) - D) (Icc 0 T) s := fun s hs => by
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(C * r))) (Real.exp (-(C * s)) * -C) s := by
      simpa using ((hasDerivAt_id s).const_mul C).neg.exp
    have h2 : HasDerivAt (fun r : ℝ => D * r) D s := by
      simpa using (hasDerivAt_id s).const_mul D
    refine (((hy s hs).mul h1.hasDerivWithinAt).sub h2.hasDerivWithinAt).congr_deriv ?_
    ring
  have hanti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hd s hs).continuousWithinAt)
      (f' := fun s => (y' s - C * y s) * Real.exp (-(C * s)) - D)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have hs' := interior_subset hs
    have h0 : 0 ≤ s := hs'.1
    have h1 : Real.exp (-(C * s)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hC h0; linarith)
    have h2 : (y' s - C * y s) * Real.exp (-(C * s)) ≤ D * Real.exp (-(C * s)) :=
      mul_le_mul_of_nonneg_right (by linarith [hle s hs']) (Real.exp_nonneg _)
    have h3 : D * Real.exp (-(C * s)) ≤ D := mul_le_of_le_one_right hD h1
    linarith
  have h := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h0 : φ 0 = y 0 := by simp [hφ]
  rw [h0] at h
  simp only [hφ] at h
  have he : Real.exp (-(C * t)) * Real.exp (C * t) = 1 := by
    rw [← Real.exp_add]; simp
  have h' : y t * Real.exp (-(C * t)) ≤ y 0 + D * t := by linarith
  have := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg (C * t))
  rwa [mul_assoc, he, mul_one] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global existence for the linear equation `h' = B(t) h + r(t)`, `h(0) = 0`, on `[0, T]`. -/
theorem exists_linear_ode {T : ℝ} (hT : 0 ≤ T) {B : ℝ → E →L[ℝ] E} {r : ℝ → E}
    (hB : Continuous B) (hr : Continuous r) {K : ℝ} (hK : ∀ t, ‖B t‖ ≤ K) :
    ∃ h : ℝ → E, h 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt h (B t (h t) + r t) (Icc 0 T) t := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  let ext : C(Icc (0 : ℝ) T, E) → ℝ → E := fun h s => h (projIcc 0 T hT s)
  have hext : ∀ h, Continuous (ext h) := fun h => h.continuous.comp continuous_projIcc
  have hint : ∀ h, Continuous fun s => B s (ext h s) + r s := fun h =>
    (hB.clm_apply (hext h)).add hr
  let Φ : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun h =>
    ⟨fun t => ∫ s in (0 : ℝ)..t.1, (B s (ext h s) + r s),
      (intervalIntegral.continuous_primitive (fun a b => (hint h).intervalIntegrable a b)
        0).comp continuous_subtypeVal⟩
  have hiter : ∀ (n : ℕ) (f g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T),
      ‖Φ^[n] f t - Φ^[n] g t‖ ≤ (K * t.1) ^ n / n.factorial * dist f g := by
    intro n f g
    induction n with
    | zero =>
      intro t
      simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist t
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ‖(∫ s in (0 : ℝ)..t.1, (B s (ext (Φ^[n] f) s) + r s)) -
        ∫ s in (0 : ℝ)..t.1, (B s (ext (Φ^[n] g) s) + r s)‖ ≤ _
      rw [← intervalIntegral.integral_sub ((hint _).intervalIntegrable _ _)
        ((hint _).intervalIntegrable _ _)]
      have hb : ∀ s ∈ Ioc 0 t.1, ‖(B s (ext (Φ^[n] f) s) + r s) - (B s (ext (Φ^[n] g) s) + r s)‖
          ≤ K * ((K * s) ^ n / n.factorial * dist f g) := fun s hs => by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
        rw [add_sub_add_right_eq_sub, ← map_sub]
        refine ((B s).le_opNorm _).trans (mul_le_mul (hK s) ?_ (norm_nonneg _) hK0)
        have := ih ⟨s, hsT⟩
        simpa only [ext, projIcc_of_mem hT hsT] using this
      refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (Eventually.of_forall hb) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans
        (le_of_eq ?_)
      have : (fun s : ℝ => K * ((K * s) ^ n / n.factorial * dist f g))
          = fun s => (K ^ (n + 1) * dist f g / n.factorial) * s ^ n := by
        funext s; rw [mul_pow, pow_succ]; ring
      rw [this, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      rw [zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow]
      field_simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (K * T) ^ n / n.factorial < 1 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)).eventually_lt_const
      one_pos).exists
  have h0 : 0 ≤ (K * T) ^ n / n.factorial := by positivity
  have hcon : ContractingWith (Real.toNNReal ((K * T) ^ n / n.factorial)) (Φ^[n]) := by
    refine ⟨Real.toNNReal_lt_one.2 hn, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    rw [Real.coe_toNNReal _ h0, ContinuousMap.dist_le (mul_nonneg h0 dist_nonneg)]
    intro t
    rw [dist_eq_norm]
    refine (hiter n f g t).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have := t.2.1
    have := t.2.2
    change _ ≤ (K * T) ^ n / n.factorial
    gcongr
  have hfix : Φ (hcon.fixedPoint _) = hcon.fixedPoint _ := hcon.isFixedPt_fixedPoint_iterate
  set h := hcon.fixedPoint _ with hh
  have heq : ∀ t ∈ Icc 0 T, ext h t = ∫ s in (0 : ℝ)..t, (B s (ext h s) + r s) := fun t ht => by
    have := congrArg (fun F : C(Icc (0 : ℝ) T, E) => F ⟨t, ht⟩) hfix
    simp only [ext, projIcc_of_mem hT ht]
    exact this.symm
  refine ⟨ext h, ?_, fun t ht => ?_⟩
  · rw [heq 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same]
  · have hd := intervalIntegral.integral_hasDerivAt_right
      ((hint h).intervalIntegrable 0 t) ((hint h).stronglyMeasurableAtFilter _ _)
      (hint h).continuousAt
    exact hd.hasDerivWithinAt.congr heq (heq t ht)

end Magnetic.LinEvo
