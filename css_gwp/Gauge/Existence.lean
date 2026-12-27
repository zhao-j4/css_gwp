module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Defs
import css_gwp.Gauge.Existence.Gauge
import css_gwp.Gauge.GaugeTransform
import css_gwp.Gauge.Helmholtz
import css_gwp.Gauge.Helmholtz.Classes
import css_gwp.Paradifferential.Box.Slices
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Section 7: existence of the caloric-temporal-Coulomb gauge

Proposition 7.2 (`prop:ctc-exists`). The function `θ`, with `Δθ = ∂^jA_j(0, S)` and
`∇θ = ℙ^cf A_x(0, S)`, comes from the Helmholtz decomposition of `A_x(0, S)` in `L⁴`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- **Proposition 7.2** (`prop:ctc-exists`). A smooth solution of (dP-CSS) has a gauge
transformation `χ = -(∂_s)⁻¹A_s - (∂_t)⁻¹A_t(S) - θ`, with `Δθ = ∂^jA_j(0, S)`, which is regular
and transforms it to a smooth solution in caloric-temporal gauge, with `∂^jA_j = 0` at
`t = 0`, `s = S`. -/
theorem exists_ctc {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) :
    ∃ θ : Plane → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, lap e θ x = A.divX 0 S x) ∧
      (∀ k, MemLp (fun x => fderiv ℝ θ x (e k)) 4 volume) ∧
      IsRegularGauge T S (ctcGauge S A θ) ∧
      IsCaloricTemporal T S (A.gaugeBox T S (ctcGauge S A θ)) ∧
      (∀ x, (A.gaugeBox T S (ctcGauge S A θ)).divX 0 S x = 0) ∧
      ∃ X', IsSmoothDP lam T S (A.gaugeBox T S (ctcGauge S A θ))
        (gaugeΦ (ctcGauge S A θ) φ) X' := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hSm : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have ha : ∀ k, ContDiff ℝ ∞ (A.pot 0 S k) := fun k =>
    contDiff_slice_box (f := fun w => A w (dx k)) (h.smooth_A.clm_apply contDiffOn_const) hSm h0
  have h4 : ∀ k, MemLp (A.pot 0 S k) 4 volume := by
    intro k
    have h1 := (X 0 S).memLp_a k
    rw [h.slice_a 0 h0 S hSm k] at h1
    exact h1
  obtain ⟨b, c, θ, hb, hc, hθ, hH, hadd, -, hcd, hcθ, hlap⟩ := exists_smooth_helmholtz_four ha h4
    fun j k => hinf_fderiv_pot hT hS h.smooth_A h.potential_x h0 hSm j k
  have hdiv : ∀ x, ∑ j, fderiv ℝ (fun y => A.pot 0 S j y - c j y) x (e j) = 0 := by
    intro x
    have heq : ∀ j, (fun y => A.pot 0 S j y - c j y) = b j := fun j => by
      funext y
      rw [hadd j y, add_sub_cancel_right]
    have hw : HasWeakDiv b 0 := by
      refine ⟨(continuous_zero (M := ℝ) (X := Plane)).locallyIntegrable, fun η hη hcs => ?_⟩
      rw [hH.div_free η hη hcs]
      simp
    simp only [heq, Fin.sum_univ_two]
    exact div_eq_zero_of_hasWeakDiv (fun k => (hb k).of_le (WithTop.coe_le_coe.2 le_top)) hw x
  obtain ⟨hreg, hct, hcoul⟩ := ctcGauge_spec hT hS h.smooth_A h.potential_t h.potential_s hθ hcθ
    hcd (fun k => hH.memLp_cf k) hdiv
  have hθk : ∀ k, (fun x => fderiv ℝ θ x (e k)) = c k := fun k => funext (hcθ k)
  refine ⟨θ, hθ, hlap, fun k => ?_, hreg, hct, hcoul, IsSmoothDP.gauge hT hS h hreg⟩
  rw [hθk]
  exact hH.memLp_cf k

end Magnetic
