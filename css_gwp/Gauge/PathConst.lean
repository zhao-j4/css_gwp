module

public import css_gwp.Picard.Path.Family
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Time independent paths

A function of `H^∞`, seen as a path which does not depend on time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A function in `H^∞`, as a path which does not depend on time. -/
theorem hinfPath_const {T : ℝ} (hT : 0 < T) {h : Plane → ℝ} (hh : Hinf h) :
    HinfPath T fun w : HPlane => h w.2 := by
  refine hinfPath_of_family hT {g | ∃ k : Plane → ℝ, Hinf k ∧ g = fun w => k w.2}
    ?_ ?_ ?_ ?_ _ ⟨h, hh, rfl⟩
  · rintro g ⟨k, hk, rfl⟩
    exact (hk.1.continuous.comp continuous_snd).continuousOn
  · rintro g ⟨k, hk, rfl⟩
    have h0 : MemLp k 2 volume := hk.2 []
    exact ⟨(eLpNorm k 2 volume).toNNReal, fun t _ =>
      (ENNReal.coe_toNNReal h0.eLpNorm_ne_top).ge⟩
  · rintro g ⟨k, hk, rfl⟩ j
    have hk' : Hinf fun x => fderiv ℝ k x (e j) := by
      refine ⟨(hk.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun J => ?_⟩
      have := hk.2 (J ++ [j])
      rwa [iterD_append] at this
    refine ⟨_, ⟨_, hk', rfl⟩, fun t _ x => ?_⟩
    have h2 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
      rwa [one_smul] at h3
    have h4 : HasFDerivAt k (fderiv ℝ k x) (x + (0 : ℝ) • e j) := by
      rw [zero_smul, add_zero]
      exact (hk.1.differentiable (by simp) x).hasFDerivAt
    exact h4.comp_hasDerivAt 0 h2
  · rintro g ⟨k, _, rfl⟩
    have h0 : Hinf (0 : Plane → ℝ) := by
      refine ⟨contDiff_const, fun J => ?_⟩
      have : iterD e J (0 : Plane → ℝ) = 0 := by
        induction J with
        | nil => rfl
        | cons i J ih =>
          funext x
          change fderiv ℝ (iterD e J 0) x (e i) = 0
          rw [ih]
          simp
      rw [this]
      exact MemLp.zero
    refine ⟨_, ⟨0, h0, rfl⟩, fun t _ x => ?_⟩
    rw [Pi.zero_apply]
    exact hasDerivWithinAt_const t (Icc 0 T) (k x)

end Magnetic
