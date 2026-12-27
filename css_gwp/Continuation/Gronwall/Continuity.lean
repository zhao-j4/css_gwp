module

public import css_gwp.Continuation.Defs
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Continuity in time of squared `L²` norms

If `v(t) ∈ L²` is Lipschitz in `t ∈ [0, T]` with values in `L²`, then `t ↦ ∫ |v(t)|²` is continuous.
Used for the integrated form of the energy estimate (4.1).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

public section

namespace Magnetic

variable {T : ℝ}

/-- If `v(t) ∈ L²` is Lipschitz in `t ∈ [0, T]`, then `t ↦ ∫ |v(t)|²` is continuous. -/
theorem continuousOn_integral_normSq {v : ℝ → Plane → ℂ}
    (hm : ∀ t ∈ Icc 0 T, MemLp (v t) 2 volume) {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hb : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => v s x - v t x) 2 volume ≤ ENNReal.ofReal |s - t| * L) :
    ContinuousOn (fun t => ∫ x, ‖v t x‖ ^ 2) (Icc 0 T) := by
  have hN : ContinuousOn (fun t => (eLpNorm (v t) 2 volume).toReal) (Icc 0 T) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun s hs t ht => ?_).continuousOn
    have h1 : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
        (eLpNorm (v a) 2 volume).toReal - (eLpNorm (v b) 2 volume).toReal ≤
          L.toReal * |a - b| := by
      intro a ha b hb'
      have hsub : eLpNorm (v a) 2 volume ≤
          eLpNorm (v b) 2 volume + ENNReal.ofReal |a - b| * L := by
        have h := eLpNorm_add_le (f := v b) (g := fun x => v a x - v b x) (μ := volume)
          (p := 2) one_le_two
        have e : v b + (fun x => v a x - v b x) = v a := by
          funext x
          exact add_sub_cancel _ _
        rw [e] at h
        exact h.trans (add_le_add_right (hb a ha b hb') _)
      have hfin : ENNReal.ofReal |a - b| * L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨(hm b hb').eLpNorm_ne_top, hfin⟩) hsub
      rw [ENNReal.toReal_add (hm b hb').eLpNorm_ne_top hfin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), mul_comm] at h2
      linarith
    change |_ - _| ≤ L.toReal * |s - t|
    refine abs_sub_le_iff.2 ⟨h1 s hs t ht, ?_⟩
    rw [abs_sub_comm]
    exact h1 t ht s hs
  refine (hN.pow 2).congr fun t ht => ?_
  have h := (hm t ht).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [ENNReal.toReal_ofNat] at h
  have h0 : 0 ≤ ∫ x, ‖v t x‖ ^ (2 : ℝ) := integral_nonneg fun _ => by positivity
  change _ = (eLpNorm (v t) 2 volume).toReal ^ 2
  rw [h, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

end Magnetic
