module

public import css_gwp.Energy.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Section 9: cutting a time interval into short pieces

Tools for the global covariant bounds (`cor:global-2`): weak envelopes can be enlarged by a
constant factor, norms over a translated time interval, and elementary bounds for the number of
pieces.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Magnetic

/-- A weak envelope stays a weak envelope after multiplication by a finite constant `m ≥ 1`. -/
theorem global_isWeakEnvelope_mul {K : ℝ≥0} {lam S : ℝ} {X : FEConfig}
    {a : ℝ → Plane → Plane →L[ℝ] ℝ} {u : ℝ → Plane → ℂ} {c : ℝ → ℝ≥0∞}
    (h : IsWeakEnvelope K lam S X a u c) {m : ℝ≥0∞} (hm : 1 ≤ m) (hm' : m ≠ ⊤) :
    IsWeakEnvelope K lam S X a u fun s => m * c s :=
  { finite := fun s hs => ENNReal.mul_ne_top hm' (h.finite s hs)
    slow := fun s hs s' hs' =>
      (mul_le_mul' le_rfl (h.slow s hs s' hs')).trans_eq (mul_left_comm _ _ _)
    under := fun s hs => (h.under s hs).trans (le_mul_of_one_le_left' hm)
    low_ge := h.low_ge.trans (mul_le_mul' le_rfl (le_mul_of_one_le_left' hm)) }

/-- The integral over `(t₀, t₀ + h)` is the integral of the translate over `(0, h)`. -/
theorem global_setLIntegral_translate (f : ℝ → ℝ≥0∞) (t₀ h : ℝ) :
    ∫⁻ t in Ioo 0 h, f (t₀ + t) = ∫⁻ r in Ioo t₀ (t₀ + h), f r := by
  have hp : (fun t => t₀ + t) ⁻¹' Ioo t₀ (t₀ + h) = Ioo 0 h := by
    rw [preimage_const_add_Ioo, sub_self, add_sub_cancel_left]
  rw [← hp]
  exact (measurePreserving_add_left volume t₀).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft t₀) f _

/-- The `L^p` norm over `(t₀, t₀ + h)` is that of the translate over `(0, h)`. -/
theorem global_eLpNorm_translate (f : ℝ → ℝ≥0∞) (p : ℝ≥0∞) (t₀ h : ℝ) :
    eLpNorm (fun t => f (t₀ + t)) p (volume.restrict (Ioo 0 h)) =
      eLpNorm f p (volume.restrict (Ioo t₀ (t₀ + h))) := by
  have hp : (fun t => t₀ + t) ⁻¹' Ioo t₀ (t₀ + h) = Ioo 0 h := by
    rw [preimage_const_add_Ioo, sub_self, add_sub_cancel_left]
  have hmp := (measurePreserving_add_left volume t₀).restrict_preimage
    (s := Ioo t₀ (t₀ + h)) measurableSet_Ioo
  rw [hp] at hmp
  rw [← hmp.map_eq]
  exact ((measurableEmbedding_addLeft t₀).eLpNorm_map_measure (g := f)).symm

/-- `2^n ≤ 2 e^x` for `n ≤ x + 1`. -/
theorem global_two_pow_le {n : ℕ} {x : ℝ} (hn : (n : ℝ) ≤ x + 1) (hx : 0 ≤ x) :
    (2 : ℝ) ^ n ≤ 2 * Real.exp x := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  rcases n with _ | m
  · simpa using le_trans one_le_two
      (le_mul_of_one_le_right zero_le_two (Real.one_le_exp hx))
  · have hm : (m : ℝ) ≤ x := by
      push_cast at hn
      linarith
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ zero_le_two h2 m
      _ = Real.exp m := Real.exp_one_pow m
      _ ≤ Real.exp x := Real.exp_le_exp.2 hm

end Magnetic
