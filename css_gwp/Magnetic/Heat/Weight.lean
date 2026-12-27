module

public import css_gwp.Magnetic.Defs
public import css_gwp.Magnetic.Analysis.WeakPartial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The exponential weight

`wt ε x = e^{-ε √(1 + |x|²)}` is the weight used to describe the functions on which the heat
propagator acts.
-/

@[expose] public noncomputable section

namespace Magnetic.Heat

/-- The weight `e^{-ε √(1 + |x|²)}`. -/
def wt (ε : ℝ) (x : Plane) : ℝ := Real.exp (-ε * Real.sqrt (1 + ‖x‖ ^ 2))

open MeasureTheory
open scoped ENNReal

/-- Squared weighted `L²` norm. -/
def wtSq {F : Type*} [NormedAddCommGroup F] (ε : ℝ) (f : Plane → F) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (wt ε x) * ‖f x‖ₑ ^ 2

end Magnetic.Heat
