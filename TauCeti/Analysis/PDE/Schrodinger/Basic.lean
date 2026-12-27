/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Laplacian.Symbol
public import TauCeti.Analysis.Fourier.PhaseGroup

/-!
Excerpt of the file `TauCeti/Analysis/PDE/Schrodinger/Basic.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The **Schrödinger propagator** `S(t) = exp(itΔ)` on `L²(E, F)`: the Fourier multiplier with
symbol `exp(-4π² i t ‖ξ‖²)`. -/
abbrev schrodingerPropagator (t : ℝ) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  phasePropagator F laplacianSymbol t

theorem schrodingerPropagator_def (t : ℝ) :
    schrodingerPropagator F t = phasePropagator (E := E) F laplacianSymbol t :=
  (rfl)

end TauCeti
