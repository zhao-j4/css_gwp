module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Picard.Defs

/-!
# Function classes on the box `[0, S] × [0, T] × ℝ²`

* `HinfBox T S f`: `f ∈ C^∞([0, S] × [0, T]; H^∞(ℝ²))`.
* `CbBox T S f`: `f` is smooth on the closed box, and bounded with all its derivatives.
* `dBox T S i f`: the derivative of `f` in the direction `dstx i`, one-sided at the boundary.

They are the analogues of `HinfPath`, `CbPath` and `dSlab` of Appendix C, with a second time
variable.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f ∈ C^∞([0, S] × [0, T]; H^∞(ℝ²))`. -/
def HinfBox (T S : ℝ) (f : DSpace → F) : Prop :=
  ContDiffOn ℝ ∞ f (dboxClosed T S) ∧ BoundedHinfDP T S f

/-- `f` is smooth on `[0, S] × [0, T] × ℝ²` and bounded with all its derivatives. -/
def CbBox (T S : ℝ) (f : DSpace → F) : Prop :=
  ContDiffOn ℝ ∞ f (dboxClosed T S) ∧
    ∀ J : List (Option (Option (Fin 2))), ∃ M : ℝ, ∀ z ∈ dbox T S, ‖iterD dstx J f z‖ ≤ M

/-- The derivative in the direction `dstx i` on the closed box, one-sided at the boundary. -/
def dBox (T S : ℝ) (i : Option (Option (Fin 2))) (f : DSpace → F) (z : DSpace) : F :=
  fderivWithin ℝ f (dboxClosed T S) z (dstx i)

end Magnetic
