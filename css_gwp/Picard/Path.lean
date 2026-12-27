module

public import css_gwp.Picard.Path.Basic
public import css_gwp.Picard.Path.Bounded
public import css_gwp.Picard.Path.Slices
public import css_gwp.Picard.Path.Family
public import css_gwp.Picard.Path.Sup

/-!
# Calculus in `C^∞([0, T]; H^∞)`

The calculus used in Appendix C of the paper.

* `css_gwp.Picard.Path.Basic`: `sderiv`, `tderiv`, sums, linear maps and derivatives of paths.
* `css_gwp.Picard.Path.Bounded`: the class `C_b^∞`, products, functions of `x` alone.
* `css_gwp.Picard.Path.Slices`: the time slices, Lipschitz continuity in time, the derivative of
  the `L²` norm.
* `css_gwp.Picard.Path.Family`: the criterion `hinfPath_of_family` and integration in time.
* `css_gwp.Picard.Path.Sup`: paths are bounded with all derivatives.
-/
