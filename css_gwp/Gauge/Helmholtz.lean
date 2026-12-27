module

public import css_gwp.Gauge.Helmholtz.Classes
public import css_gwp.Gauge.Helmholtz.Hinf
public import css_gwp.Gauge.Helmholtz.Gradient
public import css_gwp.Gauge.Helmholtz.Df
public import css_gwp.Gauge.Helmholtz.Four

/-!
# Section 7: Helmholtz decompositions of smooth fields

* `exists_smooth_df` (`css_gwp.Gauge.Helmholtz.Df`): a divergence free field in `L⁴` with curl in
  `H^∞` is smooth, with `‖∇^{(n+1)} b‖_{L²} ≤ 4 ‖∇^{(n)} F‖_{L²}`.
* `IsHelmholtz.hinf` (`css_gwp.Gauge.Helmholtz.Hinf`): the decomposition of an `H^∞` field.
* `exists_smooth_helmholtz_four` (`css_gwp.Gauge.Helmholtz.Four`): the smooth decomposition of a
  field in `L⁴` with gradient in `H^∞`, with the potential of the curl free part.
-/
