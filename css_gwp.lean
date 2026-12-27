module

public import css_gwp.Basic
public import css_gwp.Caloric
public import css_gwp.Conclusion
public import css_gwp.Configurations
public import css_gwp.Conservation
public import css_gwp.Continuation
public import css_gwp.Difference
public import css_gwp.Energy
public import css_gwp.Gauge
public import css_gwp.Introduction
public import css_gwp.Magnetic
public import css_gwp.Paradifferential
public import css_gwp.Picard
public import css_gwp.Statement
public import css_gwp.Strichartz
public import css_gwp.Tension

/-!
# The Cauchy problem for Manton's Chern–Simons–Schrödinger equation

The library follows the sections of the paper. Each folder contains a guide, `README.md`, with the
statements in the notation of the paper and links to the files that prove them.

* `css_gwp.Basic`: the definitions in the statement of the main theorem.
* `css_gwp.Introduction` (Section 1), `css_gwp.Magnetic` (2), `css_gwp.Caloric` (3),
  `css_gwp.Continuation` (4), `css_gwp.Paradifferential` (5), `css_gwp.Tension` (6),
  `css_gwp.Gauge` (7), `css_gwp.Strichartz` (8), `css_gwp.Energy` (9), `css_gwp.Difference`
  (10), `css_gwp.Conclusion` (11).
* `css_gwp.Conservation` (Appendix A), `css_gwp.Configurations` (Appendix B), `css_gwp.Picard`
  (Appendix C).

The main theorem is stated in `Challenge.lean` and proved in `Solution.lean`. `css_gwp.Statement`
repeats the definitions of `Challenge.lean`.
-/
