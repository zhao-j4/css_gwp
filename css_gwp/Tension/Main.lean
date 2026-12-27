module

public import css_gwp.Tension.Main.Transfer
public import css_gwp.Tension.Main.Endpoint
public import css_gwp.Tension.Main.Slices
public import css_gwp.Tension.Main.Sources
public import css_gwp.Tension.Main.FieldBounds
public import css_gwp.Tension.Main.Envelopes
public import css_gwp.Tension.Main.Differences

/-!
# Section 6: estimates for the tension fields

The paper results of Section 6 for smooth solutions of (dP-CSS).

* `css_gwp.Tension.Main.FieldBounds`: Proposition 6.1, (6.1)–(6.3).
* `css_gwp.Tension.Main.Envelopes`: Proposition 6.2, (6.4)–(6.6), the decomposition
  `Amp = HOT + LOT`, and the existence of frequency envelopes.
* `css_gwp.Tension.Main.Differences`: Proposition 6.3, (6.10)–(6.14).

The other files relate the flow at a fixed time to the slices of the solution.
-/
