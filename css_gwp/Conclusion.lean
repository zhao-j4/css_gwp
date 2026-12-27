module

public import css_gwp.Conclusion.Approximation
public import css_gwp.Conclusion.Basic
public import css_gwp.Conclusion.CaloricTemporal
public import css_gwp.Conclusion.DeTurck
public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.Distributional.Ampere
public import css_gwp.Conclusion.Distributional.Basic
public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Conclusion.Distributional.ElecField
public import css_gwp.Conclusion.Distributional.GaugeEquation
public import css_gwp.Conclusion.Distributional.GaugeEquation.Divergence
public import css_gwp.Conclusion.Distributional.GaugeEquation.Kernel
public import css_gwp.Conclusion.Distributional.GaugeEquation.Source
public import css_gwp.Conclusion.Distributional.GaugeTransform
public import css_gwp.Conclusion.Distributional.GaugeTransform.Config
public import css_gwp.Conclusion.Distributional.GaugeTransform.Heat
public import css_gwp.Conclusion.Distributional.GaugeTransform.Schrodinger
public import css_gwp.Conclusion.Distributional.GaugeTransform.WeakEquation
public import css_gwp.Conclusion.Distributional.GaugeTransform.WeakTest
public import css_gwp.Conclusion.Distributional.HeatDivPot
public import css_gwp.Conclusion.Distributional.HeatDivPot.Basic
public import css_gwp.Conclusion.Distributional.HeatDivPot.Grad
public import css_gwp.Conclusion.Distributional.HeatDivPot.Pairing
public import css_gwp.Conclusion.Distributional.HeatGauge
public import css_gwp.Conclusion.Distributional.HeatGauge.Defs
public import css_gwp.Conclusion.Distributional.HeatGauge.Jet
public import css_gwp.Conclusion.Distributional.HeatGauge.Stationary
public import css_gwp.Conclusion.Distributional.Limit
public import css_gwp.Conclusion.Distributional.Limit.Pairings
public import css_gwp.Conclusion.Distributional.Potential
public import css_gwp.Conclusion.Distributional.Potential.Basic
public import css_gwp.Conclusion.Distributional.Potential.Flux
public import css_gwp.Conclusion.Distributional.Potential.Uniqueness
public import css_gwp.Conclusion.Distributional.Reduced
public import css_gwp.Conclusion.Distributional.Smooth
public import css_gwp.Conclusion.Distributional.Solutions
public import css_gwp.Conclusion.Distributional.Uniqueness
public import css_gwp.Conclusion.Elec
public import css_gwp.Conclusion.Elec.Ampere
public import css_gwp.Conclusion.Elec.Field
public import css_gwp.Conclusion.ElecPotential
public import css_gwp.Conclusion.Envelopes
public import css_gwp.Conclusion.Envelopes.Data
public import css_gwp.Conclusion.GaugeCauchy
public import css_gwp.Conclusion.GaugeDiff
public import css_gwp.Conclusion.GaugeDiff.Sobolev
public import css_gwp.Conclusion.Heat
public import css_gwp.Conclusion.Heat.Basic
public import css_gwp.Conclusion.Limit
public import css_gwp.Conclusion.Limit.Complete
public import css_gwp.Conclusion.Limit.Fields
public import css_gwp.Conclusion.Limit.Pairings
public import css_gwp.Conclusion.LimitGauge
public import css_gwp.Conclusion.LimitSolution
public import css_gwp.Conclusion.Main
public import css_gwp.Conclusion.Scalar
public import css_gwp.Conclusion.Scalar.Fixed
public import css_gwp.Conclusion.Scalar.Heat
public import css_gwp.Conclusion.Smooth
public import css_gwp.Conclusion.Smooth.Congr
public import css_gwp.Conclusion.Smooth.Constant
public import css_gwp.Conclusion.Smooth.Coulomb
public import css_gwp.Conclusion.SmoothDeTurck
public import css_gwp.Conclusion.Strong
public import css_gwp.Conclusion.Strong.Basic
public import css_gwp.Conclusion.Transformation
public import css_gwp.Conclusion.Weak

/-!
# Section 11, Conclusion of the proof

This file imports the whole formalisation of Section 11. Main results: finite-energy solutions in
caloric-temporal gauge (Theorem 11.1, `css_gwp.Conclusion.Distributional.Solutions`) and in
DeTurck gauge (`css_gwp.Conclusion.DeTurck`), the gauge transformation between them (Proposition
11.2, `css_gwp.Conclusion.Smooth` and `css_gwp.Conclusion.Distributional.Solutions`), the
estimate for differences of gauge transformations (Lemma 11.3, `css_gwp.Conclusion.GaugeDiff`),
the energy estimate for the heat equation (Lemma 11.4, `css_gwp.Conclusion.Heat`), and the proof
of Theorem 1.2 (`css_gwp.Conclusion.Main`). The guide `css_gwp/Conclusion/README.md` lists all
statements with the files that prove them.
-/
