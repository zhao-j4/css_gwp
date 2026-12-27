module

public import css_gwp.Paradifferential.Box
public import css_gwp.Paradifferential.Box.Basic
public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Paradifferential.Box.Family
public import css_gwp.Paradifferential.Box.Slices
public import css_gwp.Paradifferential.Box.Sup
public import css_gwp.Paradifferential.Config
public import css_gwp.Paradifferential.Defs
public import css_gwp.Paradifferential.Existence
public import css_gwp.Paradifferential.Existence.Calc
public import css_gwp.Paradifferential.Existence.Conn
public import css_gwp.Paradifferential.Existence.Fields
public import css_gwp.Paradifferential.Gauge
public import css_gwp.Paradifferential.HeatBox
public import css_gwp.Paradifferential.HeatBox.Energy
public import css_gwp.Paradifferential.HeatBox.Operator
public import css_gwp.Paradifferential.HeatBox.Slices
public import css_gwp.Paradifferential.HeatBox.Solve
public import css_gwp.Paradifferential.HeatParam
public import css_gwp.Paradifferential.HeatParam.Closure
public import css_gwp.Paradifferential.HeatParam.Estimates
public import css_gwp.Paradifferential.HeatParam.Words
public import css_gwp.Paradifferential.MotionHeat
public import css_gwp.Paradifferential.MotionSchrodinger
public import css_gwp.Paradifferential.Neighbourhood
public import css_gwp.Paradifferential.SolutionFields
public import css_gwp.Paradifferential.SolutionFields.Basic
public import css_gwp.Paradifferential.Tension
public import css_gwp.Paradifferential.TensionLimit

/-!
# Section 5, Paradifferential formulation of the Chern–Simons–Schrödinger equation

This file imports the whole formalisation of Section 5. Main results: `Magnetic.IsSmoothDP`
(Definition 5.1), `Magnetic.exists_smooth_dP` (Proposition 5.2), and the equations of motion of
Proposition 5.3: `Magnetic.hessian_schrodinger`, `Magnetic.curv_heat`, `Magnetic.ampTension_heat`,
`Magnetic.schrTension_heat`. The guide `css_gwp/Paradifferential/README.md` lists all statements
with the files that prove them.
-/
