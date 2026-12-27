module

public import css_gwp.Tension.Ampere
public import css_gwp.Tension.Ampere.Basic
public import css_gwp.Tension.Defs
public import css_gwp.Tension.Electric
public import css_gwp.Tension.Electric.Basic
public import css_gwp.Tension.ElectricDiff
public import css_gwp.Tension.ElectricDiff.Smoothing
public import css_gwp.Tension.ElectricDiff.Terms
public import css_gwp.Tension.ElectricDiff.Zero
public import css_gwp.Tension.HeatTools
public import css_gwp.Tension.HeatTools.DuhamelNorm
public import css_gwp.Tension.HeatTools.Fderiv
public import css_gwp.Tension.HeatTools.Source
public import css_gwp.Tension.HeatTools.Uniqueness
public import css_gwp.Tension.HighDiff
public import css_gwp.Tension.HighDiff.Basic
public import css_gwp.Tension.HighDiff.Bounds
public import css_gwp.Tension.HighDiff.Pointwise
public import css_gwp.Tension.HighDiff.Slice
public import css_gwp.Tension.LowDiff
public import css_gwp.Tension.LowDiff.Basic
public import css_gwp.Tension.LowDiff.Bounds
public import css_gwp.Tension.LowDiff.Source
public import css_gwp.Tension.MagneticField
public import css_gwp.Tension.MagneticField.Basic
public import css_gwp.Tension.Main
public import css_gwp.Tension.Main.Differences
public import css_gwp.Tension.Main.Endpoint
public import css_gwp.Tension.Main.Envelopes
public import css_gwp.Tension.Main.FieldBounds
public import css_gwp.Tension.Main.Slices
public import css_gwp.Tension.Main.Sources
public import css_gwp.Tension.Main.Transfer
public import css_gwp.Tension.Schrodinger
public import css_gwp.Tension.Schrodinger.Leibniz
public import css_gwp.Tension.Schrodinger.Source
public import css_gwp.Tension.Schrodinger.ZeroOrder
public import css_gwp.Tension.SchrodingerDiff
public import css_gwp.Tension.SchrodingerDiff.Fields
public import css_gwp.Tension.SchrodingerDiff.High
public import css_gwp.Tension.SchrodingerDiff.Main
public import css_gwp.Tension.SchrodingerDiff.Pointwise
public import css_gwp.Tension.SchrodingerDiff.Terms
public import css_gwp.Tension.SchrodingerDiff.Words
public import css_gwp.Tension.Slice
public import css_gwp.Tension.Slice.Caloric
public import css_gwp.Tension.Slice.Data
public import css_gwp.Tension.Slice.Fields
public import css_gwp.Tension.Slice.Gauge
public import css_gwp.Tension.Slice.Primitive
public import css_gwp.Tension.Slice.Restrict
public import css_gwp.Tension.TimeRegularity
public import css_gwp.Tension.TimeRegularity.Basic
public import css_gwp.Tension.TimeRegularity.Elec
public import css_gwp.Tension.TimeRegularity.TimeDeriv

/-!
# Section 6, Parabolic smoothing of electromagnetic and tension fields

This file imports the whole formalisation of Section 6. Main results:

* Proposition 6.1: `Magnetic.magField_uniform`, `Magnetic.magField_Lp`, `Magnetic.elec_Lp`;
* Proposition 6.2: `Magnetic.amp_envelope`, `Magnetic.elec_envelope`, `Magnetic.schr_envelope`;
* the decomposition (6.7), (6.8) of the Ampère tension field: `Magnetic.ampSlice_eq`;
* Proposition 6.3: `Magnetic.ampHigh_diff`, `Magnetic.ampLow_diff`, `Magnetic.elec_diff`,
  `Magnetic.elec_diff_end`, `Magnetic.schr_diff`.

The guide `css_gwp/Tension/README.md` lists all statements with the files that prove them.
-/
