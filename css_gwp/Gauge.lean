module

public import css_gwp.Gauge.BiotSavart
public import css_gwp.Gauge.Bounds
public import css_gwp.Gauge.Bounds.AtUniform
public import css_gwp.Gauge.Bounds.CfBound
public import css_gwp.Gauge.Bounds.Common
public import css_gwp.Gauge.Bounds.ConnUniform
public import css_gwp.Gauge.Bounds.DfBound
public import css_gwp.Gauge.CaloricBound
public import css_gwp.Gauge.CaloricBound.Flow
public import css_gwp.Gauge.CaloricBound.High
public import css_gwp.Gauge.CaloricBound.Low
public import css_gwp.Gauge.Defs
public import css_gwp.Gauge.Differences
public import css_gwp.Gauge.Differences.AtDiff
public import css_gwp.Gauge.Differences.Basic
public import css_gwp.Gauge.Differences.ConnEnergy
public import css_gwp.Gauge.Differences.ConnFour
public import css_gwp.Gauge.Differences.Duhamel
public import css_gwp.Gauge.Differences.L4
public import css_gwp.Gauge.Existence
public import css_gwp.Gauge.Existence.Gauge
public import css_gwp.Gauge.GaugeTransform
public import css_gwp.Gauge.GaugeTransform.Config
public import css_gwp.Gauge.GaugeTransform.Regular
public import css_gwp.Gauge.GaugeTransform.Time
public import css_gwp.Gauge.HalfNorm
public import css_gwp.Gauge.Helmholtz
public import css_gwp.Gauge.Helmholtz.Classes
public import css_gwp.Gauge.Helmholtz.Df
public import css_gwp.Gauge.Helmholtz.Four
public import css_gwp.Gauge.Helmholtz.Gradient
public import css_gwp.Gauge.Helmholtz.Hinf
public import css_gwp.Gauge.NewtonL4
public import css_gwp.Gauge.PathConst
public import css_gwp.Gauge.Potentials
public import css_gwp.Gauge.Potentials.AtTransport
public import css_gwp.Gauge.Potentials.Basic
public import css_gwp.Gauge.Potentials.CfTime
public import css_gwp.Gauge.Potentials.CfTransport
public import css_gwp.Gauge.Potentials.Decomp
public import css_gwp.Gauge.Potentials.DfTransport
public import css_gwp.Gauge.Potentials.DivX
public import css_gwp.Gauge.Potentials.SDiff
public import css_gwp.Gauge.Primitive
public import css_gwp.Gauge.Primitive.Smooth

/-!
# Section 7, The caloric-temporal-Coulomb gauge

This file imports the whole formalisation of Section 7. Main results:

* regular gauge transformations: `Magnetic.IsRegularGauge.of_hinf`, `Magnetic.IsSmoothDP.gauge`;
* Proposition 7.2: `Magnetic.exists_ctc`;
* Proposition 7.3: `Magnetic.IsSmoothDP.at_transport`, `Magnetic.IsPotentialDecomp.cf_transport`,
  `Magnetic.IsPotentialDecomp.cf_transport_time`, `Magnetic.IsPotentialDecomp.df_transport`,
  `Magnetic.IsPotentialDecomp.modified_biot_savart`;
* Proposition 7.4: `Magnetic.cf_bound`, `Magnetic.df_bound`, `Magnetic.conn_uniform`,
  `Magnetic.at_uniform`;
* Proposition 7.5: `Magnetic.CaloricExt.df_bound`, and `Magnetic.coulomb_L4_bound`;
* Proposition 7.6: `Magnetic.connEnergy_deriv`, `Magnetic.connFour_deriv`, `Magnetic.at_diff`.

The guide `css_gwp/Gauge/README.md` lists all statements with the files that prove them.
-/
