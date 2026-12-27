module

public import css_gwp.Gauge.Potentials.Basic
public import css_gwp.Gauge.Potentials.DivX
public import css_gwp.Gauge.Potentials.SDiff
public import css_gwp.Gauge.Potentials.AtTransport
public import css_gwp.Gauge.Potentials.CfTransport
public import css_gwp.Gauge.Potentials.DfTransport
public import css_gwp.Gauge.Potentials.Decomp
public import css_gwp.Gauge.Potentials.CfTime

/-!
# Section 7: the transport equations for the magnetic potential in caloric gauge

* `IsSmoothDP.divX_eq` (`css_gwp.Gauge.Potentials.DivX`): the divergence of `A_x` does not depend
  on `s`.
* `IsSmoothDP.exists_potentialDecomp` (`css_gwp.Gauge.Potentials.Decomp`): smooth representatives
  of `ℙ^df A_x` and `ℙ^cf A_x`.
* `IsSmoothDP.at_transport` (`css_gwp.Gauge.Potentials.AtTransport`): (7.1).
* `IsPotentialDecomp.cf_transport` (`css_gwp.Gauge.Potentials.CfTransport`): (7.2).
* `IsPotentialDecomp.cf_transport_time` (`css_gwp.Gauge.Potentials.CfTime`): (7.3).
* `IsPotentialDecomp.df_transport` (`css_gwp.Gauge.Potentials.DfTransport`): (7.4).

(7.5) is `IsPotentialDecomp.modified_biot_savart` in `css_gwp.Gauge.BiotSavart`.
-/
