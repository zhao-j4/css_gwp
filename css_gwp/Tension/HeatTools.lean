module

public import css_gwp.Tension.HeatTools.DuhamelNorm
public import css_gwp.Tension.HeatTools.Fderiv
public import css_gwp.Tension.HeatTools.Source
public import css_gwp.Tension.HeatTools.Uniqueness

/-!
# Tools for the linear heat equation

* `eLpNorm_duhamel_le` (`HeatTools/DuhamelNorm.lean`): `L²_x` bound for the Duhamel integral.
* `eLpNorm_heat_fderiv_le` (`HeatTools/Fderiv.lean`): `‖e^{σΔ} ∂_j Q‖₂ ≤ C σ^{-1} ‖Q‖₁`.
* `duhamel_of_integrable_source`, `duhamel_sub_of_integrable` (`HeatTools/Source.lean`):
  convergence, continuity and linearity of the Duhamel integral of a source in `L¹`.
* `heat_eq_of_solution`, `eq_duhamel_of_solution` (`HeatTools/Uniqueness.lean`): representation of
  smooth solutions of the heat equation.
-/
