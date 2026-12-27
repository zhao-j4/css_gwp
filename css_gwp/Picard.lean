module

public import css_gwp.Picard.Algebra
public import css_gwp.Picard.ApproxData
public import css_gwp.Picard.ApproxData.Cauchy
public import css_gwp.Picard.ApproxData.Covariant
public import css_gwp.Picard.ApproxData.Limits
public import css_gwp.Picard.Background
public import css_gwp.Picard.Background.Bound
public import css_gwp.Picard.Background.Bounded
public import css_gwp.Picard.Background.Jet
public import css_gwp.Picard.Background.L4
public import css_gwp.Picard.Commutator
public import css_gwp.Picard.ConnBounds
public import css_gwp.Picard.ConnBounds.Basic
public import css_gwp.Picard.ConnBounds.Fields
public import css_gwp.Picard.ConnBounds.Step
public import css_gwp.Picard.ConnBounds.Sum
public import css_gwp.Picard.ConnBounds.Top
public import css_gwp.Picard.Contraction
public import css_gwp.Picard.Contraction.Basic
public import css_gwp.Picard.Contraction.Commutators
public import css_gwp.Picard.Contraction.Core
public import css_gwp.Picard.Contraction.Potential
public import css_gwp.Picard.Contraction.PotentialBounds
public import css_gwp.Picard.Contraction.PotentialMain
public import css_gwp.Picard.Contraction.PotentialTime
public import css_gwp.Picard.Contraction.Scalar
public import css_gwp.Picard.Contraction.SupBound
public import css_gwp.Picard.CoulombContraction
public import css_gwp.Picard.Defs
public import css_gwp.Picard.Differences
public import css_gwp.Picard.Energy
public import css_gwp.Picard.Energy.Basic
public import css_gwp.Picard.EnergyBound
public import css_gwp.Picard.Existence
public import css_gwp.Picard.Existence.Cauchy
public import css_gwp.Picard.Existence.Data
public import css_gwp.Picard.ExistsIterate
public import css_gwp.Picard.ExistsIterate.Basic
public import css_gwp.Picard.ExistsIterate.Potential
public import css_gwp.Picard.ExistsIterate.Solve
public import css_gwp.Picard.Fields
public import css_gwp.Picard.Fields.Calc
public import css_gwp.Picard.Fields.Step
public import css_gwp.Picard.FiniteOrder
public import css_gwp.Picard.FiniteOrder.Bound
public import css_gwp.Picard.FiniteOrder.Jet
public import css_gwp.Picard.FiniteOrder.Limit
public import css_gwp.Picard.FiniteOrder.Sup
public import css_gwp.Picard.FiniteOrder.Uniform
public import css_gwp.Picard.FixedPoint
public import css_gwp.Picard.Growth
public import css_gwp.Picard.Growth.Basic
public import css_gwp.Picard.Growth.Charge
public import css_gwp.Picard.Growth.Fields
public import css_gwp.Picard.Growth.Terms
public import css_gwp.Picard.Iterates
public import css_gwp.Picard.Iterates.Affine
public import css_gwp.Picard.Iterates.Difference
public import css_gwp.Picard.Iterates.Energy
public import css_gwp.Picard.Iterates.Sequence
public import css_gwp.Picard.LinearEvolution
public import css_gwp.Picard.LinearEvolution.Approx
public import css_gwp.Picard.LinearEvolution.Bounds
public import css_gwp.Picard.LinearEvolution.Data
public import css_gwp.Picard.LinearEvolution.Energy
public import css_gwp.Picard.LinearEvolution.Limit
public import css_gwp.Picard.LinearEvolution.Mollify
public import css_gwp.Picard.LinearEvolution.ODE
public import css_gwp.Picard.LinearEvolution.Smooth
public import css_gwp.Picard.LinearEvolution.Words
public import css_gwp.Picard.Path
public import css_gwp.Picard.Path.Basic
public import css_gwp.Picard.Path.Bounded
public import css_gwp.Picard.Path.Family
public import css_gwp.Picard.Path.Slices
public import css_gwp.Picard.Path.Sup
public import css_gwp.Picard.PathHelmholtz
public import css_gwp.Picard.PathHelmholtz.Slice
public import css_gwp.Picard.ScalarBounds
public import css_gwp.Picard.ScalarBounds.Energy
public import css_gwp.Picard.ScalarBounds.Equiv
public import css_gwp.Picard.ScalarBounds.Forcing
public import css_gwp.Picard.ScalarBounds.Product
public import css_gwp.Picard.SmoothClass
public import css_gwp.Picard.SmoothSolution
public import css_gwp.Picard.SmoothSolution.Bounded
public import css_gwp.Picard.SmoothSolution.Bounds
public import css_gwp.Picard.SmoothSolution.Classes
public import css_gwp.Picard.SmoothSolution.Construction
public import css_gwp.Picard.SmoothSolution.Construction.Basic
public import css_gwp.Picard.SmoothSolution.Construction.Equations
public import css_gwp.Picard.SmoothSolution.Limit
public import css_gwp.Picard.Tame

/-!
# Appendix C, Existence of smooth solutions

This file imports the whole formalisation of Appendix C. Main results: `Magnetic.picard_existence`
(Theorem C.1), `Magnetic.smooth_local_existence` (the local existence part of Theorem 4.2) and
`Magnetic.picard_iterates` (the properties of the Picard iterates). The guide
`css_gwp/Picard/README.md` lists all statements of the appendix with the files that prove them.
-/
