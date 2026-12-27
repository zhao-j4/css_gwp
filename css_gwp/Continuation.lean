module

public import css_gwp.Continuation.AbstractEnergy
public import css_gwp.Continuation.AbstractEnergy.Flux
public import css_gwp.Continuation.AffinePath
public import css_gwp.Continuation.AffinePath.Bootstrap
public import css_gwp.Continuation.AffinePath.Calculus
public import css_gwp.Continuation.Charge
public import css_gwp.Continuation.Commutator
public import css_gwp.Continuation.Comparable
public import css_gwp.Continuation.Continuation
public import css_gwp.Continuation.Continuation.Config
public import css_gwp.Continuation.Continuation.Extension
public import css_gwp.Continuation.Defs
public import css_gwp.Continuation.Extend
public import css_gwp.Continuation.GagliardoNirenberg
public import css_gwp.Continuation.GagliardoNirenberg.Step
public import css_gwp.Continuation.Global
public import css_gwp.Continuation.Gronwall
public import css_gwp.Continuation.Gronwall.Continuity
public import css_gwp.Continuation.Gronwall.Control
public import css_gwp.Continuation.HigherEnergy
public import css_gwp.Continuation.HigherEnergy.Estimate
public import css_gwp.Continuation.L2Lipschitz
public import css_gwp.Continuation.L2Lipschitz.Basic
public import css_gwp.Continuation.L2Lipschitz.Bounds
public import css_gwp.Continuation.L2Lipschitz.Classes
public import css_gwp.Continuation.Translate
public import css_gwp.Continuation.Unique

/-!
# Section 4, Continuation of smooth solutions

This file imports the whole formalisation of Section 4. Main results: `Magnetic.energy_estimate`
(the energy estimate (4.1)), `Magnetic.continuation_criterion` (the criterion (4.2) of Theorem 4.2)
and `Magnetic.global_regularity` (Theorem 4.4, with Proposition 4.3 as a hypothesis). The guide
`css_gwp/Continuation/README.md` lists all statements of the section with the files that prove
them.
-/
