module

-- Definitions
public import css_gwp.Magnetic.Defs
public import css_gwp.Magnetic.LinearDefs

-- Results of Section 2, in the order of the paper
public import css_gwp.Magnetic.HelmholtzLp
public import css_gwp.Magnetic.HelmholtzPotential
public import css_gwp.Magnetic.BiotSavart
public import css_gwp.Magnetic.HeatEquation
public import css_gwp.Magnetic.GaugeCovariance
public import css_gwp.Magnetic.CovariantIdentities
public import css_gwp.Magnetic.Diamagnetic
public import css_gwp.Magnetic.ParabolicBochner
public import css_gwp.Magnetic.ExpGrowth
public import css_gwp.Magnetic.MaximumPrinciple
public import css_gwp.Magnetic.DifferenceIdentities
public import css_gwp.Magnetic.MagneticInterpolation
public import css_gwp.Magnetic.ScalarDecomposition
public import css_gwp.Magnetic.ParabolicInterpolation
public import css_gwp.Magnetic.BilinearInterpolation
public import css_gwp.Magnetic.YangMillsHeatFlow
public import css_gwp.Magnetic.Helmholtz
public import css_gwp.Magnetic.HelmholtzTransport
public import css_gwp.Magnetic.HeatPropagator
public import css_gwp.Magnetic.MagneticFieldSmoothing
public import css_gwp.Magnetic.ParabolicEnergy
public import css_gwp.Magnetic.Parabolic.Commuted
public import css_gwp.Magnetic.ParabolicSmoothing
public import css_gwp.Magnetic.ParabolicDifference

-- Supporting analysis
public import css_gwp.Magnetic.Analysis.CovJet
public import css_gwp.Magnetic.Analysis.GNSobolev
public import css_gwp.Magnetic.Analysis.H1Density
public import css_gwp.Magnetic.Analysis.H1DensityAux
public import css_gwp.Magnetic.Analysis.Ladyzhenskaya
public import css_gwp.Magnetic.Analysis.Liouville
public import css_gwp.Magnetic.Analysis.MagneticJet
public import css_gwp.Magnetic.Analysis.MagneticJet.BethuelSmets
public import css_gwp.Magnetic.Analysis.MagneticJet.Tools
public import css_gwp.Magnetic.Analysis.SobolevH1
public import css_gwp.Magnetic.Analysis.SobolevScalar
public import css_gwp.Magnetic.Analysis.SobolevScalar.Complex
public import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify
public import css_gwp.Magnetic.Analysis.WeakDeriv
public import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
public import css_gwp.Magnetic.Analysis.WeakDeriv.Product
public import css_gwp.Magnetic.Analysis.WeakPartial
public import css_gwp.Magnetic.Analysis.WeakPoincare
public import css_gwp.Magnetic.BiotSavart.Convolution
public import css_gwp.Magnetic.BiotSavart.InvLap
public import css_gwp.Magnetic.BiotSavart.Kernel
public import css_gwp.Magnetic.BiotSavart.Liouville
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Magnetic.Covariant.IterD
public import css_gwp.Magnetic.Heat.HeatBounds
public import css_gwp.Magnetic.Heat.HeatKernel
public import css_gwp.Magnetic.Heat.HeatKernelBasic
public import css_gwp.Magnetic.Heat.HeatOp
public import css_gwp.Magnetic.Heat.Initial
public import css_gwp.Magnetic.Heat.Smoothing
public import css_gwp.Magnetic.Heat.Strichartz
public import css_gwp.Magnetic.Heat.Weight
public import css_gwp.Magnetic.HeatEquation.Adjoint
public import css_gwp.Magnetic.HeatEquation.Duhamel
public import css_gwp.Magnetic.HeatEquation.Homogeneous
public import css_gwp.Magnetic.HeatEquation.Potential
public import css_gwp.Magnetic.HeatEquation.Slices
public import css_gwp.Magnetic.HeatEquation.Trace
public import css_gwp.Magnetic.HeatEquation.Unique
public import css_gwp.Magnetic.HelmholtzTransport.Adjoint
public import css_gwp.Magnetic.HelmholtzTransport.Basic
public import css_gwp.Magnetic.HelmholtzTransport.DivFree
public import css_gwp.Magnetic.LpTheory.Bellman
public import css_gwp.Magnetic.LpTheory.Duality
public import css_gwp.Magnetic.LpTheory.HeatEmbedding
public import css_gwp.Magnetic.LpTheory.HeatEnergy
public import css_gwp.Magnetic.LpTheory.HeatPairing
public import css_gwp.Magnetic.Parabolic.DiffConnection
public import css_gwp.Magnetic.Parabolic.DiffConnection.Basic
public import css_gwp.Magnetic.Parabolic.DiffSource
public import css_gwp.Magnetic.Parabolic.DiffTerms
public import css_gwp.Magnetic.Parabolic.EnergyCutoff
public import css_gwp.Magnetic.Parabolic.EnergyIntegrated
public import css_gwp.Magnetic.Parabolic.EnergyLimit
public import css_gwp.Magnetic.Parabolic.MaxPrincipleCore
public import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
public import css_gwp.Magnetic.Parabolic.MaxPrincipleTest
public import css_gwp.Magnetic.Parabolic.Norms
public import css_gwp.Magnetic.Parabolic.Translate
public import css_gwp.Magnetic.Parabolic.Words

/-!
# Section 2 ("Preliminaries") in Lean

This file imports the whole formalisation of Section 2. The guide to the formalisation, with every statement in the notation
of the paper and links to the files, is `css_gwp/Magnetic/README.md`.
-/
