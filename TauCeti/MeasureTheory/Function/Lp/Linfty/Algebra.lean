/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.One

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/Lp/Linfty/Algebra.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α R 𝕜 : Type*} {m : MeasurableSpace α} {μ : Measure α}

section NormedRing

variable [NormedRing R]

/-- Pointwise multiplication on `L∞(μ, R)`, given by the Hölder product at exponents
`∞, ∞, ∞`. -/
instance inftyMul : Mul (Lp R ∞ μ) where
  mul f g := f • g

theorem coeFn_mul (f g : Lp R ∞ μ) : ⇑(f * g) =ᵐ[μ] ⇑f * ⇑g :=
  coeFn_lpSMul f g

instance inftyRing : Ring (Lp R ∞ μ) where
  mul_assoc f g h := by
    ext
    filter_upwards [coeFn_mul (f * g) h, coeFn_mul f g, coeFn_mul f (g * h), coeFn_mul g h]
      with x h₁ h₂ h₃ h₄
    simp [h₁, h₂, h₃, h₄, mul_assoc]
  one_mul f := by
    ext
    filter_upwards [coeFn_mul 1 f, coeFn_one (E := R) (μ := μ)] with x h₁ h₂
    simp [h₁, h₂]
  mul_one f := by
    ext
    filter_upwards [coeFn_mul f 1, coeFn_one (E := R) (μ := μ)] with x h₁ h₂
    simp [h₁, h₂]
  left_distrib := Lp.add_smul
  right_distrib := Lp.smul_add
  zero_mul := Lp.zero_smul R ∞
  mul_zero := Lp.smul_zero R ∞

instance inftyNormedRing : NormedRing (Lp R ∞ μ) where
  dist_eq := dist_eq_norm
  norm_mul_le := Lp.norm_smul_le

end NormedRing

instance inftyNormedCommRing [NormedCommRing R] : NormedCommRing (Lp R ∞ μ) where
  mul_comm f g := by
    ext
    filter_upwards [coeFn_mul f g, coeFn_mul g f] with x h₁ h₂
    simp [h₁, h₂, mul_comm]

end MeasureTheory.Lp
