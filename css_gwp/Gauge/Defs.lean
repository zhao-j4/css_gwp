module

public import css_gwp.Tension.Defs
public import css_gwp.Picard.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 7: the caloric-temporal-Coulomb gauge, definitions

* `DConn.pot A t s k`: the component `A_k(t, s)` of the magnetic potential on the plane, and
  `DConn.divX A t s = ∂^jA_j(t, s)`.
* `IsRegularGauge T S χ`: regular gauge transformations `χ` on `[0, T] × ℝ² × [0, S]`.
* `DConn.gaugeBox T S χ A = A + dχ`, with one-sided derivatives at the boundary.
* `IsCaloricTemporal T S A`: the caloric-temporal gauge (C-T).
* `ctcGauge S A θ`: the gauge transformation `(∂_s)⁻¹A_s - (∂_t)⁻¹A_t(S) - θ`.
* `IsPotentialDecomp T S A B C`: `B = ℙ^df A_x` and `C = ℙ^cf A_x`.
* `halfNorm`, `threeHalvesNorm`: the norms of `H^{1/2}(ℝ²)` and `H^{3/2}(ℝ²)`.
* `connEnergy`, `connFour`: `‖∇δA_x(S)‖²_{H^M}` and `‖δA_x(S)‖²_{L⁴}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-! ### Components of the magnetic potential -/

/-- The component `A_k(t, s)` of the magnetic potential, as a function on the plane. -/
def DConn.pot (A : DConn) (t s : ℝ) (k : Fin 2) (x : Plane) : ℝ := A (s, (t, x)) (dx k)

/-- The divergence `∂^jA_j(t, s)` of the magnetic potential. -/
def DConn.divX (A : DConn) (t s : ℝ) (x : Plane) : ℝ := ∑ j, fderiv ℝ (A.pot t s j) x (e j)

/-! ### Gauge transformations -/

/-- Regular gauge transformations: `χ` is smooth on `[0, T] × ℝ² × [0, S]`, the derivatives
`∂_tχ`, `∂_sχ` and `∇²χ` are in `C^∞_{t,s} H^∞_x`, and `∇χ(t, s) ∈ L⁴`. The paper asks for
`∇χ ∈ C^∞_{t,s} L⁴_x`, which is equivalent, since `∂_t∇χ` and `∂_s∇χ` are in `C^∞_{t,s} H^∞_x`. The
condition `∇χ(t, s) ∈ L²` would be too strong for the gauge transformation to Coulomb gauge:
`ℙ^cf A_x` is in `L⁴`, but in general not in `L²`. -/
structure IsRegularGauge (T S : ℝ) (χ : DSpace → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ χ (dboxClosed T S)
  deriv_t : BoundedHinfDP T S fun z => fderiv ℝ χ z dt
  deriv_s : BoundedHinfDP T S fun z => fderiv ℝ χ z ds
  deriv_xx : ∀ j k, BoundedHinfDP T S fun z => fderiv ℝ (fun w => fderiv ℝ χ w (dx k)) z (dx j)
  deriv_x : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ∀ k,
    MemLp (fun x : Plane => fderiv ℝ (fun y : Plane => χ (s, (t, y))) x (e k)) 4 volume

/-- The gauge transform `A + dχ` on `[0, T] × ℝ² × [0, S]`. The derivative is one-sided at the
boundary. -/
def DConn.gaugeBox (T S : ℝ) (χ : DSpace → ℝ) (A : DConn) : DConn := fun z =>
  A z + fderivWithin ℝ χ (dboxClosed T S) z

/-- The caloric-temporal gauge (C-T): `A_s = 0` on `[0, T] × ℝ² × [0, S]`, and `A_t = 0` at
`s = S`. -/
structure IsCaloricTemporal (T S : ℝ) (A : DConn) : Prop where
  caloric : ∀ z ∈ dboxClosed T S, A z ds = 0
  temporal : ∀ t ∈ Icc 0 T, ∀ x : Plane, A (S, (t, x)) dt = 0

/-- `χ = (∂_s)⁻¹A_s - (∂_t)⁻¹A_t(S) - θ`, where `(∂_s)⁻¹f(s) = ∫_s^S f` and
`(∂_t)⁻¹f(t) = ∫_0^t f`, as in Section 2 of the paper. In the paper `θ = Δ⁻¹∂^ℓA_ℓ(0, S)`. -/
def ctcGauge (S : ℝ) (A : DConn) (θ : Plane → ℝ) (z : DSpace) : ℝ :=
  (∫ r in z.1..S, A (r, z.2) ds) - (∫ r in (0 : ℝ)..z.2.1, A (S, (r, z.2.2)) dt) - θ z.2.2

/-! ### The divergence free and the curl free part of the magnetic potential -/

/-- `B = ℙ^df A_x` and `C = ℙ^cf A_x` on `[0, T] × ℝ² × [0, S]`, in the smooth representatives. -/
structure IsPotentialDecomp (T S : ℝ) (A : DConn) (B C : Fin 2 → DSpace → ℝ) : Prop where
  smooth_df : ∀ k, ContDiffOn ℝ ∞ (B k) (dboxClosed T S)
  smooth_cf : ∀ k, ContDiffOn ℝ ∞ (C k) (dboxClosed T S)
  helmholtz : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
    IsHelmholtz 4 (A.pot t s) (fun k => dslice (B k) t s) (fun k => dslice (C k) t s)

/-! ### Fractional Sobolev norms -/

/-- `‖f‖_{H^{1/2}(ℝ²)} = ‖f‖_{L²} + (∬ |f(x) - f(y)|² / |x - y|³ dx dy)^{1/2}`. -/
def halfNorm (f : Plane → ℝ) : ℝ≥0∞ :=
  eLpNorm f 2 volume +
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ 3)) ^ (1 / 2 : ℝ)

/-- `‖f‖_{H^{3/2}(ℝ²)} = ‖f‖_{L²} + ‖∇f‖_{H^{1/2}}`, with classical derivatives. -/
def threeHalvesNorm (f : Plane → ℝ) : ℝ≥0∞ :=
  eLpNorm f 2 volume + ∑ j, halfNorm fun x => fderiv ℝ f x (e j)

/-! ### Differences of the magnetic potential at `s = S` -/

/-- `‖∇δA_x(t, S)‖²_{H^M}`. -/
def connEnergy (M : ℕ) (S : ℝ) (A A' : DConn) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2,
    (eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume).toReal ^ 2

/-- `‖δA_x(t, S)‖²_{L⁴}`. -/
def connFour (S : ℝ) (A A' : DConn) (t : ℝ) : ℝ :=
  ∑ k, (eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume).toReal ^ 2

end Magnetic
