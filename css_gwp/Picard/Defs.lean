module

public import css_gwp.Configurations.Defs

/-!
# Definitions for Appendix C ("Existence of smooth solutions") of the paper

Space-time is `HPlane = ℝ × ℝ²` with coordinates `(t, x)`. A magnetic potential on space-time is given by
its two components `a k : HPlane → ℝ`.

* `spConn a`: the connection with components `A_t = 0`, `A_k = a k`; `dtConn a`: the connection in
  DeTurck gauge `A_t = ∂^j A_j`. The divergence is taken on time slices, so it makes sense at `t = 0`.
* `SolvesCSSDT lam a φ z`: the system (CSS-DT) at the point `z`.
* `Hinf`, `HinfPath T`, `CbPath T`: the classes `H^∞(ℝ²)`, `C^∞([0, T]; H^∞)` and `C_b^∞([0, T] × ℝ²)`.
* `IsBackground X₀`: the fixed smooth configuration `(Å, φ̊)` in Coulomb gauge, in its smooth
  representative.
* `IsAffinePath T X₀ a φ`: `(a, φ) ∈ (Å, φ̊) + C^∞([0, T]; H^∞)`.
* `magEnergy N a φ`: the magnetic energy `‖½(1 - |φ|²)‖² + ∑_{n=1}^N ‖𝐃^{(n)} φ‖²`.
* `IsIterate`: the linear system (C.5) which defines the iteration map; `IterationStep` bundles it with
  the regularity of its data.
* `CTerm`: the terms on the right side of the Schrödinger equation for `𝐃_J ψ`; `schrComm` is the
  commutator for one derivative, `schrDiff` the difference of two operators.
* `covDist`, `affDist`: the distances in which the iteration map is a contraction.
* `IsAffineData N X₀ X`: `X ∈ 𝔍^N`; `HasEnergyLe N X E`: `𝓔^N[X] ≤ E`; `IsAffineSolution`: solutions in
  `𝔖^N([0, T])`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-! ### Connections and the system in DeTurck gauge -/

/-- The components of a magnetic potential on space-time. -/
abbrev Pot := Fin 2 → HPlane → ℝ

/-- The connection with components `A_t = 0` and `A_k = a k`. -/
def spConn (a : Pot) (z : HPlane) : HPlane →L[ℝ] ℝ :=
  ∑ k, a k z • ((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))

/-- The spatial divergence `∂^j a_j`, computed on the time slice. -/
def sdiv (a : Pot) (z : HPlane) : ℝ := ∑ j, fderiv ℝ (fun y => a j (z.1, y)) z.2 (e j)

/-- The connection in DeTurck gauge: `A_t = ∂^j a_j` and `A_k = a k`. -/
def dtConn (a : Pot) (z : HPlane) : HPlane →L[ℝ] ℝ :=
  sdiv a z • ContinuousLinearMap.fst ℝ ℝ Plane + spConn a z

/-- `Re(φ̄ 𝐃_j φ)`. -/
def moment (a : Pot) (φ : HPlane → ℂ) (j : Fin 2) (z : HPlane) : ℝ :=
  (conj (φ z) * covD (spConn a) (ex j) φ z).re

/-- `K_j = -ε_{jk} Im(φ̄ 𝐃^k φ) + Re(φ̄ 𝐃_j φ)`, the term written `φ · 𝐃φ` in the paper. -/
def fluxK (a : Pot) (φ : HPlane → ℂ) (j : Fin 2) (z : HPlane) : ℝ :=
  -∑ k, eps j k * current (spConn a) φ (ex k) z + moment a φ j z

/-- The right side of (C.2), with the Gauss tension field `g`:
`-ε_{jk} Im(φ̄ 𝐃^k φ) + (Re(φ̄ 𝐃_j φ) + ∂_j g) + ε_{ℓj} (Re(φ̄ 𝐃^ℓ φ) + ∂^ℓ g)`. -/
def dtSource (a : Pot) (φ : HPlane → ℂ) (g : HPlane → ℝ) (j : Fin 2) (z : HPlane) : ℝ :=
  fluxK a φ j z + fderiv ℝ g z (ex j) + ∑ l, eps l j * (moment a φ l z + fderiv ℝ g z (ex l))

/-- The magnetic Schrödinger operator `(i∂_t + ∂^ℓ a_ℓ + 𝐃^j 𝐃_j + V) ψ`. -/
def schrOp (a : Pot) (V : HPlane → ℝ) (ψ : HPlane → ℂ) (z : HPlane) : ℂ :=
  Complex.I * fderiv ℝ ψ z es + covLap (spConn a) ex ψ z + ((sdiv a z + V z : ℝ) : ℂ) * ψ z

/-- The potential `(lam/2)(1 - |φ|²)`. -/
def higgsV (lam : ℝ) (φ : HPlane → ℂ) (z : HPlane) : ℝ := lam / 2 * (1 - ‖φ z‖ ^ 2)

/-- The system (CSS-DT) at the point `z`. -/
structure SolvesCSSDT (lam : ℝ) (a : Pot) (φ : HPlane → ℂ) (z : HPlane) : Prop where
  schrodinger : schrOp a (higgsV lam φ) φ z = 0
  heat : ∀ j, fderiv ℝ (a j) z es - lap ex (a j) z = dtSource a φ (gaussField (spConn a) φ) j z

/-! ### Function classes -/

section Classes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f ∈ H^∞(ℝ²)`. -/
def Hinf (f : Plane → F) : Prop := ContDiff ℝ ∞ f ∧ ∀ J, MemLp (iterD e J f) 2 volume

/-- `f ∈ C^∞([0, T]; H^∞(ℝ²))`. -/
def HinfPath (T : ℝ) (f : HPlane → F) : Prop :=
  ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ) ∧ BoundedHinf T f

/-- `f` is smooth on `[0, T] × ℝ²` and bounded with all its derivatives. -/
def CbPath (T : ℝ) (f : HPlane → F) : Prop :=
  ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ) ∧
    ∀ J : List (Option (Fin 2)), ∃ M : ℝ, ∀ z ∈ slab T, ‖iterD etx J f z‖ ≤ M

/-- `‖f‖_{H^N}` for a function with classical derivatives. -/
def hNorm (N : ℕ) (f : Plane → F) : ℝ≥0∞ := ∑ n ∈ Finset.range (N + 1), gradNorm n 2 f

end Classes

/-- The sum `Â = Â^df + Â^cf` of the two parts of an iterate. -/
def hat (adf acf : Pot) : Pot := fun k z => adf k z + acf k z

/-- The slice of a potential at time `t`. -/
def Pot.at (a : Pot) (t : ℝ) (k : Fin 2) (x : Plane) : ℝ := a k (t, x)

/-- The slice of a scalar field at time `t`. -/
def sl (φ : HPlane → ℂ) (t : ℝ) (x : Plane) : ℂ := φ (t, x)

/-- The background configuration `(Å, φ̊) ∈ 𝔈^∞` in Coulomb gauge, in its smooth representative. -/
structure IsBackground (X₀ : FEConfig) : Prop where
  smooth_config : IsSmoothConfig X₀
  coulomb : X₀.IsCoulomb
  smooth_a : ∀ k, ContDiff ℝ ∞ (X₀.a k)
  smooth_φ : ContDiff ℝ ∞ X₀.φ

/-- `(aI, φI) ∈ (Å, φ̊) + H^∞`. -/
structure IsAffineDatum (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) : Prop where
  a : ∀ k, Hinf fun x => aI k x - X₀.a k x
  φ : Hinf fun x => φI x - X₀.φ x

/-- `(a, φ) ∈ (Å, φ̊) + C^∞([0, T]; H^∞)`. -/
structure IsAffinePath (T : ℝ) (X₀ : FEConfig) (a : Pot) (φ : HPlane → ℂ) : Prop where
  a : ∀ k, HinfPath T fun z => a k z - X₀.a k z.2
  φ : HinfPath T fun z => φ z - X₀.φ z.2

/-- The magnetic energy `‖½(1 - |φ|²)‖²_{L²} + ∑_{n=1}^N ‖𝐃^{(n)} φ‖²_{L²}`. -/
def magEnergy (N : ℕ) (a : Fin 2 → Plane → ℝ) (φ : Plane → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => (1 - ‖φ x‖ ^ 2) / 2) 2 volume ^ 2 +
    ∑ n ∈ Finset.Icc 1 N, jetNorm (fun J => iterCovD (conn a) e J φ) n 2 ^ 2

/-! ### The iteration map -/

/-- The Gauss tension field `G = ½(1 - |φ|²) - F₁₂` of the initial data. -/
def gaussI (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) : Plane → ℝ :=
  gaussTension φI (curv (conn aI) (e 0) (e 1))

/-- `(a, φ)` is a possible input of the iteration map for the data `(aI, φI)`: either `φ` solves a
magnetic Schrödinger equation (C.6) with a real potential `V` and `φ(0) = φI`, or `(a, φ)` is the
`0`-th iterate, i.e. the initial data, constant in time. -/
def IsPrev (T : ℝ) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a : Pot) (φ : HPlane → ℂ) : Prop :=
  ((∃ V : HPlane → ℝ, ∀ z ∈ slab T,
      Complex.I * fderiv ℝ φ z es + covLap (spConn a) ex φ z + ((V z : ℝ) : ℂ) * φ z = 0) ∧
    ∀ x, φ (0, x) = φI x) ∨
  ((∀ k z, a k z = aI k z.2) ∧ ∀ z, φ z = φI z.2)

/-- The system (C.5) for `Â = adf + acf` and `φ̂ = ψ`, given the previous iterate `(a, φ)` and the data
`(aI, φI)`. The Gauss tension field is that of the data. The elliptic equation is
`Δ adf = ∇^⊥ (½(1 - |φ|²) - G)`; it determines `adf` together with the condition
`adf(t) - adf(0) ∈ L²`. -/
structure IsIterate (lam T : ℝ) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a : Pot)
    (φ : HPlane → ℂ) (adf acf : Pot) (ψ : HPlane → ℂ) : Prop where
  schrodinger : ∀ z ∈ slab T, schrOp (hat adf acf) (higgsV lam φ) ψ z = 0
  heat : ∀ t ∈ Ioo 0 T, ∃ Kdf Kcf : Fin 2 → Plane → ℝ,
    IsHelmholtz 2 (fun j x => fluxK a φ j (t, x)) Kdf Kcf ∧
      ∀ j, (fun x : Plane => fderiv ℝ (acf j) (t, x) es - lap ex (acf j) (t, x)) =ᵐ[volume]
        fun x => Kcf j x + fderiv ℝ (gaussI aI φI) x (e j)
  elliptic : ∀ z ∈ slab T, ∀ j, lap ex (adf j) z =
    ∑ l, eps l j * fderiv ℝ (fun w : HPlane => (1 - ‖φ w‖ ^ 2) / 2 - gaussI aI φI w.2) z (ex l)
  div_free : ∀ z ∈ slab T, sdiv adf z = 0
  normal : ∀ t ∈ Icc 0 T, ∀ j, MemLp (fun x : Plane => adf j (t, x) - adf j (0, x)) 2 volume
  init_a : IsHelmholtz 4 aI (adf.at 0) (acf.at 0)
  init_ψ : ∀ x, ψ (0, x) = φI x

/-- One step of the iteration, with the regularity of all fields. -/
structure IterationStep (lam T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
    (a : Pot) (φ : HPlane → ℂ) (adf acf : Pot) (ψ : HPlane → ℂ) : Prop where
  back : IsBackground X₀
  datum : IsAffineDatum X₀ aI φI
  path : IsAffinePath T X₀ a φ
  prev : IsPrev T aI φI a φ
  iterate : IsIterate lam T aI φI a φ adf acf ψ
  path_hat : IsAffinePath T X₀ (hat adf acf) ψ
  path_cf : ∀ k, HinfPath T (acf k)

/-- `(a, φ)` is a Picard iterate for the data `(aI, φI)`: either the `0`-th iterate, or the iterate of a
configuration `(c, η)` which satisfies the energy bound (C.7). -/
def IsPicardIterate (lam T E : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
    (a : Pot) (φ : HPlane → ℂ) : Prop :=
  ((∀ k z, a k z = aI k z.2) ∧ ∀ z, φ z = φI z.2) ∨
    ∃ (c cdf ccf : Pot) (η : HPlane → ℂ), IterationStep lam T X₀ aI φI c η cdf ccf φ ∧
      a = hat cdf ccf ∧ ∀ t ∈ Icc 0 T, magEnergy 3 (c.at t) (sl η t) ≤ ENNReal.ofReal (2 * E)

/-- `(a, φ)` solves a magnetic Schrödinger equation (C.6), with a real potential `V`. -/
def SolvesPrev (T : ℝ) (a : Pot) (φ : HPlane → ℂ) : Prop :=
  ∃ V : HPlane → ℝ, ∀ z ∈ slab T,
    Complex.I * fderiv ℝ φ z es + covLap (spConn a) ex φ z + ((V z : ℝ) : ℂ) * φ z = 0

/-! ### Terms of the commuted equations -/

/-- The fields in the commutators of `𝐃_J` with the magnetic Schrödinger operator: `F₁₂`, `F_{t1}`,
`F_{t2}` and the potential `V`. -/
def commField (a : Pot) (V : HPlane → ℝ) (i : Fin 4) : HPlane → ℝ :=
  ![magField (spConn a), curv (dtConn a) es (ex 0), curv (dtConn a) es (ex 1), V] i

/-- The term `∂_K f · 𝐃_L ψ`, where `f` is the field with number `i`, is given by `((i, K), L)`. -/
abbrev CTerm := (Fin 4 × List (Fin 2)) × List (Fin 2)

/-- The terms which occur in the equation for `𝐃_J ψ`, `|J| = n`: `∂_K F₁₂ · 𝐃_L ψ` with
`|K| + |L| = n`, `∂_K F_{tj} · 𝐃_L ψ` with `|K| + |L| = n - 1`, and `∂_K V · 𝐃_L ψ` with
`|K| + |L| = n`, `K ≠ []`. -/
def CTerm.IsAdmissible (n : ℕ) (τ : CTerm) : Prop :=
  if τ.1.1 = 0 then τ.1.2.length + τ.2.length = n
  else if τ.1.1 = 3 then τ.1.2 ≠ [] ∧ τ.1.2.length + τ.2.length = n
  else τ.1.2.length + τ.2.length + 1 = n

/-- The value `∂_K f · 𝐃_L ψ` of a term. -/
def CTerm.eval (a : Pot) (V : HPlane → ℝ) (ψ : HPlane → ℂ) (τ : CTerm) (z : HPlane) : ℂ :=
  ((iterD ex τ.1.2 (commField a V τ.1.1) z : ℝ) : ℂ) * iterCovD (spConn a) ex τ.2 ψ z

/-- The commutator of one covariant derivative with the magnetic Schrödinger operator:
`schrOp a V (𝐃_k ψ) = 𝐃_k (schrOp a V ψ) + schrComm a V k ψ`, where `schrComm a V k ψ` is
`F_{tk} ψ + ∑_j (2i F_{kj} 𝐃_j ψ + i (∂_j F_{kj}) ψ) - (∂_k V) ψ`. -/
def schrComm (a : Pot) (V : HPlane → ℝ) (k : Fin 2) (ψ : HPlane → ℂ) (z : HPlane) : ℂ :=
  (curv (dtConn a) es (ex k) z : ℂ) * ψ z +
    ∑ j, (2 * Complex.I * (curv (spConn a) (ex k) (ex j) z : ℂ) * covD (spConn a) (ex j) ψ z +
      Complex.I * (fderiv ℝ (curv (spConn a) (ex k) (ex j)) z (ex j) : ℂ) * ψ z) -
    (fderiv ℝ V z (ex k) : ℂ) * ψ z

/-- The zeroth order part of the difference of two magnetic Schrödinger operators:
`(1 - i) ∂^ℓ (a - b)_ℓ - (a^ℓ a_ℓ - b^ℓ b_ℓ) + (V - W)`. -/
def schrDiff (a b : Pot) (V W : HPlane → ℝ) (z : HPlane) : ℂ :=
  (1 - Complex.I) * ((sdiv a z - sdiv b z : ℝ) : ℂ) -
    ((∑ j, (a j z ^ 2 - b j z ^ 2) : ℝ) : ℂ) + ((V z - W z : ℝ) : ℂ)

/-! ### Distances -/

/-- `‖a - b‖_{L²} + ‖φ - χ‖_{L²} + ‖𝐃_a φ - 𝐃_b χ‖_{L²}` at time `t`. -/
def covDist (a b : Pot) (φ χ : HPlane → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑ k, eLpNorm (fun x => a.at t k x - b.at t k x) 2 volume +
    eLpNorm (fun x => sl φ t x - sl χ t x) 2 volume +
    ∑ j, eLpNorm (fun x : Plane =>
      covD (spConn a) (ex j) φ (t, x) - covD (spConn b) (ex j) χ (t, x)) 2 volume

/-- `‖a - b‖_{L²} + ‖φ - χ‖_{H¹}` at time `t`. -/
def affDist (a b : Pot) (φ χ : HPlane → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑ k, eLpNorm (fun x => a.at t k x - b.at t k x) 2 volume +
    hNorm 1 fun x => sl φ t x - sl χ t x

/-! ### Data and solutions of finite regularity -/

/-- `X ∈ 𝔍^N`: `X - X₀ ∈ H^N` and `G ∈ H^N`. -/
structure IsAffineData (N : ℕ) (X₀ X : FEConfig) : Prop where
  a : ∀ k, ∃ V, IsWeakJet N (fun x => X.a k x - X₀.a k x) V ∧ sobNorm V N < ⊤
  φ : ∃ V, IsWeakJet N (fun x => X.φ x - X₀.φ x) V ∧ sobNorm V N < ⊤
  G : ∃ V, IsWeakJet N X.G V ∧ sobNorm V N < ⊤

/-- `𝓔^N[X] ≤ E`. -/
def HasEnergyLe (N : ℕ) (X : FEConfig) (E : ℝ≥0∞) : Prop :=
  ∃ (U : List (Fin 2) → Plane → ℂ) (V : List (Fin 2) → Plane → ℝ),
    IsCovJet (conn X.a) N X.φ U ∧ IsWeakJet N X.G V ∧
      eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2 +
        ∑ n ∈ Finset.range (N + 1), wordNorm V n 2 ^ 2 +
        ∑ n ∈ Finset.Icc 1 N, wordNorm U n 2 ^ 2 ≤ E

/-- `(a, φ) ∈ 𝔖^N([0, T])` solves (CSS-DT) with initial data `X`: it is a classical solution, the data
are attained in `L²`, and `(a, φ) - X₀` is bounded in `H^N`, uniformly in `t`. -/
structure IsAffineSolution (N : ℕ) (lam T : ℝ) (X₀ X : FEConfig) (a : Pot) (φ : HPlane → ℂ) :
    Prop where
  smooth_a : ∀ k, ContDiffOn ℝ 2 (a k) (slab T)
  smooth_φ : ContDiffOn ℝ 2 φ (slab T)
  eq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z
  init_a : ∀ k, Tendsto (fun t => eLpNorm (fun x : Plane => a k (t, x) - X.a k x) 2 volume)
    (𝓝[>] 0) (𝓝 0)
  init_φ : Tendsto (fun t => eLpNorm (fun x : Plane => φ (t, x) - X.φ x) 2 volume) (𝓝[>] 0) (𝓝 0)
  bound : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T,
    (∀ k, ∃ V, IsWeakJet N (fun x : Plane => a k (t, x) - X₀.a k x) V ∧ sobNorm V N ≤ M) ∧
      ∃ V, IsWeakJet N (fun x : Plane => φ (t, x) - X₀.φ x) V ∧ sobNorm V N ≤ M

end Magnetic
