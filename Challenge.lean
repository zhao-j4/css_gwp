module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Global well-posedness of the Chern–Simons–Schrödinger equation

The statement of Theorem 1.2 of "The Cauchy problem for Manton's Chern–Simons–Schrödinger equation",
for a reader who wants to check what has been proved. It imports only Mathlib and contains every
definition that the theorem uses. The proof is in `Solution.lean`.

For a complex scalar field `φ` and a connection `A` on `ℝ²` let `𝐃_j = ∂_j - i A_j` be the covariant
derivatives, `F₁₂ = ∂₁A₂ - ∂₂A₁` the magnetic field and `G = ½(1 - |φ|²) - F₁₂` the Gauss tension
field. The equation is studied in the space `𝔈` of finite-energy configurations,
`𝐃φ, 1 - |φ|² ∈ L²`, `G ∈ H¹ ∩ L^∞`, `A ∈ L⁴ ∩ Ḣ¹`, in DeTurck gauge (CSS-DT):

* `i∂_tφ + 𝐃^j𝐃_jφ + (∂^jA_j)φ + (lam/2)(1 - |φ|²)φ = 0`,
* `∂_tA_j = ΔA_j + Re(φ̄ 𝐃_jφ) + ∂_jG - ε_{jk} (Im(φ̄ 𝐃^kφ) + Re(φ̄ 𝐃^kφ) + ∂^kG)`.

The theorem states that for `lam > 0` and data in Coulomb gauge there is a unique global solution in
`C_t([0, ∞) → 𝔈)`, which depends continuously on the data and conserves the abelian Higgs energy and
the topological degree. Elements of `𝔈` are functions, so equality in `𝔈` is `FEConfig.Equiv`,
equality almost everywhere.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace css_gwp_challenge

/-! ### Weak derivatives -/

section Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  {F : Type*} [NormedAddCommGroup F]

/-- `g = ∂_v f` in the sense of distributions on the open set `Ω` (`f, g ∈ L¹_loc(Ω)`). -/
def HasWeakDeriv [NormedSpace ℝ F] (Ω : Set E) (v : E) (f g : E → F) : Prop :=
  LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, fderiv ℝ ψ x v • f x = -∫ x, ψ x • g x

/-- `Ψ = 𝐃_v Φ` in the sense of distributions on the open set `Ω`, i.e. `∂_v Φ = Ψ + i A_v Φ`
weakly, with `A_v Φ ∈ L¹_loc(Ω)`. No other regularity of `A` is required. -/
def HasWeakCovD (Ω : Set E) (A : E → E →L[ℝ] ℝ) (v : E) (Φ Ψ : E → ℂ) : Prop :=
  LocallyIntegrableOn (fun x => (A x v : ℂ) * Φ x) Ω ∧
    HasWeakDeriv Ω v Φ (fun x => Ψ x + Complex.I * (A x v : ℂ) * Φ x)

end Weak

/-! ### Finite-energy configurations -/

/-- The plane `ℝ²` with its Euclidean structure and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate vector `e_j` of `ℝ²`. -/
def e (j : Fin 2) : Plane := EuclideanSpace.single j 1

/-- The connection `1`-form on `ℝ²` with components `a 0, a 1`. -/
def conn (a : Fin 2 → Plane → ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  ∑ k, a k x • (EuclideanSpace.proj k : Plane →L[ℝ] ℝ)

/-- The Gauss tension field `G = ½(1 - |φ|²) - F₁₂`. -/
def gaussTension {E : Type*} (φ : E → ℂ) (F : E → ℝ) (x : E) : ℝ := (1 - ‖φ x‖ ^ 2) / 2 - F x

/-- A finite-energy configuration `(A, φ) ∈ 𝔈` on `ℝ²`, with its weak derivatives:
`da j k = ∂_j A_k`, `Dφ j = 𝐃_j φ`, `dG j = ∂_j G`. -/
structure FEConfig where
  /-- The components `A_1, A_2` of the magnetic potential. -/
  a : Fin 2 → Plane → ℝ
  /-- The scalar field. -/
  φ : Plane → ℂ
  /-- `da j k = ∂_j A_k`. -/
  da : Fin 2 → Fin 2 → Plane → ℝ
  /-- `Dφ j = 𝐃_j φ`. -/
  Dφ : Fin 2 → Plane → ℂ
  /-- `dG j = ∂_j G`. -/
  dG : Fin 2 → Plane → ℝ
  weak_da : ∀ j k, HasWeakDeriv univ (e j) (a k) (da j k)
  weak_Dφ : ∀ j, HasWeakCovD univ (conn a) (e j) φ (Dφ j)
  weak_dG : ∀ j, HasWeakDeriv univ (e j)
    (gaussTension φ (fun x => da 0 1 x - da 1 0 x)) (dG j)
  memLp_a : ∀ k, MemLp (a k) 4 volume
  memLp_da : ∀ j k, MemLp (da j k) 2 volume
  memLp_Dφ : ∀ j, MemLp (Dφ j) 2 volume
  memLp_charge : MemLp (fun x => 1 - ‖φ x‖ ^ 2) 2 volume
  memLp_G : MemLp (gaussTension φ (fun x => da 0 1 x - da 1 0 x)) ⊤ volume
  memLp_dG : ∀ j, MemLp (dG j) 2 volume

namespace FEConfig

/-- The magnetic field `F₁₂ = ∂_1 A_2 - ∂_2 A_1`. -/
def F (X : FEConfig) (x : Plane) : ℝ := X.da 0 1 x - X.da 1 0 x

/-- The Gauss tension field `G = ½(1 - |φ|²) - F₁₂`. -/
def G (X : FEConfig) : Plane → ℝ := gaussTension X.φ X.F

/-- The abelian Higgs energy `½ ∫ |𝐃φ|² + |F₁₂|² + (lam/4) (1 - |φ|²)²`. -/
def higgsEnergy (lam : ℝ) (X : FEConfig) : ℝ≥0∞ :=
  (∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2 + eLpNorm X.F 2 volume ^ 2 +
    ENNReal.ofReal (lam / 4) * eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2) / 2

end FEConfig

/-- Coulomb gauge `∂_1 A_1 + ∂_2 A_2 = 0`. -/
def FEConfig.IsCoulomb (X : FEConfig) : Prop := ∀ᵐ x, X.da 0 0 x + X.da 1 1 x = 0

/-- `X` and `X'` are the same configuration, up to null sets. -/
def FEConfig.Equiv (X X' : FEConfig) : Prop :=
  (∀ k, X.a k =ᵐ[volume] X'.a k) ∧ X.φ =ᵐ[volume] X'.φ

/-! ### The topological degree -/

/-- The antisymmetric symbol `ε_{jk}` with `ε_{12} = 1`. -/
def eps (j k : Fin 2) : ℝ := if j = k then 0 else if j = 0 then 1 else -1

/-- `(1 - |φ|²) F₁₂ + 2 Im(conj(𝐃₁φ) 𝐃₂φ)`. -/
def FEConfig.vort (X : FEConfig) (x : Plane) : ℝ :=
  (1 - ‖X.φ x‖ ^ 2) * X.F x + 2 * (conj (X.Dφ 0 x) * X.Dφ 1 x).im

/-- The topological degree `deg[A, φ] = (2π)⁻¹ ∫ (1 - |φ|²) F₁₂ + 2 Im(conj(𝐃₁φ) 𝐃₂φ) dx`. -/
def FEConfig.degree (X : FEConfig) : ℝ := (2 * Real.pi)⁻¹ * ∫ x, X.vort x

/-- The charge current `Im(φ̄ 𝐃_k φ)` of a finite-energy configuration. -/
def FEConfig.current (X : FEConfig) (k : Fin 2) (x : Plane) : ℝ := (conj (X.φ x) * X.Dφ k x).im

/-! ### The topology of the space of finite-energy configurations -/

/-- `‖f‖_{L² + L^∞}`. -/
def normL2Linf (f : Plane → ℂ) : ℝ≥0∞ :=
  ⨅ g : Plane → ℂ, eLpNorm g 2 volume + eLpNorm (fun x => f x - g x) ⊤ volume

/-- `‖δA‖_{L⁴ ∩ Ḣ¹}`. -/
def distA (X X' : FEConfig) : ℝ≥0∞ :=
  ∑ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume +
    ∑ j, ∑ k, eLpNorm (fun x => X.da j k x - X'.da j k x) 2 volume

/-- `‖δG‖_{H¹}`. -/
def distG (X X' : FEConfig) : ℝ≥0∞ :=
  eLpNorm (fun x => X.G x - X'.G x) 2 volume +
    ∑ j, eLpNorm (fun x => X.dG j x - X'.dG j x) 2 volume

/-- `‖δ𝐃φ‖_{L²}`. -/
def distDφ (X X' : FEConfig) : ℝ≥0∞ := ∑ j, eLpNorm (fun x => X.Dφ j x - X'.Dφ j x) 2 volume

/-- The metric `dist_𝔈` on finite-energy configurations. -/
def distE (X X' : FEConfig) : ℝ≥0∞ :=
  distDφ X X' + distG X X' + distA X X' + normL2Linf (fun x => X.φ x - X'.φ x)

/-- The extended metric `dist_𝔈(X, Y) + ‖δG‖_{L^∞}`, which defines the topology of `𝔈`. -/
def edistE (X Y : FEConfig) : ℝ≥0∞ :=
  distE X Y + eLpNorm (fun x => X.G x - Y.G x) ⊤ volume

section Norms

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f g h : Plane → E}

theorem eLpNorm_sub_triangle (hp : 1 ≤ p) :
    eLpNorm (fun x => f x - h x) p volume ≤
      eLpNorm (fun x => f x - g x) p volume + eLpNorm (fun x => g x - h x) p volume := by
  have e : (fun x => f x - h x) = (fun x => f x - g x) + fun x => g x - h x := by
    funext x; simp
  rw [e]
  exact eLpNorm_add_le hp

theorem eLpNorm_sub_symm :
    eLpNorm (fun x => f x - g x) p volume = eLpNorm (fun x => g x - f x) p volume :=
  eLpNorm_sub_comm f g p volume

end Norms

theorem normL2Linf_add_le (f g : Plane → ℂ) :
    normL2Linf (fun x => f x + g x) ≤ normL2Linf f + normL2Linf g := by
  unfold normL2Linf
  refine ENNReal.le_iInf_add_iInf fun u v => ?_
  refine iInf_le_of_le (u + v) ?_
  have e : (fun x => f x + g x - (u + v) x) = (fun x => f x - u x) + fun x => g x - v x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [e]
  exact (add_le_add (eLpNorm_add_le one_le_two) (eLpNorm_add_le le_top)).trans_eq
    (add_add_add_comm _ _ _ _)

theorem normL2Linf_sub_comm (f g : Plane → ℂ) :
    normL2Linf (fun x => f x - g x) = normL2Linf (fun x => g x - f x) := by
  have h : ∀ f g : Plane → ℂ,
      normL2Linf (fun x => f x - g x) ≤ normL2Linf (fun x => g x - f x) := by
    intro f g
    refine le_iInf fun u => iInf_le_of_le (-u) ?_
    have e1 : eLpNorm (-u) 2 volume = eLpNorm u 2 volume := eLpNorm_neg ..
    have e2 : (fun x => f x - g x - (-u) x) = -fun x => g x - f x - u x := by
      funext x
      simp only [Pi.neg_apply]
      ring
    rw [e1, e2, eLpNorm_neg]
  exact le_antisymm (h f g) (h g f)

theorem normL2Linf_zero : normL2Linf (fun _ => 0) = 0 := by
  refine le_antisymm (iInf_le_of_le 0 ?_) zero_le
  simp

theorem edistE_self (X : FEConfig) : edistE X X = 0 := by
  simp [edistE, distE, distDφ, distG, distA, normL2Linf_zero]

theorem edistE_comm (X Y : FEConfig) : edistE X Y = edistE Y X := by
  unfold edistE distE distDφ distG distA
  rw [normL2Linf_sub_comm X.φ Y.φ, eLpNorm_sub_symm (f := X.G) (g := Y.G) (p := 2),
    eLpNorm_sub_symm (f := X.G) (g := Y.G) (p := ⊤)]
  simp only [fun j => eLpNorm_sub_symm (f := X.Dφ j) (g := Y.Dφ j) (p := 2),
    fun j => eLpNorm_sub_symm (f := X.dG j) (g := Y.dG j) (p := 2),
    fun j => eLpNorm_sub_symm (f := X.a j) (g := Y.a j) (p := 4),
    fun j k => eLpNorm_sub_symm (f := X.da j k) (g := Y.da j k) (p := 2)]

theorem edistE_triangle (X Y Z : FEConfig) : edistE X Z ≤ edistE X Y + edistE Y Z := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hφ : normL2Linf (fun x => X.φ x - Z.φ x) ≤
      normL2Linf (fun x => X.φ x - Y.φ x) + normL2Linf (fun x => Y.φ x - Z.φ x) := by
    have e : (fun x => X.φ x - Z.φ x) = fun x => X.φ x - Y.φ x + (Y.φ x - Z.φ x) := by
      funext x; ring
    rw [e]
    exact normL2Linf_add_le _ _
  have hD : distDφ X Z ≤ distDφ X Y + distDφ Y Z := by
    unfold distDφ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => eLpNorm_sub_triangle h2
  have hG : distG X Z ≤ distG X Y + distG Y Z := by
    unfold distG
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    exact add_le_add (eLpNorm_sub_triangle h2)
      (Finset.sum_le_sum fun j _ => eLpNorm_sub_triangle h2)
  have hA : distA X Z ≤ distA X Y + distA Y Z := by
    unfold distA
    rw [add_add_add_comm]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => eLpNorm_sub_triangle h4
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => eLpNorm_sub_triangle h2
  have hI : eLpNorm (fun x => X.G x - Z.G x) ⊤ volume ≤
      eLpNorm (fun x => X.G x - Y.G x) ⊤ volume + eLpNorm (fun x => Y.G x - Z.G x) ⊤ volume :=
    eLpNorm_sub_triangle le_top
  calc edistE X Z ≤ (distDφ X Y + distDφ Y Z + (distG X Y + distG Y Z) +
        (distA X Y + distA Y Z) + (normL2Linf (fun x => X.φ x - Y.φ x) +
          normL2Linf (fun x => Y.φ x - Z.φ x))) + (eLpNorm (fun x => X.G x - Y.G x) ⊤ volume +
          eLpNorm (fun x => Y.G x - Z.G x) ⊤ volume) := by
        unfold edistE distE
        gcongr
    _ = edistE X Y + edistE Y Z := by
        unfold edistE distE
        rw [add_add_add_comm (distDφ X Y), add_add_add_comm (distDφ X Y + distG X Y),
          add_add_add_comm (distDφ X Y + distG X Y + distA X Y)]
        exact add_add_add_comm _ _ _ _

/-- The topology of the space `𝔈` of finite-energy configurations (Definition 1.1), given by the
extended pseudometric `dist_𝔈(X, Y) + ‖δG‖_{L^∞}`. -/
instance FEConfig.instPseudoEMetricSpace : PseudoEMetricSpace FEConfig where
  edist := edistE
  edist_self := edistE_self
  edist_comm := edistE_comm
  edist_triangle := edistE_triangle

/-! ### Solutions in the energy class -/

/-- `𝐃^j𝐃_jφ + (∂^jA_j)φ + (lam/2)(1 - |φ|²)φ` tested against `ψ`, where one derivative of
`𝐃^j𝐃_jφ` is moved to `ψ`:
`∫ -∂_jψ 𝐃_jφ - i A_j 𝐃_jφ ψ + (∂^jA_j + (lam/2)(1 - |φ|²)) φ ψ dx`. -/
def FEConfig.schrPair (lam : ℝ) (X : FEConfig) (ψ : Plane → ℝ) : ℂ :=
  ∫ x, ((∑ j, (-((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * X.Dφ j x -
      Complex.I * (X.a j x : ℂ) * X.Dφ j x * (ψ x : ℂ))) +
    ((X.da 0 0 x + X.da 1 1 x + lam / 2 * (1 - ‖X.φ x‖ ^ 2) : ℝ) : ℂ) * X.φ x * (ψ x : ℂ))

/-- `Re(φ̄ 𝐃_jφ) + ∂_jG - ε_{jk} (Im(φ̄ 𝐃^kφ) + Re(φ̄ 𝐃^kφ) + ∂^kG)`, the nonlinear terms in the
heat equation for `A_j`. -/
def FEConfig.heatSource (X : FEConfig) (j : Fin 2) (x : Plane) : ℝ :=
  (conj (X.φ x) * X.Dφ j x).re + X.dG j x -
    ∑ k, eps j k * (X.current k x + (conj (X.φ x) * X.Dφ k x).re + X.dG k x)

/-- `ΔA_j + Re(φ̄ 𝐃_jφ) + ∂_jG - ε_{jk} (Im(φ̄ 𝐃^kφ) + Re(φ̄ 𝐃^kφ) + ∂^kG)` tested against `ψ`, where
one derivative of `ΔA_j` is moved to `ψ`. -/
def FEConfig.heatPair (X : FEConfig) (j : Fin 2) (ψ : Plane → ℝ) : ℝ :=
  ∫ x, (-∑ l, fderiv ℝ ψ x (e l) * X.da l j x + X.heatSource j x * ψ x)

/-- `X ∈ C_t(I → 𝔈)` solves the Chern–Simons–Schrödinger equation in DeTurck gauge (CSS-DT) on
`I × ℝ²` in the sense of distributions: for every test function `ψ` of `x` and every `t` in the
interior of `I`,
`∂_t ∫ φ ψ = i ∫ (𝐃^j𝐃_jφ + (∂^jA_j)φ + (lam/2)(1 - |φ|²)φ) ψ` and
`∂_t ∫ A_j ψ = ∫ (ΔA_j + Re(φ̄ 𝐃_jφ) + ∂_jG - ε_{jk} (Im(φ̄ 𝐃^kφ) + Re(φ̄ 𝐃^kφ) + ∂^kG)) ψ`. -/
structure IsSolutionDT (lam : ℝ) (I : Set ℝ) (X : ℝ → FEConfig) : Prop where
  continuousOn : ContinuousOn X I
  schrodinger : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ interior I,
    HasDerivAt (fun s => ∫ x, (X s).φ x * (ψ x : ℂ)) (Complex.I * (X t).schrPair lam ψ) t
  heat : ∀ j, ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ interior I,
    HasDerivAt (fun s => ∫ x, (X s).a j x * ψ x) ((X t).heatPair j ψ) t

/-- **Theorem 1.2** (`thm:gwp`), global well-posedness of (CSS-DT) in the space of finite-energy
configurations, for data in Coulomb gauge. -/
theorem global_wellposedness {lam : ℝ} (hlam : 0 < lam) :
    -- existence
    (∀ X₀ : FEConfig, X₀.IsCoulomb →
      ∃ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X ∧ (X 0).Equiv X₀) ∧
    -- unconditional uniqueness
    (∀ X X' : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → IsSolutionDT lam (Ici 0) X' →
      (X 0).IsCoulomb → (X 0).Equiv (X' 0) → ∀ t ≥ 0, (X t).Equiv (X' t)) ∧
    -- continuity of the data-to-solution map `S : 𝔈_df → C_t([0, T] → 𝔈)`
    (∀ S : FEConfig → ℝ → FEConfig,
      (∀ X₀ : FEConfig, X₀.IsCoulomb → IsSolutionDT lam (Ici 0) (S X₀) ∧ (S X₀ 0).Equiv X₀) →
      ∀ T > 0, ∀ X₀ : FEConfig, X₀.IsCoulomb →
        TendstoUniformlyOn S (S X₀) (𝓝[{Y | Y.IsCoulomb}] X₀) (Icc 0 T)) ∧
    -- conservation of the abelian Higgs energy and of the topological degree
    (∀ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → (X 0).IsCoulomb → ∀ t ≥ 0,
      (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧ (X t).degree = (X 0).degree) := by
  sorry

end css_gwp_challenge
