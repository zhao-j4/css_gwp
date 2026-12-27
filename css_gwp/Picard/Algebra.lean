module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.CovariantIdentities
public import css_gwp.Conservation.Transport
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Algebraic identities for Appendix C

Pointwise identities for the potentials `spConn a`, `dtConn a`, the DeTurck form of (CSS)
(Lemma C.2), the splitting of the flux `K`, and the Leibniz formulas for the derivatives of the
charge density and of the electric field. The smoothness on the open slab of the fields of an
iteration step is recorded here as well.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### The connections `spConn` and `dtConn` -/

/-- The open slab is open. -/
theorem isOpen_slab_picard (T : ℝ) : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ

/-- The spatial components of `spConn a` are `a`. -/
@[simp] theorem spConn_ex (a : Pot) (z : HPlane) (k : Fin 2) : spConn a z (ex k) = a k z := by
  fin_cases k <;> simp [spConn, ex, e, Fin.sum_univ_two]

/-- The time component of `spConn a` vanishes. -/
@[simp] theorem spConn_es (a : Pot) (z : HPlane) : spConn a z es = 0 := by
  simp [spConn, es]

/-- The spatial components of `dtConn a` are `a`. -/
@[simp] theorem dtConn_ex (a : Pot) (z : HPlane) (k : Fin 2) : dtConn a z (ex k) = a k z := by
  have : (ex k).1 = 0 := rfl
  simp [dtConn, this]

/-- The time component of `dtConn a` is `div a`. -/
@[simp] theorem dtConn_es (a : Pot) (z : HPlane) : dtConn a z es = sdiv a z := by
  have : (es : HPlane).1 = 1 := rfl
  simp [dtConn, this]

/-- Spatial covariant derivatives for `dtConn a` and `spConn a` agree. -/
@[simp] theorem covD_dtConn_ex (a : Pot) (k : Fin 2) (φ : HPlane → ℂ) :
    covD (dtConn a) (ex k) φ = covD (spConn a) (ex k) φ := by
  funext z
  simp [covD_apply]

/-- The spatial covariant Laplacians for `dtConn a` and `spConn a` agree. -/
@[simp] theorem covLap_dtConn_ex (a : Pot) (φ : HPlane → ℂ) :
    covLap (dtConn a) ex φ = covLap (spConn a) ex φ := by
  funext z
  simp [covLap]

/-- The spatial curvatures for `dtConn a` and `spConn a` agree. -/
@[simp] theorem curv_dtConn_ex (a : Pot) (i j : Fin 2) :
    curv (dtConn a) (ex i) (ex j) = curv (spConn a) (ex i) (ex j) := by
  funext z
  simp [curv_apply]

/-- `𝐃_t φ = ∂_t φ - i (div a) φ` in DeTurck gauge. -/
theorem covD_dtConn_es (a : Pot) (φ : HPlane → ℂ) (z : HPlane) :
    covD (dtConn a) es φ z = fderiv ℝ φ z es - Complex.I * (sdiv a z : ℂ) * φ z := by
  rw [covD_apply, dtConn_es]

/-- The spatial curvature of `spConn a` is `∂_i a_j - ∂_j a_i`. -/
theorem curv_spConn_ex (a : Pot) (i j : Fin 2) :
    curv (spConn a) (ex i) (ex j) =
      fun z => fderiv ℝ (a j) z (ex i) - fderiv ℝ (a i) z (ex j) := by
  funext z
  simp only [curv_apply, spConn_ex]

/-- The Schrödinger operator in terms of the DeTurck connection. -/
theorem schrOp_eq_dtConn (a : Pot) (V : HPlane → ℝ) (ψ : HPlane → ℂ) (z : HPlane) :
    schrOp a V ψ z = Complex.I * covD (dtConn a) es ψ z + covLap (spConn a) ex ψ z +
      (V z : ℂ) * ψ z := by
  rw [schrOp, covD_dtConn_es]
  push_cast
  linear_combination ((sdiv a z : ℂ) * ψ z) * Complex.I_mul_I

/-! ### Regularity -/

/-- The divergence on time slices is a space-time derivative where `a` is differentiable. -/
theorem sdiv_eq_sum_fderiv {a : Pot} {z : HPlane} (ha : ∀ k, DifferentiableAt ℝ (a k) z) :
    sdiv a z = ∑ j, fderiv ℝ (a j) z (ex j) :=
  Finset.sum_congr rfl fun j _ => fderiv_slice (s := z.1) (x := z.2) (ha j) (e j)

/-- `spConn a` is as smooth as `a`. -/
theorem contDiffOn_spConn {a : Pot} {Ω : Set HPlane} {n : WithTop ℕ∞}
    (ha : ∀ k, ContDiffOn ℝ n (a k) Ω) : ContDiffOn ℝ n (spConn a) Ω :=
  ContDiffOn.sum fun k _ => (ha k).smul contDiffOn_const

/-- `div a` is one derivative less smooth than `a`. -/
theorem contDiffOn_sdiv {a : Pot} {Ω : Set HPlane} (hΩ : IsOpen Ω) {n m : WithTop ℕ∞}
    (ha : ∀ k, ContDiffOn ℝ m (a k) Ω) (hnm : n + 1 ≤ m) : ContDiffOn ℝ n (sdiv a) Ω := by
  intro z hz
  have h : ContDiffAt ℝ n (fun w => ∑ j, fderiv ℝ (a j) w (ex j)) z :=
    ContDiffAt.sum fun j _ =>
      contDiffAt_fderiv_apply ((ha j).contDiffAt (hΩ.mem_nhds hz)) hnm (ex j)
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hm : m ≠ 0 := fun h0 => by simp [h0] at hnm
  filter_upwards [hΩ.mem_nhds hz] with w hw
  exact sdiv_eq_sum_fderiv fun k => ((ha k).contDiffAt (hΩ.mem_nhds hw)).differentiableAt hm

/-- `dtConn a` is one derivative less smooth than `a`. -/
theorem contDiffOn_dtConn {a : Pot} {Ω : Set HPlane} (hΩ : IsOpen Ω) {n m : WithTop ℕ∞}
    (ha : ∀ k, ContDiffOn ℝ m (a k) Ω) (hnm : n + 1 ≤ m) : ContDiffOn ℝ n (dtConn a) Ω :=
  ((contDiffOn_sdiv hΩ ha hnm).smul contDiffOn_const).add
    (contDiffOn_spConn fun k => (ha k).of_le (le_self_add.trans hnm))

/-- The potential of an affine path is smooth on the open slab. -/
theorem IsAffinePath.contDiffOn_a {T : ℝ} {X₀ : FEConfig} {a : Pot} {φ : HPlane → ℂ}
    (h : IsAffinePath T X₀ a φ) (hX₀ : IsBackground X₀) (k : Fin 2) :
    ContDiffOn ℝ ∞ (a k) (slab T) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : HPlane => a k z - X₀.a k z.2) (slab T) :=
    (h.a k).1.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have h2 : ContDiffOn ℝ ∞ (fun z : HPlane => X₀.a k z.2) (slab T) :=
    ((hX₀.smooth_a k).comp contDiff_snd).contDiffOn
  exact (h1.add h2).congr fun z _ => by simp

/-- The scalar field of an affine path is smooth on the open slab. -/
theorem IsAffinePath.contDiffOn_φ {T : ℝ} {X₀ : FEConfig} {a : Pot} {φ : HPlane → ℂ}
    (h : IsAffinePath T X₀ a φ) (hX₀ : IsBackground X₀) : ContDiffOn ℝ ∞ φ (slab T) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : HPlane => φ z - X₀.φ z.2) (slab T) :=
    h.φ.1.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have h2 : ContDiffOn ℝ ∞ (fun z : HPlane => X₀.φ z.2) (slab T) :=
    (hX₀.smooth_φ.comp contDiff_snd).contDiffOn
  exact (h1.add h2).congr fun z _ => by simp

/-- The potential `(lam/2)(1 - |φ|²)` is as smooth as `φ`. -/
theorem contDiffOn_higgsV (lam : ℝ) {φ : HPlane → ℂ} {Ω : Set HPlane} {n : WithTop ℕ∞}
    (hφ : ContDiffOn ℝ n φ Ω) : ContDiffOn ℝ n (higgsV lam φ) Ω :=
  contDiffOn_const.mul (contDiffOn_const.sub ((contDiff_norm_sq ℝ).comp_contDiffOn hφ))

/-! ### Lemma C.2: the equations in DeTurck gauge -/

/-- For `C²` potentials and fields, the `j`-th Ampère law of (CSS) in DeTurck gauge and the `j`-th
heat equation of (CSS-DT) have the same defect. -/
private theorem ampere_sub_eq_heat_sub {a : Pot} {φ : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ 2 (a k) Ω) (hφ : ContDiffOn ℝ 2 φ Ω) {z : HPlane}
    (hz : z ∈ Ω) (j : Fin 2) :
    curv (dtConn a) es (ex j) z - -∑ k, eps j k * (current (dtConn a) φ (ex k) z +
          ∑ l, fderiv ℝ (curv (dtConn a) (ex l) (ex k)) z (ex l)) =
      fderiv ℝ (a j) z es - lap ex (a j) z -
        dtSource a φ (gaussField (spConn a) φ) j z := by
  have hat : ∀ k, ContDiffAt ℝ 2 (a k) z := fun k => (ha k).contDiffAt (hΩ.mem_nhds hz)
  have hd : ∀ k u, DifferentiableAt ℝ (fun y => fderiv ℝ (a k) y u) z := fun k u =>
    (contDiffAt_fderiv_apply (n := 1) (hat k) (by norm_num) u).differentiableAt (by norm_num)
  have hφ1 : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hsdiv : sdiv a =ᶠ[𝓝 z] fun w => ∑ i, fderiv ℝ (a i) w (ex i) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact sdiv_eq_sum_fderiv fun k =>
      ((ha k).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)
  have hE : curv (dtConn a) es (ex j) z =
      fderiv ℝ (a j) z es - ∑ i, fderiv ℝ (fun y => fderiv ℝ (a i) y (ex i)) z (ex j) := by
    rw [curv_apply]
    simp only [dtConn_ex, dtConn_es]
    rw [hsdiv.fderiv_eq, fderiv_fun_sum fun i _ => hd i (ex i)]
    simp
  have hF : ∀ l k u, fderiv ℝ (curv (spConn a) (ex l) (ex k)) z u =
      fderiv ℝ (fun y => fderiv ℝ (a k) y (ex l)) z u -
        fderiv ℝ (fun y => fderiv ℝ (a l) y (ex k)) z u := by
    intro l k u
    rw [curv_spConn_ex, fderiv_fun_sub (hd _ _) (hd _ _), sub_apply]
  have hcur : ∀ k, current (dtConn a) φ (ex k) z = current (spConn a) φ (ex k) z := by
    intro k
    simp [current]
  have hmag : DifferentiableAt ℝ (magField (spConn a)) z := by
    unfold magField
    rw [curv_spConn_ex]
    exact (hd _ _).sub (hd _ _)
  have hG : ∀ u, fderiv ℝ (gaussField (spConn a) φ) z u =
      -(conj (φ z) * covD (spConn a) u φ z).re -
        fderiv ℝ (magField (spConn a)) z u := by
    intro u
    rw [show gaussField (spConn a) φ
        = fun y => (1 - ‖φ y‖ ^ 2) / 2 - magField (spConn a) y from rfl,
      fderiv_fun_sub (differentiableAt_half_one_sub_normSq hφ1) hmag, sub_apply,
      fderiv_half_one_sub_normSq (spConn a) hφ1]
  have hsym : ∀ k u v, fderiv ℝ (fun y => fderiv ℝ (a k) y u) z v =
      fderiv ℝ (fun y => fderiv ℝ (a k) y v) z u := fun k u v =>
    fderiv_apply_comm (hat k) v u
  have hm : ∀ u, fderiv ℝ (magField (spConn a)) z u =
      fderiv ℝ (fun y => fderiv ℝ (a 1) y (ex 0)) z u -
        fderiv ℝ (fun y => fderiv ℝ (a 0) y (ex 1)) z u := fun u => hF 0 1 u
  rw [hE]
  simp only [curv_dtConn_ex, hcur, hF, dtSource, fluxK, moment, hG, hm, lap, Fin.sum_univ_two]
  fin_cases j <;> simp [eps]
  · rw [hsym 1 (ex 1) (ex 0)]
    ring
  · rw [hsym 0 (ex 0) (ex 1)]
    ring

/-- Lemma C.2, (C.2): in DeTurck gauge, (CSS) is the system (CSS-DT). -/
theorem css_deturck_iff {lam : ℝ} {a : Pot} {φ : HPlane → ℂ} {Ω : Set HPlane} (hΩ : IsOpen Ω)
    (ha : ∀ k, ContDiffOn ℝ 2 (a k) Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    (∀ z ∈ Ω, SolvesCSS lam (dtConn a) φ z) ↔ ∀ z ∈ Ω, SolvesCSSDT lam a φ z := by
  have hS : ∀ z, Complex.I * covD (dtConn a) es φ z + covLap (dtConn a) ex φ z +
      ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * φ z = schrOp a (higgsV lam φ) φ z := by
    intro z
    rw [schrOp_eq_dtConn, covLap_dtConn_ex]
    rfl
  refine forall₂_congr fun z hz => ⟨fun h => ⟨?_, fun j => ?_⟩, fun h => ⟨?_, fun j => ?_⟩⟩
  · rw [← hS]
    exact h.schrodinger
  · have h1 := ampere_sub_eq_heat_sub hΩ ha hφ hz j
    rw [h.ampere j, sub_self] at h1
    exact sub_eq_zero.1 h1.symm
  · rw [hS]
    exact h.schrodinger
  · have h1 := ampere_sub_eq_heat_sub hΩ ha hφ hz j
    rw [h.heat j, sub_self] at h1
    exact sub_eq_zero.1 h1

/-! ### The difference of the fluxes -/

/-- The structure `(φ - χ) · 𝐃_a φ + χ · (𝐃_a φ - 𝐃_b χ)` of the sources in (C.28), (C.29). -/
theorem fluxK_sub (a b : Pot) (φ χ : HPlane → ℂ) (j : Fin 2) (z : HPlane) :
    fluxK a φ j z - fluxK b χ j z =
      -(∑ k, eps j k * (conj (φ z - χ z) * covD (spConn a) (ex k) φ z +
          conj (χ z) * (covD (spConn a) (ex k) φ z - covD (spConn b) (ex k) χ z)).im) +
        (conj (φ z - χ z) * covD (spConn a) (ex j) φ z +
          conj (χ z) * (covD (spConn a) (ex j) φ z - covD (spConn b) (ex j) χ z)).re := by
  have h : ∀ x y u v : ℂ, conj (x - y) * u + conj y * (u - v) = conj x * u - conj y * v := by
    intro x y u v
    rw [map_sub]
    ring
  simp only [h]
  simp only [fluxK, current, moment, Complex.sub_im, Complex.sub_re, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-! ### Derivatives of the charge density and of the electric field -/

/-- The two ways to differentiate a product `conj(𝐃_L φ) 𝐃_M φ`. -/
private noncomputable def splitStep {R : Type*} [Semiring R] (j : Fin 2)
    (c : List (Fin 2) × List (Fin 2) →₀ R) : List (Fin 2) × List (Fin 2) →₀ R :=
  c.sum fun p w => Finsupp.single (j :: p.1, p.2) w + Finsupp.single (p.1, j :: p.2) w

/-- The value of a formal combination of the products `conj(𝐃_L φ) 𝐃_M φ`. -/
private noncomputable def splitVal {R : Type*} [Semiring R] (f : R →+* ℂ) (a : Pot)
    (φ : HPlane → ℂ) (c : List (Fin 2) × List (Fin 2) →₀ R) (z : HPlane) : ℂ :=
  c.sum fun p w => f w * (conj (iterCovD (spConn a) ex p.1 φ z) * iterCovD (spConn a) ex p.2 φ z)

private theorem splitStep_length {R : Type*} [Semiring R] (j : Fin 2)
    (c : List (Fin 2) × List (Fin 2) →₀ R) {n : ℕ}
    (hc : ∀ p ∈ c.support, p.1.length + p.2.length = n) :
    ∀ p ∈ (splitStep j c).support, p.1.length + p.2.length = n + 1 := by
  classical
  intro q hq
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hq)
  have := hc p hp
  rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h <;>
  · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
    simp only [List.length_cons]
    omega

private theorem fderiv_splitVal {R : Type*} [Semiring R] (f : R →+* ℂ) {a : Pot} {φ : HPlane → ℂ}
    {Ω : Set HPlane} (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) {z : HPlane} (hz : z ∈ Ω) (j : Fin 2)
    (c : List (Fin 2) × List (Fin 2) →₀ R) :
    fderiv ℝ (splitVal f a φ c) z (ex j) = splitVal f a φ (splitStep j c) z := by
  have hU : ∀ L, DifferentiableAt ℝ (iterCovD (spConn a) ex L φ) z := fun L =>
    ((contDiffOn_iterCovD hΩ (contDiffOn_spConn ha) hφ ex L).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hP : ∀ p : List (Fin 2) × List (Fin 2), DifferentiableAt ℝ
      (fun y => conj (iterCovD (spConn a) ex p.1 φ y) * iterCovD (spConn a) ex p.2 φ y) z :=
    fun p => differentiableAt_conj_mul (hU _) (hU _)
  have h1 : splitVal f a φ c = fun y => ∑ p ∈ c.support, f (c p) *
      (conj (iterCovD (spConn a) ex p.1 φ y) * iterCovD (spConn a) ex p.2 φ y) := rfl
  have h2 : splitVal f a φ (splitStep j c) z = ∑ p ∈ c.support,
      (f (c p) * (conj (iterCovD (spConn a) ex (j :: p.1) φ z) * iterCovD (spConn a) ex p.2 φ z) +
        f (c p) * (conj (iterCovD (spConn a) ex p.1 φ z) *
          iterCovD (spConn a) ex (j :: p.2) φ z)) := by
    unfold splitVal splitStep
    rw [Finsupp.sum_sum_index (fun p => by simp) (fun p x y => by rw [map_add, add_mul])]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only
    rw [Finsupp.sum_add_index' (fun p => by simp) (fun p x y => by rw [map_add, add_mul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  rw [h1, h2, fderiv_fun_sum fun p _ => (hP p).const_mul _, sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fderiv_const_mul (hP p), smul_apply, smul_eq_mul,
    covD_product_rule (A := spConn a) (hU _) (hU _), mul_add]
  rfl

/-- The derivatives of the charge density which occur in the fields: `∂_K |φ|²` is the sum of
`conj(𝐃_L φ) 𝐃_M φ` over the ways to split `K` into two subwords `L`, `M`. -/
theorem iterate_charge_deriv (K : List (Fin 2)) :
    ∃ c : List (Fin 2) × List (Fin 2) →₀ ℕ, (∀ p ∈ c.support, p.1.length + p.2.length = K.length) ∧
    ∀ (Ω : Set HPlane) (a : Pot) (φ : HPlane → ℂ), IsOpen Ω → (∀ k, ContDiffOn ℝ ∞ (a k) Ω) →
      ContDiffOn ℝ ∞ φ Ω → ∀ z ∈ Ω, ((iterD ex K (fun w => ‖φ w‖ ^ 2) z : ℝ) : ℂ) =
        c.sum fun p m => (m : ℂ) *
          (conj (iterCovD (spConn a) ex p.1 φ z) * iterCovD (spConn a) ex p.2 φ z) := by
  induction K with
  | nil =>
    refine ⟨Finsupp.single ([], []) 1, fun p hp => ?_, fun Ω a φ _ _ _ z _ => ?_⟩
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
      rfl
    · rw [Finsupp.sum_single_index (by simp)]
      simp only [iterD_nil, iterCovD_nil, Nat.cast_one, one_mul, Complex.conj_mul']
      norm_cast
  | cons j K ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨splitStep j c, splitStep_length j c hc, fun Ω a φ hΩ ha hφ z hz => ?_⟩
    have hsm : ContDiffOn ℝ ∞ (fun w => ‖φ w‖ ^ 2) Ω := (contDiff_norm_sq ℝ).comp_contDiffOn hφ
    change _ = splitVal (Nat.castRingHom ℂ) a φ (splitStep j c) z
    rw [← fderiv_splitVal _ hΩ ha hφ hz]
    refine (iterD_ofReal hΩ hsm ex (j :: K) hz).symm.trans ?_
    rw [iterD_cons]
    have he : EqOn (iterD ex K fun w => ((‖φ w‖ ^ 2 : ℝ) : ℂ))
        (splitVal (Nat.castRingHom ℂ) a φ c) Ω := fun w hw => by
      rw [iterD_ofReal hΩ hsm ex K hw]
      exact h Ω a φ hΩ ha hφ w hw
    exact DFunLike.congr_fun (he.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq (ex j)

/-- The derivatives of the electric field: `∂_K (φ · 𝐃φ)` is a combination of the products
`conj(𝐃_L φ) 𝐃_M φ` with `|L| + |M| = |K| + 1`. -/
theorem iterate_flux_deriv (K : List (Fin 2)) (j : Fin 2) :
    ∃ c : List (Fin 2) × List (Fin 2) →₀ ℂ,
      (∀ p ∈ c.support, p.1.length + p.2.length = K.length + 1) ∧
      ∀ (Ω : Set HPlane) (a : Pot) (φ : HPlane → ℂ), IsOpen Ω → (∀ k, ContDiffOn ℝ ∞ (a k) Ω) →
        ContDiffOn ℝ ∞ φ Ω → ∀ z ∈ Ω, ((iterD ex K (fluxK a φ j) z : ℝ) : ℂ) =
          c.sum fun p w =>
            w * (conj (iterCovD (spConn a) ex p.1 φ z) * iterCovD (spConn a) ex p.2 φ z) := by
  induction K with
  | nil =>
    let im : Fin 2 → (List (Fin 2) × List (Fin 2) →₀ ℂ) := fun k =>
      Finsupp.single ([], [k]) (-Complex.I / 2) + Finsupp.single ([k], []) (Complex.I / 2)
    let re : List (Fin 2) × List (Fin 2) →₀ ℂ :=
      Finsupp.single ([], [j]) (1 / 2) + Finsupp.single ([j], []) (1 / 2)
    refine ⟨re - ((eps j 0 : ℂ) • im 0 + (eps j 1 : ℂ) • im 1), ?_,
      fun Ω a φ _ _ _ z _ => ?_⟩
    · have hsub : ∀ c : List (Fin 2) × List (Fin 2) →₀ ℂ,
          c ∈ Finsupp.supported ℂ ℂ {p | p.1.length + p.2.length = 1} →
          ∀ p ∈ c.support, p.1.length + p.2.length = ([] : List (Fin 2)).length + 1 :=
        fun c hc p hp => (Finsupp.mem_supported ℂ c).1 hc hp
      have hs : ∀ (p : List (Fin 2) × List (Fin 2)) (w : ℂ), p.1.length + p.2.length = 1 →
          Finsupp.single p w ∈ Finsupp.supported ℂ ℂ {p | p.1.length + p.2.length = 1} :=
        fun p w hp => Finsupp.single_mem_supported ℂ w hp
      refine hsub _ (sub_mem (add_mem (hs _ _ rfl) (hs _ _ rfl)) (add_mem ?_ ?_)) <;>
        exact Submodule.smul_mem _ _ (add_mem (hs _ _ rfl) (hs _ _ rfl))
    · have key : ∀ c : List (Fin 2) × List (Fin 2) →₀ ℂ,
          (c.sum fun p w => w *
            (conj (iterCovD (spConn a) ex p.1 φ z) * iterCovD (spConn a) ex p.2 φ z)) =
          Finsupp.linearCombination ℂ (fun p : List (Fin 2) × List (Fin 2) =>
            conj (iterCovD (spConn a) ex p.1 φ z) * iterCovD (spConn a) ex p.2 φ z) c := by
        intro c
        rw [Finsupp.linearCombination_apply]
        rfl
      rw [key]
      simp only [re, im, map_sub, map_add, map_smul, Finsupp.linearCombination_single,
        smul_eq_mul, iterCovD_nil, iterCovD_cons, iterD_nil, fluxK, current, moment,
        Fin.sum_univ_two]
      have h1 : ∀ u v : ℂ, conj v * u = conj (conj u * v) := by
        intro u v
        rw [map_mul, Complex.conj_conj, mul_comm]
      have him : ∀ w : ℂ, -Complex.I / 2 * w + Complex.I / 2 * conj w = (w.im : ℂ) := by
        intro w
        rw [Complex.im_eq_sub_conj]
        field_simp
        linear_combination (conj w - w) * Complex.I_sq
      have hre : ∀ w : ℂ, 1 / 2 * w + 1 / 2 * conj w = (w.re : ℂ) := by
        intro w
        rw [Complex.re_eq_add_conj]
        ring
      rw [h1 (φ z), h1 (φ z), h1 (φ z), him, him, hre]
      push_cast
      ring
  | cons i K ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨splitStep i c, splitStep_length i c hc, fun Ω a φ hΩ ha hφ z hz => ?_⟩
    have hdφ : ∀ k, ContDiffOn ℝ ∞ (covD (spConn a) (ex k) φ) Ω := fun k =>
      contDiffOn_covD hΩ (contDiffOn_spConn ha) hφ (ex k)
    have hsm : ContDiffOn ℝ ∞ (fluxK a φ j) Ω := by
      have hm : ∀ k, ContDiffOn ℝ ∞ (fun w => conj (φ w) * covD (spConn a) (ex k) φ w) Ω :=
        fun k => (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hφ).mul (hdφ k)
      exact (ContDiffOn.sum fun k _ => contDiffOn_const.mul
        (Complex.imCLM.contDiff.comp_contDiffOn (hm k))).neg.add
        (Complex.reCLM.contDiff.comp_contDiffOn (hm j))
    change _ = splitVal (RingHom.id ℂ) a φ (splitStep i c) z
    rw [← fderiv_splitVal _ hΩ ha hφ hz]
    refine (iterD_ofReal hΩ hsm ex (i :: K) hz).symm.trans ?_
    rw [iterD_cons]
    have he : EqOn (iterD ex K fun w => ((fluxK a φ j w : ℝ) : ℂ))
        (splitVal (RingHom.id ℂ) a φ c) Ω := fun w hw => by
      rw [iterD_ofReal hΩ hsm ex K hw]
      exact h Ω a φ hΩ ha hφ w hw
    exact DFunLike.congr_fun (he.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq (ex i)

end Magnetic
