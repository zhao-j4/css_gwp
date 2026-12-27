module

public import css_gwp.Difference.Defs
public import css_gwp.Magnetic.Covariant.Iterated
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Section 10: the transport equations at `s = S`

In caloric-temporal gauge `A_t(S) = 0`, so at `s = S` the definition of the electric field reads
`∂_tA_k = F_{tk}` and the definition of the Schrödinger tension field reads
`CSS = i∂_tφ + 𝐃^j𝐃_jφ + (lam/2)(1 - |φ|²)φ`.

## Main statements

* `conn_transport`: (10.10) (`eq:transport-sbar2`).
* `scalar_transport`: (10.11) (`eq:transport-sbar`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The restriction to heat-time `s` of a field which is smooth on the closed box is smooth on
the slab `(0, T) × ℝ²`. -/
private theorem contDiffOn_atS_slab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S s : ℝ}
    {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (hs : s ∈ Icc 0 S) :
    ContDiffOn ℝ ∞ (fun w : HPlane => f (s, w)) (slab T) :=
  hf.comp (contDiff_prodMk_right s).contDiffOn
    fun _ hw => ⟨hs, Ioo_subset_Icc_self hw.1, hw.2⟩

/-- The time derivative of a field which is smooth on the closed box, at an interior time. -/
private theorem hasDerivAt_atS {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S s t : ℝ}
    {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T)
    (x : Plane) :
    HasDerivAt (fun r => f (s, (r, x))) (fderiv ℝ (fun w : HPlane => f (s, w)) (t, x) es) t := by
  have h1 : DifferentiableAt ℝ (fun w : HPlane => f (s, w)) (t, x) :=
    ((contDiffOn_atS_slab hf hs).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun r : ℝ => ((r, x) : HPlane)) es t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h1.hasFDerivAt.comp_hasDerivAt t h2

/-- At `s = S` in temporal gauge, `∂_tA_k = F_{tk}`. -/
private theorem hasDerivAt_pot_end {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hS : 0 < S)
    (hA : IsCaloricTemporal T S A) (ht : t ∈ Ioo 0 T) (k : Fin 2) (x : Plane) :
    HasDerivAt (fun r => A.pot r S k x) (A.elec t S k x) t := by
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have hk : ContDiffOn ℝ ∞ (fun z => A z (dx k)) (dboxClosed T S) :=
    h.smooth_A.clm_apply contDiffOn_const
  have h1 := hasDerivAt_atS hk hSI ht x
  have h0 : fderiv ℝ (fun w : HPlane => A.atS S w es) (t, x) = 0 := by
    have hev : (fun w : HPlane => A.atS S w es) =ᶠ[𝓝 (t, x)] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show ((t, x) : HPlane) ∈ Ioo 0 T ×ˢ univ from ⟨ht, mem_univ x⟩)] with w hw
      exact hA.temporal w.1 (Ioo_subset_Icc_self hw.1) w.2
    rw [hev.fderiv_eq, fderiv_const_apply]
  have e : A.elec t S k x = fderiv ℝ (fun w : HPlane => A (S, w) (dx k)) (t, x) es := by
    have e1 : (fun y : HPlane => A.atS S y (ex k)) = fun w => A (S, w) (dx k) := rfl
    simp only [DConn.elec, curv, h0, e1, zero_apply, sub_zero]
  rw [e]
  exact h1

/-- **Lemma 10.5, (10.10)** (`eq:transport-sbar2`), the transport equation for `δA_x` at
`s = S`. -/
theorem conn_transport {lam T S t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hS : 0 < S) (hA : IsCaloricTemporal T S A) (hA' : IsCaloricTemporal T S A')
    (ht : t ∈ Ioo 0 T) (k : Fin 2) (x : Plane) :
    HasDerivAt (fun r => A.pot r S k x - A'.pot r S k x)
      (A.elec t S k x - A'.elec t S k x) t :=
  (hasDerivAt_pot_end h hS hA ht k x).sub (hasDerivAt_pot_end h' hS hA' ht k x)

/-- At `s = S` in temporal gauge,
`∂_tφ = i(𝐃^j𝐃_jφ + (lam/2)(1 - |φ|²)φ - CSS)`. -/
private theorem hasDerivAt_scalar_end {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hS : 0 < S)
    (hA : IsCaloricTemporal T S A) (ht : t ∈ Ioo 0 T) (x : Plane) :
    HasDerivAt (fun r => dslice φ r S x)
      (Complex.I * (∑ j, covPath A φ S [j, j] (t, x) +
        (lam / 2 : ℂ) * (((1 - ‖dslice φ t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ t S x) -
        schrSlice lam A φ t S x)) t := by
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have h1 := hasDerivAt_atS h.smooth_φ hSI ht x
  have hAs : ContDiffOn ℝ ∞ (A.atS S) (slab T) :=
    (contDiffOn_atS_slab h.smooth_A hSI).clm_comp contDiffOn_const
  have hus : ContDiffOn ℝ ∞ (fun w : HPlane => φ (S, w)) (slab T) :=
    contDiffOn_atS_slab h.smooth_φ hSI
  have hcov : ∀ j : Fin 2, covPath A φ S [j, j] (t, x) =
      covD (A.atS S) (ex j) (covD (A.atS S) (ex j) fun w => φ (S, w)) (t, x) := fun j =>
    (iterCovD_slice hAs hus ht [j, j] x).symm
  have h0 : A.atS S (t, x) es = 0 := hA.temporal t (Ioo_subset_Icc_self ht) x
  have e : Complex.I * (∑ j, covPath A φ S [j, j] (t, x) +
      (lam / 2 : ℂ) * (((1 - ‖dslice φ t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ t S x) -
      schrSlice lam A φ t S x) =
      fderiv ℝ (fun w : HPlane => φ (S, w)) (t, x) es := by
    have hd : covD (A.atS S) es (fun w => φ (S, w)) (t, x) =
        fderiv ℝ (fun w : HPlane => φ (S, w)) (t, x) es := by
      simp only [covD, h0, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    simp only [schrSlice, schrTension, covLap, hcov, hd, dslice]
    push_cast
    linear_combination -(fderiv ℝ (fun w : HPlane => φ (S, w)) (t, x) es) * Complex.I_mul_I
  rw [e]
  exact h1

/-- **Lemma 10.5, (10.11)** (`eq:transport-sbar`), the transport equation for `δφ` at `s = S`. -/
theorem scalar_transport {lam T S t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hS : 0 < S) (hA : IsCaloricTemporal T S A) (hA' : IsCaloricTemporal T S A')
    (ht : t ∈ Ioo 0 T) (x : Plane) :
    HasDerivAt (fun r => dslice φ r S x - dslice φ' r S x)
      (Complex.I * (∑ j, covDiff A A' φ φ' S [j, j] (t, x) +
        (lam / 2 : ℂ) * (((1 - ‖dslice φ t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ t S x -
          ((1 - ‖dslice φ' t S x‖ ^ 2 : ℝ) : ℂ) * dslice φ' t S x) -
        (schrSlice lam A φ t S x - schrSlice lam A' φ' t S x))) t := by
  refine ((hasDerivAt_scalar_end h hS hA ht x).sub
    (hasDerivAt_scalar_end h' hS hA' ht x)).congr_deriv ?_
  simp only [covDiff, Finset.sum_sub_distrib]
  ring

end Magnetic
