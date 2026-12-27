module

public import css_gwp.Energy.Defs
public import css_gwp.Energy.Fields.Slab
import css_gwp.Energy.Fields.Difference
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Paradifferential.SolutionFields
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Strichartz.Energy.Paths
import css_gwp.Picard.Path.Basic
import css_gwp.Picard.ExistsIterate.Basic
import css_gwp.Picard.ScalarBounds.Energy
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Section 9: the fields `𝐃_J φ(s)` of a smooth solution of (dP-CSS)

* `IsSmoothDP.covPath_eqOn` (in `css_gwp.Energy.Fields.Slab`): on the open slab `covPath` is the
  iterated covariant derivative in time × space.
* `IsSmoothDP.hinfPath_covPath`: `𝐃_J φ(s) ∈ C^∞([0, T]; H^∞)` for `J ≠ []`, in any gauge.
* `hessian_paraOp`: the covariant Schrödinger operator applied to the covariant Hessian.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.AffineBounds

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- `covPath` is `covP` for the spatial potential at heat-time `s`, also at `t = 0, T`. -/
private theorem covPath_eq_covP (J : List (Fin 2)) :
    covPath A φ s J = covP (paraPot A s) (fun w => φ (s, w)) J := by
  funext ⟨t, x⟩
  have ha : A.slice t s = conn ((paraPot A s).at t) := by
    funext y
    refine ContinuousLinearMap.coe_injective ((PiLp.basisFun 2 ℝ (Fin 2)).ext fun k => ?_)
    have hk : (PiLp.basisFun 2 ℝ (Fin 2)) k = e k := by
      rw [PiLp.basisFun_apply]
      rfl
    rw [hk]
    exact (conn_apply_basis ((paraPot A s).at t) y k).symm
  change iterCovD (A.slice t s) e J (dslice φ t s) x = _
  rw [ha]
  exact congrFun (iterCovD_slice_covP (paraPot A s) (fun w => φ (s, w)) t J) x

/-- For `s ∈ [0, S]` and `J ≠ []`, `𝐃_J φ(s) ∈ C^∞([0, T]; H^∞)`, in any gauge. -/
theorem IsSmoothDP.hinfPath_covPath (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) {J : List (Fin 2)} (hJ : J ≠ []) : HinfPath T (covPath A φ s J) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  obtain ⟨J', j, rfl⟩ : ∃ J' j, J = J' ++ [j] :=
    ⟨J.dropLast, J.getLast hJ, (List.dropLast_append_getLast hJ).symm⟩
  set a : Pot := paraPot A s with ha
  set u : HPlane → ℂ := fun w => φ (s, w) with hu
  have happ : ∀ K : List (Fin 2), covP a u (K ++ [j]) = covP a (covP a u [j]) K := by
    intro K
    induction K with
    | nil => rfl
    | cons k K ih => simp only [List.cons_append, covP, ih]
  rw [covPath_eq_covP, ← ha, ← hu, happ]
  refine hinfPath_covP hT (h.cbPath_paraPot hT hS hs) ?_ J'
  -- the first derivative
  have hfields := (h.isSmoothSolution_zero hT hS).fields_of_solution hT
  set u0 : HPlane → ℂ := fun w => φ (0, w) with hu0
  have hu0b : CbPath T u0 := hfields.2.1
  set δ : HPlane → ℂ := fun w => u w - u0 w with hδ
  have hδP : HinfPath T δ := (h.hinfBox_sub_zero hT hS).slice_s hT hS hs
  have hα : HinfPath T fun w => connX A j (s, w) - connX A j (0, w) :=
    (h.hinfBox_connX_sub_zero hT hS j).slice_s hT hS hs
  have h1 : HinfPath T fun z : HPlane => covD (sliceA (A.atS 0) z.1) (e j) (sl u0 z.1) z.2 :=
    hfields.2.2.2.2.1 j
  have h2 := HinfPath.cb_mul hu0b (hα.clm (Complex.I • Complex.ofRealCLM))
  have h3 : HinfPath T (covP a δ [j]) :=
    hinfPath_covP hT (h.cbPath_paraPot hT hS hs) hδP [j]
  refine ((h1.sub h2).add h3).congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hu0d : DifferentiableAt ℝ (fun y => u0 (t, y)) x :=
    (contDiff_slice_closed hu0b.1 ht).differentiable (by simp) x
  have hδd : DifferentiableAt ℝ (fun y => δ (t, y)) x :=
    (contDiff_slice_closed hδP.1 ht).differentiable (by simp) x
  have hsum : sderiv j u (t, x) = sderiv j u0 (t, x) + sderiv j δ (t, x) := by
    have e1 : (fun y => u (t, y)) = fun y => u0 (t, y) + δ (t, y) := by
      funext y
      simp only [hδ]
      ring
    simp only [sderiv]
    rw [e1, fderiv_fun_add hu0d hδd]
    rfl
  have e0 : covD (sliceA (A.atS 0) t) (e j) (sl u0 t) x =
      sderiv j u0 (t, x) - Complex.I * (connX A j (0, (t, x)) : ℂ) * u0 (t, x) := rfl
  change sderiv j u (t, x) - Complex.I * (connX A j (s, (t, x)) : ℂ) * u (t, x) =
    covD (sliceA (A.atS 0) t) (e j) (sl u0 t) x
      - u0 (t, x) * (Complex.I * ((connX A j (s, (t, x)) - connX A j (0, (t, x)) : ℝ) : ℂ))
      + (sderiv j δ (t, x) - Complex.I * (connX A j (s, (t, x)) : ℂ) * δ (t, x))
  rw [e0, hsum, Complex.ofReal_sub]
  simp only [hδ]
  ring

/-- The operator of (Paralin), applied to `𝐃_a𝐃_b φ(s)` and multiplied by `s`, is the left side of
the covariant Schrödinger equation (5.1) for the covariant Hessian `(s𝐃^{(2)})φ`. -/
theorem hessian_paraOp {lam T S s t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}
    (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Ioo 0 S) (ht : t ∈ Ioo 0 T) (a b : Fin 2)
    (x : Plane) :
    (s : ℂ) * paraOp (A.atS s) (covPath A φ s [a, b]) (t, x) =
      Complex.I * covD A dt (fun w => (w.1 : ℂ) * covD A (dx a) (covD A (dx b) φ) w)
          (s, (t, x)) +
        covLap A dx (fun w => (w.1 : ℂ) * covD A (dx a) (covD A (dx b) φ) w) (s, (t, x)) := by
  have hsI := Ioo_subset_Icc_self hs
  have hO := isOpen_dbox T S
  have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hA : ContDiffOn ℝ ∞ A (dbox T S) := h.smooth_A.mono (dbox_subset_closed T S)
  have hφ : ContDiffOn ℝ ∞ φ (dbox T S) := h.smooth_φ.mono (dbox_subset_closed T S)
  have hmem : ∀ y ∈ slab T, ((s, y) : DSpace) ∈ dbox T S := fun y hy => ⟨hs, hy⟩
  -- derivatives along `t` and `x` are computed at fixed heat-time
  have hslice : ∀ (F : DSpace → ℂ), ContDiffOn ℝ ∞ F (dbox T S) → ∀ (v : HPlane) (V : DSpace),
      (0, v) = V → ∀ y ∈ slab T,
        covD (A.atS s) v (fun y' => F (s, y')) y = covD A V F (s, y) := by
    intro F hF v V hV y hy
    subst hV
    have hd : DifferentiableAt ℝ F (s, y) :=
      (hF.contDiffAt (hO.mem_nhds (hmem y hy))).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun y' => F (s, y'))
        ((fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ HPlane)) y :=
      hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
    rw [covD_apply, covD_apply, h1.fderiv]
    rfl
  have hFb := contDiffOn_covD hO hA hφ (dx b)
  set g : DSpace → ℂ := covD A (dx a) (covD A (dx b) φ) with hg
  have hgs : ContDiffOn ℝ ∞ g (dbox T S) := contDiffOn_covD hO hA hFb (dx a)
  set Φ : DSpace → ℂ := fun w => (w.1 : ℂ) * g w with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ (dbox T S) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul hgs
  -- `covPath` is the slice of `g`
  have hu : EqOn (covPath A φ s [a, b]) (fun y => g (s, y)) (slab T) := by
    intro y hy
    rw [h.covPath_eqOn hsI [a, b] hy]
    have h1 : EqOn (covD (A.atS s) (ex b) fun w => φ (s, w))
        (fun y' => covD A (dx b) φ (s, y')) (slab T) :=
      fun y' hy' => hslice φ hφ (ex b) (dx b) rfl y' hy'
    change covD (A.atS s) (ex a) (covD (A.atS s) (ex b) fun w => φ (s, w)) y = g (s, y)
    rw [covD_congr_of_eventuallyEq (h1.eventuallyEq_of_mem (hslab.mem_nhds hy))]
    exact hslice _ hFb (ex a) (dx a) rfl y hy
  -- the right side is the operator applied to `s` times the slice of `g`
  have hΦu : EqOn (fun y => Φ (s, y)) (fun y => (s : ℂ) * covPath A φ s [a, b] y) (slab T) :=
    fun y hy => by
      change (s : ℂ) * g (s, y) = (s : ℂ) * covPath A φ s [a, b] y
      rw [hu hy]
  have hBs : ContDiffOn ℝ ∞ (A.atS s) (slab T) := by
    have hin : ContDiffOn ℝ ∞ (fun w : HPlane => ((s, w) : DSpace)) (slab T) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    exact (hA.comp hin hmem).clm_comp contDiffOn_const
  have hus : ContDiffOn ℝ ∞ (covPath A φ s [a, b]) (slab T) := by
    refine ContDiffOn.congr ?_ hu
    exact hgs.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmem
  have hud : ∀ y ∈ slab T, DifferentiableAt ℝ (covPath A φ s [a, b]) y := fun y hy =>
    (hus.contDiffAt (hslab.mem_nhds hy)).differentiableAt (by simp)
  have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  -- first derivatives of `Φ`
  have h1 : ∀ (v : HPlane) (V : DSpace), (0, v) = V → ∀ y ∈ slab T,
      covD A V Φ (s, y) = (s : ℂ) * covD (A.atS s) v (covPath A φ s [a, b]) y := by
    intro v V hV y hy
    rw [← hslice Φ hΦs v V hV y hy,
      covD_congr_of_eventuallyEq (hΦu.eventuallyEq_of_mem (hslab.mem_nhds hy)),
      covD_const_mul (s : ℂ) (hud y hy)]
  -- second derivatives
  have h2 : ∀ j : Fin 2, covD A (dx j) (covD A (dx j) Φ) (s, (t, x)) =
      (s : ℂ) * covD (A.atS s) (ex j) (covD (A.atS s) (ex j) (covPath A φ s [a, b])) (t, x) := by
    intro j
    have h3 : EqOn (fun y => covD A (dx j) Φ (s, y))
        (fun y => (s : ℂ) * covD (A.atS s) (ex j) (covPath A φ s [a, b]) y) (slab T) :=
      fun y hy => h1 (ex j) (dx j) rfl y hy
    have hd : DifferentiableAt ℝ (covD (A.atS s) (ex j) (covPath A φ s [a, b])) (t, x) :=
      ((contDiffOn_covD hslab hBs hus (ex j)).contDiffAt (hslab.mem_nhds hw)).differentiableAt
        (by simp)
    rw [← hslice _ (contDiffOn_covD hO hA hΦs (dx j)) (ex j) (dx j) rfl (t, x) hw,
      covD_congr_of_eventuallyEq (h3.eventuallyEq_of_mem (hslab.mem_nhds hw)),
      covD_const_mul (s : ℂ) hd]
  have h4 : covLap A dx Φ (s, (t, x)) =
      (s : ℂ) * covLap (A.atS s) ex (covPath A φ s [a, b]) (t, x) := by
    simp only [covLap, Finset.mul_sum, h2]
  rw [h1 es dt rfl (t, x) hw, h4, paraOp]
  ring

end Magnetic
