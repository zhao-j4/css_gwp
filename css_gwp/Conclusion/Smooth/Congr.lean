module

public import css_gwp.Conservation.Defs
import css_gwp.Picard.Path.Basic

/-!
# Section 11: changing the connection of a smooth solution

A smooth solution of (CSS) on `[0, T] × ℝ²` remains one if its connection is replaced by one which
agrees with it on the closed slab.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The equations (CSS) at a point only depend on the connection near that point. -/
private theorem solvesCSS_congr_conn {lam : ℝ} {A B : HConn} {φ : HPlane → ℂ} {z : HPlane}
    (hAB : B =ᶠ[𝓝 z] A) (h : SolvesCSS lam A φ z) : SolvesCSS lam B φ z := by
  have hcov : ∀ v : HPlane, covD B v φ =ᶠ[𝓝 z] covD A v φ := fun v => by
    filter_upwards [hAB] with w hw
    simp only [covD, hw]
  have hcurv : ∀ v w : HPlane, curv B v w =ᶠ[𝓝 z] curv A v w := fun v w => by
    filter_upwards [hAB.eventuallyEq_nhds] with y hy
    have hc : ∀ u : HPlane, (fun x => B x u) =ᶠ[𝓝 y] fun x => A x u := fun u => by
      filter_upwards [hy] with x hx
      rw [hx]
    simp only [curv, (hc w).fderiv_eq, (hc v).fderiv_eq]
  have hcov0 : ∀ v : HPlane, covD B v φ z = covD A v φ z := fun v => (hcov v).eq_of_nhds
  have hlap : covLap B ex φ z = covLap A ex φ z := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : fderiv ℝ (covD B (ex j) φ) z = fderiv ℝ (covD A (ex j) φ) z :=
      (hcov (ex j)).fderiv_eq
    have h2 := (hcov (ex j)).eq_of_nhds
    change fderiv ℝ (covD B (ex j) φ) z (ex j) - Complex.I * (B z (ex j) : ℂ) *
      covD B (ex j) φ z = fderiv ℝ (covD A (ex j) φ) z (ex j) - Complex.I * (A z (ex j) : ℂ) *
      covD A (ex j) φ z
    rw [h1, h2, hAB.eq_of_nhds]
  refine ⟨?_, fun j => ?_⟩
  · rw [hcov0, hlap]
    exact h.schrodinger
  · have hcur : ∀ k, current B φ (ex k) z = current A φ (ex k) z := fun k => by
      unfold current
      rw [hcov0]
    have hd : ∀ k l, fderiv ℝ (curv B (ex l) (ex k)) z = fderiv ℝ (curv A (ex l) (ex k)) z :=
      fun k l => (hcurv _ _).fderiv_eq
    rw [(hcurv es (ex j)).eq_of_nhds]
    simp only [hcur, hd]
    exact h.ampere j

/-- A smooth solution of (CSS) remains one if the connection is replaced by one which agrees with it
on `[0, T] × ℝ²`. -/
theorem IsSmoothSolution.congr_conn {lam T : ℝ} {A B : HConn} {φ : HPlane → ℂ}
    {X : ℝ → FEConfig} (h : IsSmoothSolution lam T A φ X)
    (hB : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), B z = A z) : IsSmoothSolution lam T B φ X := by
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hev : ∀ z ∈ slab T, B =ᶠ[𝓝 z] A := fun z hz => by
    filter_upwards [(isOpen_slab_path T).mem_nhds hz] with w hw using hB w (hsub hw)
  have hsl : ∀ t ∈ Icc 0 T, sliceA B t = sliceA A t := fun t ht => by
    funext x
    unfold sliceA
    rw [hB (t, x) ⟨ht, mem_univ x⟩]
  refine
    { smooth_A := h.smooth_A.congr hB
      smooth_φ := h.smooth_φ
      eq := fun z hz => solvesCSS_congr_conn (hev z hz) (h.eq z hz)
      slice_a := fun t ht k => ?_
      slice_φ := h.slice_φ
      smooth_slice := h.smooth_slice
      energy := fun N => ?_
      continuous := h.continuous
      potential_t := fun J => ?_
      potential_x := fun j k J => ?_ }
  · rw [h.slice_a t ht k]
    funext x
    rw [hB (t, x) ⟨ht, mem_univ x⟩]
  · obtain ⟨M, hM, hb⟩ := h.energy N
    exact ⟨M, hM, fun t ht => by rw [hsl t ht]; exact hb t ht⟩
  · obtain ⟨M, hM, hb⟩ := h.potential_t J
    refine ⟨M, hM, fun t ht => ?_⟩
    have heq : (fun x : Plane => iterD etx J (fun z => B z es) (t, x)) =
        fun x => iterD etx J (fun z => A z es) (t, x) := by
      funext x
      refine iterD_congr (isOpen_slab_path T) (fun w hw => ?_) J ⟨ht, mem_univ x⟩
      rw [hB w (hsub hw)]
    rw [heq]
    exact hb t ht
  · obtain ⟨M, hM, hb⟩ := h.potential_x j k J
    refine ⟨M, hM, fun t ht => ?_⟩
    have heq : (fun x : Plane =>
        iterD etx J (fun z => fderiv ℝ (fun w => B w (ex k)) z (ex j)) (t, x)) =
        fun x => iterD etx J (fun z => fderiv ℝ (fun w => A w (ex k)) z (ex j)) (t, x) := by
      funext x
      refine iterD_congr (isOpen_slab_path T) (fun w hw => ?_) J ⟨ht, mem_univ x⟩
      have h1 : (fun y => B y (ex k)) =ᶠ[𝓝 w] fun y => A y (ex k) := by
        filter_upwards [hev w hw] with y hy
        rw [hy]
      rw [h1.fderiv_eq]
    rw [heq]
    exact hb t ht

end Magnetic
