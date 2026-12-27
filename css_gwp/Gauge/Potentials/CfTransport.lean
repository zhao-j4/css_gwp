module

public import css_gwp.Gauge.Potentials.SDiff

/-!
# Section 7: the curl free part does not depend on the heat-time

Proposition 7.3, (7.2).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- **Proposition 7.3, (7.2)** (`eq:Ax-transport-cf`). -/
theorem IsPotentialDecomp.cf_transport {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) {B C : Fin 2 → DSpace → ℝ}
    (hBC : IsPotentialDecomp T S A B C) (k : Fin 2) :
    (∀ z ∈ dbox T S, fderiv ℝ (C k) z ds = 0) ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ∀ x : Plane, C k (s, (t, x)) = C k (S, (t, x)) := by
  have hS' : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have main : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ∀ x : Plane,
      C k (s, (t, x)) = C k (S, (t, x)) := by
    intro t ht s hs x
    choose F hF hFe using fun j => h.exists_sdiff hT hS hA j
    set d : Fin 2 → Plane → ℝ := fun j y => F j (s, (t, y)) with hd
    have hdH : ∀ j, Hinf (d j) := fun j => ((hF j).slice hT hS).1 s hs t ht
    have hd1 : ∀ j, ContDiff ℝ 1 (d j) := fun j => (hdH j).1.of_le (by exact_mod_cast le_top)
    have hpot : ∀ u ∈ Icc 0 S, ∀ j, ContDiff ℝ 1 (A.pot t u j) := fun u hu j =>
      (contDiff_slice_box (h.smooth_connX j) hu ht).of_le (by exact_mod_cast le_top)
    have hsum : ∀ j, (fun y => A.pot t s j y + d j y) = A.pot t S j := by
      intro j
      funext y
      have h1 := hFe j s hs t ht y
      change A (s, (t, y)) (dx j) + F j (s, (t, y)) = A (S, (t, y)) (dx j)
      linarith
    have hdiv : ∀ y, fderiv ℝ (d 0) y (e 0) + fderiv ℝ (d 1) y (e 1) = 0 := by
      intro y
      have h1 : ∀ j, fderiv ℝ (A.pot t S j) y =
          fderiv ℝ (A.pot t s j) y + fderiv ℝ (d j) y := by
        intro j
        rw [← hsum j]
        exact fderiv_fun_add ((hpot s hs j).differentiable one_ne_zero y)
          ((hd1 j).differentiable one_ne_zero y)
      have h2 := h.divX_eq hT hS hA ht hs y
      simp only [DConn.divX, Fin.sum_univ_two, h1, add_apply] at h2
      linarith
    have H := (hBC.helmholtz t ht s hs).add_divFree h4 hd1
      (fun j => (hdH j).memLp_four_of_sobolev) hdiv
    have e1 : (fun j y => A.pot t s j y + d j y) = A.pot t S := funext hsum
    rw [e1] at H
    have hae := (H.unique h4 (by norm_num) (hBC.helmholtz t ht S hS') k).2
    exact congrFun (((contDiff_slice_box (hBC.smooth_cf k) hs ht).continuous.ae_eq_iff_eq volume
      (contDiff_slice_box (hBC.smooth_cf k) hS' ht).continuous).1 hae) x
  refine ⟨fun z hz => ?_, main⟩
  obtain ⟨s, t, x⟩ := z
  obtain ⟨hs, ht, -⟩ := id hz
  have hd : DifferentiableAt ℝ (C k) (s, (t, x)) :=
    ((hBC.smooth_cf k).contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (t, x))
  have h2 := hd.hasFDerivAt.comp_hasDerivAt s h1
  have h3 : HasDerivAt (fun r : ℝ => C k (r, (t, x))) 0 s := by
    refine (hasDerivAt_const s (C k (S, (t, x)))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact main t (Ioo_subset_Icc_self ht) r (Ioo_subset_Icc_self hr) x
  exact h2.unique h3

end Magnetic
