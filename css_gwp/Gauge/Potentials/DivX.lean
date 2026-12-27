module

public import css_gwp.Gauge.Potentials.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import css_gwp.Gauge.GaugeTransform.Regular

/-!
# Section 7: the divergence of `A_x` in caloric gauge

In caloric gauge `∂_s A_k = ∂^l F_{lk}`, so `∂_s ∂^k A_k = 0` (`IsSmoothDP.divX_eq`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- In caloric gauge `∂_s A_k = ∂^l F_{lk}` on the open box. -/
theorem IsSmoothDP.dBox_s_connX_caloric (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) (k : Fin 2) {z : DSpace} (hz : z ∈ dbox T S) :
    dBox T S none (connX A k) z = dCurv T S A 0 k z + dCurv T S A 1 k z := by
  have h0 : dBox T S (some (some k)) (fun w => A w ds) z = 0 := by
    have he : (fun w => A w ds) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
      exact hA w (dbox_subset_closed T S hw)
    rw [dBox_eq _ hz, he.fderiv_eq]
    simp
  rw [h.dBox_s_connX k hz, heatX, h0, zero_add]

private theorem dBox_neg_eq {f g : DSpace → ℝ} (i : Option (Option (Fin 2))) {z : DSpace}
    (hz : z ∈ dbox T S) (hfg : ∀ w, f w = -g w) : dBox T S i f z = -dBox T S i g z := by
  have e : f = fun w => -g w := funext hfg
  rw [dBox_eq i hz, dBox_eq i hz, e, fderiv_fun_neg]
  rfl

private theorem dBox_add_eq {f g u : DSpace → ℝ} (i : Option (Option (Fin 2))) {z : DSpace}
    (hz : z ∈ dbox T S) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) (hu : u =ᶠ[𝓝 z] fun w => f w + g w) :
    dBox T S i u z = dBox T S i f z + dBox T S i g z := by
  have d : ∀ v : DSpace → ℝ, ContDiffOn ℝ ∞ v (dboxClosed T S) → DifferentiableAt ℝ v z :=
    fun v hv => (hv.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
  rw [dBox_eq i hz, dBox_eq i hz, dBox_eq i hz, hu.fderiv_eq, fderiv_fun_add (d f hf) (d g hg)]
  rfl

/-- `∂_s ∂^k A_k = 0` on the open box. -/
private theorem IsSmoothDP.dBox_s_div (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) {z : DSpace} (hz : z ∈ dbox T S) :
    dBox T S none (fun w => dConn T S A 0 0 w + dConn T S A 1 1 w) z = 0 := by
  have hc : ∀ a b, ContDiffOn ℝ ∞ (dConn T S A a b) (dboxClosed T S) :=
    fun a b => (h.hinf_dConn hT hS a b).1
  have hC : ∀ l k, ContDiffOn ℝ ∞ (dCurv T S A l k) (dboxClosed T S) :=
    fun l k => (h.hinf_dCurv hT hS l k).1
  set g : Fin 2 → Fin 2 → DSpace → ℝ :=
    fun l k w => dConn T S A l k w - dConn T S A k l w with hg
  have hgc : ∀ l k, ContDiffOn ℝ ∞ (g l k) (dboxClosed T S) :=
    fun l k => ContDiffOn.sub (hc l k) (hc k l)
  have key : ∀ j : Fin 2, dBox T S none (dConn T S A j j) z =
      dBox T S (some (some 0)) (dBox T S (some (some j)) (g 0 j)) z +
        dBox T S (some (some 1)) (dBox T S (some (some j)) (g 1 j)) z := by
    intro j
    have h1 : dBox T S none (dConn T S A j j) z =
        dBox T S (some (some j)) (dBox T S none (connX A j)) z :=
      dBox_comm (h.smooth_connX j) none (some (some j)) hz
    have h2 : dBox T S none (connX A j) =ᶠ[𝓝 z]
        fun w => dCurv T S A 0 j w + dCurv T S A 1 j w := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
      exact h.dBox_s_connX_caloric hA j hw
    rw [h1, dBox_add_eq _ hz (hC 0 j) (hC 1 j) h2]
    exact congrArg₂ (· + ·) (dBox_comm (hgc 0 j) (some (some j)) (some (some 0)) hz)
      (dBox_comm (hgc 1 j) (some (some j)) (some (some 1)) hz)
  have hz0 : ∀ j : Fin 2, ∀ i k : Option (Option (Fin 2)),
      dBox T S i (dBox T S k (g j j)) z = 0 := by
    intro j i k
    have e : g j j = fun _ => (0 : ℝ) := funext fun w => by simp [hg]
    have e' : dBox T S k (g j j) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
      rw [dBox_eq _ hw, e]
      simp
    rw [dBox_eq _ hz, e'.fderiv_eq]
    simp
  have hanti : dBox T S (some (some 0)) (dBox T S (some (some 1)) (g 0 1)) z =
      -dBox T S (some (some 1)) (dBox T S (some (some 0)) (g 1 0)) z := by
    rw [dBox_comm (hgc 0 1) (some (some 0)) (some (some 1)) hz]
    have e : ∀ w, g 0 1 w = -g 1 0 w := fun w => by simp [hg]
    have e' : dBox T S (some (some 0)) (g 0 1) =ᶠ[𝓝 z]
        fun w => -dBox T S (some (some 0)) (g 1 0) w := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
      exact dBox_neg_eq _ hw e
    rw [dBox_eq _ hz, e'.fderiv_eq, fderiv_fun_neg, dBox_eq _ hz]
    rfl
  rw [dBox_add_eq none hz (hc 0 0) (hc 1 1) EventuallyEq.rfl, key 0, key 1,
    hz0 0, hz0 1, hanti]
  ring

/-- In caloric gauge the divergence of `A_x` does not depend on `s`. In particular the conditions
(Coul) at `s = 0` and at `s = S` are equivalent. -/
theorem IsSmoothDP.divX_eq {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 S)
    (x : Plane) : A.divX t s x = A.divX t S x := by
  set D : DSpace → ℝ := fun w => dConn T S A 0 0 w + dConn T S A 1 1 w with hD
  have hDc : ContDiffOn ℝ ∞ D (dboxClosed T S) :=
    ContDiffOn.add (h.hinf_dConn hT hS 0 0).1 (h.hinf_dConn hT hS 1 1).1
  have h0 : EqOn (dBox T S none D) (fun _ => 0) (dboxClosed T S) :=
    eqOn_dboxClosed hT hS (contDiffOn_dBox hT hS hDc none).continuousOn continuousOn_const
      fun z hz => h.dBox_s_div hT hS hA hz
  have hdiv : ∀ r ∈ Icc 0 S, A.divX t r x = D (r, (t, x)) := by
    intro r hr
    rw [DConn.divX, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (fderiv_slice_box (h.smooth_connX 0) hr ht x 0)
      (fderiv_slice_box (h.smooth_connX 1) hr ht x 1)
  have hS' : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have hftc := sub_eq_integral_dBox_s hT hS hDc ht x hs hS'
  rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun r hr => ?_),
    intervalIntegral.integral_zero, sub_eq_zero] at hftc
  · rw [hdiv s hs, hdiv S hS', hftc]
  · exact h0 ⟨uIcc_subset_Icc hs hS' hr, ht, mem_univ x⟩

end Magnetic
