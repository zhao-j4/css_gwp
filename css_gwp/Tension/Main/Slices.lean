module

public import css_gwp.Tension.Main.Transfer
public import css_gwp.Tension.Slice
import css_gwp.Paradifferential.Box.Slices
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The flows attached to a smooth solution of (dP-CSS) at a fixed time

The restriction of a smooth solution to a fixed time, given by `css_gwp.Tension.Slice`, as a flow
whose slices are gauge transforms of the slices of the solution.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The slices of the potential of a smooth solution are smooth. -/
theorem IsSmoothDP.contDiff_connSlice (h : IsSmoothDP lam T S A φ X) {s : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (A.slice t s) := by
  have h1 : ContDiff ℝ ∞ fun x : Plane => A (s, (t, x)) := contDiff_slice_box h.smooth_A hs ht
  exact (h1.clm_comp (contDiff_const (c := ContinuousLinearMap.inr ℝ ℝ HPlane))).clm_comp
    contDiff_const

/-- The slices of the scalar field of a smooth solution are smooth. -/
theorem IsSmoothDP.contDiff_dslice (h : IsSmoothDP lam T S A φ X) {s : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (dslice φ t s) :=
  contDiff_slice_box h.smooth_φ hs ht

/-- A caloric extension whose slices are gauge transforms of the slices of a solution. -/
theorem IsSmoothDP.isSliceGauge (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Icc 0 T)
    {Y : FEConfig} {B : HConn} {ψ : HPlane → ℂ} {θ : HPlane → ℝ}
    (hext : IsSmoothExt lam S Y B ψ)
    (hθ : ∀ s ∈ Ioc 0 S, ContDiff ℝ ∞ fun x : Plane => θ (s, x))
    (hsl : ∀ s ∈ Ioc 0 S, sliceA B s = gaugeA (fun x => θ (s, x)) (A.slice t s) ∧
      (fun x => ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (dslice φ t s)) :
    IsSliceGauge S B ψ (A.slice t) (dslice φ t) :=
  { flow := hext.exists_contDiffOn
    smooth_a := fun _ hs => h.contDiff_connSlice (Ioc_subset_Icc_self hs) ht
    smooth_u := fun _ hs => h.contDiff_dslice (Ioc_subset_Icc_self hs) ht
    gauge := fun s hs => ⟨_, hθ s hs, hsl s hs⟩ }

/-- In caloric gauge the slices of the flow are those of the solution. -/
theorem IsSliceGauge.isSliceEq {S : ℝ} {B : HConn} {ψ : HPlane → ℂ}
    {a : ℝ → Plane → Plane →L[ℝ] ℝ} {u : ℝ → Plane → ℂ} (h : IsSliceGauge S B ψ a u)
    {θ : HPlane → ℝ} (hθ : θ = 0)
    (hsl : ∀ s ∈ Ioc 0 S, sliceA B s = gaugeA (fun x => θ (s, x)) (a s) ∧
      (fun x => ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (u s)) : IsSliceEq S B ψ a u := by
  subst hθ
  refine { h with eq_a := fun s hs => ?_, eq_u := fun s hs => ?_ }
  · rw [(hsl s hs).1]
    funext x
    simp [gaugeA]
  · rw [(hsl s hs).2]
    funext x
    simp [gaugeΦ]

/-- The flow of a smooth solution at a fixed time. -/
theorem IsSmoothDP.exists_sliceGauge (h : IsSmoothDP lam T S A φ X) (hlam : 0 < lam) (hT : 0 < T)
    (hS : 0 < S) (ht : t ∈ Icc 0 T) :
    ∃ (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S (X t 0) B ψ ∧
      IsSliceGauge S B ψ (A.slice t) (dslice φ t) ∧
      ((∀ z ∈ dboxClosed T S, A z ds = 0) → IsSliceEq S B ψ (A.slice t) (dslice φ t)) := by
  obtain ⟨B, ψ, θ, hext, -, hθ, hsl, h0⟩ := h.exists_caloricSlice hlam hT hS ht
  have hg := h.isSliceGauge ht hext hθ hsl
  exact ⟨B, ψ, hext, hg, fun hA => hg.isSliceEq (h0 hA) hsl⟩

/-- The flow of a smooth solution at a fixed time, with its tension fields. -/
theorem IsSmoothDP.exists_tensionGauge (h : IsSmoothDP lam T S A φ X) (hlam : 0 < lam)
    (hS : 0 < S) (ht : t ∈ Ioo 0 T) :
    ∃ (B : HConn) (ψ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (θ : HPlane → ℝ),
      IsTensionSlice lam S (X t 0) B ψ E Ψ ∧
      IsSliceGauge S B ψ (A.slice t) (dslice φ t) ∧
      (∀ s ∈ Ioc 0 S, ContDiff ℝ ∞ fun x : Plane => θ (s, x)) ∧
      (∀ s ∈ Ioc 0 S, sliceA B s = gaugeA (fun x => θ (s, x)) (A.slice t s)) ∧
      (∀ s ∈ Ioo 0 S, (∀ j, (fun x => E j (s, x)) = A.elec t s j) ∧
        (fun x => Ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (schrSlice lam A φ t s)) ∧
      ((∀ z ∈ dboxClosed T S, A z ds = 0) →
        IsSliceEq S B ψ (A.slice t) (dslice φ t) ∧ θ = 0) := by
  obtain ⟨B, ψ, E, Ψ, θ, hts, hθ, hsl, hE, h0⟩ := h.exists_tensionSlice hlam hS ht
  have hg := h.isSliceGauge (Ioo_subset_Icc_self ht) hts.ext hθ hsl
  exact ⟨B, ψ, E, Ψ, θ, hts, hg, hθ, fun s hs => (hsl s hs).1, hE,
    fun hA => ⟨hg.isSliceEq (h0 hA) hsl, h0 hA⟩⟩

end Magnetic
