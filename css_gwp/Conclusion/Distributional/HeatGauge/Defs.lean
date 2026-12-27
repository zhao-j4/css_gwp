module

public import css_gwp.Conclusion.GaugeDiff.Sobolev

/-!
# The heat equation for the gauge function

`IsHeatGauge T h g`: the gauge functions `g t` have `χ ∈ C([0, T]; H²)`, solving
`∂_tχ - Δχ = h` in `L²` with `χ(0) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-- `χ ∈ C([0, T]; H²)` solves `∂_tχ - Δχ = h` in `L²`, with `χ(0) = 0`. -/
structure IsHeatGauge (T : ℝ) (h : ℝ → Plane → ℝ) (g : ℝ → Gauge) : Prop where
  init : (g 0).χ =ᵐ[volume] 0
  memLp : ∀ t ∈ Icc 0 T, MemLp (g t).χ 2 volume
  memLp_d : ∀ t ∈ Icc 0 T, ∀ k, MemLp ((g t).dχ k) 2 volume
  continuous : ∀ t ∈ Icc 0 T,
    Tendsto (fun r => (g r).hTwoDiff (g t)) (𝓝[Icc 0 T] t) (𝓝 0)
  heat : ∀ t ∈ Ioo 0 T, Tendsto (fun r => eLpNorm (fun x =>
    (r - t)⁻¹ * ((g r).χ x - (g t).χ x) - (∑ l, (g t).ddχ l l x + h t x)) 2 volume)
    (𝓝[≠] t) (𝓝 0)

end Magnetic
