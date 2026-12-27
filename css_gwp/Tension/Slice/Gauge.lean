module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Conservation.Defs
public import css_gwp.Magnetic.GaugeCovariance
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gauge covariance on the open slab

The action of a smooth gauge function `θ` on `(0, S) × ℝ²` on covariant derivatives, the heat
operator, the curvature and the charge current.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ} {θ : HPlane → ℝ} {z : HPlane}

private theorem isOpen_slab_gauge : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ

private theorem diffAt_slab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (slab S)) (hz : z ∈ slab S) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_slab_gauge.mem_nhds hz)).differentiableAt (by simp)

/-- The norm of a phase is one. -/
theorem norm_phase_gauge (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The gauge transform of a smooth function is smooth. -/
theorem contDiffOn_gaugePhi (hθ : ContDiffOn ℝ ∞ θ (slab S)) (hφ : ContDiffOn ℝ ∞ φ (slab S)) :
    ContDiffOn ℝ ∞ (gaugeΦ θ φ) (slab S) :=
  ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hθ)).cexp).mul hφ

/-- `𝐃̃_v (e^{iθ} φ) = e^{iθ} 𝐃_v φ` on the slab. -/
theorem covD_gaugeSlab (hθ : ContDiffOn ℝ ∞ θ (slab S)) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    (hz : z ∈ slab S) (v : HPlane) :
    covD (gaugeA θ A) v (gaugeΦ θ φ) z = gaugeΦ θ (covD A v φ) z := by
  have h := covD_gauge (A := A) (diffAt_slab hφ hz) (diffAt_slab hθ hz) v
  change _ = Complex.exp (Complex.I * (θ z : ℂ)) * covD A v φ z
  rw [h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- `𝐃̃_u 𝐃̃_v (e^{iθ} φ) = e^{iθ} 𝐃_u 𝐃_v φ` on the slab. -/
theorem covD_covD_gaugeSlab (hA : ContDiffOn ℝ ∞ A (slab S)) (hθ : ContDiffOn ℝ ∞ θ (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (hz : z ∈ slab S) (u v : HPlane) :
    covD (gaugeA θ A) u (covD (gaugeA θ A) v (gaugeΦ θ φ)) z =
      gaugeΦ θ (covD A u (covD A v φ)) z := by
  have he : covD (gaugeA θ A) v (gaugeΦ θ φ) =ᶠ[𝓝 z] gaugeΦ θ (covD A v φ) := by
    filter_upwards [isOpen_slab_gauge.mem_nhds hz] with y hy using covD_gaugeSlab hθ hφ hy v
  rw [covD_congr_of_eventuallyEq he]
  exact covD_gaugeSlab hθ (contDiffOn_covD isOpen_slab_gauge hA hφ v) hz u

/-- The covariant heat operator is gauge covariant on the slab. -/
theorem parOp_gaugeSlab (hA : ContDiffOn ℝ ∞ A (slab S)) (hθ : ContDiffOn ℝ ∞ θ (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (hz : z ∈ slab S) :
    parOp (gaugeA θ A) (gaugeΦ θ φ) z = gaugeΦ θ (parOp A φ) z := by
  unfold parOp covLap
  simp only [covD_covD_gaugeSlab hA hθ hφ hz, covD_gaugeSlab hθ hφ hz]
  simp only [gaugeΦ, mul_sub, Finset.mul_sum]

/-- The curvature is gauge invariant on the slab. -/
theorem curv_gaugeSlab (hA : ContDiffOn ℝ ∞ A (slab S)) (hθ : ContDiffOn ℝ ∞ θ (slab S))
    (hz : z ∈ slab S) (v w : HPlane) : curv (gaugeA θ A) v w z = curv A v w z :=
  (curv_gaugeA (diffAt_slab hA hz)
    ((hθ.contDiffAt (isOpen_slab_gauge.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top))
    v w).symm

/-- The derivatives of the curvature are gauge invariant on the slab. -/
theorem fderiv_curv_gaugeSlab (hA : ContDiffOn ℝ ∞ A (slab S)) (hθ : ContDiffOn ℝ ∞ θ (slab S))
    (hz : z ∈ slab S) (v w : HPlane) :
    fderiv ℝ (curv (gaugeA θ A) v w) z = fderiv ℝ (curv A v w) z := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [isOpen_slab_gauge.mem_nhds hz] with y hy using curv_gaugeSlab hA hθ hy v w

end Magnetic
