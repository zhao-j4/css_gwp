module

public import css_gwp.Strichartz.Defs
public import css_gwp.Picard.Path.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import css_gwp.Picard.Path.Slices

/-!
# An `H^∞` path as a continuous path in `L²`, and the source of the Schrödinger equation

Section 8 of the paper, Lemma 8.3. For `f ∈ C^∞([0, T]; H^∞)` the slices `f(t, ·)` form a
continuous path in `L²(ℝ²)`. The source `(i∂_t + Δ) u` of an `H^∞` path `u` is again an `H^∞`
path, with the time derivative one-sided at `t = 0, T`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {T : ℝ} {f u : HPlane → ℂ}

open Classical in
/-- The path `t ↦ f(t, ·)` in `L²(ℝ²)` on `[0, T]`, extended by `0` outside `[0, T]`. -/
@[expose] noncomputable def classicalPath (T : ℝ) (f : HPlane → ℂ) (t : ℝ) :
    Lp ℂ 2 (volume : Measure Plane) :=
  if h : t ∈ Icc 0 T ∧ MemLp (sl f t) 2 volume then h.2.toLp _ else 0

/-- The time slices of an `H^∞` path are square integrable, also at `t = 0, T`. -/
theorem classicalPath_memLp (hT : 0 < T) (hf : HinfPath T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (sl f t) 2 volume := by
  have h := (hf.slice hT t ht).2 []
  simp only [iterD] at h
  exact h

/-- On `[0, T]` the `L²` path is represented by the slice. -/
theorem classicalPath_coeFn (hT : 0 < T) (hf : HinfPath T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    classicalPath T f t =ᵐ[volume] sl f t := by
  have h := classicalPath_memLp hT hf ht
  unfold classicalPath
  rw [dite_eq_left_of_eq_true (eq_true ⟨ht, h⟩)]
  exact h.coeFn_toLp

/-- The norm of the `L²` path is the `L²` norm of the slice. -/
theorem classicalPath_enorm (hT : 0 < T) (hf : HinfPath T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖classicalPath T f t‖ₑ = eLpNorm (sl f t) 2 volume := by
  rw [Lp.eNorm_def]
  exact eLpNorm_congr_ae (classicalPath_coeFn hT hf ht)

/-- An `H^∞` path is continuous on `[0, T]` with values in `L²`. -/
theorem classicalPath_continuousOn (hT : 0 < T) (hf : HinfPath T f) :
    ContinuousOn (classicalPath T f) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := hf.eLpNorm_sub_le hT
  refine (LipschitzOnWith.of_dist_le_mul (K := M) fun s hs t ht => ?_).continuousOn
  rw [Real.dist_eq, dist_eq_norm]
  have h : ‖classicalPath T f s - classicalPath T f t‖ₑ ≤ M * ENNReal.ofReal |s - t| := by
    rw [Lp.eNorm_def]
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (hM t ht s hs)
    filter_upwards [Lp.coeFn_sub (classicalPath T f s) (classicalPath T f t),
      classicalPath_coeFn hT hf hs, classicalPath_coeFn hT hf ht] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rfl
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.coe_toReal] at h'

/-- The `L²` path, extended by zero, is integrable in time. -/
theorem classicalPath_integrable (hT : 0 < T) (hf : HinfPath T f) :
    Integrable (classicalPath T f) volume := by
  have h : (Icc 0 T).indicator (classicalPath T f) = classicalPath T f := by
    refine indicator_eq_self.2 fun t ht => ?_
    by_contra hc
    exact ht (by simp [classicalPath, hc])
  rw [← h, integrable_indicator_iff measurableSet_Icc]
  exact (classicalPath_continuousOn hT hf).integrableOn_Icc

/-- The source `(i∂_t + Δ) u`, with `∂_t` one-sided at `t = 0, T`. -/
@[expose] noncomputable def classicalSrc (T : ℝ) (u : HPlane → ℂ) (z : HPlane) : ℂ :=
  Complex.I * tderiv T u z + (sderiv 0 (sderiv 0 u) z + sderiv 1 (sderiv 1 u) z)

/-- The source of an `H^∞` path is an `H^∞` path. -/
theorem classicalSrc_hinfPath (hT : 0 < T) (hu : HinfPath T u) :
    HinfPath T (classicalSrc T u) :=
  ((hu.tderiv hT).clm ((ContinuousLinearMap.mul ℝ ℂ) Complex.I)).add
    (((hu.sderiv hT 0).sderiv hT 0).add ((hu.sderiv hT 1).sderiv hT 1))

/-- On the open slab `classicalSrc` is `(i∂_t + Δ) u = paraOp 0 u`. -/
theorem classicalSrc_eqOn (hu : HinfPath T u) : EqOn (classicalSrc T u) (paraOp 0 u) (slab T) := by
  intro z hz
  have hT : 0 < T := hz.1.1.trans hz.1.2
  have h0 : ∀ (v : HPlane) (g : HPlane → ℂ) (w : HPlane),
      covD (0 : HConn) v g w = fderiv ℝ g w v := by
    intro v g w
    simp [covD]
  have h2 : ∀ j, sderiv j (sderiv j u) z =
      covD (0 : HConn) (ex j) (covD (0 : HConn) (ex j) u) z := by
    intro j
    have hj := hu.sderiv hT j
    have he : sderiv j u =ᶠ[𝓝 z] covD (0 : HConn) (ex j) u := by
      refine eventuallyEq_of_mem ((isOpen_slab_path T).mem_nhds hz) fun w hw => ?_
      rw [h0, sderiv_eq hu.1 j w hw]
    rw [sderiv_eq hj.1 j z hz, h0, he.fderiv_eq]
  unfold classicalSrc paraOp covLap
  rw [Fin.sum_univ_two, ← h2, ← h2, h0, tderiv_eq hu.1 z hz]

end Magnetic
