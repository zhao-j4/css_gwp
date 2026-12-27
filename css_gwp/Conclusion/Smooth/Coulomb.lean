module

public import css_gwp.Conclusion.Defs
import css_gwp.Gauge.Potentials.DivX
import css_gwp.Gauge.GaugeTransform.Regular
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Section 11: data in Coulomb gauge

In caloric gauge the divergence `∂^jA_j(t, s)` does not depend on `s`, so that the data at `s = 0`
of a smooth solution in caloric-temporal gauge are in Coulomb gauge. The Coulomb condition does not
depend on the representative of a configuration.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The weak derivatives `da` of a configuration whose potential is a smooth function are the
classical derivatives. -/
theorem FEConfig.da_ae_eq_fderiv (X : FEConfig) {j k : Fin 2} {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : X.a k = f) :
    X.da j k =ᵐ[volume] fun x => fderiv ℝ f x (e j) := by
  have h1 : HasWeakDeriv univ (e j) f (X.da j k) := h ▸ X.weak_da j k
  have h2 : HasWeakDeriv univ (e j) f fun x => fderiv ℝ f x (e j) :=
    hasWeakDeriv_of_contDiffOn isOpen_univ
      (hf.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (e j)
  have h3 := h1.ae_unique isOpen_univ h2
  rwa [Measure.restrict_univ] at h3

/-- The Coulomb condition does not depend on the representative of a configuration. -/
theorem FEConfig.Equiv.isCoulomb {X Y : FEConfig} (h : X.Equiv Y) (hX : X.IsCoulomb) :
    Y.IsCoulomb := by
  have hda : ∀ j k, X.da j k =ᵐ[volume] Y.da j k := by
    intro j k
    have h1 : HasWeakDeriv univ (e j) (Y.a k) (X.da j k) :=
      (X.weak_da j k).congr_ae (by simpa using h.1 k) EventuallyEq.rfl
    have h2 := h1.ae_unique isOpen_univ (Y.weak_da j k)
    rwa [Measure.restrict_univ] at h2
  unfold FEConfig.IsCoulomb at hX ⊢
  filter_upwards [hX, hda 0 0, hda 1 1] with x hx h0 h1
  rwa [← h0, ← h1]

/-- The data `(A_x(0, 0), φ(0, 0))` of a smooth solution of (dP-CSS) in caloric-temporal gauge with
`∂^jA_j(0, S) = 0` are in Coulomb gauge (Section 11 of the paper). -/
theorem IsSmoothCT.isCoulomb {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothCT lam T S A φ X) :
    (X 0 0).IsCoulomb := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  have hsm : ∀ k, ContDiff ℝ ∞ (A.pot 0 0 k) := fun k =>
    contDiff_slice_box (f := fun w => A w (dx k)) (h.dp.smooth_A.clm_apply contDiffOn_const) h0S h0
  have hda : ∀ k, (X 0 0).da k k =ᵐ[volume] fun x => fderiv ℝ (A.pot 0 0 k) x (e k) := fun k =>
    (X 0 0).da_ae_eq_fderiv (hsm k) (h.dp.slice_a 0 h0 0 h0S k)
  unfold FEConfig.IsCoulomb
  filter_upwards [hda 0, hda 1] with x hx0 hx1
  have hdiv : A.divX 0 0 x = 0 :=
    (h.dp.divX_eq hT hS h.gauge.caloric h0 h0S x).trans (h.coulomb x)
  rw [DConn.divX, Fin.sum_univ_two] at hdiv
  rw [hx0, hx1]
  exact hdiv

end Magnetic
