module

public import css_gwp.Gauge.Potentials.CfTransport
public import css_gwp.Magnetic.Analysis.WeakDeriv

/-!
# Section 7: the transport equation for `ℙ^df A_x`

Proposition 7.3, (7.4).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {T S : ℝ} {A : DConn} {B C : Fin 2 → DSpace → ℝ}

/-- `A_x = B + C` pointwise on the closed box. -/
theorem IsPotentialDecomp.add_eq
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (h : IsPotentialDecomp T S A B C) (k : Fin 2)
    {z : DSpace} (hz : z ∈ dboxClosed T S) : A z (dx k) = B k z + C k z := by
  obtain ⟨s, t, x⟩ := z
  obtain ⟨hs, ht, -⟩ := hz
  have c : ∀ f : DSpace → ℝ, ContinuousOn f (dboxClosed T S) →
      Continuous fun y : Plane => f (s, (t, y)) := fun f hf =>
    hf.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      fun y => ⟨hs, ht, mem_univ y⟩
  have h1 := (h.helmholtz t ht s hs).add k
  have h2 := ((c _ (hA.clm_apply (contDiffOn_const (c := dx k))).continuousOn).ae_eq_iff_eq
    volume ((c _ (h.smooth_df k).continuousOn).add (c _ (h.smooth_cf k).continuousOn))).1 h1
  exact congrFun h2 x

/-- **Proposition 7.3, (7.4)** (`eq:Ax-transport-df`), given that `C` does not depend on `s`. -/
theorem IsPotentialDecomp.df_transport_of_cf {lam : ℝ}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) (hBC : IsPotentialDecomp T S A B C) (k : Fin 2)
    (hC : ∀ z ∈ dbox T S, fderiv ℝ (C k) z ds = 0) :
    ∀ z ∈ dbox T S, fderiv ℝ (B k) z ds = ∑ l, fderiv ℝ (curv A (dx l) (dx k)) z (dx l) := by
  intro z hz
  have hO := (isOpen_dbox T S).mem_nhds hz
  have he : B k =ᶠ[𝓝 z] fun w => A w (dx k) - C k w := by
    filter_upwards [hO] with w hw
    rw [hBC.add_eq h.smooth_A k (dbox_subset_closed T S hw)]
    ring
  have hd : DifferentiableAt ℝ (fun w => A w (dx k)) z :=
    ((h.smooth_connX k).contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
  have hdC : DifferentiableAt ℝ (C k) z :=
    ((hBC.smooth_cf k).contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
  have h0 : (fun w => A w ds) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hO] with w hw
    exact hA w (dbox_subset_closed T S hw)
  have h1 := (h.heat z hz).gauge (some k)
  have h2 : curv A ds (dtx (some k)) z = fderiv ℝ (fun w => A w (dx k)) z ds := by
    rw [curv_apply, h0.fderiv_eq]
    simp [dtx]
  rw [h2] at h1
  rw [he.fderiv_eq, fderiv_fun_sub hd hdC]
  change fderiv ℝ (fun w => A w (dx k)) z ds - fderiv ℝ (C k) z ds = _
  rw [hC z hz, sub_zero]
  exact h1

/-- **Proposition 7.3, (7.4)** (`eq:Ax-transport-df`). -/
theorem IsPotentialDecomp.df_transport {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) {B C : Fin 2 → DSpace → ℝ}
    (hBC : IsPotentialDecomp T S A B C) (k : Fin 2) :
    ∀ z ∈ dbox T S, fderiv ℝ (B k) z ds = ∑ l, fderiv ℝ (curv A (dx l) (dx k)) z (dx l) :=
  hBC.df_transport_of_cf h hA k (hBC.cf_transport hT hS h hA k).1

end Magnetic
