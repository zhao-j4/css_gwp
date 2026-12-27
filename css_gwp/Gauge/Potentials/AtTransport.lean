module

public import css_gwp.Gauge.Defs

/-!
# Section 7: the transport equation for `A_t`

Proposition 7.3, (7.1).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- **Proposition 7.3, (7.1)** (`eq:At-transport`). -/
theorem IsSmoothDP.at_transport {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A) :
    (∀ z ∈ dbox T S, fderiv ℝ (fun w => A w dt) z ds =
      ∑ l, fderiv ℝ (curv A (dx l) dt) z (dx l)) ∧
    ∀ t ∈ Icc 0 T, ∀ x : Plane, A (S, (t, x)) dt = 0 := by
  refine ⟨fun z hz => ?_, hA.temporal⟩
  have h1 := (h.heat z hz).gauge none
  have h0 : (fun w => A w ds) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    have hO : IsOpen (dbox T S) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
    filter_upwards [hO.mem_nhds hz] with w hw
    exact hA.caloric w
      ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2.1, mem_univ _⟩
  have h2 : curv A ds (dtx none) z = fderiv ℝ (fun w => A w dt) z ds := by
    rw [curv_apply, h0.fderiv_eq]
    simp [dtx]
  rw [h2] at h1
  exact h1

end Magnetic
