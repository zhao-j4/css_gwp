module

public import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Gauge.GaugeTransform.Regular

/-!
# Section 7: the transport equation for `ℙ^cf A_x(S)` in time

Proposition 7.3, (7.3).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- **Proposition 7.3, (7.3)** (`eq:Ax-transport-t`): `∂_tℙ^cf A_x(S) = ℙ^cf F_{tx}(S)`, and
`ℙ^cf A_x(S) = 0` at `t = 0`. -/
theorem IsPotentialDecomp.cf_transport_time {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (hA : IsCaloricTemporal T S A) (hC : ∀ x, A.divX 0 S x = 0) {B C : Fin 2 → DSpace → ℝ}
    (hBC : IsPotentialDecomp T S A B C) :
    (∀ t ∈ Ioo 0 T, ∃ P : Fin 2 → Plane → ℝ,
      IsHelmholtz 2 (A.elec t S) P fun k x => deriv (fun r => C k (S, (r, x))) t) ∧
    ∀ k, ∀ x : Plane, C k (S, (0, x)) = 0 := by
  have hS' : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hcont : ∀ (C' : Fin 2 → DSpace → ℝ), (∀ k, ContDiffOn ℝ ∞ (C' k) (dboxClosed T S)) →
      ∀ t ∈ Icc 0 T, ∀ k, Continuous (dslice (C' k) t S) := fun C' hC' t ht k =>
    (contDiff_slice_box (hC' k) hS' ht).continuous
  refine ⟨fun t ht => ?_, fun k x => ?_⟩
  · obtain ⟨Bw, Cw, c₀, B', C', hBC', hCw, hH, hform⟩ := h.exists_decomp_data hT hS hA.caloric
    have huniq : ∀ r ∈ Icc 0 T, ∀ k x, C k (S, (r, x)) = C' k (S, (r, x)) := by
      intro r hr k x
      have hae := ((hBC.helmholtz r hr S hS').unique h4 (by norm_num)
        (hBC'.helmholtz r hr S hS') k).2
      exact congrFun (((hcont C hBC.smooth_cf r hr k).ae_eq_iff_eq volume
        (hcont C' hBC'.smooth_cf r hr k)).1 hae) x
    have hderiv : ∀ k x, deriv (fun r => C k (S, (r, x))) t = Cw k (t, x) := by
      intro k x
      have hc : ContinuousOn (fun r => Cw k (r, x)) (Icc 0 T) :=
        (hCw k).1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨hr, mem_univ x⟩
      have hmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hd : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, Cw k (r, x)) (Cw k (t, x)) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hc.continuousAt hmem)
      refine ((hd.add_const (c₀ k x)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [hmem] with r hr
      rw [huniq r hr, hform]
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have helec : (fun k x => dBox T S (some none) (connX A k) (S, (t, x))) = A.elec t S := by
      funext k x
      have h0 : fderiv ℝ (fun y : Plane => connT A (S, (t, y))) x (e k) = 0 := by
        have e0 : (fun y : Plane => connT A (S, (t, y))) = fun _ => (0 : ℝ) :=
          funext fun y => hA.temporal t htI y
        rw [e0]
        simp
      rw [h.elec_eq hS' ht k x, elecBox,
        ← fderiv_slice_box h.hinf_connT.1 hS' htI x k, h0, sub_zero]
    refine ⟨Bw.at t, ?_⟩
    have e1 : (fun k x => deriv (fun r => C k (S, (r, x))) t) = Cw.at t := by
      funext k x
      exact hderiv k x
    rw [e1, ← helec]
    exact hH t htI
  · have H := hBC.helmholtz 0 h0T S hS'
    have ha1 : ∀ j, ContDiff ℝ 1 (A.pot 0 S j) := fun j =>
      (contDiff_slice_box (h.smooth_connX j) hS' h0T).of_le (by exact_mod_cast le_top)
    have ha4 : ∀ j, MemLp (A.pot 0 S j) 4 volume := fun j => by
      have h1 := (X 0 S).memLp_a j
      rw [h.slice_a 0 h0T S hS' j] at h1
      exact h1
    have H0 : IsHelmholtz 4 (A.pot 0 S) (A.pot 0 S) fun _ _ => 0 :=
      { memLp_df := ha4
        memLp_cf := fun _ => MemLp.zero
        add := fun j => Eventually.of_forall fun y => (add_zero _).symm
        div_free := fun ψ hψ hc => by
          rw [integral_div_of_contDiff ha1 hψ hc]
          have hdiv : ∀ y, fderiv ℝ (A.pot 0 S 0) y (e 0) + fderiv ℝ (A.pot 0 S 1) y (e 1) = 0 :=
            fun y => by
              have h1 := hC y
              rwa [DConn.divX, Fin.sum_univ_two] at h1
          simp [hdiv]
        curl_free := fun ψ _ _ => by simp }
    have hae := (H.unique h4 (by norm_num) H0 k).2
    exact congrFun (((hcont C hBC.smooth_cf 0 h0T k).ae_eq_iff_eq volume
      continuous_const).1 hae) x

end Magnetic
