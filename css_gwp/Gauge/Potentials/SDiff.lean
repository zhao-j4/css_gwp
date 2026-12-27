module

public import css_gwp.Gauge.Potentials.DivX
public import css_gwp.Gauge.Primitive
public import css_gwp.Gauge.Helmholtz.Classes
public import css_gwp.Magnetic.Helmholtz

/-!
# Section 7: the dependence of `A_x` on the heat-time

In caloric gauge `A_x(S) - A_x(s) = ∫_s^S ∂^l F_{lx}` is in `C^∞_{t,s} H^∞_x` and divergence free.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- `A_j(S) - A_j(s)` belongs to `C^∞_{t,s} H^∞_x`. -/
theorem IsSmoothDP.exists_sdiff (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) (j : Fin 2) :
    ∃ F : DSpace → ℝ, HinfBox T S F ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      A (S, (t, x)) (dx j) - A (s, (t, x)) (dx j) = F (s, (t, x)) := by
  have hG : HinfBox T S fun w => dCurv T S A 0 j w + dCurv T S A 1 j w :=
    (h.hinf_dCurv hT hS 0 j).add (h.hinf_dCurv hT hS 1 j)
  refine ⟨_, hG.primitive_s hT hS, fun s hs t ht x => ?_⟩
  have h0 : EqOn (dBox T S none (connX A j))
      (fun w => dCurv T S A 0 j w + dCurv T S A 1 j w) (dboxClosed T S) :=
    eqOn_dboxClosed hT hS (contDiffOn_dBox hT hS (h.smooth_connX j) none).continuousOn
      hG.1.continuousOn fun w hw => h.dBox_s_connX_caloric hA j hw
  have hS' : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have hftc := sub_eq_integral_dBox_s hT hS (h.smooth_connX j) ht x hs hS'
  refine hftc.trans (intervalIntegral.integral_congr fun r hr => ?_)
  exact h0 ⟨uIcc_subset_Icc hs hS' hr, ht, mem_univ x⟩

/-- A Helmholtz decomposition stays one after adding a smooth divergence free field in `L^p` to the
field and to its divergence free part. -/
theorem IsHelmholtz.add_divFree {p : ℝ≥0∞} (hp : 1 ≤ p) {a b c d : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p a b c) (hd : ∀ j, ContDiff ℝ 1 (d j)) (hdp : ∀ j, MemLp (d j) p volume)
    (hdiv : ∀ x, fderiv ℝ (d 0) x (e 0) + fderiv ℝ (d 1) x (e 1) = 0) :
    IsHelmholtz p (fun j x => a j x + d j x) (fun j x => b j x + d j x) c where
  memLp_df j := (h.memLp_df j).add (hdp j)
  memLp_cf := h.memLp_cf
  add j := by
    filter_upwards [h.add j] with x hx
    rw [hx]
    ring
  curl_free := h.curl_free
  div_free ψ hψ hc := by
    have i : ∀ (g : Plane → ℝ), LocallyIntegrable g → ∀ v : Plane,
        Integrable fun x => fderiv ℝ ψ x v * g x := fun g hg v =>
      hg.integrable_smul_left_of_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
    have ib : ∀ j, LocallyIntegrable (b j) := fun j => (h.memLp_df j).locallyIntegrable hp
    have id' : ∀ j, LocallyIntegrable (d j) := fun j => (hd j).continuous.locallyIntegrable
    have hsplit : (∫ x, (fderiv ℝ ψ x (e 0) * (b 0 x + d 0 x) +
        fderiv ℝ ψ x (e 1) * (b 1 x + d 1 x))) =
        (∫ x, (fderiv ℝ ψ x (e 0) * b 0 x + fderiv ℝ ψ x (e 1) * b 1 x)) +
          ∫ x, (fderiv ℝ ψ x (e 0) * d 0 x + fderiv ℝ ψ x (e 1) * d 1 x) := by
      have h1 : Integrable fun x => fderiv ℝ ψ x (e 0) * b 0 x + fderiv ℝ ψ x (e 1) * b 1 x :=
        (i _ (ib 0) _).add (i _ (ib 1) _)
      have h2 : Integrable fun x => fderiv ℝ ψ x (e 0) * d 0 x + fderiv ℝ ψ x (e 1) * d 1 x :=
        (i _ (id' 0) _).add (i _ (id' 1) _)
      rw [← integral_add h1 h2]
      congr 1
      funext x
      ring
    rw [hsplit, h.div_free ψ hψ hc, integral_div_of_contDiff hd hψ hc]
    simp [hdiv]

end Magnetic
