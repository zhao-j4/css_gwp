module

public import css_gwp.Strichartz.Defs
public import css_gwp.Paradifferential.Defs
public import css_gwp.Picard.ScalarBounds.Energy
public import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Paradifferential.SolutionFields
import css_gwp.Gauge.Primitive
import css_gwp.Gauge.Potentials.Basic
import css_gwp.Picard.Path.Basic
import css_gwp.Picard.Path.Bounded
import css_gwp.Picard.Path.Sup
import css_gwp.Picard.Growth.Basic

/-!
# The paths of a smooth solution at a fixed heat-time

Section 8 of the paper. For a smooth solution of (dP-CSS) and a heat-time `s`, the components
`A_k(s)` are bounded smooth paths in time and `A_t(s)` is an `H^∞` path. Hence, for an `H^∞` path
`u`, the covariant derivatives `𝐃_J u` and `(i𝐃_t + 𝐃^j𝐃_j) 𝐃_J u` are `H^∞` paths.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.AffineBounds

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} {u : HPlane → ℂ}

private theorem cbPath_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {f g : HPlane → F} (hf : CbPath T f) (h : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), g z = f z) :
    CbPath T g := by
  refine ⟨hf.1.congr h, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 J
  refine ⟨M, fun z hz => ?_⟩
  rw [iterD_congr (isOpen_Ioo.prod isOpen_univ) (fun w hw => h w (slab_subset_closed T hw)) J hz]
  exact hM z hz

/-- The spatial potential `A_x(s)` at heat-time `s`, on time × space. -/
@[expose] noncomputable def paraPot (A : DConn) (s : ℝ) : Pot := fun k z => A (s, z) (dx k)

/-- `A_x(s)` is a bounded smooth path. -/
theorem IsSmoothDP.cbPath_paraPot (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (k : Fin 2) : CbPath T (paraPot A s k) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hSS : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have hF : HinfBox T S (heatX T S A k) :=
    (h.hinf_connS.dBox hT hS _).add ((h.hinf_dCurv hT hS 0 k).add (h.hinf_dCurv hT hS 1 k))
  have hP := hF.primitive_s hT hS
  have hz : CbPath T (paraPot A 0 k) :=
    ((h.isSmoothSolution_zero hT hS).fields_of_solution hT).1 k
  refine cbPath_congr (hz.add (((hP.slice_s hT hS h0).sub (hP.slice_s hT hS hs)).cb hT)) ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hftc := sub_eq_integral_dBox_s hT hS (h.smooth_connX k) ht x h0 hs
  have heq : EqOn (dBox T S none (connX A k)) (heatX T S A k) (dboxClosed T S) :=
    eqOn_dboxClosed hT hS (contDiffOn_dBox hT hS (h.smooth_connX k) none).continuousOn
      hF.1.continuousOn fun z hz => h.dBox_s_connX k hz
  have hint : (∫ r in (0 : ℝ)..s, dBox T S none (connX A k) (r, (t, x))) =
      ∫ r in (0 : ℝ)..s, heatX T S A k (r, (t, x)) :=
    intervalIntegral.integral_congr fun r hr =>
      heq ⟨uIcc_subset_Icc h0 hs hr, ht, mem_univ x⟩
  rw [hint] at hftc
  have hc : ContinuousOn (fun r => heatX T S A k (r, (t, x))) (Icc 0 S) :=
    hF.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr, ht, mem_univ x⟩
  have hi : ∀ a ∈ Icc 0 S, ∀ b ∈ Icc 0 S,
      IntervalIntegrable (fun r => heatX T S A k (r, (t, x))) volume a b := fun a ha b hb =>
    (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 h0 s hs) (hi s hs S hSS)
  change connX A k (s, (t, x)) = connX A k (0, (t, x)) +
    ((∫ r in (0 : ℝ)..S, heatX T S A k (r, (t, x))) -
      ∫ r in s..S, heatX T S A k (r, (t, x)))
  linear_combination hftc + hadd

/-- `A_t(s)` is an `H^∞` path. -/
theorem IsSmoothDP.hinfPath_connT (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) : HinfPath T fun z : HPlane => connT A (s, z) :=
  h.hinf_connT.slice_s hT hS hs

/-- The `H^∞` path which is `(i𝐃_t + 𝐃^j𝐃_j) 𝐃_J u` at heat-time `s`, with `∂_t` one-sided at the
end points. -/
@[expose] noncomputable def paraPath (T : ℝ) (A : DConn) (s : ℝ) (u : HPlane → ℂ)
    (J : List (Fin 2)) (z : HPlane) : ℂ :=
  Complex.I * tderiv T (covP (paraPot A s) u J) z
    + (connT A (s, z) : ℂ) * covP (paraPot A s) u J z
    + ∑ j, covP (paraPot A s) u (j :: j :: J) z

/-- `𝐃_J u` is an `H^∞` path. -/
theorem IsSmoothDP.hinfPath_covPara (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hu : HinfPath T u) (J : List (Fin 2)) :
    HinfPath T (covP (paraPot A s) u J) :=
  hinfPath_covP hT (h.cbPath_paraPot hT hS hs) hu J

/-- `(i𝐃_t + 𝐃^j𝐃_j) 𝐃_J u` is an `H^∞` path. -/
theorem IsSmoothDP.hinfPath_paraPath (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hu : HinfPath T u) (J : List (Fin 2)) :
    HinfPath T (paraPath T A s u J) := by
  have hv := h.hinfPath_covPara hT hS hs hu
  have h1 : HinfPath T fun z => Complex.I * tderiv T (covP (paraPot A s) u J) z :=
    ((hv J).tderiv hT).clm
      ((ContinuousLinearMap.mul ℝ ℂ) Complex.I)
  have h2 : HinfPath T fun z => (connT A (s, z) : ℂ) * covP (paraPot A s) u J z :=
    HinfPath.cb_mul (((h.hinfPath_connT hT hS hs).clm Complex.ofRealCLM).cb hT) (hv J)
  have h3 : HinfPath T fun z => ∑ j, covP (paraPot A s) u (j :: j :: J) z := by
    simp only [Fin.sum_univ_two]
    exact (hv _).add (hv _)
  exact (h1.add h2).add h3

/-- The covariant derivatives for `A.atS s` are `covP`. -/
theorem IsSmoothDP.iterCovD_atS_eqOn (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hu : HinfPath T u) (J : List (Fin 2)) :
    EqOn (iterCovD (A.atS s) ex J u) (covP (paraPot A s) u J) (slab T) := by
  have key : ∀ (J : List (Fin 2)) (f : HPlane → ℂ),
      iterCovD (A.atS s) ex J f = iterCovD (spConn (paraPot A s)) ex J f := by
    intro J f
    induction J with
    | nil => rfl
    | cons j J ih =>
      funext z
      have : A.atS s z (ex j) = spConn (paraPot A s) z (ex j) := by
        rw [spConn_ex]
        rfl
      simp only [iterCovD, covD, ih, this]
  rw [key]
  exact iterCovD_eqOn_covP hT (h.cbPath_paraPot hT hS hs) hu J

/-- On the open slab `paraPath` is `(i𝐃_t + 𝐃^j𝐃_j) 𝐃_J u`. -/
theorem IsSmoothDP.paraOp_eqOn_paraPath (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hu : HinfPath T u) (J : List (Fin 2)) :
    EqOn (paraOp (A.atS s) (covP (paraPot A s) u J)) (paraPath T A s u J) (slab T) := by
  intro z hz
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hv := h.hinfPath_covPara hT hS hs hu J
  have h1 : covD (A.atS s) es (covP (paraPot A s) u J) z =
      tderiv T (covP (paraPot A s) u J) z
        - Complex.I * (connT A (s, z) : ℂ) * covP (paraPot A s) u J z := by
    rw [tderiv_eq hv.1 z hz]
    rfl
  have h2 : ∀ j, covD (A.atS s) (ex j) (covD (A.atS s) (ex j) (covP (paraPot A s) u J)) z =
      covP (paraPot A s) u (j :: j :: J) z := by
    intro j
    have e1 : EqOn (covD (A.atS s) (ex j) (covP (paraPot A s) u J))
        (iterCovD (A.atS s) ex (j :: J) u) (slab T) := by
      exact covD_congr hΩ (h.iterCovD_atS_eqOn hT hS hs hu J).symm (ex j)
    rw [covD_congr_of_eventuallyEq (e1.eventuallyEq_of_mem (hΩ.mem_nhds hz))]
    exact h.iterCovD_atS_eqOn hT hS hs hu (j :: j :: J) hz
  unfold paraOp paraPath covLap
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j]
  linear_combination (-(connT A (s, z) : ℂ) * covP (paraPot A s) u J z) * Complex.I_mul_I

end Magnetic
