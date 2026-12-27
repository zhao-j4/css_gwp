module

public import css_gwp.Caloric.MagneticDiff
public import css_gwp.Magnetic.HelmholtzTransport.Basic
import css_gwp.Caloric.Evolution
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.Parabolic.Norms

/-!
# The difference of the magnetic potentials: helpers

The difference `δF₁₂(r)` of the magnetic fields of two caloric solutions is `e^{rΔ} δF̄`; bounds
for its gradient by heat smoothing from time `r/2`; the integrated form of the transport equation
`∂_s A_k = ∂^ℓ F_{ℓk}`; and passage from bounds on balls, or on `(0, S)`, to the whole plane and
to the initial data.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A bound for the `L^p` norm on every ball is a bound on the plane. -/
theorem eLpNorm_le_of_forall_closedBall_plane {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : AEStronglyMeasurable f volume) {p B : ℝ≥0∞}
    (h : ∀ n : ℕ, eLpNorm f p (volume.restrict (Metric.closedBall 0 n)) ≤ B) :
    eLpNorm f p volume ≤ B := by
  set g : ℕ → Plane → F := fun n => (Metric.closedBall (0 : Plane) n).indicator f with hg
  have hgm : ∀ n, AEStronglyMeasurable (g n) volume := fun n =>
    hf.indicator measurableSet_closedBall
  have hlim : ∀ x : Plane, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have : x ∈ Metric.closedBall (0 : Plane) n := by
      rw [mem_closedBall_zero_iff]
      exact hN.trans (by exact_mod_cast hn)
    simp only [hg, indicator_of_mem this]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hgm f hf (Eventually.of_forall hlim)).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  simp only [hg]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
  exact h n

/-- Bounds in `L^p` for the slices of a difference `A_k(s) - A'_k(s)` on `(0, S)` pass to the
difference of the initial traces, for every exponent `p`. -/
theorem eLpNorm_trace_le_of_forall_Ioo {S T : ℝ} {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hS : 0 < S)
    (hST : S < T) (k : Fin 2) {p M : ℝ≥0∞}
    (hM : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) p volume ≤ M) :
    eLpNorm (fun x => X.a k x - X'.a k x) p volume ≤ M := by
  set a : Plane → ℝ := fun x => X.a k x - X'.a k x with ha
  have ham : AEStronglyMeasurable a volume :=
    (X.memLp_a k).aestronglyMeasurable.sub (X'.memLp_a k).aestronglyMeasurable
  refine eLpNorm_le_of_forall_closedBall_plane ham fun n => ?_
  set K : Set Plane := Metric.closedBall 0 n with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  set s : ℕ → ℝ := fun m => S / (m + 2) with hs
  have hmem : ∀ m, s m ∈ Ioo 0 S := fun m => by
    refine ⟨div_pos hS (by positivity), ?_⟩
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hs]
    exact div_lt_self hS (by linarith)
  have hs0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (hmem m).1⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  set u : ℕ → Plane → ℝ := fun m x => A (s m, x) (ex k) - A' (s m, x) (ex k) with hu
  have hsT : ∀ m, s m ∈ Ioo 0 T := fun m => ⟨(hmem m).1, (hmem m).2.trans hST⟩
  have hc : ∀ m, Continuous fun x : Plane => A (s m, x) (ex k) := fun m =>
    continuous_slice_of_continuousOn_slab (h.ym.smooth.continuousOn.clm_apply continuousOn_const)
      (hsT m)
  have hc' : ∀ m, Continuous fun x : Plane => A' (s m, x) (ex k) := fun m =>
    continuous_slice_of_continuousOn_slab (h'.ym.smooth.continuousOn.clm_apply continuousOn_const)
      (hsT m)
  have hum : ∀ m, AEStronglyMeasurable (u m) (volume.restrict K) := fun m =>
    ((hc m).sub (hc' m)).aestronglyMeasurable
  have hL1 : Tendsto (fun m => eLpNorm (u m - a) 1 (volume.restrict K)) atTop (𝓝 0) := by
    have h1 := (h.trace_a k K hKc).comp hs0
    have h2 := (h'.trace_a k K hKc).comp hs0
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ => zero_le) fun m => ?_
    have he : u m - a = (fun x => A (s m, x) (ex k) - X.a k x) -
        fun x => A' (s m, x) (ex k) - X'.a k x := by
      funext x
      simp only [hu, ha, Pi.sub_apply]
      ring
    rw [he]
    exact eLpNorm_sub_le le_rfl
  have htm := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1
  obtain ⟨ns, hns, hae⟩ := htm.exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m => hum (ns m)) a ham.restrict hae).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hM _ (hmem _))

/-- Bounds for the slices of a difference `A_k(s) - A'_k(s)` on `(0, S)` pass to the difference of
the initial traces. -/
theorem eLpNorm_four_trace_le {S T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hS : 0 < S) (hST : S < T)
    (k : Fin 2) {M : ℝ≥0∞}
    (hM : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) 4 volume ≤ M) :
    eLpNorm (fun x => X.a k x - X'.a k x) 4 volume ≤ M :=
  eLpNorm_trace_le_of_forall_Ioo h h' hS hST k hM

/-! ### The magnetic field difference as a heat flow -/

/-- `δF₁₂(r) = e^{rΔ} δF̄` for two caloric solutions. -/
theorem magField_sub_eq_heat {T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hT : 0 < T) {r : ℝ}
    (hr : r ∈ Ioo 0 T) :
    (fun x : Plane => magField A (r, x) - magField A' (r, x)) =
      heat r (fun x => X.F x - X'.F x) := by
  obtain ⟨hB, hm, hF⟩ := diff_flow h h' hT
  funext x
  have h1 := magField_eq_heat hB hm (F₀ := fun x => X.F x - X'.F x)
    (X.memLp_F.sub X'.memLp_F) hr x
  rw [← h1]
  exact (hF (mem_slab.2 hr : ((r, x) : HPlane) ∈ slab T)).symm

/-- `‖∂_j δF₁₂(r)‖_p ≤ 2 (r/2)^{-1/2-(1/2-1/p)} ‖δF₁₂(r/2)‖₂`. -/
theorem eLpNorm_fderiv_heat_F_le (X X' : FEConfig) {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (j : Fin 2) :
    eLpNorm (fun x => fderiv ℝ (heat r (fun x => X.F x - X'.F x)) x (e j)) p volume ≤
      ENNReal.ofReal (2 * (r / 2) ^ (-(1 / 2) - (((2 : ℝ≥0∞)⁻¹).toReal - (p⁻¹).toReal))) *
        eLpNorm (heat (r / 2) (fun x => X.F x - X'.F x)) 2 volume := by
  have hF : MemLp (fun x => X.F x - X'.F x) 2 volume := X.memLp_F.sub X'.memLp_F
  have hadm := Heat.heatAdm_of_memLp one_le_two hF
  have h2 : 0 < r / 2 := by positivity
  have hm : MemLp (heat (r / 2) (fun x => X.F x - X'.F x)) 2 volume :=
    Heat.memLp_heat h2 one_le_two le_rfl hF
  have he := Heat.heat_heat hadm h2 h2
  rw [add_halves] at he
  rw [← he]
  exact Heat.eLpNorm_fderiv_heat_le hm.aestronglyMeasurable h2 one_le_two hp j

/-! ### The transport equation, integrated -/

private lemma curv_swap (A : HConn) (v w : HPlane) : curv A v w = fun z => -curv A w v z := by
  funext z
  simp only [curv]
  ring

private lemma sum_fderiv_curv_eq (A : HConn) (z : HPlane) (k : Fin 2) :
    ∑ l, fderiv ℝ (curv A (ex l) (ex k)) z (ex l) =
      (if k = 0 then -1 else 1) * fderiv ℝ (magField A) z (ex k.rev) := by
  have h1 : curv A (ex 0) (ex 1) = magField A := rfl
  have h2 : curv A (ex 1) (ex 0) = fun y => -magField A y := curv_swap A _ _
  rw [Fin.sum_univ_two]
  fin_cases k
  · simp [h2, fderiv_fun_neg]
  · simp [h1]

/-- The integrated transport equation: `|δA_k(s)| ≤ |δA_k(S)| + ∫_s^S |∂δF₁₂(r)| dr`. -/
theorem enorm_conn_sub_le {S T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hST : S < T) {s : ℝ}
    (hs : s ∈ Ioc 0 S) (x : Plane) (k : Fin 2) :
    ‖(A (s, x) (ex k) - A' (s, x) (ex k)) - (A (S, x) (ex k) - A' (S, x) (ex k))‖ₑ ≤
      ∫⁻ r in Ioo s S, ‖fderiv ℝ (heat r (fun x => X.F x - X'.F x)) x (e k.rev)‖ₑ := by
  have hT : 0 < T := (hs.1.trans_le hs.2).trans hST
  have hsub : ∀ r ∈ Icc s S, r ∈ Ioo 0 T := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt hST⟩
  set g : ℝ → ℝ := fun r => A (r, x) (ex k) - A' (r, x) (ex k) with hg
  set g' : ℝ → ℝ := fun r => (∑ l, fderiv ℝ (curv A (ex l) (ex k)) (r, x) (ex l)) -
    ∑ l, fderiv ℝ (curv A' (ex l) (ex k)) (r, x) (ex l) with hg'
  have hd : ∀ r ∈ uIcc s S, HasDerivAt g (g' r) r := by
    intro r hr
    rw [uIcc_of_le hs.2] at hr
    exact (h.hasDerivAt_conn (hsub r hr) x k).sub (h'.hasDerivAt_conn (hsub r hr) x k)
  have hcont : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab T) →
      ContinuousOn (fun r : ℝ => ∑ l, fderiv ℝ (curv B (ex l) (ex k)) (r, x) (ex l))
        (Icc s S) := by
    intro B hB
    refine continuousOn_finsetSum _ fun l _ => ?_
    have h1 : ContinuousOn (fun z => fderiv ℝ (curv B (ex l) (ex k)) z (ex l)) (slab T) :=
      (contDiffOn_fderiv_apply (isOpen_slab T)
        (contDiffOn_curv (isOpen_slab T) hB (ex l) (ex k)) (ex l)).continuousOn
    exact h1.comp (by fun_prop : Continuous fun r : ℝ => ((r, x) : HPlane)).continuousOn
      fun r hr => mem_slab.2 (hsub r hr)
  have hi : IntervalIntegrable g' volume s S :=
    ContinuousOn.intervalIntegrable_of_Icc hs.2
      ((hcont A h.ym.smooth).sub (hcont A' h'.ym.smooth))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have he : g s - g S = -∫ r in Ioo s S, g' r := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2, hftc]
    ring
  change ‖g s - g S‖ₑ ≤ _
  rw [he, eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hrT := hsub r (Ioo_subset_Icc_self hr)
  have hz : ((r, x) : HPlane) ∈ slab T := mem_slab.2 hrT
  have hdiff : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab T) →
      DifferentiableAt ℝ (magField B) (r, x) := fun B hB =>
    ((contDiffOn_magField (isOpen_slab T) hB).contDiffAt
      ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)
  have hsl : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab T) →
      DifferentiableAt ℝ (fun y : Plane => magField B (r, y)) x := fun B hB =>
    (hdiff B hB).comp x (hasFDerivAt_prodMk_right r x).differentiableAt
  have hval : g' r = (if k = 0 then -1 else 1) *
      fderiv ℝ (heat r (fun x => X.F x - X'.F x)) x (e k.rev) := by
    rw [← magField_sub_eq_heat h h' hT hrT,
      fderiv_fun_sub (hsl A h.ym.smooth) (hsl A' h'.ym.smooth)]
    change _ = _ * (fderiv ℝ (fun y : Plane => magField A (r, y)) x (e k.rev) -
      fderiv ℝ (fun y : Plane => magField A' (r, y)) x (e k.rev))
    rw [HelmholtzTransport.slice_fderiv (hdiff A h.ym.smooth),
      HelmholtzTransport.slice_fderiv (hdiff A' h'.ym.smooth), mul_sub]
    simp only [hg', sum_fderiv_curv_eq]
  change ‖g' r‖ₑ = _
  rw [hval, eNorm_mul]
  have h1 : ‖(if k = 0 then -1 else 1 : ℝ)‖ₑ = 1 := by
    split <;> simp
  rw [h1, one_mul]

end Magnetic
