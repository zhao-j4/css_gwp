module

public import css_gwp.Conclusion.Basic
public import css_gwp.Caloric.ExtDefs
public import css_gwp.Picard.Defs
import css_gwp.Conclusion.Limit.Fields
import css_gwp.Conclusion.Limit.Complete
import css_gwp.Picard.Contraction.Basic
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Section 11: limits of gauge transformations

If two sequences of finite-energy configurations converge in `dist_𝔈`, and are related by gauge
transformations with gauge functions which are Cauchy in `H²`, then the limits are gauge
equivalent.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

private theorem limit_exists_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane}
    {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → Plane → E} {g : Plane → E}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k => f (ns k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm hp h).exists_seq_tendsto_ae

/-- The limit of gauge transformations which converge in `H²`: the limits of the two sequences of
configurations are related by a gauge transformation with `χ ∈ L²` and `∇χ ∈ L²`. Section 11. -/
theorem exists_gauge_limit {Z Zt : ℕ → FEConfig} {Y Yt : FEConfig} {θ : ℕ → Plane → ℝ}
    (hθ : ∀ n, Hinf (θ n))
    (hZt : ∀ n, (∀ k, (Zt n).a k =ᵐ[volume] fun x => (Z n).a k x + fderiv ℝ (θ n) x (e k)) ∧
      (Zt n).φ =ᵐ[volume] gaugeΦ (θ n) (Z n).φ)
    (h1 : Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0))
    (h2 : Tendsto (fun n => distE (Zt n) Yt) atTop (𝓝 0))
    (h3 : Tendsto (fun p : ℕ × ℕ => hNorm 2 (fun x => θ p.1 x - θ p.2 x)) atTop (𝓝 0)) :
    ∃ g : Gauge, IsGaugeTransform g Y Yt ∧ MemLp g.χ 2 volume ∧ ∀ k, MemLp (g.dχ k) 2 volume := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hsm : ∀ n, ContDiff ℝ ∞ (θ n) := fun n => (hθ n).1
  have hθ2 : ∀ n, MemLp (θ n) 2 volume := fun n => by
    simpa [iterD] using (hθ n).2 []
  have hdθ : ∀ n k, MemLp (fun x => fderiv ℝ (θ n) x (e k)) 2 volume := fun n k => by
    simpa [iterD] using (hθ n).2 [k]
  -- the gradient norms are controlled by `H²`
  have hle : ∀ n, n ≤ 2 → ∀ f : Plane → ℝ, gradNorm n 2 f ≤ hNorm 2 f := fun n hn f =>
    Finset.single_le_sum (f := fun n => gradNorm n 2 f) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have c0 : Tendsto (fun p : ℕ × ℕ => eLpNorm (fun x => θ p.1 x - θ p.2 x) 2 volume) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun p => ?_
    rw [← Contraction.gradNorm_zero']
    exact hle 0 (by norm_num) _
  have c1 : ∀ k, Tendsto (fun p : ℕ × ℕ => eLpNorm
      (fun x => fderiv ℝ (θ p.1) x (e k) - fderiv ℝ (θ p.2) x (e k)) 2 volume) atTop (𝓝 0) := by
    intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun p => ?_
    refine le_trans ?_ (hle 1 (by norm_num) _)
    rw [Contraction.gradNorm_one']
    have e1 : (fun x => fderiv ℝ (θ p.1) x (e k) - fderiv ℝ (θ p.2) x (e k)) =
        fun x => fderiv ℝ (fun y => θ p.1 y - θ p.2 y) x (e k) := by
      funext x
      rw [fderiv_fun_sub ((hsm p.1).differentiable (by simp) x)
        ((hsm p.2).differentiable (by simp) x)]
      rfl
    rw [e1]
    exact Finset.single_le_sum
      (f := fun j => eLpNorm (fun x => fderiv ℝ (fun y => θ p.1 y - θ p.2 y) x (e j)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  obtain ⟨χ, hχ, hχt⟩ := exists_memLp_limit_of_cauchy (p := 2) hθ2 c0
  have hw : ∀ k, ∃ w : Plane → ℝ, MemLp w 2 volume ∧ Tendsto (fun n =>
      eLpNorm (fun x => fderiv ℝ (θ n) x (e k) - w x) 2 volume) atTop (𝓝 0) := fun k =>
    exists_memLp_limit_of_cauchy (p := 2) (fun n => hdθ n k) (c1 k)
  choose w hw hwt using hw
  set dχ : Fin 2 → Plane → ℝ := fun k x => Yt.a k x - Y.a k x with hdχ
  -- the difference of the potentials converges in `L⁴`
  have c4 : ∀ k, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (θ n) x (e k) - dχ k x) 4 volume)
      atTop (𝓝 0) := by
    intro k
    have h := h2.add h1
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    have e1 : (fun x => fderiv ℝ (θ n) x (e k) - dχ k x) =ᵐ[volume]
        (fun x => (Zt n).a k x - Yt.a k x) - fun x => (Z n).a k x - Y.a k x := by
      filter_upwards [(hZt n).1 k] with x hx
      simp only [hdχ, Pi.sub_apply, hx]
      ring
    rw [eLpNorm_congr_ae e1]
    exact (eLpNorm_sub_le (by norm_num)).trans
      (add_le_add (eLpNorm_a_le_distE _ _ k) (eLpNorm_a_le_distE _ _ k))
  have hwd : ∀ k, w k =ᵐ[volume] dχ k := by
    intro k
    obtain ⟨ns, hns, hae⟩ := limit_exists_ae two_ne_zero (hwt k)
    obtain ⟨ms, _, hae'⟩ := limit_exists_ae (p := 4) (by norm_num)
      ((c4 k).comp hns.tendsto_atTop)
    filter_upwards [hae, hae'] with x hx hx'
    exact tendsto_nhds_unique (hx.comp (StrictMono.tendsto_atTop ‹_›)) hx'
  -- the weak derivative of the limit
  have hloc : ∀ (u : ℕ → Plane → ℝ) (u₀ : Plane → ℝ), (∀ n, MemLp (u n) 2 volume) →
      MemLp u₀ 2 volume → Tendsto (fun n => eLpNorm (fun x => u n x - u₀ x) 2 volume) atTop (𝓝 0) →
      ∀ K : Set Plane, IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => u n x - u₀ x) 1 (volume.restrict K)) atTop (𝓝 0) := by
    intro u u₀ hu hu₀ ht K hK
    refine tendsto_eLpNorm_one_of_restrict one_le_two hK.measure_lt_top.ne
      (Eventually.of_forall fun n => ((hu n).sub hu₀).aestronglyMeasurable.restrict) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
  have wd : ∀ k, HasWeakDeriv univ (e k) χ (dχ k) := by
    intro k
    have h : HasWeakDeriv univ (e k) χ (w k) :=
      HasWeakDeriv.of_tendsto_eLpNorm_one (l := atTop)
        (fun n => hasWeakDeriv_of_contDiffOn isOpen_univ
          ((hsm n).of_le (by exact_mod_cast le_top)).contDiffOn (e k))
        (hχ.locallyIntegrable one_le_two) ((hw k).locallyIntegrable one_le_two)
        (hloc _ _ hθ2 hχ hχt) (hloc _ _ (fun n => hdθ n k) (hw k) (hwt k))
    exact HasWeakDeriv.congr_ae h EventuallyEq.rfl (ae_restrict_of_ae (hwd k))
  let g : Gauge :=
    { χ := χ, dχ := dχ, ddχ := fun j k x => Yt.da j k x - Y.da j k x
      weak_d := wd
      weak_dd := fun j k => (Yt.weak_da j k).sub (Y.weak_da j k)
      memLp_d := fun k => (Yt.memLp_a k).sub (Y.memLp_a k)
      memLp_dd := fun j k => (Yt.memLp_da j k).sub (Y.memLp_da j k) }
  refine ⟨g, ⟨fun k => Eventually.of_forall fun x => ?_, ?_⟩, hχ,
    fun k => (hw k).ae_eq (hwd k)⟩
  · change Yt.a k x = Y.a k x + (Yt.a k x - Y.a k x)
    ring
  -- the scalar fields, on each ball
  have hball : ∀ m : ℕ, ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : Plane) m),
      Yt.φ x = g.phase x * Y.φ x := by
    intro m
    have hK : volume (Metric.closedBall (0 : Plane) m) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    obtain ⟨n1, hn1, a1⟩ := limit_exists_ae two_ne_zero (tendsto_distE_φ h1 hK)
    obtain ⟨n2, hn2, a2⟩ := limit_exists_ae two_ne_zero
      ((tendsto_distE_φ h2 hK).comp hn1.tendsto_atTop)
    obtain ⟨n3, hn3, a3⟩ := limit_exists_ae (μ := volume.restrict (Metric.closedBall 0 m))
      two_ne_zero (f := fun n => θ (n1 (n2 n))) (g := χ)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hχt.comp (hn1.comp hn2).tendsto_atTop) (fun _ => zero_le)
        fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hZ : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : Plane) m), ∀ n,
        (Zt n).φ x = gaugeΦ (θ n) (Z n).φ x :=
      ae_restrict_of_ae (ae_all_iff.2 fun n => (hZt n).2)
    filter_upwards [a1, a2, a3, hZ] with x x1 x2 x3 x4
    have t1 := x1.comp (hn2.comp hn3).tendsto_atTop
    have t2 := x2.comp hn3.tendsto_atTop
    have t3 : Tendsto (fun k => gaugeΦ (θ (n1 (n2 (n3 k)))) (Z (n1 (n2 (n3 k)))).φ x) atTop
        (𝓝 (g.phase x * Y.φ x)) := by
      have hc : Continuous fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)) := by fun_prop
      exact ((hc.tendsto (χ x)).comp x3).mul t1
    exact tendsto_nhds_unique t2 (t3.congr fun k => (x4 _).symm)
  have hall := (ae_restrict_iUnion_iff (μ := volume)
    (fun m : ℕ => Metric.closedBall (0 : Plane) m) _).2 hball
  rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at hall

end Magnetic
