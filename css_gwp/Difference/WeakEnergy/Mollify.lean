module

public import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
public import css_gwp.Difference.WeakEnergy.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Mollification of a family of functions depending on a parameter

Auxiliary facts for the energy identity of weak solutions (`css_gwp.Difference.WeakEnergy`):
uniform convergence in `L^p` of mollifications of a continuous family, convergence of the bilinear
integrals `∫ w ā b`, and the derivatives of mollifications.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff ComplexConjugate Convolution

public section

namespace Magnetic

variable {S : Set Plane} {t : ℝ} {p q : ℝ≥0∞}

/-- On a finite measure space, convergence in `L^q` implies convergence in `L^p`, `p ≤ q`. -/
theorem tendsto_eLpNorm_of_exponent_le {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] (hpq : p ≤ q) (hp : p ≠ 0) {l : Filter ι} {h : ι → α → E}
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (h i) μ)
    (hc : Tendsto (fun i => eLpNorm (h i) q μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (h i) p μ) l (𝓝 0) := by
  set C : ℝ≥0∞ := μ univ ^ (1 / p.toReal - 1 / q.toReal) with hC
  have hCtop : C ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top _ _)).ne
    rcases eq_or_ne q ⊤ with rfl | hq
    · simp
    have hp' : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
    have h1 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    have h2 : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
    exact sub_nonneg.2 (one_div_le_one_div_of_le h1 h2)
  have h1 := ENNReal.Tendsto.mul_const (b := C) hc (Or.inr hCtop)
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with i hi
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hi

/-- The `L¹` norms of an `L^p`-continuous family on a finite measure space are locally bounded. -/
theorem eventually_integral_norm_le {μ : Measure Plane} [IsFiniteMeasure μ] (hp : 1 ≤ p)
    {h : ℝ → Plane → ℂ} (hm : ∀ᶠ r in 𝓝 t, MemLp (h r) p μ) (hmt : MemLp (h t) p μ)
    (hc : Tendsto (fun r => eLpNorm (fun x => h r x - h t x) p μ) (𝓝 t) (𝓝 0)) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝 t, ∫ x, ‖h r x‖ ∂μ ≤ M := by
  have h1 := tendsto_eLpNorm_of_exponent_le (p := 1) hp one_ne_zero
    (h := fun r x => h r x - h t x)
    (hm.mono fun r hr => (hr.sub hmt).aestronglyMeasurable) hc
  refine ⟨(∫ x, ‖h t x‖ ∂μ) + 1, ?_⟩
  filter_upwards [hm, h1.eventually_le_const zero_lt_one] with r hr hr1
  have hit : Integrable (h t) μ := hmt.integrable hp
  have hir : Integrable (h r) μ := hr.integrable hp
  have h2 : ∫ x, ‖h r x - h t x‖ ∂μ ≤ 1 := by
    have hid : Integrable (fun x => h r x - h t x) μ := hir.sub hit
    rw [integral_norm_eq_lintegral_eNorm hid.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hid.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hr1)
  have h3 : ∫ x, ‖h r x‖ ∂μ ≤ ∫ x, (‖h t x‖ + ‖h r x - h t x‖) ∂μ :=
    integral_mono hir.norm (hit.norm.add (hir.sub hit).norm) fun x =>
      norm_le_norm_add_norm_sub' (h r x) (h t x)
  have h4 : ∫ x, (‖h t x‖ + ‖h r x - h t x‖) ∂μ =
      (∫ x, ‖h t x‖ ∂μ) + ∫ x, ‖h r x - h t x‖ ∂μ := integral_add hit.norm (hir.sub hit).norm
  linarith

/-- A function which is in `L^p(S)` for some `p ≥ 1`, extended by zero, is integrable. -/
theorem integrable_indicator_of_memLp (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) (hp : 1 ≤ p)
    {h : Plane → ℂ} (hh : MemLp h p (volume.restrict S)) : Integrable (S.indicator h) volume := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hSf.lt_top⟩
  exact (integrable_indicator_iff hS).2 (hh.integrable hp)

/-- The mollifications of a family which is continuous in `L^p(S)` at `t` converge in `L^p`,
jointly in the radius and the parameter. -/
theorem tendsto_eLpNorm_moll_indicator (hS : MeasurableSet S)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {u : ℝ → Plane → ℂ}
    (hm : ∀ᶠ r in 𝓝 t, MemLp (u r) p (volume.restrict S))
    (hmt : MemLp (u t) p (volume.restrict S))
    (hc : Tendsto (fun r => eLpNorm (fun x => u r x - u t x) p (volume.restrict S)) (𝓝 t) (𝓝 0)) :
    Tendsto (fun z : ℕ × ℝ =>
        eLpNorm (fun x => moll z.1 (S.indicator (u z.2)) x - S.indicator (u t) x) p volume)
      (atTop ×ˢ 𝓝 t) (𝓝 0) := by
  have ht : MemLp (S.indicator (u t)) p volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hmt
  have h1 := (hc.comp (tendsto_snd (f := atTop (α := ℕ)))).add
    ((tendsto_eLpNorm_moll_sub hp hp' ht).comp (tendsto_fst (g := 𝓝 t)))
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [tendsto_snd.eventually hm] with z hz
  have hr : MemLp (S.indicator (u z.2)) p volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hz
  have hd := hr.sub ht
  have e : (fun x => moll z.1 (S.indicator (u z.2)) x - S.indicator (u t) x) =
      moll z.1 (S.indicator (u z.2) - S.indicator (u t)) +
        (moll z.1 (S.indicator (u t)) - S.indicator (u t)) := by
    rw [moll_sub z.1 (hr.locallyIntegrable hp) (ht.locallyIntegrable hp)]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, sub_add_sub_cancel]
  rw [e]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_moll_le hp hp' z.1 hd).trans_eq ?_
  rw [← indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  rfl

/-- `‖w h̄‖_p ≤ C ‖h‖_p` for `|w| ≤ C`. -/
theorem eLpNorm_mul_conj_le {w h : Plane → ℂ} (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hC : ∀ x, ‖w x‖ ≤ C) (hh : AEStronglyMeasurable h volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => w x * conj (h x)) p volume ≤ ENNReal.ofReal C * eLpNorm h p volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hw.mul (Complex.continuous_conj.comp_aestronglyMeasurable hh))
    (Eventually.of_forall fun x => by
      simp only [Pi.mul_apply, norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) p

/-- `w h̄ ∈ L^p` for `h ∈ L^p`, `p ≠ 0`, and `w` bounded. -/
theorem memLp_mul_conj {w h : Plane → ℂ} (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hC : ∀ x, ‖w x‖ ≤ C) (hp : p ≠ 0) (hh : MemLp h p volume) :
    MemLp (fun x => w x * conj (h x)) p volume :=
  (memLp_iff_eLpNorm_of_ne_zero hp).2
    ((eLpNorm_mul_conj_le hw hC hh.aestronglyMeasurable p).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.eLpNorm_lt_top))

/-- `∫ w ā_i b_i → ∫ w ā b` if `a_i → a` in `L^p`, `b_i → b` in `L^q`, `1/p + 1/q = 1` and `w`
is bounded. -/
theorem tendsto_integral_mul_conj_mul {ι : Type*} {l : Filter ι} [ENNReal.HolderTriple p q 1]
    (hp : 1 ≤ p) (hq : 1 ≤ q) {w : Plane → ℂ} (hw : AEStronglyMeasurable w volume) {C : ℝ}
    (hC : ∀ x, ‖w x‖ ≤ C) {a b : ι → Plane → ℂ} {a₀ b₀ : Plane → ℂ} (ha₀ : MemLp a₀ p volume)
    (hb₀ : MemLp b₀ q volume) (ham : ∀ᶠ i in l, MemLp (a i) p volume)
    (hbm : ∀ᶠ i in l, MemLp (b i) q volume)
    (ha : Tendsto (fun i => eLpNorm (fun x => a i x - a₀ x) p volume) l (𝓝 0))
    (hb : Tendsto (fun i => eLpNorm (fun x => b i x - b₀ x) q volume) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, w x * conj (a i x) * b i x) l (𝓝 (∫ x, w x * conj (a₀ x) * b₀ x)) := by
  have hwle : ∀ {f : Plane → ℂ}, AEStronglyMeasurable f volume →
      eLpNorm (fun x => w x * conj (f x)) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume :=
    fun hf => eLpNorm_mul_conj_le hw hC hf p
  have hmem : ∀ {f : Plane → ℂ}, MemLp f p volume →
      MemLp (fun x => w x * conj (f x)) p volume := fun hf =>
    memLp_mul_conj hw hC (zero_lt_one.trans_le hp).ne' hf
  have hint : ∀ {f g : Plane → ℂ}, MemLp f p volume → MemLp g q volume →
      Integrable (fun x => w x * conj (f x) * g x) volume := fun hf hg =>
    (hmem hf).integrable_mul hg
  refine tendsto_integral_of_L1' (fun x => w x * conj (a₀ x) * b₀ x) ?_ ?_
  · filter_upwards [ham, hbm] with i h1 h2 using hint h1 h2
  have h1 : Tendsto (fun i => eLpNorm (fun x => w x * conj (a i x) - w x * conj (a₀ x)) p volume)
      l (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ha (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [ham] with i hi
    have e : (fun x => w x * conj (a i x) - w x * conj (a₀ x)) =
        fun x => w x * conj (a i x - a₀ x) := by
      funext x
      rw [map_sub, mul_sub]
    rw [e]
    exact hwle (hi.sub ha₀).aestronglyMeasurable
  exact tendsto_eLpNorm_mul_sub (p := p) (q := q) le_rfl hq (hmem ha₀) hb₀
    (ham.mono fun i hi => (hmem hi).aestronglyMeasurable)
    (hbm.mono fun i hi => hi.aestronglyMeasurable) h1 hb

/-- The mollifier vanishes outside the unit ball. -/
theorem mollifier_sub_eq_zero {n : ℕ} {x y : Plane} (h : 1 ≤ dist x y) :
    (mollifier n : Plane → ℝ) (x - y) = 0 ∧ fderiv ℝ (mollifier n : Plane → ℝ) (x - y) = 0 := by
  have hr : (mollifierBump Plane n).rOut < 1 := by
    change 1 / ((n : ℝ) + 2) < 1
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : x - y ∉ tsupport (mollifier n : Plane → ℝ) := by
    rw [tsupport, support_mollifier, closure_ball _ (mollifierBump Plane n).rOut_pos.ne']
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact fun h2 => absurd (h.trans h2) (not_le.2 hr)
  refine ⟨image_eq_zero_of_notMem_tsupport h1, ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun h2 => h1 (tsupport_fderiv_subset ℝ h2)

/-- Derivative of a mollification: the derivative falls on the mollifier. -/
theorem fderiv_moll_eq_integral (n : ℕ) {h : Plane → ℂ} (hh : LocallyIntegrable h volume)
    (v x : Plane) :
    fderiv ℝ (moll n h) x v = ∫ y, fderiv ℝ (mollifier n : Plane → ℝ) (x - y) v • h y := by
  set ρ : Plane → ℝ := mollifier n with hρdef
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hρ : ContDiff ℝ ∞ ρ := contDiff_mollifier n
  have hc : HasCompactSupport ρ := hasCompactSupport_mollifier n
  have h1 : HasFDerivAt (moll n h) ((fderiv ℝ ρ ⋆[L.precompL Plane, volume] h) x) x :=
    hc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) hh x
  have hex := (hc.fderiv ℝ).convolutionExists_left (L.precompL Plane)
    (hρ.continuous_fderiv (by simp)) hh x
  rw [h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  simp only [ContinuousLinearMap.precompL_apply, hL, ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self (fun y => fderiv ℝ ρ (x - y) v • h y) volume x]
  simp only [sub_sub_cancel]

end Magnetic
