module

public import css_gwp.Magnetic.Heat.HeatKernel
public import css_gwp.Magnetic.Heat.HeatOp
public import css_gwp.Magnetic.Parabolic.Norms
public import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Covariant.Iterated
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tools for the linear covariant heat equation

A `W^{2,1}_loc ⊂ L^∞` embedding with constant one, the `L^p` norm of a series, and the vanishing of
the divergence of `e^{sΔ} a` for weakly divergence free `a`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- One dimensional embedding: `‖g 0‖ ≤ ∫₀¹ (‖g t‖ + ‖g' t‖) dt`. -/
theorem enorm_le_lintegral_add_deriv {g g' : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') : ‖g 0‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (‖g t‖ₑ + ‖g' t‖ₑ) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖g 0‖ₑ ≤ ‖g t‖ₑ + ∫⁻ r in Icc (0 : ℝ) 1, ‖g' r‖ₑ := by
    intro t ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun r _ => hg r) (hg'.intervalIntegrable _ _)
    have h0 : g 0 = g t - ∫ r in (0 : ℝ)..t, g' r := by rw [h]; abel
    rw [h0]
    refine eNorm_sub_le.trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_of_le ht.1]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  calc ‖g 0‖ₑ = ∫⁻ _ in Icc (0 : ℝ) 1, ‖g 0‖ₑ := by
        rw [setLIntegral_const, hvol, mul_one]
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (‖g t‖ₑ + ∫⁻ r in Icc (0 : ℝ) 1, ‖g' r‖ₑ) :=
        setLIntegral_mono' measurableSet_Icc h1
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hgc.eNorm.measurable,
          setLIntegral_const, hvol, mul_one]

/-- The embedding along the direction `v`: `‖f x‖ ≤ ∫₀¹ (‖f‖ + ‖∂_v f‖)(x + t v) dt`. -/
theorem enorm_le_lintegral_line {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (x v : Plane) :
    ‖f x‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (‖f (x + t • v)‖ₑ + ‖fderiv ℝ f (x + t • v) v‖ₑ) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
  have hc : Continuous fun t : ℝ => fderiv ℝ f (x + t • v) v :=
    ((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  simpa using enorm_le_lintegral_add_deriv hd hc

/-- The integral over the unit square is bounded by any `L^p` norm. -/
theorem lintegral_square_le {p : ℝ≥0∞} (hp : 1 ≤ p) {h : Plane → ℂ} (hh : Continuous h)
    (x : Plane) :
    (∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1, ‖h (x + a • e 0 + b • e 1)‖ₑ) ≤
      eLpNorm h p volume := by
  set Φ : ℝ × ℝ → Plane := fun q => q.1 • e 0 + q.2 • e 1 with hΦ
  have hmp : MeasurePreserving Φ (volume : Measure (ℝ × ℝ)) volume := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 2)).comp
      (volume_preserving_finTwoArrow ℝ).symm
    have h2 : ((WithLp.toLp 2) ∘ ⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm) = Φ := by
      funext q
      ext i
      fin_cases i <;> simp [Φ, e, MeasurableEquiv.finTwoArrow]
    rwa [h2] at h1
  set s : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hs
  have hvol : (volume.restrict s) univ = 1 := by
    rw [Measure.restrict_apply_univ, hs, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  set k : ℝ × ℝ → ℂ := fun q => h (x + Φ q) with hk
  have hkc : Continuous k := by
    refine hh.comp ?_
    simp only [hΦ]
    fun_prop
  have h1 : (∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1, ‖h (x + a • e 0 + b • e 1)‖ₑ)
      = eLpNorm k 1 (volume.restrict s) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hkc.aestronglyMeasurable, hs, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod _ hkc.eNorm.aemeasurable]
    simp only [hk, hΦ, add_assoc]
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict s) hp
    hkc.aestronglyMeasurable
  rw [hvol, ENNReal.one_rpow, mul_one] at h2
  rw [h1]
  refine h2.trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
  have h3 : MeasurePreserving (fun y : Plane => x + y) volume volume :=
    measurePreserving_add_left volume x
  have h4 : eLpNorm k p volume = eLpNorm (fun y => h (x + y)) p volume :=
    eLpNorm_comp_measurePreserving (hh.comp (by fun_prop)).aestronglyMeasurable hmp
  have h5 : eLpNorm (fun y => h (x + y)) p volume = eLpNorm h p volume :=
    eLpNorm_comp_measurePreserving hh.aestronglyMeasurable h3
  exact (h4.trans h5).le

/-- **`W^{2,1}_loc ⊂ L^∞` on the plane**: `‖f x‖ ≤ ‖f‖_p + ‖∂₁f‖_p + ‖∂₀f‖_p + ‖∂₁∂₀f‖_p`
for every smooth `f` and every `p ∈ [1, ∞]`. -/
theorem enorm_le_sum_eLpNorm_iterD {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : Plane) :
    ‖f x‖ₑ ≤ eLpNorm f p volume + eLpNorm (iterD e [1] f) p volume +
      eLpNorm (iterD e [0] f) p volume + eLpNorm (iterD e [1, 0] f) p volume := by
  have hd : ∀ (g : Plane → ℂ), ContDiff ℝ ∞ g → ∀ v : Plane,
      ContDiff ℝ ∞ fun y => fderiv ℝ g y v := fun g hg v =>
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  set f1 : Plane → ℂ := iterD e [1] f with hf1
  set f0 : Plane → ℂ := iterD e [0] f with hf0
  set f10 : Plane → ℂ := iterD e [1, 0] f with hf10
  have c0 : ContDiff ℝ ∞ f0 := hd f hf (e 0)
  have c1 : ContDiff ℝ ∞ f1 := hd f hf (e 1)
  have c10 : ContDiff ℝ ∞ f10 := hd f0 c0 (e 1)
  set F : Plane → ℝ≥0∞ := fun y => ‖f y‖ₑ + ‖f1 y‖ₑ + ‖f0 y‖ₑ + ‖f10 y‖ₑ with hF
  have hstep : ‖f x‖ₑ ≤
      ∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1, F (x + a • e 0 + b • e 1) := by
    refine (enorm_le_lintegral_line hf x (e 0)).trans (lintegral_mono fun a => ?_)
    have h1 := enorm_le_lintegral_line hf (x + a • e 0) (e 1)
    have h2 := enorm_le_lintegral_line c0 (x + a • e 0) (e 1)
    refine (add_le_add h1 h2).trans ?_
    have hm : Measurable fun b : ℝ => ‖f (x + a • e 0 + b • e 1)‖ₑ +
        ‖fderiv ℝ f (x + a • e 0 + b • e 1) (e 1)‖ₑ :=
      ((hf.continuous.comp (by fun_prop)).eNorm.add (c1.continuous.comp
        (show Continuous fun b : ℝ => x + a • e 0 + b • e 1 by fun_prop)).eNorm).measurable
    rw [← lintegral_add_left hm]
    refine lintegral_mono fun b => le_of_eq ?_
    simp only [hF]
    change (‖f (x + a • e 0 + b • e 1)‖ₑ + ‖f1 (x + a • e 0 + b • e 1)‖ₑ) +
      (‖f0 (x + a • e 0 + b • e 1)‖ₑ + ‖f10 (x + a • e 0 + b • e 1)‖ₑ) = _
    ring
  refine hstep.trans ?_
  have hm : ∀ g : Plane → ℂ, Continuous g →
      Measurable fun q : ℝ × ℝ => ‖g (x + q.1 • e 0 + q.2 • e 1)‖ₑ := fun g hg =>
    (hg.comp (by fun_prop)).eNorm.measurable
  have hsplit : ∀ g h : Plane → ℝ≥0∞, Measurable g →
      (∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1,
        (g (x + a • e 0 + b • e 1) + h (x + a • e 0 + b • e 1))) =
      (∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1, g (x + a • e 0 + b • e 1)) +
        ∫⁻ a in Icc (0 : ℝ) 1, ∫⁻ b in Icc (0 : ℝ) 1, h (x + a • e 0 + b • e 1) := by
    intro g h hg
    have hgm : Measurable fun q : ℝ × ℝ => g (x + q.1 • e 0 + q.2 • e 1) :=
      hg.comp (Continuous.measurable (by fun_prop))
    have h1 : ∀ a : ℝ, Measurable fun b : ℝ => g (x + a • e 0 + b • e 1) := fun a =>
      hgm.comp (f := fun b : ℝ => (a, b)) measurable_prodMk_left
    have h2 : Measurable fun a : ℝ => ∫⁻ b in Icc (0 : ℝ) 1, g (x + a • e 0 + b • e 1) :=
      hgm.lintegral_prod_right'
    rw [← lintegral_add_left h2]
    exact lintegral_congr fun a => lintegral_add_left (h1 a) _
  have m0 : Measurable fun y => ‖f y‖ₑ := hf.continuous.eNorm.measurable
  have m1 : Measurable fun y => ‖f1 y‖ₑ := c1.continuous.eNorm.measurable
  have m2 : Measurable fun y => ‖f0 y‖ₑ := c0.continuous.eNorm.measurable
  simp only [hF]
  rw [hsplit (fun y => ‖f y‖ₑ + ‖f1 y‖ₑ + ‖f0 y‖ₑ) (fun y => ‖f10 y‖ₑ) ((m0.add m1).add m2),
    hsplit (fun y => ‖f y‖ₑ + ‖f1 y‖ₑ) (fun y => ‖f0 y‖ₑ) (m0.add m1),
    hsplit (fun y => ‖f y‖ₑ) (fun y => ‖f1 y‖ₑ) m0]
  exact add_le_add (add_le_add (add_le_add (lintegral_square_le hp hf.continuous x)
    (lintegral_square_le hp c1.continuous x)) (lintegral_square_le hp c0.continuous x))
    (lintegral_square_le hp c10.continuous x)

/-- The `L^p` norm of a pointwise convergent series of measurable functions. -/
theorem eLpNorm_tsum_le_tsum {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℕ → α → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hs : ∀ x, Summable fun n => f n x) :
    eLpNorm (fun x => ∑' n, f n x) p μ ≤ ∑' n, eLpNorm (f n) p μ := by
  have hm : AEStronglyMeasurable (fun x => ∑' n, f n x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N => ∑ n ∈ Finset.range N, f n)
      (fun N => Finset.aestronglyMeasurable_sum _ fun n _ => hf n)
      (Eventually.of_forall fun x => by
        simpa only [Finset.sum_apply] using (hs x).hasSum.tendsto_sum_nat)
  have h := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := μ) (p := p)
    (f := fun N => ∑ n ∈ Finset.range N, f n)
    (fun N => Finset.aestronglyMeasurable_sum _ fun n _ => hf n) (fun x => ∑' n, f n x) hm
    (Eventually.of_forall fun x => by
      simpa only [Finset.sum_apply] using (hs x).hasSum.tendsto_sum_nat)
  refine h.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun N => ?_))
  exact (eLpNorm_sum_le hp).trans (sum_le_tsum _)

/-- **Divergence of the heat extension**: if `div a = 0` weakly, `a ∈ L^q`, then
`∂_j e^{tΔ} a_j = 0` for `t > 0`. -/
theorem sum_fderiv_heat_eq_zero {q : ℝ≥0∞} (hq : 1 ≤ q) {a : Fin 2 → Plane → ℝ}
    (ha : ∀ k, MemLp (a k) q volume) (hdiv : HasWeakDiv a 0) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ∑ j, fderiv ℝ (heat t (a j)) x (e j) = 0 := by
  have hA : ∀ k, Heat.HeatAdm (a k) := fun k => Heat.heatAdm_of_memLp hq (ha k)
  obtain ⟨χ, C, hC, hχ⟩ := exists_spaceCutoff
  have hI : ∀ j, Integrable (fun y => Heat.dHeatKernel j t (x - y) * a j y) := fun j => by
    simpa only [smul_eq_mul] using Heat.integrable_dHeatKernel_smul (hA j) j ht x
  have hK : ∀ j, Integrable (fun y => heatKernel t (x - y) * a j y) := fun j => by
    simpa only [smul_eq_mul] using Heat.integrable_heatKernel_smul (hA j) ht x
  have hKs : ContDiff ℝ ∞ fun y => heatKernel t (x - y) := by
    unfold heatKernel
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).neg.div_const _))
  have hKd : ∀ y j, fderiv ℝ (fun y => heatKernel t (x - y)) y (e j)
      = -Heat.dHeatKernel j t (x - y) := by
    intro y j
    have hk : Differentiable ℝ (heatKernel t) := by
      unfold heatKernel
      exact (contDiff_const.mul (Real.contDiff_exp.comp
        ((contDiff_norm_sq ℝ).neg.div_const _)) : ContDiff ℝ 1 _).differentiable one_ne_zero
    have h : HasFDerivAt (fun y => heatKernel t (x - y))
        ((fderiv ℝ (heatKernel t) (x - y)).comp (-ContinuousLinearMap.id ℝ Plane)) y :=
      (hk _).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    rw [h.fderiv]
    simp [Heat.fderiv_heatKernel ht]
  -- the two pieces of the cut off identity
  set P : ℕ → ℝ := fun n => ∑ j, ∫ y, χ n y * (Heat.dHeatKernel j t (x - y) * a j y) with hP
  set R : ℕ → ℝ := fun n => ∑ j, ∫ y, fderiv ℝ (χ n) y (e j) * (heatKernel t (x - y) * a j y)
    with hR
  have hχm : ∀ n, AEStronglyMeasurable (χ n) volume := fun n =>
    (hχ n).1.continuous.aestronglyMeasurable
  have hdχ : ∀ n j, AEStronglyMeasurable (fun y => fderiv ℝ (χ n) y (e j)) volume := fun n j =>
    (((hχ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hC' : ∀ n : ℕ, C / ((n : ℝ) + 1) ≤ C := fun n =>
    div_le_self hC (by have := n.cast_nonneg (α := ℝ); linarith)
  have hPi : ∀ n j, Integrable (fun y => χ n y * (Heat.dHeatKernel j t (x - y) * a j y)) :=
    fun n j => (hI j).bdd_mul (c := 1) (hχm n) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg ((hχ n).2.2.1 y)]; exact (hχ n).2.2.2.1 y)
  have hRi : ∀ n j, Integrable
      (fun y => fderiv ℝ (χ n) y (e j) * (heatKernel t (x - y) * a j y)) :=
    fun n j => (hK j).bdd_mul (c := C) (hdχ n j) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact ((hχ n).2.2.2.2.2.1 j y).trans (hC' n))
  have hPR : ∀ n, P n = R n := by
    intro n
    have h := hdiv.2 (fun y => χ n y * heatKernel t (x - y)) ((hχ n).1.mul hKs)
      (hχ n).2.1.mul_right
    have h0 : (∫ y, χ n y * heatKernel t (x - y) * (0 : Plane → ℝ) y) = 0 := by simp
    rw [h0, neg_zero] at h
    have hd : ∀ y j, fderiv ℝ (fun y => χ n y * heatKernel t (x - y)) y (e j) =
        fderiv ℝ (χ n) y (e j) * heatKernel t (x - y) -
          χ n y * Heat.dHeatKernel j t (x - y) := by
      intro y j
      rw [fderiv_fun_mul ((hχ n).1.differentiable (by simp) y)
        (hKs.differentiable (by simp) y)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hKd]
      ring
    have he : (fun y => fderiv ℝ (fun y => χ n y * heatKernel t (x - y)) y (e 0) * a 0 y +
          fderiv ℝ (fun y => χ n y * heatKernel t (x - y)) y (e 1) * a 1 y) = fun y =>
        (fderiv ℝ (χ n) y (e 0) * (heatKernel t (x - y) * a 0 y) +
          fderiv ℝ (χ n) y (e 1) * (heatKernel t (x - y) * a 1 y)) -
        (χ n y * (Heat.dHeatKernel 0 t (x - y) * a 0 y) +
          χ n y * (Heat.dHeatKernel 1 t (x - y) * a 1 y)) := by
      funext y
      rw [hd, hd]
      ring
    have hR01 := (hRi n 0).add (hRi n 1)
    have hP01 := (hPi n 0).add (hPi n 1)
    simp only [Pi.add_def] at hR01 hP01
    rw [he, integral_sub hR01 hP01, integral_add (hRi n 0) (hRi n 1),
      integral_add (hPi n 0) (hPi n 1)] at h
    simp only [hP, hR, Fin.sum_univ_two]
    linarith
  have hPlim : Tendsto P atTop (𝓝 (∑ j, ∫ y, Heat.dHeatKernel j t (x - y) * a j y)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖Heat.dHeatKernel j t (x - y) * a j y‖) (fun n => (hPi n j).aestronglyMeasurable)
      (hI j).norm (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [norm_mul, Real.norm_of_nonneg ((hχ n).2.2.1 y)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2.2.1 y)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
      have hn' : ‖y‖ ≤ (n : ℝ) + 1 :=
        (Nat.le_ceil _).trans ((Nat.cast_le.2 hn).trans (by linarith))
      rw [(hχ n).2.2.2.2.1 y hn', one_mul]
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j : Fin 2, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine squeeze_zero_norm (a := fun n : ℕ => C / ((n : ℝ) + 1) *
      ∫ y, ‖heatKernel t (x - y) * a j y‖) (fun n => ?_) ?_
    · rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hK j).norm.const_mul _)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs (fderiv ℝ (χ n) y (e j))]
      exact mul_le_mul_of_nonneg_right ((hχ n).2.2.2.2.2.1 j y) (norm_nonneg _)
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      simp only [mul_one_div, mul_zero] at h
      simpa using h.mul_const (∫ y, ‖heatKernel t (x - y) * a j y‖)
  have hlim : (∑ j, ∫ y, Heat.dHeatKernel j t (x - y) * a j y) = 0 :=
    tendsto_nhds_unique hPlim (hRlim.congr fun n => (hPR n).symm)
  rw [← hlim]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Heat.fderiv_heat_apply (hA j) ht]
  rfl

end Magnetic
