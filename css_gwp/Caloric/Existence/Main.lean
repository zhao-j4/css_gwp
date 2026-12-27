module

public import css_gwp.Caloric.Existence.Flow
public import css_gwp.Caloric.Existence.Gradient
public import css_gwp.Caloric.Equations
public import css_gwp.Magnetic.MaximumPrinciple
public import css_gwp.Magnetic.ExpGrowth
public import css_gwp.Magnetic.HeatEquation

/-!
# The traces and the energy bound for the covariant heat equation with Coulomb data

Given the solution `φ` of the covariant heat equation written through the Duhamel formula, with the
bounds coming from the linear theory in `L^∞ + L⁴`, we show that it is a caloric flow for the data.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

/-! ### The Duhamel term of the derivative -/

/-- `∫₀^s 2 (s-r)^{-1/2} e^{2(s-r)Δ} n(r) dr`. -/
@[expose] noncomputable def dW (n : ℝ → Plane → ℝ≥0∞) (s : ℝ) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ r in Ioo 0 s,
    ENNReal.ofReal (2 * (s - r) ^ (-(1 / 2) : ℝ)) * heatL (2 * (s - r)) (n r) x

/-- Joint measurability of the integrand of `dW`. -/
theorem measurable_dW_integrand {n : ℝ → Plane → ℝ≥0∞} (hn : Measurable (Function.uncurry n)) :
    Measurable fun q : HPlane × ℝ => ENNReal.ofReal (2 * (q.1.1 - q.2) ^ (-(1 / 2) : ℝ)) *
      heatL (2 * (q.1.1 - q.2)) (n q.2) q.1.2 := by
  refine Measurable.mul (by fun_prop) ?_
  have hk : Measurable fun p : (HPlane × ℝ) × Plane =>
      heatKernel (2 * (p.1.1.1 - p.1.2)) (p.1.1.2 - p.2) :=
    measurable_heatKernel_uncurry.comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  have h : Measurable fun p : (HPlane × ℝ) × Plane =>
      ENNReal.ofReal (heatKernel (2 * (p.1.1.1 - p.1.2)) (p.1.1.2 - p.2)) * n p.1.2 p.2 :=
    hk.ennreal_ofReal.mul (hn.comp (Measurable.prodMk (by fun_prop) (by fun_prop)))
  exact h.lintegral_prod_right'

/-- `(s, x) ↦ dW n s x` is measurable. -/
theorem measurable_dW {n : ℝ → Plane → ℝ≥0∞} (hn : Measurable (Function.uncurry n)) :
    Measurable fun z : HPlane => dW n z.1 z.2 := by
  set G : HPlane × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (2 * (q.1.1 - q.2) ^ (-(1 / 2) : ℝ)) *
    heatL (2 * (q.1.1 - q.2)) (n q.2) q.1.2 with hG
  have hGm : Measurable G := measurable_dW_integrand hn
  have hs : MeasurableSet {q : HPlane × ℝ | 0 < q.2 ∧ q.2 < q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  have h : Measurable fun z : HPlane =>
      ∫⁻ r, {q : HPlane × ℝ | 0 < q.2 ∧ q.2 < q.1.1}.indicator G (z, r) :=
    (hGm.indicator hs).lintegral_prod_right'
  have e : (fun z : HPlane => dW n z.1 z.2) =
      fun z => ∫⁻ r, {q : HPlane × ℝ | 0 < q.2 ∧ q.2 < q.1.1}.indicator G (z, r) := by
    funext z
    rw [dW, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun r => rfl
  rw [e]
  exact h

/-- `‖dW n (s)‖_p ≤ 16 M s^{1/2-β}` if `‖n(r)‖_p ≤ M r^{-β}`. -/
theorem eLpNorm_dW_le {n : ℝ → Plane → ℝ≥0∞} (hn : Measurable (Function.uncurry n))
    {p M : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) (hM : M ≠ ⊤) {s β : ℝ} (hs : 0 < s)
    (hβ : β ≤ 1 / 2)
    (h : ∀ᵐ r ∂(volume.restrict (Ioo 0 s)),
      eLpNorm (n r) p volume ≤ M * ENNReal.ofReal (r ^ (-β))) :
    eLpNorm (dW n s) p volume ≤ 16 * M * ENNReal.ofReal (s ^ (1 / 2 - β)) := by
  have hsec : ∀ r, Measurable (n r) := fun r => hn.comp measurable_prodMk_left
  have hjm : Measurable fun q : ℝ × Plane => ENNReal.ofReal (2 * (s - q.1) ^ (-(1 / 2) : ℝ)) *
      heatL (2 * (s - q.1)) (n q.1) q.2 :=
    (measurable_dW_integrand hn).comp (f := fun q : ℝ × Plane => (((s, q.2) : HPlane), q.1))
      (by fun_prop)
  unfold dW
  refine (eLpNorm_lintegral_le hjm.aemeasurable hp1 hp).trans ?_
  have h1 : ∀ᵐ r ∂(volume.restrict (Ioo 0 s)),
      eLpNorm (fun x => ENNReal.ofReal (2 * (s - r) ^ (-(1 / 2) : ℝ)) *
        heatL (2 * (s - r)) (n r) x) p volume ≤
      (2 * M * ENNReal.ofReal (s ^ (1 / 2 - β))) *
        ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hrs
    have hsr : 0 < s - r := sub_pos.2 hrs.2
    have h2 : eLpNorm (fun x => ENNReal.ofReal (2 * (s - r) ^ (-(1 / 2) : ℝ)) *
        heatL (2 * (s - r)) (n r) x) p volume ≤
        ENNReal.ofReal (2 * (s - r) ^ (-(1 / 2) : ℝ)) *
          (M * ENNReal.ofReal (r ^ (-β))) := by
      have hm : AEStronglyMeasurable (heatL (2 * (s - r)) (n r)) volume :=
        (aemeasurable_heatL _ (hsec r).aemeasurable).aestronglyMeasurable
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := heatL (2 * (s - r)) (n r))
        (c := ENNReal.ofReal (2 * (s - r) ^ (-(1 / 2) : ℝ))) p
        (((aemeasurable_heatL _ (hsec r).aemeasurable).const_mul _).aestronglyMeasurable)
        (Eventually.of_forall fun x => by simp only [eNorm_eq_self]; exact le_rfl)).trans
          (mul_le_mul_right ?_ _)
      exact (eLpNorm_heatL_le (by linarith) (hsec r).aemeasurable hp1.le hp).trans hr
    refine h2.trans ?_
    have h3 : r ^ (-β) ≤ s ^ (1 / 2 - β) * r ^ (-(1 / 2) : ℝ) := by
      have e : r ^ (-β) = r ^ (1 / 2 - β) * r ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_add hrs.1]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hrs.1.le hrs.2.le (by linarith)) (Real.rpow_nonneg hrs.1.le _)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (Real.rpow_nonneg hsr.le _),
      ENNReal.ofReal_ofNat]
    refine (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) M) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    ring
  refine (lintegral_mono_ae h1).trans ?_
  have hc : 2 * M * ENNReal.ofReal (s ^ (1 / 2 - β)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM) ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hc]
  have h4 := lintegral_Ioo_beta_le (a := 1 / 2) hs (by norm_num) le_rfl
  rw [sub_self, Real.rpow_zero, mul_one, ENNReal.ofReal_ofNat] at h4
  refine (mul_le_mul_right h4 _).trans_eq ?_
  ring

/-- The Duhamel term of `∂_j φ` is controlled by `dW` of a splitting of the source. -/
theorem lintegral_dheat_le_dW {N : HPlane → ℂ} {n4 n2 : ℝ → Plane → ℝ≥0∞}
    (h4 : Measurable (Function.uncurry n4)) {s : ℝ}
    (hN : ∀ r ∈ Ioo 0 s, MemLp (fun y => N (r, y)) 4 volume)
    (hb : ∀ᵐ r ∂(volume.restrict (Ioo 0 s)), ∀ᵐ y, ‖N (r, y)‖ₑ ≤ n4 r y + n2 r y)
    (x : Plane) (j : Fin 2) :
    ∫⁻ r in Ioo 0 s, ‖fderiv ℝ (heat (s - r) (fun y => N (r, y))) x (e j)‖ₑ ≤
      dW n4 s x + dW n2 s x := by
  have hm : ∀ n : ℝ → Plane → ℝ≥0∞, Measurable (Function.uncurry n) → Measurable fun r =>
      ENNReal.ofReal (2 * (s - r) ^ (-(1 / 2) : ℝ)) * heatL (2 * (s - r)) (n r) x :=
    fun n hn => (measurable_dW_integrand hn).comp (f := fun r : ℝ => (((s, x) : HPlane), r))
      (by fun_prop)
  rw [dW, dW, ← lintegral_add_left (hm n4 h4)]
  refine lintegral_mono_ae ?_
  filter_upwards [hb, ae_restrict_mem measurableSet_Ioo] with r hr hrs
  have hsr : 0 < s - r := sub_pos.2 hrs.2
  refine (enorm_fderiv_heat_le (heatAdm_of_memLp (by norm_num) (hN r hrs)) hsr j x).trans ?_
  have hsec : ∀ n : ℝ → Plane → ℝ≥0∞, Measurable (Function.uncurry n) → Measurable (n r) :=
    fun n hn => hn.comp measurable_prodMk_left
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  refine (heatL_mono _ hr x).trans_eq ?_
  unfold heatL
  simp only [mul_add]
  exact lintegral_add_left ((measurable_ofReal_heatKernel_sub _ x).mul (hsec n4 h4)) _

/-! ### Elementary consequences of a splitting -/

/-- An `L⁴ + L²` bound gives an `L²` bound on sets of finite measure. -/
theorem eLpNorm_restrict_two_le_of_split {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    {M : ℝ≥0∞} (hf : Split M f) (hfm : AEStronglyMeasurable f volume) (K : Set Plane) :
    eLpNorm f 2 (volume.restrict K) ≤ M * (volume K ^ (1 / 4 : ℝ) + 1) := by
  obtain ⟨h4, h2, m4, m2, hb, n4, n2⟩ := hf
  have h1 : eLpNorm f 2 (volume.restrict K) ≤
      eLpNorm (h4 + h2) 2 (volume.restrict K) :=
    eLpNorm_mono_eNorm_ae hfm.restrict (ae_restrict_of_ae (hb.mono fun x hx => by
      simpa only [Pi.add_apply, eNorm_eq_self] using hx))
  refine h1.trans ((eLpNorm_add_le one_le_two).trans ?_)
  have h3 : eLpNorm h4 2 (volume.restrict K) ≤
      eLpNorm h4 4 (volume.restrict K) * volume K ^ (1 / 4 : ℝ) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (p := 2) (q := 4)
      (by norm_num) m4.aestronglyMeasurable.restrict
    rw [Measure.restrict_apply_univ] at this
    refine this.trans_eq ?_
    congr 2
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num
  rw [mul_add, mul_one]
  refine add_le_add (h3.trans (mul_le_mul_left ?_ _)) ?_
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans n4
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans n2

/-- Hölder `L⁴ × L⁴ → L²`. -/
theorem eLpNorm_mul_four {μ : Measure Plane} {f g : Plane → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  exact eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf hg

/-- `‖c f‖_p ≤ B ‖f‖_p` if `|c| ≤ B`. -/
theorem eLpNorm_mul_bdd {μ : Measure Plane} {c f : Plane → ℂ} {B p : ℝ≥0∞}
    (hc : AEStronglyMeasurable c μ) (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖c x‖ₑ ≤ B) :
    eLpNorm (fun x => c x * f x) p μ ≤ B * eLpNorm f p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hc.mul hf) (h.mono fun x hx => by
    rw [eNorm_mul]; exact mul_le_mul_left hx _)

/-- A function with a splitting on each slice has exponential growth. -/
theorem expGrowth_of_split {S : ℝ} {U : HPlane → ℂ} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ s ∈ Ioo 0 S, Split M fun x => U (s, x))
    (hU : AEStronglyMeasurable U (volume.restrict (slab S))) : ExpGrowth S U := by
  have hvol : (volume.restrict (slab S) : Measure HPlane) =
      (volume.restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  set w : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-1 * ‖x‖)) with hw
  have hwm : Measurable w := by fun_prop
  have hwp : ∀ q : ℝ≥0∞, q ≠ 0 → eLpNorm w q volume < ⊤ := by
    intro q hq
    have h1 := memLp_wt (ε := 1) one_pos hq
    have h2 : MemLp (fun x : Plane => Real.exp (-1 * ‖x‖)) q volume := by
      refine MemLp.of_le_mul (c := Real.exp 1) h1 (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (wt_pos _ _).le, wt,
        ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [norm_nonneg x]
      linarith
    have h3 : eLpNorm w q volume = eLpNorm (fun x : Plane => Real.exp (-1 * ‖x‖)) q volume := by
      rw [← eLpNorm_eNorm _ h2.aestronglyMeasurable]
      refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hw, Real.eNorm_of_nonneg (Real.exp_pos _).le]
    rw [h3]
    exact h2.eLpNorm_lt_top
  set C := eLpNorm w (4 / 3) volume * M + eLpNorm w 2 volume * M with hC
  have hC' : C ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (hwp _ (ENNReal.div_pos (by norm_num) (by norm_num)).ne').ne hM,
      ENNReal.mul_ne_top (hwp _ two_ne_zero).ne hM⟩
  have hslice : ∀ s ∈ Ioo 0 S, ∫⁻ x, w x * ‖U (s, x)‖ₑ ≤ C := by
    intro s hs
    obtain ⟨h4, h2, m4, m2, hb, n4, n2⟩ := h s hs
    have h43 : (4 / 3 : ℝ).HolderConjugate 4 := by constructor <;> norm_num
    have e43 : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by simp [ENNReal.toReal_div]
    have h43t : (4 / 3 : ℝ≥0∞) ≠ ⊤ := (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
    have h430 : (4 / 3 : ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
    have i4 : ∫⁻ x, w x * h4 x ≤ eLpNorm w (4 / 3) volume * eLpNorm h4 4 volume := by
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume h43 hwm.aemeasurable m4).trans_eq ?_
      rw [eLpNorm_ennreal hwm.aemeasurable h430 h43t, eLpNorm_ennreal m4 (by norm_num)
        (by norm_num), e43, ENNReal.toReal_ofNat]
    have i2 : ∫⁻ x, w x * h2 x ≤ eLpNorm w 2 volume * eLpNorm h2 2 volume := by
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hwm.aemeasurable m2).trans_eq ?_
      rw [eLpNorm_ennreal hwm.aemeasurable two_ne_zero ENNReal.ofNat_ne_top,
        eLpNorm_ennreal m2 two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    calc ∫⁻ x, w x * ‖U (s, x)‖ₑ ≤ ∫⁻ x, (w x * h4 x + w x * h2 x) :=
          lintegral_mono_ae (hb.mono fun x hx => by
            rw [← mul_add]; exact mul_le_mul_right hx _)
      _ = (∫⁻ x, w x * h4 x) + ∫⁻ x, w x * h2 x :=
          lintegral_add_left' (hwm.aemeasurable.mul m4) _
      _ ≤ C := add_le_add (i4.trans (mul_le_mul_right n4 _)) (i2.trans (mul_le_mul_right n2 _))
  refine ⟨1, ?_⟩
  have hm : AEMeasurable (fun z : HPlane => w z.2 * ‖U z‖ₑ)
      ((volume.restrict (Ioo 0 S)).prod volume) :=
    (hwm.comp measurable_snd).aemeasurable.mul (hvol ▸ hU.eNorm)
  change ∫⁻ z in slab S, w z.2 * ‖U z‖ₑ < ⊤
  rw [hvol, lintegral_prod _ hm]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hslice) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top hC'.lt_top measure_Ioo_lt_top

end Magnetic.Existence
