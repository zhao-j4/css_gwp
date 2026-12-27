module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.Existence.Solution
import css_gwp.Caloric.LinearSolution
import css_gwp.Caloric.PicardStep
import css_gwp.Magnetic.MaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Existence for the covariant heat equation in caloric gauge

For finite-energy data in Coulomb gauge the connection is the heat flow `A(s) = e^{sΔ} a`, and the
scalar field is the sum of the two solutions of the linear covariant heat equation with data in
`L^∞` and in `L⁴` (the existence part of `lem:lwp-heat`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Magnetic.Heat Magnetic.Existence

/-- The free heat flow solves the heat equation. -/
private lemma heatEq_free {f : Plane → ℂ} (hf : HeatAdm f) {S : ℝ} {z : HPlane}
    (hz : z ∈ slab S) :
    fderiv ℝ (fun w : HPlane => heat w.1 f w.2) z es -
      lap ex (fun w : HPlane => heat w.1 f w.2) z = 0 := by
  set H : HPlane → ℂ := fun w => heat w.1 f w.2 with hH
  have hs : 0 < z.1 := hz.1.1
  have hsm : ContDiffOn ℝ ∞ H (slab S) :=
    (contDiffOn_heat hf).mono (prod_mono (fun _ h => h.1) Subset.rfl)
  have hdiff : ∀ y ∈ slab S, DifferentiableAt ℝ H y := fun y hy =>
    (hsm.contDiffAt ((isOpen_slab' S).mem_nhds hy)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun τ => heat τ f z.2) (fderiv ℝ H z es) z.1 := by
    have h0 : HasDerivAt (fun τ : ℝ => ((τ, z.2) : HPlane)) es z.1 :=
      HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2)
    exact (hdiff z hz).hasFDerivAt.comp_hasDerivAt z.1 h0
  rw [sub_eq_zero, h1.unique (hasDerivAt_heat_time hf hs z.2)]
  unfold lap
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ H y (ex l)) z := by
    have h : ContDiffOn ℝ ∞ (fun y => fderiv ℝ H y (ex l)) (slab S) :=
      (hsm.fderiv_of_isOpen (isOpen_slab' S) (by simp)).clm_apply contDiffOn_const
    exact (h.contDiffAt ((isOpen_slab' S).mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_ex_slice hd]
  congr 2
  funext y
  have hz' : ((z.1, y) : HPlane) ∈ slab S := ⟨hz.1, mem_univ _⟩
  rw [fderiv_ex_slice (hdiff _ hz')]

/-- A smooth solution of the heat equation on the slab whose `L^p` norms are `O(s^{1/4})` is
zero. -/
private lemma heatEq_zero {S : ℝ} {D : HPlane → ℂ} {p C : ℝ≥0∞} (hp : 1 ≤ p) (hC : C ≠ ⊤)
    (hD : ContDiffOn ℝ ∞ D (slab S))
    (heq : ∀ z ∈ slab S, fderiv ℝ D z es - lap ex D z = 0)
    (hb : ∀ s ∈ Ioo 0 S, eLpNorm (fun x => D (s, x)) p volume ≤
      C * ENNReal.ofReal (s ^ (1 / 4 : ℝ))) :
    ∀ z ∈ slab S, D z = 0 := by
  intro z hz
  have hslab : MeasurableSet (slab S) := measurableSet_Ioo.prod MeasurableSet.univ
  have hm : ∀ s ∈ Ioo 0 S, AEStronglyMeasurable (fun x => D (s, x)) volume := fun s hs =>
    (hD.continuousOn.comp_continuous (Continuous.prodMk_right s)
      fun y => ⟨hs, mem_univ _⟩).aestronglyMeasurable
  have hS : 0 < S := hz.1.1.trans hz.1.2
  have htr : HasTrace 1 D 0 := by
    intro K hK
    have he : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
      rw [ENNReal.toReal_one, div_one, sub_nonneg]
      by_cases hpt : p = ⊤
      · simp [hpt]
      have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
      exact (div_le_one (by linarith)).2 h1
    set V := volume K ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) with hV
    have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he hK.measure_lt_top.ne
    have h1 : Tendsto (fun s : ℝ => s ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.const_mul (a := C * V) (ENNReal.tendsto_ofReal h1)
      (Or.inr (ENNReal.mul_ne_top hC hVt))
    rw [ENNReal.ofReal_zero, mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have e : (fun x => D (s, x) - (0 : Plane → ℂ) x) = fun x => D (s, x) := by
      funext x; simp
    rw [e]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) hp
      (hm s hs).restrict
    rw [Measure.restrict_apply_univ] at h
    refine h.trans ((mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hb s hs)) _).trans_eq ?_)
    ring
  have hgrow : ExpGrowth S D := by
    refine expGrowth_of_eLpNorm hp (hD.continuousOn.aestronglyMeasurable hslab) ?_
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo (g := fun _ =>
      C * ENNReal.ofReal (S ^ (1 / 4 : ℝ))) fun s hs => (hb s hs).trans ?_) ?_
    · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow hs.1.le hs.2.le (by norm_num))) _
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top)
        measure_Ioo_lt_top
  have hcov : ∀ (d : HPlane) (Φ : HPlane → ℂ),
      covD (0 : HPlane → HPlane →L[ℝ] ℝ) d Φ = fun y => fderiv ℝ Φ y d := by
    intro d Φ
    funext y
    simp [covD]
  have hpar : ∀ y ∈ slab S, parOp (0 : HPlane → HPlane →L[ℝ] ℝ) D y = 0 := by
    intro y hy
    rw [← heq y hy]
    simp only [parOp, covLap, lap, hcov]
  have h := parabolic_maximum_principle (S := S) (A := 0) (Φ := D) (Φ₀ := 0) contDiffOn_const
    (contDiffOn_infty.1 hD 2) hgrow htr hz.1 z.2
  have h0 : heatL z.1 (fun y => ‖(0 : Plane → ℂ) y‖ₑ) z.2 = 0 := by
    simp [heatL]
  have h1 : ∫⁻ s' in Ioo 0 z.1,
      heatL (z.1 - s') (fun y => ‖parOp (0 : HPlane → HPlane →L[ℝ] ℝ) D (s', y)‖ₑ) z.2 = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s' hs' => ?_).trans lintegral_zero
    have e : (fun y => ‖parOp (0 : HPlane → HPlane →L[ℝ] ℝ) D (s', y)‖ₑ) = fun _ => 0 :=
      funext fun y => by
        rw [hpar (s', y) ⟨⟨hs'.1, hs'.2.trans hz.1.2⟩, mem_univ _⟩, eNorm_zero]
    rw [e]
    simp [heatL]
  rw [h0, h1, add_zero] at h
  simpa using h

/-- The linear solution, with the bounds needed for the traces. -/
private lemma linSol_of {X : FEConfig} (hX : X.IsCoulomb) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u₀ : Plane → ℂ} (hm : StronglyMeasurable u₀) (h₀ : MemLp u₀ p volume) :
    ∃ U : HPlane → ℂ, ∀ S, 0 < S → ∃ B₀ : ℝ≥0∞, B₀ ≠ ⊤ ∧
      ∀ B, B₀ ≤ B → LinSol X.a S p u₀ B U := by
  obtain ⟨U, hUs, hUeq, hUn, hUnear⟩ :=
    exists_linear_solution X.memLp_a (hasWeakDiv_of_coulomb hX) hp h₀
  refine ⟨U, fun S hS => ?_⟩
  have hdiv := hasWeakDiv_of_coulomb hX
  obtain ⟨Cn, hCn⟩ := hUnear S hS
  have hsm : ContDiffOn ℝ ∞ U (slab S) :=
    hUs.mono (prod_mono (fun _ h => h.1) Subset.rfl)
  have heq : ∀ z ∈ slab S, parOp (heatConn X.a) U z = 0 := fun z hz => hUeq z hz.1.1
  set N := picardNorm S 0 1 p U with hN
  have hNt : N ≠ ⊤ := (hUn S hS 1).ne
  obtain ⟨hpic1, -, C, hpic3⟩ := picard_step X.memLp_a hdiv hS hp
  have hfin : ∀ k, picardNorm S 0 k p U < ⊤ := hUn S hS
  obtain ⟨hws, hweq⟩ := hpic1 U hsm hfin
  set w := duhamel (picardSource (heatConn X.a) U) with hw
  -- the two norms in `picardNorm`
  have hsum : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => U (r, x)) p volume +
      ENNReal.ofReal (r ^ (1 / 2 : ℝ)) *
        ∑ J : Fin 1 → Fin 2, eLpNorm (fun x => iterCovD 0 ex (List.ofFn J) U (r, x)) p volume ≤
      N := by
    intro r hr
    refine le_trans (le_of_eq ?_) (le_supNorm (g := fun s =>
      ENNReal.ofReal (Real.exp (-(0 * s))) * ∑ m ∈ Finset.range (1 + 1), parNorm 0 0 m p U s) hr)
    simp [Finset.sum_range_succ, parNorm]
  have hbound : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => U (r, x)) p volume ≤ N := fun r hr =>
    le_self_add.trans (hsum r hr)
  have hgrad : ∀ r ∈ Ioo 0 S, ∀ j, eLpNorm (fun x => fderiv ℝ U (r, x) (ex j)) p volume ≤
      N * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
    intro r hr j
    have h := le_add_self.trans (hsum r hr)
    have h1 : eLpNorm (fun x => fderiv ℝ U (r, x) (ex j)) p volume ≤
        ∑ J : Fin 1 → Fin 2, eLpNorm (fun x => iterCovD 0 ex (List.ofFn J) U (r, x)) p volume := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 =>
        eLpNorm (fun x => iterCovD 0 ex (List.ofFn J) U (r, x)) p volume)
        (a := fun _ => j) (fun _ _ => zero_le)
        (Finset.mem_univ (fun _ => j)))
      congr 1
      funext x
      simp [List.ofFn_succ, iterCovD, covD]
    have h2 := (mul_le_mul_right h1 (ENNReal.ofReal (r ^ (1 / 2 : ℝ)))).trans h
    have e : ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (r ^ (1 / 2 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc eLpNorm (fun x => fderiv ℝ U (r, x) (ex j)) p volume
        = ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (r ^ (1 / 2 : ℝ)) *
            eLpNorm (fun x => fderiv ℝ U (r, x) (ex j)) p volume) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * N := mul_le_mul_right h2 _
      _ = N * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := mul_comm _ _
  -- the Duhamel formula
  have hadm : HeatAdm u₀ := heatAdm_of_memLp hp h₀
  set H : HPlane → ℂ := fun z => heat z.1 u₀ z.2 with hH
  have hHs : ContDiffOn ℝ ∞ H (slab S) :=
    (contDiffOn_heat hadm).mono (prod_mono (fun _ h => h.1) Subset.rfl)
  set D : HPlane → ℂ := U - H - w with hD
  have hDs : ContDiffOn ℝ ∞ D (slab S) := (hsm.sub hHs).sub hws
  have hDeq : ∀ z ∈ slab S, fderiv ℝ D z es - lap ex D z = 0 := by
    intro z hz
    have hopen := isOpen_slab' S
    have hd : ∀ f : HPlane → ℂ, ContDiffOn ℝ ∞ f (slab S) → ∀ y ∈ slab S,
        DifferentiableAt ℝ f y := fun f hf y hy =>
      (hf.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
    have hsub : ∀ f g : HPlane → ℂ, ContDiffOn ℝ ∞ f (slab S) → ContDiffOn ℝ ∞ g (slab S) →
        fderiv ℝ (f - g) z es - lap ex (f - g) z =
          (fderiv ℝ f z es - lap ex f z) - (fderiv ℝ g z es - lap ex g z) := by
      intro f g hf hg
      have h2 : ∀ l : Fin 2, fderiv ℝ (fun y => fderiv ℝ (f - g) y (ex l)) z (ex l) =
          fderiv ℝ (fun y => fderiv ℝ f y (ex l)) z (ex l) -
            fderiv ℝ (fun y => fderiv ℝ g y (ex l)) z (ex l) := by
        intro l
        have e : (fun y => fderiv ℝ (f - g) y (ex l)) =ᶠ[𝓝 z]
            fun y => fderiv ℝ f y (ex l) - fderiv ℝ g y (ex l) := by
          filter_upwards [hopen.mem_nhds hz] with y hy
          rw [fderiv_sub (hd f hf y hy) (hd g hg y hy), sub_apply]
        have hd' : ∀ f : HPlane → ℂ, ContDiffOn ℝ ∞ f (slab S) →
            DifferentiableAt ℝ (fun y => fderiv ℝ f y (ex l)) z := fun f hf =>
          hd _ ((hf.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const) z hz
        rw [e.fderiv_eq, fderiv_fun_sub (hd' f hf) (hd' g hg), sub_apply]
      unfold lap
      rw [fderiv_sub (hd f hf z hz) (hd g hg z hz), sub_apply,
        Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_sub_distrib]
      ring
    have hUeq' : fderiv ℝ U z es - lap ex U z = picardSource (heatConn X.a) U z := by
      have h := LinearSeries.parOp_heatConn X.memLp_a hdiv hUs
        (LinearSeries.halfSpace_slab S hz)
      rw [heq z hz] at h
      exact sub_eq_zero.1 h.symm
    have hUH : ContDiffOn ℝ ∞ (U - H) (slab S) := hsm.sub hHs
    rw [hD, hsub _ _ hUH hws, hsub _ _ hsm hHs, hUeq', hweq z hz,
      heatEq_free hadm hz]
    ring
  have hDb : ∀ s ∈ Ioo 0 S, eLpNorm (fun x => D (s, x)) p volume ≤
      (Cn + C * N) * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) := by
    intro s hs
    have hm : ∀ f : HPlane → ℂ, ContDiffOn ℝ ∞ f (slab S) →
        AEStronglyMeasurable (fun x => f (s, x)) volume := fun f hf =>
      (hf.continuousOn.comp_continuous (Continuous.prodMk_right s)
        fun y => ⟨hs, mem_univ _⟩).aestronglyMeasurable
    have e : (fun x => D (s, x)) =
        (fun x => U (s, x) - heat s u₀ x) - fun x => w (s, x) := by
      funext x
      simp only [hD, hH, Pi.sub_apply]
    rw [e, add_mul]
    refine (eLpNorm_sub_le hp).trans (add_le_add (hCn s hs) ?_)
    refine (hpic3 U hsm hfin s hs).trans_eq ?_
    rw [← hN]
    ring
  have hzero := heatEq_zero hp (ENNReal.add_ne_top.2
    ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hNt⟩) hDs hDeq hDb
  have hduh : ∀ z ∈ slab S, U z = heat z.1 u₀ z.2 + w z := by
    intro z hz
    have h := hzero z hz
    simp only [hD, Pi.sub_apply, hH] at h
    linear_combination h
  refine ⟨eLpNorm u₀ p volume + N + Cn, ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨h₀.eLpNorm_ne_top, hNt⟩, ENNReal.coe_ne_top⟩, fun B hB => ?_⟩
  have hNB : N ≤ B := (le_add_self.trans le_self_add).trans hB
  have hCB : (Cn : ℝ≥0∞) ≤ B := le_add_self.trans hB
  exact
    { data_meas := hm
      data := (le_self_add.trans le_self_add).trans hB
      smooth := hsm
      eq := heq
      bound := fun r hr => (hbound r hr).trans hNB
      grad := fun r hr j => (hgrad r hr j).trans (mul_le_mul_left hNB _)
      near := fun r hr => (hCn r hr).trans (mul_le_mul_left hCB _)
      duh := hduh }

/-- Existence for the covariant heat equation in caloric gauge, for data in Coulomb gauge. -/
theorem exists_isCaloricFlow {X : FEConfig} (hX : X.IsCoulomb) :
    ∃ φ : HPlane → ℂ, ∀ S, 0 < S → IsCaloricFlow S X (heatConn X.a) φ := by
  have hXm : AEStronglyMeasurable X.φ volume := by
    have := (X.weak_Dφ 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  set f : Plane → ℂ := hXm.mk X.φ with hf
  have hfm : StronglyMeasurable f := hXm.stronglyMeasurable_mk
  have hfe : X.φ =ᵐ[volume] f := hXm.ae_eq_mk
  set u₀ : Plane → ℂ := {x | ‖f x‖ ≤ 2}.indicator f with hu₀
  set v₀ : Plane → ℂ := {x | ‖f x‖ ≤ 2}ᶜ.indicator f with hv₀
  have hset : MeasurableSet {x | ‖f x‖ ≤ 2} :=
    measurableSet_le hfm.norm.measurable measurable_const
  have hu₀m : StronglyMeasurable u₀ := hfm.indicator hset
  have hv₀m : StronglyMeasurable v₀ := hfm.indicator hset.compl
  have hu₀b : ∀ x, ‖u₀ x‖ ≤ 2 := by
    intro x
    by_cases hx : x ∈ {x | ‖f x‖ ≤ 2}
    · rw [hu₀, indicator_of_mem hx]; exact hx
    · rw [hu₀, indicator_of_notMem hx, norm_zero]; norm_num
  have hu₀p : MemLp u₀ ⊤ volume :=
    memLp_top_of_bound hu₀m.aestronglyMeasurable 2 (Eventually.of_forall hu₀b)
  have hv₀p : MemLp v₀ 4 volume := by
    have hc : MemLp (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume := X.memLp_charge
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hv₀m.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have h2 : ∫⁻ x, ‖1 - ‖X.φ x‖ ^ 2‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h := hc.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hc.aestronglyMeasurable, ENNReal.toReal_ofNat] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
    have hle : ∀ᵐ x, ‖v₀ x‖ₑ ^ (4 : ℝ≥0∞).toReal ≤ 2 * ‖1 - ‖X.φ x‖ ^ 2‖ₑ ^ (2 : ℝ) := by
      filter_upwards [hfe] with x hx
      rw [ENNReal.toReal_ofNat]
      by_cases hx2 : x ∈ {x | ‖f x‖ ≤ 2}ᶜ
      · have h2x : 2 < ‖f x‖ := not_le.1 hx2
        rw [hv₀, indicator_of_mem hx2, hx]
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ENNReal.rpow_natCast, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, sq_abs]
        have h4 : 4 ≤ ‖f x‖ ^ 2 := by nlinarith only [h2x]
        have h5 : ‖f x‖ ^ 4 = (‖f x‖ ^ 2) ^ 2 := by ring
        rw [h5]
        nlinarith only [h4]
      · rw [hv₀, indicator_of_notMem hx2, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        exact zero_le
    refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top h2
  obtain ⟨u, hu⟩ := linSol_of hX le_top hu₀m hu₀p
  obtain ⟨v, hv⟩ := linSol_of hX (by norm_num : (1 : ℝ≥0∞) ≤ 4) hv₀m hv₀p
  refine ⟨u + v, fun S hS => ?_⟩
  obtain ⟨Bu, hBu, hu'⟩ := hu S hS
  obtain ⟨Bv, hBv, hv'⟩ := hv S hS
  set A := eLpNorm (X.a 0) 4 volume + eLpNorm (X.a 1) 4 volume with hA
  have hAt : A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨(X.memLp_a 0).eLpNorm_ne_top, (X.memLp_a 1).eLpNorm_ne_top⟩
  set B : ℝ≥0∞ := 1 + 2 + A + Bu + Bv with hB
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofNat_ne_top⟩, hAt⟩, hBu⟩, hBv⟩
  have h1B : 1 ≤ B := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have h2B : (2 : ℝ≥0∞) ≤ B :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hAB : A ≤ B := le_add_self.trans (le_self_add.trans le_self_add)
  have hBuB : Bu ≤ B := le_add_self.trans le_self_add
  have hBvB : Bv ≤ B := le_add_self
  refine isCaloricFlow_of hX hS hBt h1B (fun k => ?_) (hu' B hBuB) (hv' B hBvB) ?_ fun x => ?_
  · refine le_trans ?_ hAB
    fin_cases k
    · exact le_self_add
    · exact le_add_self
  · filter_upwards [hfe] with x hx
    rw [hx, hu₀, hv₀]
    exact indicator_self_add_compl_apply _ _ _
  · refine le_trans ?_ h2B
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (hu₀b x)

end Magnetic
