module

public import css_gwp.Caloric.TraceMap.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# The square of a heat-time integral

For `Z(r) = ∫_r^S W(t) dt` with values in `L²(ℝ²)`:
`‖Z(σ)‖₂² ≤ 2 ∫_σ^S |⟨Z(r), W(r)⟩| dr` and `|⟨Z(r), Y⟩| ≤ ∫_r^S |⟨W(t), Y⟩| dt`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Cauchy–Schwarz for lower integrals on the plane. -/
theorem lintegral_enorm_mul_le_two {f g : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Plane)
    Real.HolderConjugate.two_two hf.eNorm hg.eNorm
  refine h.trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  simp

/-- Fubini for `conj(F(t,x)) G(t,x)` with `L²` bounds in the space variable. -/
private lemma integrable_conj_mul {I : Set ℝ} (hI : MeasurableSet I) (hIf : volume I ≠ ⊤)
    {F G : ℝ → Plane → ℂ} (hF : ContinuousOn (fun q : ℝ × Plane => F q.1 q.2) (I ×ˢ univ))
    (hG : ContinuousOn (fun q : ℝ × Plane => G q.1 q.2) (I ×ˢ univ)) {M N : ℝ≥0∞} (hM : M ≠ ⊤)
    (hN : N ≠ ⊤) (hFb : ∀ t ∈ I, eLpNorm (F t) 2 volume ≤ M)
    (hGb : ∀ t ∈ I, eLpNorm (G t) 2 volume ≤ N) :
    Integrable (Function.uncurry fun t x => conj (F t x) * G t x)
      ((volume.restrict I).prod volume) := by
  have hmeas : (volume.restrict I).prod (volume : Measure Plane) =
      (volume : Measure (ℝ × Plane)).restrict (I ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hc : ContinuousOn (Function.uncurry fun t x => conj (F t x) * G t x) (I ×ˢ univ) :=
    (Complex.continuous_conj.comp_continuousOn hF).mul hG
  have hm : AEStronglyMeasurable (Function.uncurry fun t x => conj (F t x) * G t x)
      ((volume.restrict I).prod volume) := by
    rw [hmeas]
    exact hc.aestronglyMeasurable (hI.prod MeasurableSet.univ)
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
  have hslice : ∀ {H : ℝ → Plane → ℂ},
      ContinuousOn (fun q : ℝ × Plane => H q.1 q.2) (I ×ˢ univ) → ∀ t ∈ I,
      AEStronglyMeasurable (H t) volume := fun hH t ht =>
    (hH.comp_continuous (Continuous.prodMk_right t) fun x =>
      ⟨ht, mem_univ x⟩).aestronglyMeasurable
  have h : ∀ t ∈ I, ∫⁻ x, ‖conj (F t x) * G t x‖ₑ ≤ M * N := by
    intro t ht
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      ((lintegral_enorm_mul_le_two (hslice hF t ht) (hslice hG t ht)).trans
        (mul_le_mul' (hFb t ht) (hGb t ht)))
    rw [eNorm_mul, RCLike.eNorm_conj]
  refine (setLIntegral_mono' hI h).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hM.lt_top hN.lt_top) hIf.lt_top

/-- The square of a heat-time integral: `‖∫_σ^S W‖₂² ≤ 2 ∫_σ^S |⟨∫_r^S W, W(r)⟩| dr`, and
`|⟨∫_r^S W, Y⟩| ≤ ∫_r^S |⟨W(t), Y⟩| dt`. -/
theorem sq_eLpNorm_intervalIntegral_le {W : HPlane → ℂ} {T σ S : ℝ}
    (hW : ContinuousOn W (slab T)) (hσ : 0 < σ) (hσS : σ ≤ S) (hST : S < T) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hWM : ∀ t ∈ Ico σ S, eLpNorm (fun x : Plane => W (t, x)) 2 volume ≤ M) :
    eLpNorm (fun x : Plane => ∫ t in σ..S, W (t, x)) 2 volume ^ 2 ≤
        2 * ∫⁻ r in Ioo σ S,
          ‖∫ x : Plane, conj (∫ t in r..S, W (t, x)) * W (r, x)‖ₑ ∧
      ∀ r ∈ Ioo σ S, ∀ Y : Plane → ℂ, Continuous Y → eLpNorm Y 2 volume ≠ ⊤ →
        ‖∫ x : Plane, conj (∫ t in r..S, W (t, x)) * Y x‖ₑ ≤
          ∫⁻ t in Ioo r S, ‖∫ x : Plane, conj (W (t, x)) * Y x‖ₑ := by
  have hmemT : ∀ t ∈ Icc σ S, t ∈ Ioo 0 T := fun t ht => ⟨hσ.trans_le ht.1, ht.2.trans_lt hST⟩
  -- a globally continuous extension in heat-time
  set Wt : ℝ → Plane → ℂ := fun t x => W ((projIcc σ S hσS t : ℝ), x) with hWt
  have hWtc : Continuous fun q : ℝ × Plane => Wt q.1 q.2 := by
    refine hW.comp_continuous (((continuous_subtypeVal.comp
      ((continuous_projIcc (h := hσS)).comp continuous_fst))).prodMk continuous_snd) fun q => ?_
    exact ⟨hmemT _ (projIcc σ S hσS q.1).2, mem_univ _⟩
  have hWteq : ∀ t ∈ Icc σ S, ∀ x, Wt t x = W (t, x) := fun t ht x => by
    simp only [hWt, projIcc_of_mem hσS ht]
  set Z : ℝ → Plane → ℂ := fun r x => ∫ t in r..S, Wt t x with hZ
  have hZeq : ∀ r ∈ Icc σ S, ∀ x, Z r x = ∫ t in r..S, W (t, x) := fun r hr x => by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hr.2] at ht
    exact hWteq t ⟨hr.1.trans ht.1, ht.2⟩ x
  have hZc : Continuous fun q : ℝ × Plane => Z q.1 q.2 := by
    have h1 : Continuous fun p : Plane × ℝ => ∫ t in S..p.2, Wt t p.1 :=
      intervalIntegral.continuous_parametric_primitive_of_continuous
        (f := fun (x : Plane) (t : ℝ) => Wt t x) (μ := volume)
        (hWtc.comp continuous_swap)
    refine ((h1.comp continuous_swap).neg).congr fun q => ?_
    simp only [hZ, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Pi.neg_apply]
    rw [intervalIntegral.integral_symm, neg_neg]
  have hWslice : ∀ t ∈ Icc σ S, Continuous fun x : Plane => W (t, x) := fun t ht =>
    continuous_slice_of_continuousOn_slab hW (hmemT t ht)
  have hZslice : ∀ r, Continuous (Z r) := fun r => hZc.comp (Continuous.prodMk_right r)
  have hvol : ∀ a b : ℝ, volume (Ioo a b) ≠ ⊤ := fun a b => by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hWM' : ∀ t ∈ Ioo σ S, eLpNorm (fun x : Plane => W (t, x)) 2 volume ≤ M := fun t ht =>
    hWM t ⟨ht.1.le, ht.2⟩
  set M' : ℝ≥0∞ := M * volume (Ioo σ S) with hM'
  have hM't : M' ≠ ⊤ := ENNReal.mul_ne_top hM (hvol _ _)
  have hZM : ∀ r ∈ Ico σ S, eLpNorm (Z r) 2 volume ≤ M' := by
    intro r hr
    have hsub : Ioo r S ⊆ Ioo σ S := Ioo_subset_Ioo hr.1 le_rfl
    refine (eLpNorm_two_le_lintegral_slices hW (hσ.trans_le hr.1).le hST.le (hZslice r)
      fun x => ?_).trans ?_
    · rw [hZeq r ⟨hr.1, hr.2.le⟩, intervalIntegral.integral_of_le hr.2.le,
        integral_Ioc_eq_integral_Ioo]
      exact eNorm_integral_le_lintegral_eNorm _
    · refine (setLIntegral_mono' measurableSet_Ioo fun t ht => hWM' t (hsub ht)).trans ?_
      rw [setLIntegral_const]
      exact mul_le_mul_right (measure_mono hsub) _
  have hIcc : Ioo σ S ⊆ Icc σ S := Ioo_subset_Icc_self
  have hWc : ContinuousOn (fun q : ℝ × Plane => W (q.1, q.2)) (Ioo σ S ×ˢ univ) :=
    hW.mono (prod_mono (Ioo_subset_Ioo hσ.le hST.le) Subset.rfl)
  constructor
  · have hint : Integrable (Function.uncurry fun r x => conj (Z r x) * W (r, x))
        ((volume.restrict (Ioo σ S)).prod volume) :=
      integrable_conj_mul measurableSet_Ioo (hvol _ _) (F := Z) (G := fun r x => W (r, x))
        hZc.continuousOn hWc hM't hM (fun r hr => hZM r ⟨hr.1.le, hr.2⟩) hWM'
    have hpt : ∀ x : Plane, ‖Z σ x‖ ^ 2 =
        ∫ r in Ioo σ S, 2 * (conj (Z r x) * W (r, x)).re := by
      intro x
      have hc : Continuous fun t => Wt t x := hWtc.comp (Continuous.prodMk_left x)
      have hder : ∀ r ∈ uIcc σ S, HasDerivAt (fun r => ‖Z r x‖ ^ 2)
          (-(2 * (conj (Z r x) * W (r, x)).re)) r := by
        intro r hr
        rw [uIcc_of_le hσS] at hr
        have h1 : HasDerivAt (fun r => Z r x) (-Wt r x) r :=
          intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
            (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
        refine h1.norm_sq.congr_deriv ?_
        rw [Complex.inner, hWteq r hr, neg_mul, Complex.neg_re, mul_comm (W (r, x))]
        ring
      have hcont : ContinuousOn (fun r => -(2 * (conj (Z r x) * W (r, x)).re)) (uIcc σ S) := by
        rw [uIcc_of_le hσS]
        have h1 : ContinuousOn (fun r => Z r x) (Icc σ S) :=
          (hZc.comp (Continuous.prodMk_left x)).continuousOn
        have h2 : ContinuousOn (fun r => W (r, x)) (Icc σ S) :=
          hW.comp (Continuous.prodMk_left x).continuousOn fun r hr => ⟨hmemT r hr, mem_univ _⟩
        exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn h1).mul h2))).neg
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
      have hZS : Z S x = 0 := intervalIntegral.integral_same
      rw [intervalIntegral.integral_neg, hZS, norm_zero, intervalIntegral.integral_of_le hσS,
        integral_Ioc_eq_integral_Ioo] at h
      linarith
    have hZmem : MemLp (Z σ) 2 volume := by
      rcases hσS.lt_or_eq with h | h
      · exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
          ((hZM σ ⟨le_rfl, h⟩).trans_lt hM't.lt_top)
      · have h0 : Z σ = 0 := by
          funext x
          simp only [hZ, h, intervalIntegral.integral_same, Pi.zero_apply]
        rw [h0]
        exact MemLp.zero
    have he : (fun x : Plane => ∫ t in σ..S, W (t, x)) = Z σ := by
      funext x
      exact (hZeq σ ⟨le_rfl, hσS⟩ x).symm
    have hsq : Integrable (fun x => ‖Z σ x‖ ^ 2) volume := (memLp_two_iff_integrable_sq_norm hZmem.aestronglyMeasurable).1 hZmem
    have hint2 : Integrable (Function.uncurry fun r x => 2 * (conj (Z r x) * W (r, x)).re)
        ((volume.restrict (Ioo σ S)).prod volume) := hint.re.const_mul 2
    have hmain : ∫ x, ‖Z σ x‖ ^ 2 =
        ∫ r in Ioo σ S, 2 * (∫ x : Plane, conj (Z r x) * W (r, x)).re := by
      rw [integral_congr_ae (Eventually.of_forall hpt), ← integral_integral_swap hint2]
      refine integral_congr_ae ?_
      filter_upwards [hint.prod_right_ae] with r hr
      rw [integral_const_mul]
      congr 1
      exact integral_re hr
    rw [he, eLpNorm_two_sq hZmem.aestronglyMeasurable]
    have h1 : ∫⁻ x, ‖Z σ x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖Z σ x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h1, hmain, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans
      (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_))
    have h2 : (fun x : Plane => conj (∫ t in r..S, W (t, x)) * W (r, x)) =
        fun x => conj (Z r x) * W (r, x) := by
      funext x
      rw [hZeq r (hIcc hr) x]
    rw [eNorm_mul, Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat, h2]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  · intro r hr Y hY hYt
    have hrI : r ∈ Icc σ S := hIcc hr
    have hsub : Ioo r S ⊆ Ioo σ S := Ioo_subset_Ioo hr.1.le le_rfl
    have hint : Integrable (Function.uncurry fun t x => conj (W (t, x)) * Y x)
        ((volume.restrict (Ioo r S)).prod volume) :=
      integrable_conj_mul measurableSet_Ioo (hvol _ _) (F := fun t x => W (t, x))
        (G := fun _ x => Y x) (hWc.mono (prod_mono hsub Subset.rfl))
        (hY.comp continuous_snd).continuousOn hM hYt (fun t ht => hWM' t (hsub ht))
        (fun _ _ => le_rfl)
    have he : ∫ x : Plane, conj (∫ t in r..S, W (t, x)) * Y x =
        ∫ t in Ioo r S, ∫ x : Plane, conj (W (t, x)) * Y x := by
      rw [integral_integral_swap hint]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [integral_mul_const, integral_conj, intervalIntegral.integral_of_le hr.2.le,
        integral_Ioc_eq_integral_Ioo]
    rw [he]
    exact eNorm_integral_le_lintegral_eNorm _

end Magnetic
