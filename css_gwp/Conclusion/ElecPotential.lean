module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Elec.Field
import css_gwp.Picard.Energy
import css_gwp.Picard.Path.Slices
import css_gwp.Picard.Path.Basic
import css_gwp.Picard.ConnBounds.Basic
import css_gwp.Picard.Contraction.Basic
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Tension.TimeRegularity.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import css_gwp.Difference.Source.Bounds

/-!
# Section 11: the time component `A_t` at `s = 0` in terms of the electric field

In caloric-temporal gauge `A_t(0) = ∫_0^S ∂^ℓF_{tℓ} ds`, and `ΔA_t(0) = ∂^j(F_{tj}(S) - F_{tj}(0))`.
The electric field solves the heat equation, so that `‖A_t(0)‖_{H^1} ≤ C_S ‖F_{tx}(0)‖_{L²}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace ElecAux

/-- `∫_0^S f ≤ S^{1/2} (∫_0^S f²)^{1/2}`. -/
private theorem lintegral_le_sqrt {S : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo 0 S))) :
    ∫⁻ r in Ioo 0 S, f r ≤
      ENNReal.ofReal S ^ (1 / 2 : ℝ) * (∫⁻ r in Ioo 0 S, f r ^ 2) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 S))
    Real.HolderConjugate.two_two (f := fun _ => 1) (g := f) aemeasurable_const hf
  simpa using h

/-- The estimate for `a = ∫_0^S ∂^ℓw_ℓ` and `Δa = ∂^ℓ(w_ℓ(S) - w_ℓ(0))`, for solutions `w_ℓ` of
the heat equation. -/
private theorem hNorm_le_of_heat {S : ℝ} (hS : 0 < S) {w : Fin 2 → HPlane → ℝ}
    (hw : ∀ l, HinfPath S (w l))
    (heq : ∀ l, ∀ z ∈ slab S, fderiv ℝ (w l) z es - lap ex (w l) z = 0)
    {a : Plane → ℝ} (ha : Hinf a) {d : HPlane → ℝ} (hd : ContinuousOn d (Icc 0 S ×ˢ univ))
    (hdw : ∀ z ∈ slab S, d z = ∑ l, fderiv ℝ (fun y => w l (z.1, y)) z.2 (e l))
    (hint : ∀ x, a x = ∫ r in (0 : ℝ)..S, d (r, x))
    (hlap : ∀ x, ∑ l, fderiv ℝ (fun y => fderiv ℝ a y (e l)) x (e l) =
      ∑ l, (fderiv ℝ (fun y => w l (S, y)) x (e l) - fderiv ℝ (fun y => w l (0, y)) x (e l))) :
    hNorm 1 a ≤ ((3 * NNReal.sqrt S.toNNReal + 4 : ℝ≥0) : ℝ≥0∞) *
      ∑ l, eLpNorm (fun x => w l (0, x)) 2 volume := by
  set n : Fin 2 → ℝ≥0∞ := fun l => eLpNorm (fun x => w l (0, x)) 2 volume with hn
  set N := ∑ l, n l with hN
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hSS : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have hsl : ∀ l, ∀ s ∈ Icc 0 S, Hinf fun x => w l (s, x) := fun l => (hw l).slice hS
  have hzero : HinfPath S (fun _ : HPlane => (0 : ℝ)) := by
    have h := (hw 0).sub (hw 0)
    simpa only [sub_self] using h
  have hE := fun l => heat_energy hS (hw l) hzero (heq l)
  have hg0 : ∀ t : ℝ, (∫⁻ _ in Ioo 0 t, eLpNorm (fun _ : Plane => (0 : ℝ)) 2 volume) = 0 := by
    intro t
    have : eLpNorm (fun _ : Plane => (0 : ℝ)) 2 volume = 0 := eLpNorm_zero
    simp [this]
  have htop : ∀ l, eLpNorm (fun x => w l (S, x)) 2 volume ≤ n l := by
    intro l
    have h := (hE l S hSS).1
    rwa [hg0, add_zero] at h
  -- the `L²` norm
  set D : Fin 2 → ℝ → ℝ≥0∞ := fun l r =>
    ∑ k, eLpNorm (fun x : Plane => fderiv ℝ (w l) (r, x) (ex k)) 2 volume with hD
  have hDm : ∀ l k, ContinuousOn (fun z => fderiv ℝ (w l) z (ex k)) (slab S) := by
    intro l k
    have h1 : ContDiffOn ℝ ∞ (w l) (slab S) :=
      (hw l).1.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
    exact ((h1.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ)
      (by simp)).clm_apply continuousOn_const)
  have hDmeas : ∀ l, AEMeasurable (D l) (volume.restrict (Ioo 0 S)) := fun l =>
    Finset.aemeasurable_fun_sum _ fun k _ => 
      aemeasurable_eLpNorm_slab (H := fun z => fderiv ℝ (w l) z (ex k)) (hDm l k)
  have hD2 : ∀ l, ∫⁻ r in Ioo 0 S, D l r ^ 2 ≤ 4 * n l ^ 2 := by
    intro l
    have h := (hE l S hSS).2.1
    rwa [hg0, add_zero] at h
  set y : ℝ → ℝ≥0∞ := fun r => D 0 r + D 1 r with hy
  have hym : AEMeasurable y (volume.restrict (Ioo 0 S)) := (hDmeas 0).add (hDmeas 1)
  have hNn : N = n 0 + n 1 := by rw [hN, Fin.sum_univ_two]
  have hsq : ∀ p q : ℝ≥0∞, p ^ 2 + q ^ 2 ≤ (p + q) ^ 2 := by
    intro p q
    rw [add_sq]
    exact add_le_add le_self_add le_rfl
  have h2sq : ∀ p q : ℝ≥0∞, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
    intro p q
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow p q (p := 2) one_le_two
    norm_num at h
    exact h
  have hy2 : ∫⁻ r in Ioo 0 S, y r ^ 2 ≤ (3 * N) ^ 2 := by
    refine (lintegral_mono fun r => h2sq (D 0 r) (D 1 r)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_add_left' ((hDmeas 0).pow_const 2)]
    refine (mul_le_mul_right (add_le_add (hD2 0) (hD2 1)) 2).trans ?_
    rw [← mul_add, ← mul_assoc, mul_pow]
    refine mul_le_mul' (by norm_num) ?_
    rw [hNn]
    exact hsq _ _
  have hdy : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => d (r, x)) 2 volume ≤ y r := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have e1 : (fun x => d (r, x)) = ∑ l, fun x => fderiv ℝ (fun z => w l (r, z)) x (e l) := by
      funext x
      rw [Finset.sum_apply]
      exact hdw (r, x) ⟨hr, mem_univ x⟩
    have e2 : ∀ l k : Fin 2, (fun x => fderiv ℝ (fun z => w l (r, z)) x (e k)) =
        fun x => fderiv ℝ (w l) (r, x) (ex k) := by
      intro l k
      funext x
      have h1 : DifferentiableAt ℝ (w l) (r, x) :=
        (((hw l).1.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds
            (show (r, x) ∈ Ioo 0 S ×ˢ univ from ⟨hr, mem_univ x⟩))).differentiableAt (by simp)
      rw [show (fun z => w l (r, z)) = w l ∘ Prod.mk r from rfl,
        (h1.hasFDerivAt.comp x (hasFDerivAt_prodMk_right r x)).fderiv]
      rfl
    have hle : ∀ l, eLpNorm (fun x => fderiv ℝ (fun z => w l (r, z)) x (e l)) 2 volume ≤ D l r := by
      intro l
      rw [e2]
      exact Finset.single_le_sum
        (f := fun k => eLpNorm (fun x : Plane => fderiv ℝ (w l) (r, x) (ex k)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ l)
    rw [e1]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [Fin.sum_univ_two]
    exact add_le_add (hle 0) (hle 1)
  have hL2 : eLpNorm a 2 volume ≤ ENNReal.ofReal S ^ (1 / 2 : ℝ) * (3 * N) := by
    set W : HPlane → ℂ := fun z => (d z : ℂ) with hW
    have hWc : ContinuousOn W (slab S) := Complex.continuous_ofReal.comp_continuousOn
      (hd.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    have hgc : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp ha.1.continuous
    have hpt : ∀ x, ‖(a x : ℂ)‖ₑ ≤ ∫⁻ r in Ioo 0 S, ‖W (r, x)‖ₑ := by
      intro x
      have : (a x : ℂ) = ∫ r in Ioo 0 S, W (r, x) := by
        rw [hint x, ← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hS.le,
          integral_Ioc_eq_integral_Ioo]
      rw [this]
      exact eNorm_integral_le_lintegral_eNorm _
    have hmink := eLpNorm_two_le_lintegral_slices hWc le_rfl le_rfl hgc hpt
    have e1 : eLpNorm a 2 volume = eLpNorm (fun x => (a x : ℂ)) 2 volume :=
      eLpNorm_congr_norm_ae ha.1.continuous.aestronglyMeasurable hgc.aestronglyMeasurable
        (Eventually.of_forall fun x => (Complex.norm_real _).symm)
    rw [e1]
    refine hmink.trans ((setLIntegral_mono_ae' measurableSet_Ioo
      (g := y) (Eventually.of_forall fun r hr => ?_)).trans ?_)
    · have hc : Continuous fun x => d (r, x) :=
        hd.comp_continuous (Continuous.prodMk_right r) fun x =>
          ⟨Ioo_subset_Icc_self hr, mem_univ x⟩
      refine le_of_eq_of_le ?_ (hdy r hr)
      exact eLpNorm_congr_norm_ae
        (Complex.continuous_ofReal.comp hc).aestronglyMeasurable hc.aestronglyMeasurable
        (Eventually.of_forall fun x => Complex.norm_real _)
    · refine (lintegral_le_sqrt hym).trans (mul_le_mul_right ?_ _)
      refine (ENNReal.rpow_le_rpow hy2 (by norm_num)).trans_eq ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
  -- the gradient
  have hgrad : ∑ l, eLpNorm (fun x => fderiv ℝ a x (e l)) 2 volume ≤ 4 * N := by
    set u : Fin 2 → Plane → ℝ := fun l x => fderiv ℝ a x (e l) with hu
    set v : Fin 2 → Plane → ℝ := fun l x => w l (S, x) - w l (0, x) with hv
    have hu1 : ∀ l, ContDiff ℝ ∞ (u l) := fun l =>
      (ha.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hv1 : ∀ l, ContDiff ℝ ∞ (v l) := fun l => (hsl l S hSS).1.sub (hsl l 0 h0S).1
    have ha2 : MemLp a 2 volume := ha.2 []
    have huL : ∀ l, MemLp (u l) 2 volume := fun l => ha.2 [l]
    have huuL : ∀ l, MemLp (fun x => fderiv ℝ (u l) x (e l)) 2 volume := fun l => ha.2 [l, l]
    have hvL : ∀ l, MemLp (v l) 2 volume := fun l => ((hsl l S hSS).2 []).sub ((hsl l 0 h0S).2 [])
    have hvvL : ∀ l, MemLp (fun x => fderiv ℝ (v l) x (e l)) 2 volume := by
      intro l
      have e1 : (fun x => fderiv ℝ (v l) x (e l)) = fun x =>
          fderiv ℝ (fun y => w l (S, y)) x (e l) - fderiv ℝ (fun y => w l (0, y)) x (e l) := by
        funext x
        rw [hv]
        dsimp only
        rw [fderiv_fun_sub ((hsl l S hSS).1.differentiable (by simp) x)
          ((hsl l 0 h0S).1.differentiable (by simp) x), sub_apply]
      rw [e1]
      exact ((hsl l S hSS).2 [l]).sub ((hsl l 0 h0S).2 [l])
    have ibp : ∀ (l : Fin 2) (g : Plane → ℝ), ContDiff ℝ ∞ g → MemLp g 2 volume →
        MemLp (fun x => fderiv ℝ g x (e l)) 2 volume →
        ∫ x, a x * fderiv ℝ g x (e l) = -∫ x, u l x * g x := by
      intro l g hg hg2 hg3
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((huL l).integrable_mul hg2) (ha2.integrable_mul hg3) (ha2.integrable_mul hg2)
        (fun x _ => ha.1.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
    have hkey : ∑ l, ∫ x, u l x * u l x = ∑ l, ∫ x, u l x * v l x := by
      have h1 : ∀ l, ∫ x, u l x * u l x = -∫ x, a x * fderiv ℝ (u l) x (e l) := by
        intro l
        rw [ibp l (u l) (hu1 l) (huL l) (huuL l), neg_neg]
      have h2 : ∀ l, ∫ x, u l x * v l x = -∫ x, a x * fderiv ℝ (v l) x (e l) := by
        intro l
        rw [ibp l (v l) (hv1 l) (hvL l) (hvvL l), neg_neg]
      simp only [h1, h2, Finset.sum_neg_distrib]
      congr 1
      have i1 : ∀ l, Integrable fun x => a x * fderiv ℝ (u l) x (e l) := fun l =>
        ha2.integrable_mul (huuL l)
      have i2 : ∀ l, Integrable fun x => a x * fderiv ℝ (v l) x (e l) := fun l =>
        ha2.integrable_mul (hvvL l)
      rw [← integral_finsetSum _ fun l _ => i1 l, ← integral_finsetSum _ fun l _ => i2 l]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [← Finset.mul_sum]
      congr 1
      refine (hlap x).trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [hv]
      dsimp only
      rw [fderiv_fun_sub ((hsl l S hSS).1.differentiable (by simp) x)
        ((hsl l 0 h0S).1.differentiable (by simp) x), sub_apply]
    have hNtop : N ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => ((hsl l 0 h0S).2 []).eLpNorm_ne_top
    set m := N.toReal with hm
    set α : Fin 2 → ℝ := fun l => lpNorm (u l) 2 volume with hα
    have hα0 : ∀ l, 0 ≤ α l := fun l => lpNorm_nonneg
    have hα2 : ∀ l, ∫ x, u l x * u l x = α l ^ 2 := by
      intro l
      have h1 : ‖(huL l).toLp (u l)‖ = α l := by
        rw [Lp.norm_toLp, hα]
        exact toReal_eLpNorm
      rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(huL l).coeFn_toLp] with x hx
      rw [hx]
      simp [pow_two]
    have hvb : ∀ l, lpNorm (v l) 2 volume ≤ 2 * m := by
      intro l
      rw [← toReal_eLpNorm]
      have h1 : eLpNorm (v l) 2 volume ≤ 2 * N := by
        refine (eLpNorm_sub_le one_le_two).trans ?_
        rw [two_mul]
        have h2 : n l ≤ N := Finset.single_le_sum (f := n) (fun _ _ => zero_le) (Finset.mem_univ l)
        exact add_le_add ((htop l).trans h2) h2
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hNtop) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
    have huv : ∀ l, ∫ x, u l x * v l x ≤ α l * (2 * m) := by
      intro l
      have h1 : ∫ x, u l x * v l x =
          inner ℝ ((huL l).toLp (u l)) ((hvL l).toLp (v l)) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(huL l).coeFn_toLp, (hvL l).coeFn_toLp] with x hx hx'
        rw [hx, hx']
        simp [mul_comm]
      rw [h1]
      refine (real_inner_le_norm _ _).trans ?_
      rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm,
        toReal_eLpNorm]
      exact mul_le_mul_of_nonneg_left (hvb l) (hα0 l)
    have hsum : α 0 ^ 2 + α 1 ^ 2 ≤ α 0 * (2 * m) + α 1 * (2 * m) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hα2, hα2] at hkey
      rw [hkey]
      exact add_le_add (huv 0) (huv 1)
    have hfin : α 0 + α 1 ≤ 4 * m := by
      have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
      by_contra hc
      rw [not_le] at hc
      nlinarith only [hsum, hc, hm0, hα0 0, hα0 1, sq_nonneg (α 0 - α 1)]
    have e1 : ∀ l, eLpNorm (u l) 2 volume = ENNReal.ofReal (α l) := fun l =>
      (ofReal_lpNorm (huL l)).symm
    change ∑ l, eLpNorm (u l) 2 volume ≤ 4 * N
    rw [Fin.sum_univ_two, e1, e1, ← ENNReal.ofReal_add (hα0 0) (hα0 1),
      ← ENNReal.ofReal_toReal hNtop, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hfin
  -- conclusion
  have h1 : hNorm 1 a =
      eLpNorm a 2 volume + ∑ l, eLpNorm (fun x => fderiv ℝ a x (e l)) 2 volume := by
    rw [hNorm, Finset.sum_range_succ, Finset.sum_range_one, AffineBounds.gradNorm_zero_eq,
      Contraction.gradNorm_one']
  have hsqrt : ENNReal.ofReal S ^ (1 / 2 : ℝ) = (NNReal.sqrt S.toNNReal : ℝ≥0∞) := by
    rw [NNReal.sqrt_eq_rpow, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    rfl
  rw [h1]
  refine (add_le_add hL2 hgrad).trans_eq ?_
  rw [hsqrt]
  push_cast
  ring

end ElecAux

open ElecAux in
/-- **Section 11.** In caloric-temporal gauge `-ΔδĀ_t = ∂^j(δF_{tj}(0) - δF_{tj}(S))`, and the
difference of the electric fields solves the heat equation. Hence
`‖δĀ_t‖_{H^1} ≤ C_S ‖δF_{tx}(0)‖_{L²}`. -/
theorem at_le_elec {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0, ∀ (lam T : ℝ) (A A' : DConn)
    (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t : ℝ), 0 < T →
    IsSmoothCT lam T S A φ X → IsSmoothCT lam T S A' φ' X' → t ∈ Ioo 0 T →
    hNorm 1 (fun x : Plane => A (0, (t, x)) dt - A' (0, (t, x)) dt) ≤
      C * ∑ j, eLpNorm (fun x => A.elec t 0 j x - A'.elec t 0 j x) 2 volume := by
  refine ⟨3 * NNReal.sqrt S.toNNReal + 4, fun lam T A A' φ φ' X X' t hT h h' ht => ?_⟩
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hSS : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have ht' := Ioo_subset_Icc_self ht
  set w : Fin 2 → HPlane → ℝ := fun l z =>
    elecBox T S A l (z.1, (t, z.2)) - elecBox T S A' l (z.1, (t, z.2)) with hw
  set d : HPlane → ℝ := fun z =>
    ∑ l, dBox T S (some (some l)) (elecBox T S A l) (z.1, (t, z.2)) -
      ∑ l, dBox T S (some (some l)) (elecBox T S A' l) (z.1, (t, z.2)) with hd
  set a : Plane → ℝ := fun x => A (0, (t, x)) dt - A' (0, (t, x)) dt with ha
  have hslice : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      IsSmoothCT lam T S B φ X → ∀ s ∈ Icc 0 S, Hinf fun x => connT B (s, (t, x)) :=
    fun B φ X hB s hs => ((hB.dp.hinf_connT.slice hT hS).1 s hs t ht')
  have hsubH : ∀ {f g : Plane → ℝ}, Hinf f → Hinf g → Hinf fun x => f x - g x := by
    intro f g hf hg
    refine ⟨hf.1.sub hg.1, fun J => ?_⟩
    have key : ∀ J, (iterD e J (fun x => f x - g x) = fun x => iterD e J f x - iterD e J g x) ∧
        ContDiff ℝ ∞ (iterD e J f) ∧ ContDiff ℝ ∞ (iterD e J g) := by
      intro J
      induction J with
      | nil => exact ⟨rfl, hf.1, hg.1⟩
      | cons j J ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨funext fun x => ?_, (h2.fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const, (h3.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
        change fderiv ℝ (iterD e J fun x => f x - g x) x (e j) =
          fderiv ℝ (iterD e J f) x (e j) - fderiv ℝ (iterD e J g) x (e j)
        rw [h1, fderiv_fun_sub (h2.differentiable (by simp) x) (h3.differentiable (by simp) x),
          sub_apply]
    rw [(key J).1]
    exact (hf.2 J).sub (hg.2 J)
  have haH : Hinf a := hsubH (hslice A φ X h 0 h0S) (hslice A' φ' X' h' 0 h0S)
  have hmaps : MapsTo (fun z : HPlane => ((z.1, (t, z.2)) : DSpace)) (Icc 0 S ×ˢ univ)
      (dboxClosed T S) := fun z hz => ⟨hz.1, ht', mem_univ _⟩
  have hcomp : ∀ f : DSpace → ℝ, ContinuousOn f (dboxClosed T S) →
      ContinuousOn (fun z : HPlane => f (z.1, (t, z.2))) (Icc 0 S ×ˢ univ) := fun f hf =>
    hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn hmaps
  have hc1 : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      IsSmoothCT lam T S B φ X → ContinuousOn (fun z : HPlane =>
        ∑ l, dBox T S (some (some l)) (elecBox T S B l) (z.1, (t, z.2))) (Icc 0 S ×ˢ univ) :=
    fun B φ X hB => continuousOn_finsetSum _ fun l _ =>
      hcomp _ (contDiffOn_dBox hT hS (hB.dp.smooth_elecBox hT hS l) _).continuousOn
  have hdc : ContinuousOn d (Icc 0 S ×ˢ univ) := (hc1 A φ X h).sub (hc1 A' φ' X' h')
  have hwd : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      IsSmoothCT lam T S B φ X → ∀ s ∈ Icc 0 S, ∀ l, ∀ x : Plane,
      fderiv ℝ (fun y => elecBox T S B l (s, (t, y))) x (e l) =
        dBox T S (some (some l)) (elecBox T S B l) (s, (t, x)) := fun B φ X hB s hs l x =>
    fderiv_slice_dbox (hB.dp.smooth_elecBox hT hS l) hs ht l x
  have hdiff : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      IsSmoothCT lam T S B φ X → ∀ s ∈ Icc 0 S, ∀ l,
      Differentiable ℝ (fun y => elecBox T S B l (s, (t, y))) := fun B φ X hB s hs l =>
    (hinf_elecSlice hB.dp hT hS l hs ht).1.differentiable (by simp)
  have hwx : ∀ s ∈ Icc 0 S, ∀ l, ∀ x : Plane, fderiv ℝ (fun y => w l (s, y)) x (e l) =
      dBox T S (some (some l)) (elecBox T S A l) (s, (t, x)) -
        dBox T S (some (some l)) (elecBox T S A' l) (s, (t, x)) := by
    intro s hs l x
    simp only [hw]
    rw [fderiv_fun_sub (hdiff A φ X h s hs l x) (hdiff A' φ' X' h' s hs l x), sub_apply,
      hwd A φ X h s hs, hwd A' φ' X' h' s hs]
  have hint : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      IsSmoothCT lam T S B φ X → ∀ x : Plane, connT B (0, (t, x)) =
        ∫ r in (0 : ℝ)..S, ∑ l, dBox T S (some (some l)) (elecBox T S B l) (r, (t, x)) := by
    intro B φ X hB x
    have hm : MapsTo (fun r : ℝ => ((r, (t, x)) : DSpace)) (Icc 0 S) (dboxClosed T S) :=
      fun r hr => ⟨hr, ht', mem_univ x⟩
    have hc : ∀ f : DSpace → ℝ, ContinuousOn f (dboxClosed T S) →
        ContinuousOn (fun r => f (r, (t, x))) (Icc 0 S) := fun f hf =>
      hf.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have hsm : ContDiffOn ℝ ∞ (connT B) (dboxClosed T S) := hB.dp.hinf_connT.1
    have hVc : ContinuousOn (fun r => ∑ l, dBox T S (some (some l)) (elecBox T S B l) (r, (t, x)))
        (Icc 0 S) := continuousOn_finsetSum _ fun l _ =>
      hc _ (contDiffOn_dBox hT hS (hB.dp.smooth_elecBox hT hS l) _).continuousOn
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r => connT B (r, (t, x)))
      (f' := fun r => -∑ l, dBox T S (some (some l)) (elecBox T S B l) (r, (t, x))) hS.le
      (hc _ hsm.continuousOn) (fun r hr => by
        have hz : ((r, (t, x)) : DSpace) ∈ dbox T S := ⟨hr, ht, mem_univ x⟩
        have hdf : DifferentiableAt ℝ (connT B) (r, (t, x)) :=
          (hsm.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
        have h1 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r (t, x))
        have h2 := hdf.hasFDerivAt.comp_hasDerivAt r h1
        refine h2.congr_deriv ?_
        rw [← dBox_s_connT hB.dp hB.gauge hz, dBox_eq _ hz]
        rfl)
      (hVc.neg.intervalIntegrable_of_Icc hS.le)
    rw [intervalIntegral.integral_neg] at key
    have h0 : connT B (S, (t, x)) = 0 := hB.gauge.temporal t ht' x
    rw [h0, zero_sub, neg_inj] at key
    exact key.symm
  have hlap : ∀ x : Plane, ∑ l, fderiv ℝ (fun y => fderiv ℝ a y (e l)) x (e l) =
      ∑ l, (fderiv ℝ (fun y => w l (S, y)) x (e l) - fderiv ℝ (fun y => w l (0, y)) x (e l)) := by
    intro x
    have h2 : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
        IsSmoothCT lam T S B φ X → ∀ l,
        (fun y => fderiv ℝ (fun z => connT B (0, (t, z))) y (e l)) =
          fun y => dBox T S (some (some l)) (connT B) (0, (t, y)) := fun B φ X hB l =>
      funext fun y => fderiv_slice_dbox hB.dp.hinf_connT.1 h0S ht l y
    have h3 : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
        IsSmoothCT lam T S B φ X → ∀ l,
        fderiv ℝ (fun y => dBox T S (some (some l)) (connT B) (0, (t, y))) x (e l) =
          dBox T S (some (some l)) (dBox T S (some (some l)) (connT B)) (0, (t, x)) :=
      fun B φ X hB l => fderiv_slice_dbox (contDiffOn_dBox hT hS hB.dp.hinf_connT.1 _) h0S ht l x
    have hsm : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
        IsSmoothCT lam T S B φ X → ∀ l,
        Differentiable ℝ (fun y => dBox T S (some (some l)) (connT B) (0, (t, y))) :=
      fun B φ X hB l => (contDiff_slice_box (contDiffOn_dBox hT hS hB.dp.hinf_connT.1 _) h0S
        ht').differentiable (by simp)
    have h4 : ∀ l, fderiv ℝ (fun y => fderiv ℝ a y (e l)) x (e l) =
        dBox T S (some (some l)) (dBox T S (some (some l)) (connT A)) (0, (t, x)) -
          dBox T S (some (some l)) (dBox T S (some (some l)) (connT A')) (0, (t, x)) := by
      intro l
      have e1 : (fun y => fderiv ℝ a y (e l)) = fun y =>
          dBox T S (some (some l)) (connT A) (0, (t, y)) -
            dBox T S (some (some l)) (connT A') (0, (t, y)) := by
        funext y
        have d1 := (hslice A φ X h 0 h0S).1.differentiable (by simp) y
        have d2 := (hslice A' φ' X' h' 0 h0S).1.differentiable (by simp) y
        rw [← congrFun (h2 A φ X h l) y, ← congrFun (h2 A' φ' X' h' l) y]
        change fderiv ℝ (fun x => connT A (0, (t, x)) - connT A' (0, (t, x))) y (e l) = _
        rw [fderiv_fun_sub d1 d2, sub_apply]
      rw [e1, fderiv_fun_sub (hsm A φ X h l x) (hsm A' φ' X' h' l x), sub_apply,
        h3 A φ X h, h3 A' φ' X' h']
    simp only [h4, hwx S hSS, hwx 0 h0S]
    rw [Finset.sum_sub_distrib, lap_connT h.dp h.gauge hT hS ht x,
      lap_connT h'.dp h'.gauge hT hS ht x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hwP : ∀ l, HinfPath S (w l) := fun l =>
    (hinfPath_elec h.dp hT hS l ht).sub (hinfPath_elec h'.dp hT hS l ht)
  have hheat : ∀ l, ∀ z ∈ slab S, fderiv ℝ (w l) z es - lap ex (w l) z = 0 := by
    intro l z hz
    have p1 := hinfPath_elec h.dp hT hS l ht
    have p2 := hinfPath_elec h'.dp hT hS l ht
    have e1 := heat_elec h.dp h.gauge hT hS l ht hz
    have e2 := heat_elec h'.dp h'.gauge hT hS l ht hz
    set u : HPlane → ℝ := fun w => elecBox T S A l (w.1, (t, w.2)) with hu
    set v : HPlane → ℝ := fun w => elecBox T S A' l (w.1, (t, w.2)) with hv
    have hO : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
    have hsub : slab S ⊆ Icc 0 S ×ˢ (univ : Set Plane) := prod_mono Ioo_subset_Icc_self Subset.rfl
    have su : ContDiffOn ℝ ∞ u (slab S) := p1.1.mono hsub
    have sv : ContDiffOn ℝ ∞ v (slab S) := p2.1.mono hsub
    have du : ∀ y ∈ slab S, DifferentiableAt ℝ u y := fun y hy =>
      (su.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have dv : ∀ y ∈ slab S, DifferentiableAt ℝ v y := fun y hy =>
      (sv.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have hsubd : ∀ y ∈ slab S, ∀ q : HPlane, fderiv ℝ (w l) y q =
        fderiv ℝ u y q - fderiv ℝ v y q := by
      intro y hy q
      change fderiv ℝ (fun y => u y - v y) y q = _
      rw [fderiv_fun_sub (du y hy) (dv y hy), sub_apply]
    have hlapw : lap ex (w l) z = lap ex u z - lap ex v z := by
      simp only [lap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he : (fun y => fderiv ℝ (w l) y (ex j)) =ᶠ[𝓝 z]
          fun y => fderiv ℝ u y (ex j) - fderiv ℝ v y (ex j) := by
        filter_upwards [hO.mem_nhds hz] with y hy using hsubd y hy _
      have dd : ∀ f : HPlane → ℝ, ContDiffOn ℝ ∞ f (slab S) →
          DifferentiableAt ℝ (fun y => fderiv ℝ f y (ex j)) z := fun f hf =>
        ((((hf.contDiffAt (hO.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
          contDiffAt_const)).differentiableAt (by simp)
      rw [he.fderiv_eq, fderiv_fun_sub (dd u su) (dd v sv), sub_apply]
    rw [hsubd z hz, hlapw]
    linear_combination e1 - e2
  have key := hNorm_le_of_heat hS hwP hheat haH hdc (fun z hz => by
      have hz' : z.1 ∈ Icc 0 S := Ioo_subset_Icc_self hz.1
      simp only [hwx z.1 hz', hd, Finset.sum_sub_distrib]) (fun x => by
      have hi : ∀ (B : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
          IsSmoothCT lam T S B φ X → IntervalIntegrable (fun r =>
            ∑ l, dBox T S (some (some l)) (elecBox T S B l) (r, (t, x))) volume 0 S := by
        intro B φ X hB
        refine ContinuousOn.intervalIntegrable_of_Icc hS.le ?_
        exact (hc1 B φ X hB).comp (f := fun r : ℝ => (r, x))
          (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨hr, mem_univ x⟩
      change connT A (0, (t, x)) - connT A' (0, (t, x)) = _
      rw [hint A φ X h x, hint A' φ' X' h' x]
      exact (intervalIntegral.integral_sub (hi A φ X h) (hi A' φ' X' h')).symm) hlap
  refine key.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  funext x
  rw [h.dp.elec_eq h0S ht, h'.dp.elec_eq h0S ht]

end Magnetic
