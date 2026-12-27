module

public import css_gwp.Caloric.Existence.Main

/-!
# The solution built from the linear theory is a caloric flow

`φ = u + v`, where `u` and `v` solve the covariant heat equation with data in `L^∞` and `L⁴`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

/-- The bounds for one of the two linear solutions, with data `u₀ ∈ L^p`. -/
structure LinSol (a : Fin 2 → Plane → ℝ) (S : ℝ) (p : ℝ≥0∞) (u₀ : Plane → ℂ) (K : ℝ≥0∞)
    (u : HPlane → ℂ) : Prop where
  data_meas : StronglyMeasurable u₀
  data : eLpNorm u₀ p volume ≤ K
  smooth : ContDiffOn ℝ ∞ u (slab S)
  eq : ∀ z ∈ slab S, parOp (heatConn a) u z = 0
  bound : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => u (r, x)) p volume ≤ K
  grad : ∀ r ∈ Ioo 0 S, ∀ j, eLpNorm (fun x => fderiv ℝ u (r, x) (ex j)) p volume ≤
    K * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))
  near : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => u (r, x) - heat r u₀ x) p volume ≤
    K * ENNReal.ofReal (r ^ (1 / 4 : ℝ))
  duh : ∀ z ∈ slab S, u z = heat z.1 u₀ z.2 + duhamel (picardSource (heatConn a) u) z

/-- `‖picardSource‖ ≤ Σ_k (2 |a_k| |∂_k U| + |a_k|² |U|)`. -/
theorem enorm_picardSource_le (X : FEConfig) (U : HPlane → ℂ) (z : HPlane) :
    ‖picardSource (heatConn X.a) U z‖ₑ ≤
      ∑ k, (2 * (‖(hc X k z : ℂ)‖ₑ * ‖fderiv ℝ U z (ex k)‖ₑ) +
        ‖(hc X k z : ℂ)‖ₑ * ‖(hc X k z : ℂ)‖ₑ * ‖U z‖ₑ) := by
  unfold picardSource
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [show heatConn X.a z (ex k) = hc X k z from congrFun (heatConn_ex X k) z]
  refine eNorm_sub_le.trans (le_of_eq ?_)
  have h2 : ‖(2 : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm, RCLike.norm_ofNat, ENNReal.ofReal_ofNat]
  have hI : ‖Complex.I‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  congr 1
  · rw [eNorm_neg, eNorm_mul, eNorm_mul, eNorm_mul, h2, hI, mul_one, mul_assoc]
  · rw [eNorm_mul, sq, Complex.ofReal_mul, eNorm_mul]

/-- The lower order terms are continuous on the slab. -/
theorem continuousOn_picardSource (X : FEConfig) {S : ℝ} {U : HPlane → ℂ}
    (hU : ContDiffOn ℝ ∞ U (slab S)) :
    ContinuousOn (picardSource (heatConn X.a) U) (slab S) := by
  unfold picardSource
  refine continuousOn_finsetSum _ fun k _ => ?_
  have h1 : ContinuousOn (fun z => (heatConn X.a z (ex k) : ℂ)) (slab S) := by
    have e : (fun z => heatConn X.a z (ex k)) = hc X k := heatConn_ex X k
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    rw [e]
    exact (hc_smooth X k S).continuousOn
  have h2 : ContinuousOn (fun z => fderiv ℝ U z (ex k)) (slab S) :=
    (hU.continuousOn_fderiv_of_isOpen (isOpen_slab' S) (by simp)).clm_apply continuousOn_const
  have h3 : ContinuousOn (fun z => ((heatConn X.a z (ex k) ^ 2 : ℝ) : ℂ)) (slab S) := by
    refine (h1.pow 2).congr fun z _ => ?_
    simp
  exact ((continuousOn_const.mul h1).mul h2).neg.sub (h3.mul hU.continuousOn)

/-- The lower order terms are additive in `U`. -/
theorem picardSource_add (B : HConn) {U V : HPlane → ℂ} {z : HPlane}
    (hU : DifferentiableAt ℝ U z) (hV : DifferentiableAt ℝ V z) :
    picardSource B (U + V) z = picardSource B U z + picardSource B V z := by
  unfold picardSource
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_add hU hV, add_apply, Pi.add_apply]
  ring

end Magnetic.Existence

namespace Magnetic.Existence

open Magnetic.Heat

/-! ### Small facts -/

/-- On `(0, S)`, `r^{-α} ≤ max(1, S) r^{-β}` for `0 ≤ β - α ≤ 1`. -/
theorem rpow_le_max {S r α β : ℝ} (hr : r ∈ Ioo 0 S) (h : α ≤ β) (h1 : β - α ≤ 1) :
    ENNReal.ofReal (r ^ (-α)) ≤ ENNReal.ofReal (max 1 S) * ENNReal.ofReal (r ^ (-β)) := by
  have hr0 := hr.1
  rw [← ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : r ^ (-α) = r ^ (β - α) * r ^ (-β) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
  have hm : (1 : ℝ) ≤ max 1 S := le_max_left _ _
  calc r ^ (β - α) ≤ (max 1 S) ^ (β - α) :=
        Real.rpow_le_rpow hr0.le (hr.2.le.trans (le_max_right _ _)) (by linarith)
    _ ≤ (max 1 S) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm h1
    _ = max 1 S := Real.rpow_one _

/-- `(s, x) ↦ (e^{sΔ} g)(x)` is measurable. -/
theorem measurable_heat_uncurry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Plane → F} (hg : AEStronglyMeasurable g volume) :
    StronglyMeasurable fun z : HPlane => heat z.1 g z.2 := by
  have e : (fun z : HPlane => heat z.1 g z.2) =
      fun z : HPlane => ∫ y, heatKernel z.1 (z.2 - y) • hg.mk g y := by
    funext z
    exact integral_congr_ae (hg.ae_eq_mk.mono fun y hy => by simp only [hy])
  rw [e]
  have hk : Measurable fun q : HPlane × Plane => heatKernel q.1.1 (q.1.2 - q.2) :=
    measurable_heatKernel_uncurry.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact (hk.stronglyMeasurable.smul
    (hg.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'

/-- A function on the slab has a representative which is jointly measurable in `(s, x)`. -/
theorem exists_measurable_rep {S : ℝ} {F : HPlane → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict (slab S))) :
    ∃ n : ℝ → Plane → ℝ≥0∞, Measurable (Function.uncurry n) ∧
      ∀ᵐ r ∂(volume.restrict (Ioo 0 S)), ∀ᵐ y, F (r, y) = n r y := by
  have hvol : (volume.restrict (slab S) : Measure HPlane) =
      (volume.restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hvol] at hF
  exact ⟨fun r y => hF.mk F (r, y), hF.measurable_mk,
    Measure.ae_ae_of_ae_prod hF.ae_eq_mk⟩

/-- Hölder `L⁴ × L⁴ → L²` for `[0, ∞]`-valued functions. -/
theorem eLpNorm_mul_four_ennreal {f g : Plane → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f 4 volume * eLpNorm g 4 volume := by
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_ennreal (hf.fun_mul hg) two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_ennreal hf h4 h4', eLpNorm_ennreal hg h4 h4', ENNReal.toReal_ofNat,
    ENNReal.toReal_ofNat]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (hf.pow_const (2 : ℝ)) (hg.pow_const (2 : ℝ))
  have e : ∀ a : ℝ≥0∞, (a ^ (2 : ℝ)) ^ (2 : ℝ) = a ^ (4 : ℝ) := by
    intro a; rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, e] at h
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- The `L^p` norm of a real function viewed as a complex one. -/
theorem eLpNorm_ofReal_comp {μ : Measure Plane} {f : Plane → ℝ} (hf : AEStronglyMeasurable f μ)
    (p : ℝ≥0∞) : eLpNorm (fun x => (f x : ℂ)) p μ = eLpNorm f p μ :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun x => by simp)

/-- The heat flow commutes with the inclusion `ℝ → ℂ`. -/
theorem heat_ofReal (f : Plane → ℝ) (t : ℝ) (x : Plane) :
    heat t (fun y => (f y : ℂ)) x = ((heat t f x : ℝ) : ℂ) := by
  unfold heat
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [Complex.real_smul]

/-- The `L^p` norm of the lower order terms. -/
theorem eLpNorm_picardSource_le (X : FEConfig) {S : ℝ} {U : HPlane → ℂ}
    (hU : ContDiffOn ℝ ∞ U (slab S)) {r : ℝ} (hr : r ∈ Ioo 0 S) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => picardSource (heatConn X.a) U (r, x)) p volume ≤
      ∑ k, (eLpNorm (fun x => (hc X k (r, x) : ℂ) * fderiv ℝ U (r, x) (ex k)) p volume +
        eLpNorm (fun x => (hc X k (r, x) : ℂ) * fderiv ℝ U (r, x) (ex k)) p volume +
        eLpNorm (fun x => (hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * U (r, x)) p volume) := by
  set T1 : Fin 2 → Plane → ℂ := fun k x => (hc X k (r, x) : ℂ) * fderiv ℝ U (r, x) (ex k)
    with hT1
  set T2 : Fin 2 → Plane → ℂ := fun k x => (hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * U (r, x)
    with hT2
  have hslice : ∀ f : HPlane → ℂ, ContinuousOn f (slab S) → Continuous fun x => f (r, x) :=
    fun f hf => hf.comp_continuous (Continuous.prodMk_right r) fun y => ⟨hr, mem_univ _⟩
  have ha : ∀ k, Continuous fun x => (hc X k (r, x) : ℂ) := fun k =>
    hslice _ (Complex.continuous_ofReal.comp_continuousOn (hc_smooth X k S).continuousOn)
  have hd : ∀ k, Continuous fun x => fderiv ℝ U (r, x) (ex k) := fun k =>
    hslice _ ((hU.continuousOn_fderiv_of_isOpen (isOpen_slab' S) (by simp)).clm_apply
      continuousOn_const)
  have hUc := hslice U hU.continuousOn
  have hm1 : ∀ k, AEStronglyMeasurable (T1 k) volume := fun k =>
    ((ha k).mul (hd k)).aestronglyMeasurable
  have hm2 : ∀ k, AEStronglyMeasurable (T2 k) volume := fun k =>
    (((ha k).mul (ha k)).mul hUc).aestronglyMeasurable
  have e : (fun x => picardSource (heatConn X.a) U (r, x)) =
      ∑ k, fun x => -((2 * Complex.I) • T1 k) x - T2 k x := by
    funext x
    rw [Finset.sum_apply]
    unfold picardSource
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show heatConn X.a (r, x) (ex k) = hc X k (r, x) from congrFun (heatConn_ex X k) _]
    simp only [hT1, hT2, Pi.smul_apply, smul_eq_mul, sq, Complex.ofReal_mul]
    ring
  rw [e]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (eLpNorm_sub_le (f := -((2 * Complex.I) • T1 k)) (g := T2 k) hp).trans
    (add_le_add ?_ le_rfl)
  rw [eLpNorm_neg, eLpNorm_const_smul]
  have h2 : ‖2 * Complex.I‖ₑ = 2 := by
    rw [← ofReal_norm, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat,
      ENNReal.ofReal_ofNat]
  rw [h2, two_mul]

end Magnetic.Existence
