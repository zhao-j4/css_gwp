module

public import css_gwp.Caloric.MagneticPotential.Basic
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.GNSobolev
import css_gwp.Magnetic.Analysis.SobolevScalar

/-!
# The difference of the magnetic potentials: helpers for the `L^∞` bound

The Sobolev bound `‖δA(S)‖_∞ ≤ C(‖δA(S)‖₄ + ‖∇δA(S)‖_{H^M})` and the bound
`‖∇δF₁₂(r)‖_∞ ≤ (r/2)^{-1} ‖(s^{1/2}∇)δF₁₂(s)‖₂` at `s = r/2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

lemma rpow_half_mul_le (x y : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) ≤ x + y := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (le_self_add : x ≤ x + y) h0)
    (ENNReal.rpow_le_rpow (le_add_self : y ≤ x + y) h0)).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ h0 h0, add_halves, ENNReal.rpow_one]

/-- `‖δA_k(S)‖_∞ ≤ C (‖δA(S)‖₄ + ‖∇δA(S)‖_{H^M})`, `M ≥ 1`. -/
lemma conn_slice_top {M : ℕ} (hM : 1 ≤ M) : ∃ K : ℝ≥0, ∀ (S T : ℝ) (A A' : HConn)
    (d : ℝ≥0∞), 0 < S → S < T → ContDiffOn ℝ ∞ A (slab T) → ContDiffOn ℝ ∞ A' (slab T) →
    distAS M S A A' ≤ d → d ≠ ⊤ → ∀ k,
    eLpNorm (fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k)) ⊤ volume ≤ K * d := by
  obtain ⟨Cs, hCs⟩ := sobolev_scalar_Linfty
  obtain ⟨Cg, hCg⟩ := gn_scalar (p := 4) (by norm_num)
  refine ⟨Cs * (1 + 6 * Cg), fun S T A A' d hS hST hA hA' hd hdt k => ?_⟩
  set w : HPlane → ℝ := fun z => A z (ex k) - A' z (ex k) with hw
  have hwc : ContDiffOn ℝ ∞ w (slab T) :=
    (hA.clm_apply contDiffOn_const).sub (hA'.clm_apply contDiffOn_const)
  set f : Plane → ℝ := fun x => w (S, x) with hf
  have hfs : ContDiff ℝ ∞ f := HelmholtzTransport.contDiff_slice_of_slab ⟨hS, hST⟩ hwc
  set g : Fin 2 → Plane → ℝ := fun j x => fderiv ℝ f x (e j) with hg
  have hgs : ∀ j, ContDiff ℝ ∞ (g j) := fun j =>
    (hfs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  set gg : Fin 2 → Fin 2 → Plane → ℝ := fun j i x => fderiv ℝ (g j) x (e i) with hgg
  have hweak : ∀ (v : Plane → ℝ), ContDiff ℝ ∞ v → ∀ j : Fin 2,
      HasWeakDeriv univ (e j) v (fun x => fderiv ℝ v x (e j)) := fun v hv j =>
    hasWeakDeriv_of_contDiffOn isOpen_univ (hv.of_le (by simp)).contDiffOn (e j)
  have hf4 : eLpNorm f 4 volume ≤ d := by
    refine le_trans ?_ hd
    refine le_trans ?_ le_self_add
    exact Finset.single_le_sum
      (f := fun k => eLpNorm (fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k)) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  -- the derivatives of the slice
  have hd1 : ∀ (z : Plane) (j : Fin 2), fderiv ℝ f z (e j) = fderiv ℝ w (S, z) (ex j) := by
    intro z j
    exact HelmholtzTransport.slice_fderiv ((hwc.contDiffAt
      ((isOpen_slab T).mem_nhds (mem_slab.2 ⟨hS, hST⟩))).differentiableAt (by simp)) j
  have hg2 : ∀ j, eLpNorm (g j) 2 volume ≤ d := by
    intro j
    have h1 := eLpNorm_iterD_le_distAS (M := M) (m := 0) (Nat.succ_pos M) S A A' k ![j]
    have he : g j = fun x : Plane =>
        iterD ex (List.ofFn ![j]) (fun z => A z (ex k) - A' z (ex k)) (S, x) :=
      funext fun x => hd1 x j
    rw [he]
    exact h1.trans hd
  have hgg2 : ∀ j i, eLpNorm (gg j i) 2 volume ≤ d := by
    intro j i
    have h1 := eLpNorm_iterD_le_distAS (M := M) (m := 1) (by omega) S A A' k ![i, j]
    have he : gg j i = fun x : Plane =>
        iterD ex (List.ofFn ![i, j]) (fun z => A z (ex k) - A' z (ex k)) (S, x) := by
      funext x
      have h2 : g j = fun y : Plane => fderiv ℝ w (S, y) (ex j) := funext fun y => hd1 y j
      have h3 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ w z (ex j)) (slab T) :=
        contDiffOn_fderiv_apply (isOpen_slab T) hwc (ex j)
      simp only [hgg, h2]
      exact HelmholtzTransport.slice_fderiv (f := fun z => fderiv ℝ w z (ex j)) ((h3.contDiffAt
        ((isOpen_slab T).mem_nhds (mem_slab.2 ⟨hS, hST⟩))).differentiableAt (by simp)) i
    rw [he]
    exact h1.trans hd
  have hg4 : ∀ j, eLpNorm (g j) 4 volume ≤ 3 * Cg * d := by
    intro j
    have hm : ∀ {v : Plane → ℝ}, Continuous v → eLpNorm v 2 volume ≤ d → MemLp v 2 volume :=
      fun hv h => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt hdt.lt_top)
    have h1 := hCg (g j) (gg j) (hm (hgs j).continuous (hg2 j)) (fun i => hweak _ (hgs j) i)
      (fun i => hm (((hgs j).continuous_fderiv (by simp)).clm_apply continuous_const) (hgg2 j i))
    rw [ENNReal.ofReal_ofNat, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc] at h1
    refine h1.trans ?_
    have h2 : ∑ i, eLpNorm (gg j i) 2 volume ≤ 2 * d := by
      rw [Fin.sum_univ_two, two_mul]
      exact add_le_add (hgg2 j 0) (hgg2 j 1)
    refine (mul_le_mul' le_rfl ((rpow_half_mul_le _ _).trans (add_le_add (hg2 j) h2))).trans_eq ?_
    ring
  have hfin : ∀ {a : ℝ≥0∞}, a ≤ 3 * Cg * d → a < ⊤ := fun h => h.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top) hdt.lt_top)
  have h1 := hCs f g ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hf4.trans_lt hdt.lt_top))
    (fun j => hweak f hfs j)
    (fun j => (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hfin (hg4 j)))
  rw [mul_assoc] at h1
  refine h1.trans ?_
  have h2 : ∑ j, eLpNorm (g j) 4 volume ≤ 6 * Cg * d := by
    rw [Fin.sum_univ_two]
    refine (add_le_add (hg4 0) (hg4 1)).trans_eq ?_
    ring
  refine (mul_le_mul' le_rfl ((rpow_half_mul_le _ _).trans (add_le_add hf4 h2))).trans_eq ?_
  push_cast
  ring

/-- `‖∂_j δF₁₂(r)‖_∞ ≤ (r/2)^{-1} ‖(s^{1/2}∇)δF₁₂(s)‖₂` at `s = r/2`. -/
lemma enorm_fderiv_F_le {T r : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hr : 0 < r) (hrT : r / 2 < T)
    (x : Plane) (j : Fin 2) :
    ‖fderiv ℝ (heat r (fun x => X.F x - X'.F x)) x (e j)‖ₑ ≤
      2 * (magDiffGrad A A' (r / 2) * ENNReal.ofReal r⁻¹) := by
  set F₀ : Plane → ℝ := fun x => X.F x - X'.F x with hF₀def
  have hF₀ : MemLp F₀ 2 volume := X.memLp_F.sub X'.memLp_F
  have hadm := Heat.heatAdm_of_memLp one_le_two hF₀
  set t := r / 2 with ht
  have ht0 : 0 < t := by positivity
  have htT : t ∈ Ioo 0 T := ⟨ht0, hrT⟩
  have hT : 0 < T := ht0.trans hrT
  set h0 : Plane → ℝ := heat t F₀ with hh0
  set h1 : Plane → ℝ := fun y => fderiv ℝ h0 y (e j) with hh1
  have h0s : ContDiff ℝ ∞ h0 := Heat.contDiff_heat hadm ht0
  have h0m : MemLp h0 2 volume := Heat.memLp_heat ht0 one_le_two le_rfl hF₀
  have h1c : Continuous h1 := (h0s.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1m : MemLp h1 2 volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    exact (Heat.eLpNorm_fderiv_heat_le hF₀.aestronglyMeasurable ht0 one_le_two le_rfl j).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₀.eLpNorm_lt_top)
  have h0a := Heat.heatAdm_of_memLp one_le_two h0m
  have h1a := Heat.heatAdm_of_memLp one_le_two h1m
  have hweak : HasWeakPartial j h0 h1 := hasWeakPartial_iff.2
    (hasWeakDeriv_of_contDiffOn isOpen_univ (h0s.of_le (by simp)).contDiffOn (e j))
  have hsplit : heat r F₀ = heat t h0 := by
    rw [hh0, Heat.heat_heat hadm ht0 ht0, ht, add_halves]
  rw [hsplit, Heat.fderiv_heat_of_hasWeakPartial h0a h1a hweak ht0]
  have hc : Continuous (heat t h1) := Heat.continuous_heat h1a ht0
  refine (eNorm_le_eLpNorm_top_of_continuous hc x).trans ?_
  refine (Heat.eLpNorm_heat_le h1m.aestronglyMeasurable ht0 one_le_two le_top).trans ?_
  -- the `L²` norm of `∂_j δF(t)`
  have h2 : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * eLpNorm h1 2 volume ≤ magDiffGrad A A' t := by
    rw [magDiffGrad, parNorm_one, zero_add]
    refine mul_le_mul' le_rfl ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => eLpNorm (fun x : Plane =>
      covD 0 (ex i) (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (t, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j))
    set W : HPlane → ℝ := fun z => magField A z - magField A' z with hW
    have hWc : ContDiffOn ℝ ∞ W (slab T) :=
      (contDiffOn_magField (isOpen_slab T) h.ym.smooth).sub
        (contDiffOn_magField (isOpen_slab T) h'.ym.smooth)
    have hdW : ∀ y : Plane, DifferentiableAt ℝ W (t, y) := fun y =>
      (hWc.contDiffAt ((isOpen_slab T).mem_nhds (mem_slab.2 htT))).differentiableAt (by simp)
    have hslice : (fun y => W (t, y)) = h0 := magField_sub_eq_heat h h' hT htT
    have he : (fun x : Plane => covD 0 (ex j) (fun z => (W z : ℂ)) (t, x)) =
        fun x => (h1 x : ℂ) := by
      funext y
      have h3 : HasFDerivAt (fun z => (W z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ W (t, y)))
          (t, y) := Complex.ofRealCLM.hasFDerivAt.comp (t, y) (hdW y).hasFDerivAt
      simp only [covD, Pi.zero_apply, zero_apply, Complex.ofReal_zero,
        mul_zero, zero_mul, sub_zero]
      rw [h3.fderiv]
      simp only [hh1, ← hslice, HelmholtzTransport.slice_fderiv (hdW y)]
      rfl
    rw [he, eLpNorm_ofReal_comp h1c.aestronglyMeasurable]
  have he : ((2 : ℝ≥0∞)⁻¹).toReal - ((⊤ : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  have h3 : ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) =
      ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), ← Real.rpow_neg_one, ← Real.rpow_add ht0]
    norm_num
  have h4 : ENNReal.ofReal t⁻¹ = 2 * ENNReal.ofReal r⁻¹ := by
    rw [show t⁻¹ = 2 * r⁻¹ by rw [ht, inv_div, div_eq_mul_inv],
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [he, h3, mul_assoc]
  refine (mul_le_mul' le_rfl h2).trans_eq ?_
  rw [h4]
  ring

/-- The substitution `r = 2t` in heat-time. -/
lemma lintegral_half (f : ℝ → ℝ≥0∞) (S : ℝ) :
    ∫⁻ r in Ioo 0 S, f (r / 2) * ENNReal.ofReal r⁻¹ =
      ∫⁻ t in Ioo 0 (S / 2), f t * ENNReal.ofReal t⁻¹ := by
  have himg : (fun t : ℝ => 2 * t) '' Ioo 0 (S / 2) = Ioo 0 S := by
    rw [image_mul_left_Ioo two_pos, mul_zero, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => (2 : ℝ))
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).hasDerivWithinAt)
    (mul_right_injective₀ two_ne_zero).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have h1 : ENNReal.ofReal |(2 : ℝ)| * ENNReal.ofReal (2 * t)⁻¹ = ENNReal.ofReal t⁻¹ := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_two, mul_inv, mul_inv_cancel_left₀ two_ne_zero]
  change ENNReal.ofReal |(2 : ℝ)| * (f (2 * t / 2) * ENNReal.ofReal (2 * t)⁻¹) = _
  rw [mul_div_cancel_left₀ t (two_ne_zero' ℝ), mul_left_comm, h1]

end Magnetic
