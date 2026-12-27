module

public import css_gwp.Continuation.AffinePath.Calculus
public import css_gwp.Picard.SmoothClass
public import css_gwp.Picard.SmoothSolution.Construction.Basic
public import css_gwp.Paradifferential.SolutionFields.Basic
import css_gwp.Continuation.Comparable
import css_gwp.Picard.ConnBounds.Basic
import css_gwp.Picard.Iterates.Difference
import css_gwp.Conservation.Conservation
import css_gwp.Continuation.Gronwall.Control
import css_gwp.Continuation.L2Lipschitz.Bounds
import css_gwp.Configurations.SmoothRep

/-!
# The bootstrap for the fields of a smooth solution of (CSS)

Sections 4 and 5 of the paper. For a smooth solution `(A, φ)` of (CSS) on `[0, T]`, in any gauge,
whose potential `A_x(0)` is bounded with all its derivatives, the differences `A_x(t) - A_x(0)` and
`φ(t) - φ(0)` belong to `C^∞([0, T]; H^∞)` (`IsSmoothSolution.hinfPath_sub_initial`).

The `L²` bounds of the differences come from an integration in time, and those of their spatial
derivatives from the covariant energies. The time derivatives are then obtained from the
equations, one order at a time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.Iterates Magnetic.AffinePathAux Magnetic.SolutionFieldsAux

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-! ### The data controlled by the solution class -/

/-- The spatial derivatives of the potential are in `C^∞([0, T]; H^∞)`. -/
theorem IsSmoothSolution.hinfPath_potential_sderiv (hT : 0 < T)
    (h : IsSmoothSolution lam T A φ X) (j k : Fin 2) :
    HinfPath T (sderiv j fun z => A z (ex k)) := by
  have sa : Smooth T fun z => A z (ex k) := h.smooth_A.clm_apply (contDiffOn_const (c := ex k))
  exact hinfPath_of_eqOn (smooth_sderiv hT sa j) (h.potential_x j k)
    fun z hz => sderiv_eq sa j z hz

/-- The charge density `½(1 - |φ|²)` is in `C^∞([0, T]; H^∞)`: it differs from `∂₁A₂ - ∂₂A₁` by
the Gauss tension field, which does not depend on time. -/
theorem IsSmoothSolution.hinfPath_chargeField (hT : 0 < T) (h : IsSmoothSolution lam T A φ X) :
    HinfPath T (chargeField φ) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hda := h.hinfPath_potential_sderiv hT
  have hG : Hinf (slG A φ 0) := ⟨h.contDiff_slG h0, fun J => h.memLp_iterD_slG h0 J⟩
  have hF := (hda 0 1).sub (hda 1 0)
  refine ((hinfPath_space (T := T) hG).add hF).congr fun z hz => ?_
  obtain ⟨t, x⟩ := z
  have ht : t ∈ Icc 0 T := hz.1
  have hc : curv (sliceA A t) (e 0) (e 1) x =
      sderiv 0 (fun z => A z (ex 1)) (t, x) - sderiv 1 (fun z => A z (ex 0)) (t, x) := by
    have e1 : ∀ k : Fin 2, (fun y => sliceA A t y (e k)) = fun y => A (t, y) (ex k) :=
      fun k => rfl
    simp only [curv, e1]
    rfl
  change chargeField φ (t, x) = slG A φ 0 x + _
  rw [h.slG_eq_slG h0 ht]
  change (1 - ‖φ (t, x)‖ ^ 2) / 2 =
    ((1 - ‖φ (t, x)‖ ^ 2) / 2 - curv (sliceA A t) (e 0) (e 1) x) + _
  rw [hc]
  ring

/-- The scalar field of a smooth solution is bounded. -/
theorem IsSmoothSolution.exists_norm_scalar_le (hT : 0 < T)
    (h : IsSmoothSolution lam T A φ X) : ∃ C : ℝ≥0, ∀ z ∈ cslab T, ‖φ z‖ ≤ C := by
  obtain ⟨M, hM⟩ := (h.hinfPath_chargeField hT).exists_norm_le hT
  refine ⟨(1 + 2 * M).toNNReal + 1, fun z hz => ?_⟩
  have h1 := (le_abs_self _).trans ((Real.norm_eq_abs (-chargeField φ z)).symm.le.trans
    ((norm_neg _).le.trans (hM z hz)))
  have h2 : ‖φ z‖ ^ 2 ≤ 1 + 2 * M := by
    simp only [chargeField] at h1
    linarith
  have h3 : 1 + 2 * M ≤ ((1 + 2 * M).toNNReal : ℝ) := Real.le_coe_toNNReal _
  have h4 := ((1 + 2 * M).toNNReal).coe_nonneg
  push_cast
  nlinarith [norm_nonneg (φ z)]

/-- The covariant derivatives of `φ` on a time slice are given by `covW`, in any gauge. -/
theorem iterCovD_sliceA_eq_covW (A : HConn) (φ : HPlane → ℂ) (t : ℝ) (J : List (Fin 2)) :
    iterCovD (sliceA A t) e J (sl φ t) =
      fun x => covW (fun k z => A z (ex k)) φ J (t, x) := by
  set a : Pot := fun k z => A z (ex k) with ha
  rw [← conn_timeSlice A t (a.at t) fun _ => rfl]
  exact iterCovD_slice_eq_covW a φ t J

/-! ### `L²` bounds of the time derivatives and of the differences -/

/-- The `L²` norms of `∂_t A_k` and of `∂_t φ` are bounded on `(0, T)`: `∂_t A_k` is
`F_{tk} + ∂_k A_t`, and `∂_t φ` is `D_t φ + i A_t φ` with `φ` bounded. -/
private theorem exists_tderiv_bounds (hT : 0 < T) (h : IsSmoothSolution lam T A φ X) :
    ∃ M : ℝ≥0, (∀ k, ∀ r ∈ Ioo 0 T,
        eLpNorm (fun x : Plane => fderiv ℝ (fun z => A z (ex k)) (r, x) es) 2 volume ≤ M) ∧
      ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => fderiv ℝ φ (r, x) es) 2 volume ≤ M := by
  set α : HPlane → ℝ := fun z => A z es with hαdef
  have hα : HinfPath T α :=
    ⟨h.smooth_A.clm_apply (contDiffOn_const (c := es)), h.potential_t⟩
  have sφ : Smooth T φ := h.smooth_φ
  obtain ⟨M, hM, hb⟩ := h.exists_bounds
  obtain ⟨P, hP⟩ := hα.eLpNorm_slice_le hT
  have hd := fun k => (hα.sderiv hT k).eLpNorm_slice_le hT
  choose Q hQ using hd
  obtain ⟨C, hC⟩ := h.exists_norm_scalar_le hT
  refine ⟨M.toNNReal + (∑ k, Q k) + C * P, fun k r hr => ?_, fun r hr => ?_⟩
  · have hrc := Ioo_subset_Icc_self hr
    have e1 : (fun x : Plane => fderiv ℝ (fun z => A z (ex k)) (r, x) es) =
        (fun x : Plane => curv A es (ex k) (r, x)) + fun x => sderiv k α (r, x) := by
      funext x
      have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
      have e3 : (fun y => A y es) = α := rfl
      rw [Pi.add_apply, curv, e3, sderiv_eq hα.1 k _ hz]
      ring
    have h1 : eLpNorm (fun x : Plane => curv A es (ex k) (r, x)) 2 volume ≤
        (M.toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hM]
      exact (hb r hr).2.2.2.1 k
    have h2 : (Q k : ℝ≥0∞) ≤ (∑ k, Q k : ℝ≥0) :=
      ENNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k))
    rw [e1, ENNReal.coe_add, ENNReal.coe_add]
    exact ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add h1 ((hQ k r hrc).trans h2))).trans le_self_add
  · have hrc := Ioo_subset_Icc_self hr
    have e1 : (fun x : Plane => fderiv ℝ φ (r, x) es) =
        (fun x : Plane => covD A es φ (r, x)) +
          fun x => Complex.I * (α (r, x) : ℂ) * φ (r, x) := by
      funext x
      rw [Pi.add_apply, covD]
      simp only [hαdef]
      ring
    have h1 : eLpNorm (fun x : Plane => covD A es φ (r, x)) 2 volume ≤
        (M.toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hM]
      exact (hb r hr).1
    have hcd : Continuous fun x : Plane => α (r, x) :=
      (contDiff_slice_closed hα.1 hrc).continuous
    have hcφ : Continuous fun x : Plane => φ (r, x) := (contDiff_slice_closed sφ hrc).continuous
    have h2 : eLpNorm (fun x : Plane => Complex.I * (α (r, x) : ℂ) * φ (r, x)) 2 volume ≤
        ((C * P : ℝ≥0) : ℝ≥0∞) := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp hcd)).mul
          hcφ).aestronglyMeasurable (c := (C : ℝ))
        (g := fun x : Plane => α (r, x)) (Eventually.of_forall fun x => ?_) 2).trans ?_
      · change ‖Complex.I * (α (r, x) : ℂ) * φ (r, x)‖ ≤ (C : ℝ) * ‖α (r, x)‖
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC _ ⟨hrc, mem_univ x⟩) (norm_nonneg _)
      · rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
        exact mul_le_mul' le_rfl (hP r hrc)
    rw [e1, ENNReal.coe_add, ENNReal.coe_add]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (h1.trans le_self_add) h2)

section Differences

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Subtracting a smooth function of `x` alone does not change the time derivative. -/
private theorem fderiv_sub_space_es {f : HPlane → F} (hf : Smooth T f) {g : Plane → F}
    (hg : ContDiff ℝ ∞ g) {z : HPlane} (hz : z ∈ slab T) :
    fderiv ℝ (fun w => f w - g w.2) z es = fderiv ℝ f z es := by
  have hopen := isOpen_slab_path T
  have d1 : DifferentiableAt ℝ f z :=
    ((hf.mono (slab_subset_closed T)).differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hz)
  have hg' : DifferentiableAt ℝ g z.2 := hg.differentiable (by simp) _
  have d2 : HasFDerivAt (fun w : HPlane => g w.2)
      ((fderiv ℝ g z.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) z :=
    hg'.hasFDerivAt.comp z hasFDerivAt_snd
  rw [fderiv_fun_sub d1 d2.differentiableAt, sub_apply, d2.fderiv,
    ContinuousLinearMap.comp_apply]
  simp [es]

/-- If `∂_t f` is bounded in `L²` on `(0, T)`, then `f(t) - f(0)` is bounded in `L²`, uniformly on
`[0, T]`. -/
private theorem spaceBound_zero_sub_initial [CompleteSpace F] (hT : 0 < T) {f : HPlane → F}
    (hf : Smooth T f) (M : ℝ≥0) (hM : ∀ r ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => fderiv ℝ f (r, x) es) 2 volume ≤ M) :
    SpaceBound T 0 fun z => f z - f (0, z.2) := by
  have hg : ContDiff ℝ ∞ fun x => f (0, x) := contDiff_slice_closed hf ⟨le_rfl, hT.le⟩
  have hu : Smooth T fun z => f z - f (0, z.2) := hf.sub (hg.comp contDiff_snd).contDiffOn
  refine spaceBound_zero_of_tderiv hT hu (fun x => sub_self _) M fun r hr => ?_
  have e1 : (fun x : Plane => tderiv T (fun z => f z - f (0, z.2)) (r, x)) =
      fun x => fderiv ℝ f (r, x) es := funext fun x => by
    have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
    rw [tderiv_eq hu _ hz, fderiv_sub_space_es hf hg hz]
  rw [e1]
  exact hM r hr

end Differences

/-! ### Spatial derivatives -/

/-- All spatial derivatives of `A_k(t) - A_k(0)` are bounded in `L²`: the difference is, and its
derivatives are differences of the `H^∞` paths `∂_j A_k`. -/
private theorem spaceBound_potential_sub (hT : 0 < T) (h : IsSmoothSolution lam T A φ X)
    (cbA : ∀ k, CbPath T fun z : HPlane => A (0, z.2) (ex k))
    (v00 : ∀ k, SpaceBound T 0 fun z => A z (ex k) - A (0, z.2) (ex k)) :
    ∀ n k, SpaceBound T n fun z => A z (ex k) - A (0, z.2) (ex k) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  intro n k
  have sa : Smooth T fun z => A z (ex k) := h.smooth_A.clm_apply (contDiffOn_const (c := ex k))
  cases n with
  | zero => exact v00 k
  | succ n =>
    refine spaceBound_succ (v00 k) fun j => spaceBound_of_hinfPath hT ?_ n
    have h1 := h.hinfPath_potential_sderiv hT j k
    have h2 := hinfPath_space (T := T) (h1.slice hT 0 h0)
    refine (h1.sub h2).congr fun z hz => ?_
    have d1 := differentiableAt_sl sa hz
    have d2 := differentiableAt_sl (cbA k).1 hz
    change fderiv ℝ (fun y => A (z.1, y) (ex k) - A (0, y) (ex k)) z.2 (e j) = _
    rw [fderiv_fun_sub d1 d2, sub_apply]
    rfl

/-- The covariant derivatives of `φ` given by `covW` are smooth. -/
private theorem smooth_covW (hT : 0 < T) {a : Pot} {φ : HPlane → ℂ} (sa : ∀ k, Smooth T (a k))
    (sφ : Smooth T φ) : ∀ J, Smooth T (covW a φ J) := by
  intro J
  induction J with
  | nil => exact sφ
  | cons j J ih =>
    exact (smooth_sderiv hT ih j).sub ((contDiffOn_const (c := Complex.I).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (sa j))).mul ih)

/-- All spatial derivatives of the covariant derivatives `D^J φ`, `J ≠ ∅`, are bounded in `L²`:
by induction, from the covariant energies and `∂_j D^J φ = D_j D^J φ + i A_j D^J φ`. -/
private theorem spaceBound_covW (hT : 0 < T) (h : IsSmoothSolution lam T A φ X)
    (cA : ∀ k, Conv0 T fun _ : ℕ => fun z => A z (ex k)) :
    ∀ n J, J ≠ [] → SpaceBound T n (covW (fun k z => A z (ex k)) φ J) := by
  set a : Pot := fun k z => A z (ex k) with ha
  have sW : ∀ J, Smooth T (covW a φ J) :=
    smooth_covW hT (fun k => h.smooth_A.clm_apply (contDiffOn_const (c := ex k))) h.smooth_φ
  have W0 : ∀ J, J ≠ [] → SpaceBound T 0 (covW a φ J) := by
    intro J hJ
    refine ⟨sW J, fun K hK => ?_⟩
    obtain rfl : K = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hK)
    obtain ⟨N, hN⟩ := h.exists_slice_bounds J.length
    refine ⟨N, fun t ht => ?_⟩
    have h1 := (hN t ht).2.2 J hJ le_rfl
    rw [iterCovD_sliceA_eq_covW] at h1
    exact h1
  intro n
  induction n with
  | zero => exact W0
  | succ n ih =>
    intro J hJ
    refine spaceBound_succ (W0 J hJ) fun j => ?_
    set mR : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hmR
    set mI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I with hmI
    refine ((ih (j :: J) (List.cons_ne_nil _ _)).add hT
      (((ih J hJ).bilin hT mR.flip (cA j)).clm hT mI)).congr fun z _ => ?_
    change sderiv j (covW a φ J) z =
      (sderiv j (covW a φ J) z - Complex.I * (a j z : ℂ) * covW a φ J z) +
        Complex.I * (a j z • covW a φ J z)
    rw [Complex.real_smul]
    ring

/-- With `v = a - a(0)` and `u = φ - φ(0)`:
`D_j φ = (D_j φ)(0) + ∂_j u - i a_j u - i v_j φ(0)`. -/
private theorem covW_single_eq {a : Pot} {φ : HPlane → ℂ} (sφ : Smooth T φ)
    (cbΦ : Smooth T fun z : HPlane => φ (0, z.2)) (j : Fin 2) :
    EqOn (covW a φ [j]) (fun z => covW a φ [j] (0, z.2) +
      sderiv j (fun w => φ w - φ (0, w.2)) z -
      Complex.I * ((a j z : ℂ) * (φ z - φ (0, z.2))) -
      Complex.I * (((a j z - a j (0, z.2) : ℝ) : ℂ) * φ (0, z.2))) (cslab T) := by
  intro z hz
  have h1 : sderiv j (fun w => φ w - φ (0, w.2)) z =
      sderiv j φ z - sderiv j (fun w : HPlane => φ (0, w.2)) z := by
    have d1 := differentiableAt_sl sφ hz
    have d2 := differentiableAt_sl cbΦ hz
    change fderiv ℝ (fun y => φ (z.1, y) - φ (0, y)) z.2 (e j) = _
    rw [fderiv_fun_sub d1 d2, sub_apply]
    rfl
  have h3 : covW a φ [j] (0, z.2) = sderiv j (fun w : HPlane => φ (0, w.2)) z -
      Complex.I * (a j (0, z.2) : ℂ) * φ (0, z.2) := rfl
  change sderiv j φ z - Complex.I * (a j z : ℂ) * φ z = _
  beta_reduce
  rw [h1, h3]
  push_cast
  ring

/-- All spatial derivatives of `φ(t) - φ(0)` are bounded in `L²`, by induction from
`covW_single_eq`. -/
private theorem spaceBound_scalar_sub (hT : 0 < T) {a : Pot} (sφ : Smooth T φ)
    (cbΦ : CbPath T fun z : HPlane => φ (0, z.2))
    (vn : ∀ n k, SpaceBound T n fun z => a k z - a k (0, z.2))
    (cA : ∀ k, Conv0 T fun _ : ℕ => a k)
    (Wn : ∀ n J, J ≠ [] → SpaceBound T n (covW a φ J))
    (hD0i : ∀ j, Hinf fun x => covW a φ [j] (0, x))
    (u00 : SpaceBound T 0 fun z => φ z - φ (0, z.2)) :
    ∀ n, SpaceBound T n fun z => φ z - φ (0, z.2) := by
  intro n
  induction n with
  | zero => exact u00
  | succ n ih =>
    refine spaceBound_succ u00 fun j => ?_
    set mR : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hmR
    set mI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I with hmI
    have t1 := Wn n [j] (List.cons_ne_nil _ _)
    have t2 := spaceBound_of_hinfPath hT (hinfPath_space (T := T) (hD0i j)) n
    have t3 := (ih.bilin hT mR.flip (cA j)).clm hT mI
    have t4 := ((vn n j).bilin hT mR (conv_const hT 0 cbΦ : Conv0 T _)).clm hT mI
    refine (((t1.sub hT t2).add hT t3).add hT t4).congr fun z hz => ?_
    have e1 := covW_single_eq (a := a) sφ cbΦ.1 j hz
    simp only [hmR, hmI, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.mul_apply', Complex.real_smul]
    linear_combination -e1

/-- `φ(0)` is bounded with all its derivatives, since `φ` is bounded and `(D_j φ)(0)` is in
`H^∞`. -/
private theorem cbPath_initial_scalar (hT : 0 < T) {a : Pot} (sφ : Smooth T φ)
    (sa0 : ∀ k, ContDiff ℝ ∞ fun x => a k (0, x))
    (ha0b : ∀ k, BddD fun x => a k (0, x))
    (hD0i : ∀ j, Hinf fun x => covW a φ [j] (0, x))
    (hφbdd : ∃ C : ℝ≥0, ∀ z ∈ cslab T, ‖φ z‖ ≤ C) :
    CbPath T fun z : HPlane => φ (0, z.2) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have sφ0 : ContDiff ℝ ∞ fun x => φ (0, x) := contDiff_slice_closed sφ h0
  refine cbPath_of_bddD sφ0 ?_
  have hof : ∀ j, BddD fun x => (a j (0, x) : ℂ) := by
    intro j J
    obtain ⟨N, hN⟩ := ha0b j J
    refine ⟨N, fun x => ?_⟩
    have h1 : iterD e J (fun x => (a j (0, x) : ℂ)) =
        fun x => ((iterD e J (fun x => a j (0, x)) x : ℝ) : ℂ) :=
      iterD_clm_comp e Complex.ofRealCLM (sa0 j) J
    rw [h1, Complex.norm_real]
    exact hN x
  obtain ⟨C, hC⟩ := hφbdd
  refine bddD_of_deriv (a := fun j x => (a j (0, x) : ℂ))
    (D := fun j x => covW a φ [j] (0, x)) sφ0
    (fun j => Complex.ofRealCLM.contDiff.comp (sa0 j)) (fun j => (hD0i j).1) hof
    (fun j => bddD_of_hinf (hD0i j)) ⟨C, fun x => hC _ ⟨h0, mem_univ x⟩⟩ fun j x => ?_
  change sderiv j φ (0, x) =
    sderiv j φ (0, x) - Complex.I * (a j (0, x) : ℂ) * φ (0, x) +
      Complex.I * ((a j (0, x) : ℂ) * φ (0, x))
  ring

/-! ### The equations solved for the time derivatives -/

/-- The right hand side of Ampère's law solved for `∂_t a_k`, with `α = A_t`. -/
private noncomputable def ampereRhs (a : Pot) (α : HPlane → ℝ) (φ : HPlane → ℂ) (k : Fin 2) :
    HPlane → ℝ := fun z =>
  -(eps k 0 * ((conj (φ z) * covW a φ [0] z).im +
      (sderiv 0 (fun w => sderiv 0 (a 0) w - sderiv 0 (a 0) w) z +
        sderiv 1 (fun w => sderiv 1 (a 0) w - sderiv 0 (a 1) w) z)) +
    eps k 1 * ((conj (φ z) * covW a φ [1] z).im +
      (sderiv 0 (fun w => sderiv 0 (a 1) w - sderiv 1 (a 0) w) z +
        sderiv 1 (fun w => sderiv 1 (a 1) w - sderiv 1 (a 1) w) z))) + sderiv k α z

/-- The right hand side of the Schrödinger equation solved for `∂_t φ`, with `α = A_t`. -/
private noncomputable def schrodingerRhs (lam : ℝ) (a : Pot) (α : HPlane → ℝ) (φ : HPlane → ℂ) :
    HPlane → ℂ := fun z => Complex.I *
  ((sderiv 0 (covW a φ [0]) z - Complex.I * ((a 0 z : ℂ) * covW a φ [0] z)) +
    (sderiv 1 (covW a φ [1]) z - Complex.I * ((a 1 z : ℂ) * covW a φ [1] z)) +
    (((lam * chargeField φ z : ℝ) : ℂ) * φ z + (α z : ℂ) * φ z))

/-- On the open slab the covariant derivative of the space-time field `D^J φ` is `D^{lJ} φ`. -/
private theorem covD_covW (hT : 0 < T) (sa : ∀ k, Smooth T fun z => A z (ex k))
    (sφ : Smooth T φ) (J : List (Fin 2)) (l : Fin 2) {z : HPlane} (hz : z ∈ slab T) :
    covD A (ex l) (covW (fun k z => A z (ex k)) φ J) z =
      covW (fun k z => A z (ex k)) φ (l :: J) z := by
  set a : Pot := fun k z => A z (ex k) with ha
  change fderiv ℝ (covW a φ J) z (ex l) - Complex.I * (a l z : ℂ) * covW a φ J z = _
  rw [← sderiv_eq (smooth_covW hT sa sφ J) l z hz]
  rfl

/-- Ampère's law: `∂_t A_k = ampereRhs` on the open slab. -/
private theorem fderiv_potential_eq (hT : 0 < T) (h : IsSmoothSolution lam T A φ X) (k : Fin 2)
    {z : HPlane} (hz : z ∈ slab T) :
    fderiv ℝ (fun w => A w (ex k)) z es =
      ampereRhs (fun k w => A w (ex k)) (fun w => A w es) φ k z := by
  set a : Pot := fun k z => A z (ex k) with ha
  set α : HPlane → ℝ := fun z => A z es with hαdef
  have sa : ∀ k, Smooth T (a k) := fun k => h.smooth_A.clm_apply (contDiffOn_const (c := ex k))
  have sα : Smooth T α := h.smooth_A.clm_apply (contDiffOn_const (c := es))
  have hopen := isOpen_slab_path T
  have hda := h.hinfPath_potential_sderiv hT
  set Φ : Fin 2 → Fin 2 → HPlane → ℝ := fun m l z => sderiv m (a l) z - sderiv l (a m) z with hΦ
  have sΦ : ∀ m l, Smooth T (Φ m l) := fun m l => ((hda m l).sub (hda l m)).1
  have h1 := (h.eq z hz).ampere k
  have hcur : ∀ l, current A φ (ex l) z = (conj (φ z) * covW a φ [l] z).im := by
    intro l
    have e1 : covD A (ex l) φ z = covW a φ [l] z := covD_covW hT sa h.smooth_φ [] l hz
    simp only [current, e1]
  have hF : ∀ m l, fderiv ℝ (curv A (ex m) (ex l)) z (ex m) = sderiv m (Φ m l) z := by
    intro m l
    have e1 : curv A (ex m) (ex l) =ᶠ[𝓝 z] Φ m l := by
      refine eventuallyEq_of_mem (hopen.mem_nhds hz) fun y hy => ?_
      have e2 : ∀ k : Fin 2, (fun w => A w (ex k)) = a k := fun _ => rfl
      simp only [curv, e2, hΦ, sderiv_eq (sa _) _ y hy]
    rw [e1.fderiv_eq, sderiv_eq (sΦ m l) m z hz]
  have h2 : curv A es (ex k) z = fderiv ℝ (a k) z es - sderiv k α z := by
    have e2 : (fun y => A y (ex k)) = a k := rfl
    have e3 : (fun y => A y es) = α := rfl
    rw [curv, e2, e3, sderiv_eq sα k _ hz]
  rw [h2] at h1
  simp only [hcur, hF, Fin.sum_univ_two] at h1
  simp only [ampereRhs]
  linear_combination h1

/-- The Schrödinger equation: `∂_t φ = schrodingerRhs` on the open slab. -/
private theorem fderiv_scalar_eq (hT : 0 < T) (h : IsSmoothSolution lam T A φ X)
    {z : HPlane} (hz : z ∈ slab T) :
    fderiv ℝ φ z es =
      schrodingerRhs lam (fun k w => A w (ex k)) (fun w => A w es) φ z := by
  set a : Pot := fun k z => A z (ex k) with ha
  set α : HPlane → ℝ := fun z => A z es with hαdef
  have sa : ∀ k, Smooth T (a k) := fun k => h.smooth_A.clm_apply (contDiffOn_const (c := ex k))
  have sW := smooth_covW hT sa h.smooth_φ
  have hopen := isOpen_slab_path T
  have h1 := (h.eq z hz).schrodinger
  have hcov : ∀ l : Fin 2, covD A (ex l) (covD A (ex l) φ) z =
      sderiv l (covW a φ [l]) z - Complex.I * ((a l z : ℂ) * covW a φ [l] z) := by
    intro l
    have e1 : covD A (ex l) φ =ᶠ[𝓝 z] covW a φ [l] :=
      eventuallyEq_of_mem (hopen.mem_nhds hz) fun y hy => covD_covW hT sa h.smooth_φ [] l hy
    have e2 : covD A (ex l) (covD A (ex l) φ) z = covD A (ex l) (covW a φ [l]) z := by
      change fderiv ℝ (covD A (ex l) φ) z (ex l) -
          Complex.I * (a l z : ℂ) * covD A (ex l) φ z =
        fderiv ℝ (covW a φ [l]) z (ex l) - Complex.I * (a l z : ℂ) * covW a φ [l] z
      rw [e1.fderiv_eq, e1.eq_of_nhds]
    rw [e2, sderiv_eq (sW [l]) l z hz, ← mul_assoc]
    rfl
  have hpot : lam / 2 * (1 - ‖φ z‖ ^ 2) = lam * chargeField φ z := by
    simp only [chargeField]
    ring
  have ht : covD A es φ z = fderiv ℝ φ z es - Complex.I * (α z : ℂ) * φ z := rfl
  rw [ht, hpot] at h1
  simp only [covLap, Fin.sum_univ_two, hcov] at h1
  simp only [schrodingerRhs]
  linear_combination (-Complex.I) * h1 +
    (fderiv ℝ φ z es - Complex.I * (α z : ℂ) * φ z) * Complex.I_mul_I

/-! ### Time derivatives, one order at a time -/

/-- If `a` and `φ` are controlled to time order `m` and `D_j φ` too, then so is Ampère's right
hand side. -/
private theorem good_ampereRhs (hT : 0 < T) {m : ℕ} {a : Pot} {α : HPlane → ℝ}
    (hα : HinfPath T α) (hda : ∀ j k, HinfPath T (sderiv j (a k)))
    (cΦm : Conv T m fun _ : ℕ => φ) (gW : ∀ l, Good T m fun _ : ℕ => covW a φ [l])
    (k : Fin 2) : Good T m fun _ : ℕ => ampereRhs a α φ k := by
  have gP : ∀ l, Good T m fun _ : ℕ => fun z => (conj (φ z) * covW a φ [l] z).im := fun l =>
    (Good.clm hT (Good.bilin' hT (ContinuousLinearMap.mul ℝ ℂ)
      (Conv.clm hT cΦm Complex.conjCLE.toContinuousLinearMap) (gW l))
      Complex.imCLM).congr fun _ _ _ => rfl
  have gF : ∀ j l i, Good T m fun _ : ℕ =>
      sderiv j fun w => sderiv i (a l) w - sderiv l (a i) w := fun j l i =>
    Good.sderiv hT (good_const hT m ((hda i l).sub (hda l i))) j
  have t := fun l => Good.clm hT (Good.add hT (gP l) (Good.add hT (gF 0 l 0) (gF 1 l 1)))
    (eps k l • ContinuousLinearMap.id ℝ ℝ)
  exact (Good.add hT (Good.clm hT (Good.add hT (t 0) (t 1))
    (-ContinuousLinearMap.id ℝ ℝ)) (Good.sderiv hT (good_const hT m hα) k)).congr
    fun _ _ _ => rfl

/-- If `a`, `φ` and `D_j φ` are controlled to time order `m`, then so is the right hand side of
the Schrödinger equation. -/
private theorem good_schrodingerRhs (hT : 0 < T) {m : ℕ} {a : Pot} {α : HPlane → ℝ}
    (hα : HinfPath T α) (hρ : HinfPath T (chargeField φ))
    (cAm : ∀ k, Conv T m fun _ : ℕ => a k) (cΦm : Conv T m fun _ : ℕ => φ)
    (gW : ∀ l, Good T m fun _ : ℕ => covW a φ [l]) :
    Good T m fun _ : ℕ => schrodingerRhs lam a α φ := by
  set mR : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hmR
  set mI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I with hmI
  have gL : ∀ l : Fin 2, Good T m fun _ : ℕ => fun z =>
      sderiv l (covW a φ [l]) z - Complex.I * ((a l z : ℂ) * covW a φ [l] z) := by
    intro l
    refine (Good.sub hT (Good.sderiv hT (gW l) l)
      (Good.clm hT (Good.bilin' hT mR (cAm l) (gW l)) mI)).congr fun _ z _ => ?_
    simp only [hmR, hmI, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
      Complex.real_smul]
  have gρ : Good T m fun _ : ℕ => chargeField φ := good_const hT m hρ
  have t1 := Good.bilin hT mR (Good.clm hT gρ (lam • ContinuousLinearMap.id ℝ ℝ)) cΦm
  have t2 := Good.bilin hT mR (good_const hT m hα) cΦm
  refine (Good.clm hT (Good.add hT (Good.add hT (gL 0) (gL 1)) (Good.add hT t1 t2))
    mI).congr fun _ z _ => ?_
  simp only [schrodingerRhs, hmR, hmI, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.mul_apply', Complex.real_smul, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]

/-- If `v = A_x - A_x(0)` and `u = φ - φ(0)` are controlled to time order `m`, then so are `A_x`,
`φ` and `D_j φ`. -/
private theorem good_fields (hT : 0 < T) {m : ℕ} {a : Pot} (sφ : Smooth T φ)
    (cbA : ∀ k, CbPath T fun z : HPlane => a k (0, z.2))
    (cbΦ : CbPath T fun z : HPlane => φ (0, z.2))
    (hD0i : ∀ j, Hinf fun x => covW a φ [j] (0, x))
    (gv : ∀ k, Good T m fun _ : ℕ => fun z => a k z - a k (0, z.2))
    (gu : Good T m fun _ : ℕ => fun z => φ z - φ (0, z.2)) :
    (∀ k, Conv T m fun _ : ℕ => a k) ∧ (Conv T m fun _ : ℕ => φ) ∧
      ∀ l, Good T m fun _ : ℕ => covW a φ [l] := by
  set mR : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hmR
  set mI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I with hmI
  have cAm : ∀ k, Conv T m fun _ : ℕ => a k := fun k =>
    (Conv.add hT (conv_const hT m (cbA k)) (gv k).conv).congr fun _ z _ => by
      change a k z = a k (0, z.2) + (a k z - a k (0, z.2))
      ring
  have cΦm : Conv T m fun _ : ℕ => φ :=
    (Conv.add hT (conv_const hT m cbΦ) gu.conv).congr fun _ z _ => by
      change φ z = φ (0, z.2) + (φ z - φ (0, z.2))
      ring
  refine ⟨cAm, cΦm, fun l => ?_⟩
  have t1 : Good T m fun (_ : ℕ) (z : HPlane) => covW a φ [l] (0, z.2) :=
    good_const hT m (hinfPath_space (hD0i l))
  have t2 := Good.sderiv hT gu l
  have t3 := Good.clm hT (Good.bilin' hT mR (cAm l) gu) mI
  have t4 := Good.clm hT (Good.bilin hT mR (gv l) (conv_const hT m cbΦ)) mI
  refine (Good.sub hT (Good.sub hT (Good.add hT t1 t2) t3) t4).congr fun _ z hz => ?_
  rw [covW_single_eq sφ cbΦ.1 l hz]
  simp only [hmR, hmI, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
    Complex.real_smul]

/-- All time derivatives of `v = A_x - A_x(0)` and `u = φ - φ(0)` are controlled, one order at a
time: the equations express `∂_t v` and `∂_t u` through `v`, `u` and their space derivatives. -/
private theorem good_sub_initial (hT : 0 < T) (h : IsSmoothSolution lam T A φ X)
    (cbA : ∀ k, CbPath T fun z : HPlane => A (0, z.2) (ex k))
    (cbΦ : CbPath T fun z : HPlane => φ (0, z.2))
    (hD0i : ∀ j, Hinf fun x => covW (fun k z => A z (ex k)) φ [j] (0, x))
    (vn : ∀ n k, SpaceBound T n fun z => A z (ex k) - A (0, z.2) (ex k))
    (un : ∀ n, SpaceBound T n fun z => φ z - φ (0, z.2)) :
    ∀ m, (∀ k, Good T m fun _ : ℕ => fun z => A z (ex k) - A (0, z.2) (ex k)) ∧
      Good T m fun _ : ℕ => fun z => φ z - φ (0, z.2) := by
  set a : Pot := fun k z => A z (ex k) with ha
  set α : HPlane → ℝ := fun z => A z es with hαdef
  have sa : ∀ k, Smooth T (a k) := fun k => h.smooth_A.clm_apply (contDiffOn_const (c := ex k))
  have sφ : Smooth T φ := h.smooth_φ
  have hα : HinfPath T α :=
    ⟨h.smooth_A.clm_apply (contDiffOn_const (c := es)), h.potential_t⟩
  have hρ := h.hinfPath_chargeField hT
  have sv : ∀ k, Smooth T fun z => a k z - a k (0, z.2) := fun k => (sa k).sub (cbA k).1
  have su : Smooth T fun z => φ z - φ (0, z.2) := sφ.sub cbΦ.1
  have eqv : ∀ k, ∀ z ∈ slab T,
      tderiv T (fun w => a k w - a k (0, w.2)) z = ampereRhs a α φ k z := by
    intro k z hz
    have sa0 : ContDiff ℝ ∞ fun x => a k (0, x) :=
      contDiff_slice_closed (sa k) ⟨le_rfl, hT.le⟩
    rw [tderiv_eq (sv k) _ hz, fderiv_sub_space_es (sa k) sa0 hz]
    exact fderiv_potential_eq hT h k hz
  have equ : ∀ z ∈ slab T,
      tderiv T (fun w => φ w - φ (0, w.2)) z = schrodingerRhs lam a α φ z := by
    intro z hz
    have sφ0 : ContDiff ℝ ∞ fun x => φ (0, x) := contDiff_slice_closed sφ ⟨le_rfl, hT.le⟩
    rw [tderiv_eq su _ hz, fderiv_sub_space_es sφ sφ0 hz]
    exact fderiv_scalar_eq hT h hz
  intro m
  have gv0 : ∀ k, Good T 0 fun _ : ℕ => fun z => a k z - a k (0, z.2) := fun k =>
    good_zero (conv0_of_spaceBound_real hT fun n => vn n k) fun n => vn n k
  have gu0 : Good T 0 fun _ : ℕ => fun z => φ z - φ (0, z.2) :=
    good_zero (conv0_of_spaceBound_complex hT un) un
  induction m with
  | zero => exact ⟨gv0, gu0⟩
  | succ m ih =>
    obtain ⟨cAm, cΦm, gW⟩ := good_fields hT sφ cbA cbΦ hD0i ih.1 ih.2
    have gRv : ∀ k, Good T m fun _ : ℕ => ampereRhs a α φ k :=
      good_ampereRhs hT hα (h.hinfPath_potential_sderiv hT) cΦm gW
    have gRu : Good T m fun _ : ℕ => schrodingerRhs lam a α φ :=
      good_schrodingerRhs hT hα hρ cAm cΦm gW
    refine ⟨fun k => Good.succ (gv0 k) ((gRv k).congr fun _ => ?_),
      Good.succ gu0 (gRu.congr fun _ => ?_)⟩
    · exact AffineBounds.eqOn_closed hT (smooth_tderiv hT (sv k)).continuousOn
        ((gRv k).smooth 0).continuousOn (eqv k)
    · exact AffineBounds.eqOn_closed hT (smooth_tderiv hT su).continuousOn
        (gRu.smooth 0).continuousOn equ

/-! ### The result -/

/-- For a smooth solution of (CSS), in any gauge, whose potential `A_x(0)` is bounded with all its
derivatives: `A_x - A_x(0)` and `φ - φ(0)` are in `C^∞([0, T]; H^∞)`, `φ(0)` is bounded with all
its derivatives, and the covariant derivatives `D_j φ` are in `C^∞([0, T]; H^∞)`. -/
theorem IsSmoothSolution.hinfPath_sub_initial (hT : 0 < T) (h : IsSmoothSolution lam T A φ X)
    (cbA : ∀ k, CbPath T fun z : HPlane => A (0, z.2) (ex k)) :
    (∀ k, HinfPath T fun z => A z (ex k) - A (0, z.2) (ex k)) ∧
      (HinfPath T fun z => φ z - φ (0, z.2)) ∧
      (CbPath T fun z : HPlane => φ (0, z.2)) ∧
      ∀ j, HinfPath T (covW (fun k z => A z (ex k)) φ [j]) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  set a : Pot := fun k z => A z (ex k) with ha
  have sa : ∀ k, Smooth T (a k) := fun k => h.smooth_A.clm_apply (contDiffOn_const (c := ex k))
  have sφ : Smooth T φ := h.smooth_φ
  have sa0 : ∀ k, ContDiff ℝ ∞ fun x => a k (0, x) := fun k => contDiff_slice_closed (sa k) h0
  have ha0b : ∀ k, BddD fun x => a k (0, x) := by
    intro k J
    obtain ⟨M, hM⟩ := cbPath_bdd hT (cbPath_iterSD hT (cbA k) J)
    refine ⟨M, fun x => ?_⟩
    rw [congrFun (iterD_slice_eq_iterSD J (fun z : HPlane => a k (0, z.2)) 0) x]
    exact hM (0, x) ⟨h0, mem_univ x⟩
  -- Step 1: `L²` bounds of the differences, by integrating the time derivatives
  obtain ⟨M, hMa, hMφ⟩ := exists_tderiv_bounds hT h
  have v00 : ∀ k, SpaceBound T 0 fun z => a k z - a k (0, z.2) := fun k =>
    spaceBound_zero_sub_initial hT (sa k) M (hMa k)
  have u00 : SpaceBound T 0 fun z => φ z - φ (0, z.2) :=
    spaceBound_zero_sub_initial hT sφ M hMφ
  -- Step 2: spatial derivatives of the potential
  have vn := spaceBound_potential_sub hT h cbA v00
  have cA : ∀ k, Conv0 T fun _ : ℕ => a k := fun k =>
    ((conv_const hT 0 (cbA k) : Conv0 T _).add hT
      (conv0_of_spaceBound_real hT fun n => vn n k)).congr fun _ z _ => by
      change a k z = a k (0, z.2) + (a k z - a k (0, z.2))
      ring
  -- Step 3: covariant derivatives of the scalar field, and the data at `t = 0`
  have Wn := spaceBound_covW hT h cA
  have hD0i : ∀ j, Hinf fun x => covW a φ [j] (0, x) := by
    intro j
    refine ⟨contDiff_slice_closed (smooth_covW hT sa sφ [j]) h0, fun J => ?_⟩
    obtain ⟨N, hN⟩ := (Wn J.length [j] (List.cons_ne_nil _ _)).bound J le_rfl
    rw [iterD_slice_eq_iterSD J (covW a φ [j]) 0]
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hN 0 h0).trans_lt ENNReal.coe_lt_top)
  have cbΦ := cbPath_initial_scalar hT sφ sa0 ha0b hD0i (h.exists_norm_scalar_le hT)
  -- Step 4: spatial derivatives of the scalar field
  have un := spaceBound_scalar_sub hT sφ cbΦ vn cA Wn hD0i u00
  -- Step 5: time derivatives, from the equations
  have gall := good_sub_initial hT h cbA cbΦ hD0i vn un
  have hvp : ∀ k, HinfPath T fun z => a k z - a k (0, z.2) := fun k =>
    hinfPath_of_good hT fun m => (gall m).1 k
  have hup : HinfPath T fun z => φ z - φ (0, z.2) := hinfPath_of_good hT fun m => (gall m).2
  refine ⟨hvp, hup, cbΦ, fun j => ?_⟩
  -- Step 6: the covariant derivatives `D_j φ`
  set mR : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hmR
  set mI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I with hmI
  have cbAx : CbPath T (a j) := by
    have e1 : a j = fun z => (a j z - a j (0, z.2)) + a j (0, z.2) := by
      funext z; ring
    rw [e1]
    exact ((hvp j).cb hT).add (cbA j)
  have t1 := hinfPath_space (T := T) (hD0i j)
  have t2 := hup.sderiv hT j
  have t3 := (CbPath.bilin_hinf mR cbAx hup).clm mI
  have t4 := (CbPath.bilin_hinf mR.flip cbΦ (hvp j)).clm mI
  refine (((t1.add t2).sub t3).sub t4).congr fun z hz => ?_
  rw [covW_single_eq sφ cbΦ.1 j hz]
  simp only [hmR, hmI, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.mul_apply', Complex.real_smul]

end Magnetic
