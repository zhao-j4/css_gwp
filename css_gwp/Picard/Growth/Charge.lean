module

public import css_gwp.Picard.Growth.Basic
public import css_gwp.Picard.Fields.Step
import css_gwp.Picard.Commutator
import css_gwp.Picard.Algebra
import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Growth of the `L²` norm of the charge density (Appendix C)

`d/dt ‖ρ(ψ)‖² = -2 ⟨∇ρ(ψ), J(ψ)⟩ ≤ 2 ‖ψ‖_∞² ‖𝐃ψ‖²`, from the transport equation of the iterate.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace Growth

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- The `L²` norm of `ρ(ψ)` of an iteration step grows at most by `∫ 2 M² ∑_j ‖𝐃_j ψ‖²`. -/
theorem charge_growth (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T) (M : ℝ≥0)
    {Q : ℝ → ℝ} (hQc : Continuous Q)
    (hsup : ∀ r ∈ Ioo 0 T, eLpNorm (sl ψ r) ⊤ volume ≤ M)
    (hQ : ∀ r ∈ Ioo 0 T, 2 * (M : ℝ) ^ 2 * ∑ j : Fin 2,
      l2N (iterCovD (conn ((Magnetic.hat adf acf).at r)) e [j] (sl ψ r)) ^ 2 ≤ Q r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    rn ψ t ^ 2 ≤ rn ψ 0 ^ 2 + ∫ r in (0 : ℝ)..t, Q r := by
  set b := Magnetic.hat adf acf with hb
  have hp : IsAffinePath T X₀ b ψ := h.path_hat
  have hfields := IsAffinePath.fields hT h.back hp
  set f : HPlane → ℂ := fun z => (chargeField ψ z : ℂ) with hf
  have hfp : HinfPath T f := hfields.2.2.1.clm Complex.ofRealCLM
  have hsq : ∀ s ∈ Icc 0 T, rn ψ s ^ 2 = ∫ x : Plane, ‖f (s, x)‖ ^ 2 := by
    intro s hs
    have hm : MemLp (fun x : Plane => f (s, x)) 2 volume := (hfp.slice hT s hs).2 []
    rw [integral_norm_sq_eq_l2N hm]
    congr 1
    unfold rn l2N
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (memLp_rho hT h.back hp hs).aestronglyMeasurable hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_))
    exact (Complex.norm_real _).symm
  have hcont : ContinuousOn (fun s => rn ψ s ^ 2) (Icc 0 t) :=
    ((continuousOn_rn hT h.back hp).pow 2).mono (Icc_subset_Icc_right ht.2)
  set D : ℝ → ℝ := fun r => 2 * ∫ x : Plane, (conj (f (r, x)) * fderiv ℝ f (r, x) es).re with hD
  have hder : ∀ r ∈ Ioo 0 t, HasDerivAt (fun s => rn ψ s ^ 2) (D r) r := by
    intro r hr
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
    refine (hfp.hasDerivAt_sq hT r hrT).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hrT] with s hs
    exact hsq s (Ioo_subset_Icc_self hs)
  have hDQ : ∀ r ∈ Ioo 0 t, D r + 0 ≤ Q r := by
    intro r hr
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hrI : r ∈ Icc 0 T := Ioo_subset_Icc_self hrT
    rw [add_zero]
    refine le_trans ?_ (hQ r hrT)
    set A : Fin 2 → Plane → ℝ := b.at r with hA
    set p : Plane → ℂ := sl ψ r with hpdef
    have hz : ∀ x : Plane, ((r, x) : HPlane) ∈ slab T := fun x => ⟨hrT, mem_univ x⟩
    have hΩ := isOpen_slab_picard T
    have hψ : ContDiffOn ℝ ∞ ψ (slab T) := h.contDiffOn_new
    have hbs : ∀ k, ContDiffOn ℝ ∞ (b k) (slab T) := h.contDiffOn_hat
    have hAs : ∀ k, ContDiff ℝ ∞ (A k) := fun k => contDiff_slice (hbs k) hrT
    have hps : ContDiff ℝ ∞ p := contDiff_slice hψ hrT
    have hcA : ContDiff ℝ ∞ (conn A) := contDiff_conn_of hAs
    set Dp : Fin 2 → Plane → ℂ := fun j => iterCovD (conn A) e [j] p with hDp
    have hDps : ∀ j, ContDiff ℝ ∞ (Dp j) := fun j => contDiff_iterCovD_conn hAs hps [j]
    have hconn : ∀ (x : Plane) (j : Fin 2), conn A x (e j) = A j x := by
      intro x j
      simp only [conn, e, Fin.sum_univ_two]
      fin_cases j <;> simp
    have hDpx : ∀ j x, Dp j x = fderiv ℝ p x (e j) - Complex.I * (A j x : ℂ) * p x := by
      intro j x
      simp only [hDp, iterCovD_cons, iterCovD_nil, covD, hconn]
    set ρ : Plane → ℝ := fun x => (1 - ‖p x‖ ^ 2) / 2 with hρ
    set J : Fin 2 → Plane → ℝ := fun j x => (conj (p x) * Dp j x).im with hJ
    have hρs : ContDiff ℝ ∞ ρ := (contDiff_const.sub ((contDiff_norm_sq ℝ).comp hps)).div_const _
    have hJs : ∀ j, ContDiff ℝ ∞ (J j) := fun j =>
      Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hps).mul (hDps j))
    -- bounds
    have hpM : ∀ x, ‖p x‖ ≤ M := by
      have hae : ∀ᵐ x : Plane, ‖p x‖ ≤ M := by
        filter_upwards [eNorm_ae_le_eLpNormEssSup p volume] with x hx
        have hx' : ‖p x‖ₑ ≤ M := hx.trans (by
          rw [← eLpNorm_exponent_top hps.continuous.aestronglyMeasurable]
          exact hsup r hrT)
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hx'
        exact (ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).1 hx'
      intro x
      have hclosed : IsClosed {x : Plane | ‖p x‖ ≤ M} :=
        isClosed_le hps.continuous.norm continuous_const
      exact hclosed.closure_subset ((Measure.dense_of_ae hae) x)
    have hcb := hfields.2.1
    obtain ⟨K0, hK0⟩ := hcb.2 []
    obtain ⟨K1, hK1⟩ := hcb.2 [some 0]
    obtain ⟨K2, hK2⟩ := hcb.2 [some 1]
    have hdpj : ∀ j : Fin 2, ∃ K : ℝ, ∀ x, ‖fderiv ℝ p x (e j)‖ ≤ K := by
      intro j
      have hs : ∀ x, fderiv ℝ p x (e j) = fderiv ℝ ψ (r, x) (ex j) := fun x =>
        fderiv_slice_slab hψ hrT x j
      fin_cases j
      · exact ⟨K1, fun x => by rw [hs]; exact hK1 _ (hz x)⟩
      · exact ⟨K2, fun x => by rw [hs]; exact hK2 _ (hz x)⟩
    have hAbd : ∀ j : Fin 2, ∃ K : ℝ, ∀ x, ‖Complex.I * (A j x : ℂ)‖ ≤ K := by
      intro j
      obtain ⟨K, hK⟩ := (hfields.1 j).2 []
      refine ⟨K, fun x => ?_⟩
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact hK _ (hz x)
    -- integrability
    have hDp2 : ∀ j, MemLp (Dp j) 2 volume := fun j =>
      memLp_jet hT h.back hp (List.cons_ne_nil j []) hrI
    have hρ2 : MemLp ρ 2 volume := memLp_rho hT h.back hp hrI
    have hJ2 : ∀ j, MemLp (J j) 2 volume := fun j => by
      refine (hDp2 j).of_le_mul (c := M) (hJs j).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hpM x) (norm_nonneg _)
    have hdρ : ∀ j x, fderiv ℝ ρ x (e j) = -(conj (p x) * Dp j x).re := by
      intro j x
      have hd : HasFDerivAt p (fderiv ℝ p x) x :=
        (hps.differentiable (by simp) x).hasFDerivAt
      have h1 : HasFDerivAt ρ
          ((1 / 2 : ℝ) • -((2 : ℕ) • (innerSL ℝ (p x)).comp (fderiv ℝ p x))) x := by
        have h2 := ((hd.norm_sq).const_sub 1).const_smul (1 / 2 : ℝ)
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp only [hρ, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1.fderiv, hDpx]
      simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Complex.inner, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Complex.mul_re,
        Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hρd2 : ∀ j, MemLp (fun x => fderiv ℝ ρ x (e j)) 2 volume := fun j => by
      refine (hDp2 j).of_le_mul (c := M)
        (((hρs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
          ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [hdρ, norm_neg, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hpM x) (norm_nonneg _)
    have hJd2 : ∀ j, MemLp (fun x => fderiv ℝ (J j) x (e j)) 2 volume := by
      intro j
      set E : Plane → ℂ := iterCovD (conn A) e [j, j] p with hE
      have hE2 : MemLp E 2 volume := memLp_jet hT h.back hp (List.cons_ne_nil j [j]) hrI
      have hEx : ∀ x, fderiv ℝ (Dp j) x (e j) = E x + Complex.I * (A j x : ℂ) * Dp j x := by
        intro x
        have : E x = fderiv ℝ (Dp j) x (e j) - Complex.I * (A j x : ℂ) * Dp j x := by
          rw [hE, iterCovD_cons, covD, hconn]
        rw [this, sub_add_cancel]
      obtain ⟨Kp, hKp⟩ := hdpj j
      obtain ⟨KA, hKA⟩ := hAbd j
      have hbound : MemLp (fun x => (Kp + M * KA) * ‖Dp j x‖ + M * ‖E x‖) 2 volume :=
        ((hDp2 j).norm.const_mul _).add (hE2.norm.const_mul _)
      refine hbound.of_le
        (((hJs j).fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const).continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have hd1 : HasFDerivAt (fun y => conj (p y))
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ p x)) x :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
          (hps.differentiable (by simp) x).hasFDerivAt
      have hd2 := ((hd1.mul ((hDps j).differentiable (by simp) x).hasFDerivAt))
      have hd3 : HasFDerivAt (J j) (Complex.imCLM.comp (conj (p x) • fderiv ℝ (Dp j) x +
          Dp j x • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ p x))) x :=
        Complex.imCLM.hasFDerivAt.comp x hd2
      have hval : fderiv ℝ (J j) x (e j) = (conj (p x) * fderiv ℝ (Dp j) x (e j) +
          Dp j x * conj (fderiv ℝ p x (e j))).im := by
        rw [hd3.fderiv]
        rfl
      have hKp0 : 0 ≤ Kp := (norm_nonneg _).trans (hKp x)
      have hKA0 : 0 ≤ KA := (norm_nonneg _).trans (hKA x)
      have hrhs : 0 ≤ (Kp + M * KA) * ‖Dp j x‖ + M * ‖E x‖ :=
        add_nonneg (mul_nonneg (add_nonneg hKp0 (mul_nonneg M.coe_nonneg hKA0)) (norm_nonneg _))
          (mul_nonneg M.coe_nonneg (norm_nonneg _))
      rw [hval, Real.norm_eq_abs, Real.norm_of_nonneg hrhs]
      refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hEx]
      have h1 : ‖E x + Complex.I * (A j x : ℂ) * Dp j x‖ ≤ ‖E x‖ + KA * ‖Dp j x‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hKA x) (norm_nonneg _)
      calc ‖p x‖ * ‖E x + Complex.I * (A j x : ℂ) * Dp j x‖ + ‖Dp j x‖ * ‖fderiv ℝ p x (e j)‖
          ≤ M * (‖E x‖ + KA * ‖Dp j x‖) + ‖Dp j x‖ * Kp :=
            add_le_add (mul_le_mul (hpM x) h1 (norm_nonneg _) M.coe_nonneg)
              (mul_le_mul_of_nonneg_left (hKp x) (norm_nonneg _))
        _ = (Kp + M * KA) * ‖Dp j x‖ + M * ‖E x‖ := by ring
    -- the transport equation on the slice
    have htr : ∀ x, fderiv ℝ (chargeField ψ) (r, x) es = ∑ j, fderiv ℝ (J j) x (e j) := by
      intro x
      rw [iterate_charge_transport h (r, x) (hz x)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcur : ContDiffOn ℝ ∞ (current (spConn b) ψ (ex j)) (slab T) :=
        Complex.imCLM.contDiff.comp_contDiffOn ((Complex.conjCLE.contDiff.comp_contDiffOn
          hψ).mul (contDiffOn_covD hΩ (contDiffOn_spConn (n := ∞) hbs) hψ (ex j)))
      rw [← fderiv_slice_slab hcur hrT x j]
      have e1 : (fun y : Plane => current (spConn b) ψ (ex j) (r, y)) = J j := by
        funext y
        have hjet : iterCovD (spConn b) ex [j] ψ (r, y) = Dp j y := by
          have := iterCovD_slice (contDiffOn_spConn (n := ∞) hbs) hψ hrT [j] y
          refine this.trans ?_
          have hs : sliceA (spConn b) r = conn A := by
            funext w
            refine ContinuousLinearMap.ext fun v => ?_
            simp only [sliceA_apply, spConn, conn, sum_apply, smul_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hA, Pot.at]
          rw [hs]
          rfl
        simp only [current, hJ]
        rw [iterCovD_cons, iterCovD_nil] at hjet
        rw [hjet]
        rfl
      rw [e1]
    have hDval : D r = 2 * ∫ x : Plane, ρ x * ∑ j, fderiv ℝ (J j) x (e j) := by
      simp only [hD]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hcd : DifferentiableAt ℝ (chargeField ψ) (r, x) :=
        (((contDiffOn_const.sub ((contDiff_norm_sq ℝ).comp_contDiffOn hψ)).div_const 2).contDiffAt
          (hΩ.mem_nhds (hz x))).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have h1 : fderiv ℝ f (r, x) es = ((fderiv ℝ (chargeField ψ) (r, x) es : ℝ) : ℂ) := by
        have : HasFDerivAt f (Complex.ofRealCLM.comp (fderiv ℝ (chargeField ψ) (r, x))) (r, x) :=
          Complex.ofRealCLM.hasFDerivAt.comp ((r, x) : HPlane) hcd.hasFDerivAt
        rw [this.fderiv]
        rfl
      have h2 : f (r, x) = (ρ x : ℂ) := rfl
      simp only [h1, h2, htr, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.ofReal_re]
    have hint : ∀ j, Integrable (fun x => ρ x * fderiv ℝ (J j) x (e j)) volume := fun j =>
      hρ2.integrable_mul (hJd2 j)
    have hibp : ∫ x : Plane, ρ x * ∑ j, fderiv ℝ (J j) x (e j) =
        ∑ j, ∫ x : Plane, -(fderiv ℝ ρ x (e j) * J j x) := by
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ => hint j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_neg]
      exact integral_mul_fderiv_e j (hρs.differentiable (by simp))
        ((hJs j).differentiable (by simp)) hρ2 (hJ2 j) (hρd2 j) (hJd2 j)
    have hle : ∀ j, ∫ x : Plane, -(fderiv ℝ ρ x (e j) * J j x) ≤
        (M : ℝ) ^ 2 * l2N (Dp j) ^ 2 := by
      intro j
      rw [← integral_norm_sq_eq_l2N (hDp2 j), ← integral_const_mul]
      refine integral_mono ((hρd2 j).integrable_mul (hJ2 j)).neg
        (((hDp2 j).integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
      simp only [hdρ, neg_mul, neg_neg, hJ]
      have h1 : ‖conj (p x) * Dp j x‖ ≤ M * ‖Dp j x‖ := by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hpM x) (norm_nonneg _)
      calc (conj (p x) * Dp j x).re * (conj (p x) * Dp j x).im
          ≤ |(conj (p x) * Dp j x).re| * |(conj (p x) * Dp j x).im| := by
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ (M * ‖Dp j x‖) * (M * ‖Dp j x‖) :=
            mul_le_mul ((Complex.abs_re_le_norm _).trans h1) ((Complex.abs_im_le_norm _).trans h1)
              (abs_nonneg _) (mul_nonneg M.coe_nonneg (norm_nonneg _))
        _ = (M : ℝ) ^ 2 * ‖Dp j x‖ ^ 2 := by ring
    rw [hDval, hibp, mul_assoc, Finset.mul_sum (a := (M : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hle j) zero_le_two
  have hmain := energy_dissipation_le (t := t) ht.1 hcont
    (continuousOn_const (c := (0 : ℝ))) hQc.continuousOn hder hDQ
  simpa using hmain

end Growth

end Magnetic
