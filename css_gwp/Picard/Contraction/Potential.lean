module

public import css_gwp.Picard.Contraction.Basic
public import css_gwp.Picard.Energy
public import css_gwp.Picard.PathHelmholtz
import css_gwp.Picard.Fields.Calc
import css_gwp.Caloric.DivCurl
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# The difference of two magnetic potentials

The estimates for `w = Â - B̂`, where `Â` and `B̂` are the potentials of the iterates of `(a, φ)`
with data `(aI, φI)` and of `(b, χ)` with data `(bI, χI)` (Lemma C.10 of the paper).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

/-! ### General facts -/

/-- `‖f‖₄ ≤ C (‖f‖₂ + ‖∇f‖₂)` for `f ∈ H^∞`. -/
theorem l4_hinf : ∃ C : ℝ≥0, ∀ f : Plane → ℝ, Hinf f →
    MemLp f 4 volume ∧ eLpNorm f 4 volume ≤
      C * (eLpNorm f 2 volume + ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume) := by
  obtain ⟨C, hC⟩ := eLpNorm_four_le_of_weak
  refine ⟨C, fun f hf => ?_⟩
  exact hC f (fun j x => fderiv ℝ f x (e j)) (hf.2 []) (fun j => hf.2 [j]) fun j =>
    hasWeakDeriv_of_contDiffOn isOpen_univ (hf.1.of_le (by simp)).contDiffOn (e j)

/-- The norm of a slice of a measurable function depends measurably on time. -/
theorem measurable_slice_norm {g : HPlane → ℝ} (hg : Measurable g) :
    Measurable fun r : ℝ => eLpNorm (fun x : Plane => g (r, x)) 2 volume := by
  have h : (fun r : ℝ => eLpNorm (fun x : Plane => g (r, x)) 2 volume) =
      fun r => (∫⁻ x : Plane, ‖g (r, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    funext r
    have hm : AEStronglyMeasurable (fun x : Plane => g (r, x)) volume :=
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
      ENNReal.toReal_ofNat]
  rw [h]
  exact (Measurable.lintegral_prod_right'
    (f := fun z : HPlane => ‖g z‖ₑ ^ (2 : ℝ)) (hg.eNorm.pow_const _)).pow_const _

/-- `∫₀^T f ≤ A` if `T ≤ 1` and `∫₀^T f² ≤ 4 A²`. -/
theorem lintegral_le_of_sq {f : ℝ → ℝ≥0∞} {T : ℝ} (hT1 : T ≤ 1) (hf : Measurable f)
    {A : ℝ≥0∞} (h : ∫⁻ r in Ioo 0 T, f r ^ 2 ≤ 4 * A ^ 2) :
    ∫⁻ r in Ioo 0 T, f r ≤ 2 * A := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) T))
    (p := 2) (q := 2) Real.HolderConjugate.two_two hf.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at hH
  have h1 : (∫⁻ r in Ioo 0 T, f r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * A := by
    have e1 : (2 * A) = ((2 * A) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    rw [e1]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    simp only [ENNReal.rpow_two]
    refine h.trans_eq ?_
    ring
  have h2 : ENNReal.ofReal T ^ (1 / 2 : ℝ) ≤ 1 :=
    ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 hT1) (by norm_num)
  exact hH.trans ((mul_le_mul' h1 h2).trans_eq (mul_one _))

/-- The bounds for the Gauss tension field of the data. -/
theorem gauss_bnd {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {E : ℝ}
    (h : covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E) (n : ℕ) (hn : n ≤ 3)
    (_hI : IsAffineDatum X₀ aI φI) :
    gradNorm n 2 (gaussI aI φI) ≤ ENNReal.ofReal (max 1 E) := by
  refine le_of_sq_le (le_max_left _ _)
    (le_trans ?_ (h.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))))
  unfold covEnergy
  refine le_add_right (le_add_left ?_)
  exact Finset.single_le_sum (f := fun n =>
    gradNorm n 2 (gaussTension φI (curv (conn aI) (e 0) (e 1))) ^ 2)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

/-! ### Two iterates -/

/-- The standing assumptions on two iterates: the bounds on the previous fields and on the data. -/
structure Pair (lam T M N : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
    (a adf acf : Pot) (φ ψ : HPlane → ℂ) (bI : Fin 2 → Plane → ℝ) (χI : Plane → ℂ)
    (b bdf bcf : Pot) (χ θ : HPlane → ℂ) : Prop where
  pos : 0 < T
  le_one : T ≤ 1
  one_le_M : 1 ≤ M
  one_le_N : 1 ≤ N
  step : IterationStep lam T X₀ aI φI a φ adf acf ψ
  step' : IterationStep lam T X₀ bI χI b χ bdf bcf θ
  prev : SolvesPrev T a φ
  prev' : SolvesPrev T b χ
  bnd : ∀ r ∈ Ioo 0 T, SliceBnd M a φ r
  bnd' : ∀ r ∈ Ioo 0 T, SliceBnd M b χ r
  gauss : ∀ n ≤ 3, gradNorm n 2 (gaussI aI φI) ≤ ENNReal.ofReal N
  gauss' : ∀ n ≤ 3, gradNorm n 2 (gaussI bI χI) ≤ ENNReal.ofReal N
  close : ∑ k, hNorm 2 (fun x => aI k x - bI k x) ≤ 1

/-- The smallness of the data and of the previous iterates. -/
structure Small (T : ℝ) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a : Pot) (φ : HPlane → ℂ)
    (bI : Fin 2 → Plane → ℝ) (χI : Plane → ℂ) (b : Pot) (χ : HPlane → ℂ) (D D₀ : ℝ≥0∞) :
    Prop where
  data : ∑ k, eLpNorm (fun x => aI k x - bI k x) 2 volume +
    hNorm 1 (fun x => gaussI aI φI x - gaussI bI χI x) ≤ D₀
  prev : ∀ r ∈ Ioo 0 T, eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume +
    ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x) -
      covD (spConn b) (ex j) χ (r, x)) 2 volume ≤ D

/-- The difference of the potentials `Â - B̂`. -/
@[expose] def wpot (adf acf bdf bcf : Pot) (j : Fin 2) (z : HPlane) : ℝ :=
  hat adf acf j z - hat bdf bcf j z

/-- The difference of the curl free parts. -/
@[expose] def wcf (acf bcf : Pot) (j : Fin 2) (z : HPlane) : ℝ := acf j z - bcf j z

/-- The difference of the divergence free parts, written so that it is a path. -/
@[expose] def wdf (adf acf bdf bcf : Pot) (j : Fin 2) (z : HPlane) : ℝ :=
  wpot adf acf bdf bcf j z - wcf acf bcf j z

theorem wdf_apply (adf acf bdf bcf : Pot) (j : Fin 2) :
    wdf adf acf bdf bcf j = fun z => adf j z - bdf j z := by
  funext z
  simp only [wdf, wpot, wcf, hat]
  ring

namespace Pair

variable {lam T M N : ℝ} {X₀ : FEConfig} {aI bI : Fin 2 → Plane → ℝ} {φI χI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}
  (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)

include P

theorem M_nonneg : 0 ≤ M := zero_le_one.trans P.one_le_M

theorem N_nonneg : 0 ≤ N := zero_le_one.trans P.one_le_N

theorem path_wpot (j : Fin 2) : HinfPath T (wpot adf acf bdf bcf j) :=
  ((P.step.path_hat.a j).sub (P.step'.path_hat.a j)).congr fun z _ => by
    simp only [wpot]
    ring

theorem path_wcf (j : Fin 2) : HinfPath T (wcf acf bcf j) :=
  (P.step.path_cf j).sub (P.step'.path_cf j)

theorem path_wdf (j : Fin 2) : HinfPath T (wdf adf acf bdf bcf j) :=
  (P.path_wpot j).sub (P.path_wcf j)

theorem hinf_gauss_sub : Hinf fun x => gaussI aI φI x - gaussI bI χI x := by
  have h := P.step.datum.hinf_gaussI P.step.back
  have h' := P.step'.datum.hinf_gaussI P.step'.back
  exact (HinfPath.slice P.pos
    ((hinfPath_space (T := T) h).sub (hinfPath_space h'))) 0 ⟨le_rfl, P.pos.le⟩

/-! #### The fluxes -/

theorem contDiff_flux {r : ℝ} (hr : r ∈ Ioo 0 T) (j : Fin 2) :
    ContDiff ℝ ∞ fun x : Plane => fluxK a φ j (r, x) - fluxK b χ j (r, x) :=
  (P.step.contDiff_fluxK hr j).sub (P.step'.contDiff_fluxK hr j)

/-- The flux of one iterate is bounded in `L²`. -/
theorem flux_le {r : ℝ} (hr : r ∈ Ioo 0 T) (j : Fin 2) :
    eLpNorm (fun x : Plane => fluxK a φ j (r, x)) 2 volume ≤ ENNReal.ofReal (3 * M ^ 2) := by
  have hb := P.bnd r hr
  have hM := P.M_nonneg
  have hc : ∀ k, Continuous fun x : Plane => covD (spConn a) (ex k) φ (r, x) := fun k => by
    have : (fun x : Plane => covD (spConn a) (ex k) φ (r, x)) =
        fun x => fderiv ℝ φ (r, x) (ex k) - Complex.I * (a k (r, x) : ℂ) * φ (r, x) := by
      funext x
      rw [covD, spConn_ex]
    rw [this]
    have hφ := P.step.contDiffOn_old
    refine ((contDiff_slice_slab ((hφ.fderiv_of_isOpen (isOpen_slab_picard T) (m := ∞)
      le_rfl).clm_apply contDiffOn_const) hr).continuous).sub ((continuous_const.mul
        (Complex.continuous_ofReal.comp ?_)).mul (contDiff_slice_slab hφ hr).continuous)
    exact (contDiff_slice_slab (P.step.path.contDiffOn_a P.step.back k) hr).continuous
  set g : Plane → ℝ := fun x => ∑ k, M * ‖covD (spConn a) (ex k) φ (r, x)‖ +
    M * ‖covD (spConn a) (ex j) φ (r, x)‖ with hg
  have hle : ∀ x, ‖fluxK a φ j (r, x)‖ ≤ g x := by
    intro x
    have h1 : ∀ k, ‖conj (φ (r, x)) * covD (spConn a) (ex k) φ (r, x)‖ ≤
        M * ‖covD (spConn a) (ex k) φ (r, x)‖ := fun k => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hb.φ_le x) (norm_nonneg _)
    have h2 : ∀ k, ‖eps j k * current (spConn a) φ (ex k) (r, x)‖ ≤
        M * ‖covD (spConn a) (ex k) φ (r, x)‖ := fun k => by
      have he : ‖eps j k‖ ≤ 1 := by
        unfold eps
        split_ifs <;> simp
      rw [norm_mul]
      refine le_trans (mul_le_mul he ?_ (norm_nonneg _) zero_le_one) (by rw [one_mul])
      exact (Complex.abs_im_le_norm _).trans (h1 k)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h2 k)
    · exact (Complex.abs_re_le_norm _).trans (h1 j)
  have hgc : AEStronglyMeasurable g volume := by
    refine Continuous.aestronglyMeasurable ?_
    exact (continuous_finsetSum _ fun k _ => continuous_const.mul (hc k).norm).add
      (continuous_const.mul (hc j).norm)
  refine (eLpNorm_mono_real (P.step.contDiff_fluxK hr j).continuous.aestronglyMeasurable
    hle).trans ?_
  have hterm : ∀ k, eLpNorm (fun x => M * ‖covD (spConn a) (ex k) φ (r, x)‖) 2 volume ≤
      ENNReal.ofReal (M ^ 2) := fun k => by
    refine (l2_le (g := fun x => covD (spConn a) (ex k) φ (r, x)) (c := M)
      (continuous_const.mul (hc k).norm).aestronglyMeasurable fun x => ?_).trans ?_
    · change ‖M * ‖covD (spConn a) (ex k) φ (r, x)‖‖ ≤ _
      rw [norm_mul, norm_norm, Real.norm_of_nonneg hM]
    · rw [sq, ENNReal.ofReal_mul hM]
      exact mul_le_mul_right (hb.D_two k) _
  have hs : g = (∑ k, fun x => M * ‖covD (spConn a) (ex k) φ (r, x)‖) +
      fun x => M * ‖covD (spConn a) (ex j) φ (r, x)‖ := by
    funext x
    simp [hg]
  rw [hs]
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add ((eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ => hterm k))
    (hterm j)).trans_eq ?_
  rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
  congr 1
  ring

end Pair

end Magnetic.Contraction
