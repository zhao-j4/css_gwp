module

public import css_gwp.Difference.RoughEstimate.Product
public import css_gwp.Caloric.Defs
public import css_gwp.Magnetic.Diamagnetic
public import css_gwp.Magnetic.Analysis.SobolevH1
public import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify
public import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
public import css_gwp.Magnetic.Analysis.WeakDeriv.Product
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weak derivatives of the fields of two finite-energy configurations

The height `Θ(|φ|)`, which dominates `|φ| - 2`, the modulus `|φ - φ'|` and products with a cut-off.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic.RoughC

/-- A smooth version of `(t - 1)₊`. -/
def theta (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.smoothTransition (s - 1)

/-- The derivative of `theta` is continuous. -/
lemma continuous_trans : Continuous fun s : ℝ => Real.smoothTransition (s - 1) :=
  Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)

/-- The derivative of `theta`. -/
lemma hasDerivAt_theta (t : ℝ) : HasDerivAt theta (Real.smoothTransition (t - 1)) t :=
  continuous_trans.integral_hasStrictDerivAt 0 t |>.hasDerivAt

/-- `theta` is `C¹`. -/
lemma contDiff_theta : ContDiff ℝ 1 theta := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_theta t).differentiableAt, ?_⟩
  rw [show deriv theta = fun s => Real.smoothTransition (s - 1) from
    funext fun t => (hasDerivAt_theta t).deriv]
  exact continuous_trans

/-- `theta` is `1`-Lipschitz. -/
lemma norm_fderiv_theta_le (t : ℝ) : ‖fderiv ℝ theta t‖ ≤ 1 := by
  rw [← norm_deriv_eq_norm_fderiv, (hasDerivAt_theta t).deriv,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- `theta` is nonnegative. -/
lemma theta_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ theta t :=
  intervalIntegral.integral_nonneg ht fun _ _ => Real.smoothTransition.nonneg _

/-- `theta` vanishes on `[0, 1]`. -/
lemma theta_eq_zero {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : theta t = 0 := by
  rw [theta, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
    intervalIntegral.integral_zero]
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])

/-- The increment of `theta`. -/
lemma theta_sub (a b : ℝ) : theta b - theta a = ∫ s in a..b, Real.smoothTransition (s - 1) :=
  intervalIntegral.integral_interval_sub_left (continuous_trans.intervalIntegrable _ _)
    (continuous_trans.intervalIntegrable _ _)

/-- `t ≤ Θ(t) + 2`. -/
lemma le_theta_add_two {t : ℝ} (ht : 0 ≤ t) : t ≤ theta t + 2 := by
  rcases le_or_gt t 2 with h | h
  · linarith [theta_nonneg ht]
  have h1 : theta t - theta 2 = t - 2 := by
    rw [theta_sub, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    intro s hs
    rw [uIcc_of_le h.le] at hs
    exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
  linarith [theta_nonneg (zero_le_two (α := ℝ))]

/-- `Θ(t) ≤ |1 - t²|`. -/
lemma theta_le_abs {t : ℝ} (ht : 0 ≤ t) : theta t ≤ |1 - t ^ 2| := by
  rcases le_or_gt t 1 with h | h
  · rw [theta_eq_zero ht h]
    exact abs_nonneg _
  have h1 : theta t - theta 1 ≤ ∫ _ in (1 : ℝ)..t, (1 : ℝ) := by
    rw [theta_sub]
    exact intervalIntegral.integral_mono_on h.le (continuous_trans.intervalIntegrable _ _)
      intervalIntegrable_const fun _ _ => Real.smoothTransition.le_one _
  rw [theta_eq_zero zero_le_one le_rfl] at h1
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  rw [abs_sub_comm]
  refine h1.trans (le_trans ?_ (le_abs_self _))
  nlinarith

/-- The height `Θ(|φ|)` of a configuration. -/
def height (X : FEConfig) (x : Plane) : ℝ := theta ‖X.φ x‖

variable (X X' : FEConfig)

/-- `φ` is measurable. -/
lemma aesm_phi : AEStronglyMeasurable X.φ volume := by
  have h := (X.weak_Dφ 0).2.1.aestronglyMeasurable
  rwa [Measure.restrict_univ] at h

/-- The height is nonnegative. -/
lemma height_nonneg (x : Plane) : 0 ≤ height X x := theta_nonneg (norm_nonneg _)

/-- `|φ|` is bounded by the height plus two. -/
lemma norm_phi_le (x : Plane) : ‖X.φ x‖ ≤ height X x + 2 := le_theta_add_two (norm_nonneg _)

/-- The height is measurable. -/
lemma aesm_height : AEStronglyMeasurable (height X) volume :=
  contDiff_theta.continuous.comp_aestronglyMeasurable (aesm_phi X).norm

/-- The height is controlled by the charge density. -/
lemma eLpNorm_height_le :
    eLpNorm (height X) 2 volume ≤ eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume := by
  refine eLpNorm_mono (aesm_height X) fun x => ?_
  rw [Real.norm_of_nonneg (height_nonneg X x), Real.norm_eq_abs]
  exact theta_le_abs (norm_nonneg _)

/-- The height is in `L²`. -/
lemma memLp_height : MemLp (height X) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_height_le X).trans_lt X.memLp_charge.eLpNorm_lt_top)

/-- A weak derivative of the height, bounded by `|𝐃φ|`. -/
lemma exists_deriv_height (j : Fin 2) : ∃ d : Plane → ℝ,
    HasWeakDeriv univ (e j) (height X) d ∧ MemLp d 2 volume ∧
      eLpNorm d 2 volume ≤ eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨h1, h2⟩ := diamagnetic isOpen_univ (X.weak_Dφ j)
  have h3 := h1.comp_smooth isOpen_univ contDiff_theta norm_fderiv_theta_le
  set d : Plane → ℝ := fun x => fderiv ℝ theta ‖X.φ x‖
    ((conj (X.φ x) * X.Dφ j x).re / ‖X.φ x‖) with hd
  have hm : AEStronglyMeasurable d volume := by
    have h := h3.2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at h
  have hle : eLpNorm d 2 volume ≤ eLpNorm (X.Dφ j) 2 volume := by
    refine eLpNorm_mono hm fun x => ?_
    refine ((fderiv ℝ theta _).le_opNorm _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_fderiv_theta_le _)).trans ?_
    exact h2 x
  exact ⟨d, h3, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (hle.trans_lt (X.memLp_Dφ j).eLpNorm_lt_top), hle⟩

/-- The covariant derivative `𝐃_j (φ - φ')` with respect to `A`. -/
def covW (j : Fin 2) (x : Plane) : ℂ :=
  X.Dφ j x - X'.Dφ j x + Complex.I * ((X.a j x - X'.a j x : ℝ) : ℂ) * X'.φ x

/-- The components of the connection form. -/
lemma conn_apply_e (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) : conn a x (e j) = a j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

/-- `φ` is locally square integrable. -/
lemma memLp_phi_restrict {s : Set Plane} (hs : IsCompact s) :
    MemLp X'.φ 2 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  refine ((memLp_const (2 : ℝ)).add ((memLp_height X').restrict s)).mono'
    (aesm_phi X').restrict (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  linarith [norm_phi_le X' x]

/-- The weak covariant derivative of `φ - φ'` with respect to `A`. -/
lemma hasWeakCovD_sub (j : Fin 2) :
    HasWeakCovD univ (conn X.a) (e j) (fun x => X.φ x - X'.φ x) (covW X X' j) := by
  have hmix : LocallyIntegrable fun x => (X.a j x : ℂ) * X'.φ x := by
    rw [locallyIntegrable_iff]
    intro s hs
    have : IsFiniteMeasure (volume.restrict s) :=
      isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
    have ha : MemLp (fun x => (X.a j x : ℂ)) 2 (volume.restrict s) :=
      (((X.memLp_a j).restrict s).mono_exponent (by norm_num)).ofReal
    exact (memLp_phi_restrict X' hs).integrable_mul ha |>.congr
      (Eventually.of_forall fun x => mul_comm _ _)
  obtain ⟨h1, h2⟩ := X.weak_Dφ j
  obtain ⟨h1', h2'⟩ := X'.weak_Dφ j
  simp only [conn_apply_e] at h1 h2 h1' h2'
  have h3 : LocallyIntegrableOn (fun x => (X.a j x : ℂ) * (X.φ x - X'.φ x)) univ := by
    have := h1.sub (locallyIntegrableOn_univ.2 hmix)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  refine ⟨by simpa only [conn_apply_e] using h3, ?_⟩
  have h4 := h2.sub h2'
  simp only [conn_apply_e]
  have e1 : (fun x => covW X X' j x + Complex.I * (X.a j x : ℂ) * (X.φ x - X'.φ x)) =
      fun x => (X.Dφ j x + Complex.I * (X.a j x : ℂ) * X.φ x) -
        (X'.Dφ j x + Complex.I * (X'.a j x : ℂ) * X'.φ x) := by
    funext x
    simp only [covW]
    push_cast
    ring
  rw [e1]
  exact h4

/-- A weak derivative of `|φ - φ'|`. -/
lemma exists_deriv_modulus (j : Fin 2) : ∃ d : Plane → ℝ,
    HasWeakDeriv univ (e j) (fun x => ‖X.φ x - X'.φ x‖) d ∧ AEStronglyMeasurable d volume ∧
      ∀ x, |d x| ≤ ‖covW X X' j x‖ := by
  obtain ⟨h1, h2⟩ := diamagnetic isOpen_univ (hasWeakCovD_sub X X' j)
  refine ⟨_, h1, ?_, h2⟩
  have h := h1.2.1.aestronglyMeasurable
  rwa [Measure.restrict_univ] at h

/-- The weak derivative of the product of a smooth function and a function. -/
lemma hasWeakPartial_cutoff {η u d : Plane → ℝ} {j : Fin 2} (hη : ContDiff ℝ ∞ η)
    (h : HasWeakDeriv univ (e j) u d) :
    HasWeakPartial j (fun x => ((η x * u x : ℝ) : ℂ))
      (fun x => ((fderiv ℝ η x (e j) * u x + η x * d x : ℝ) : ℂ)) := by
  have hη1 : Continuous η := hη.continuous
  have hη' : Continuous fun x => fderiv ℝ η x (e j) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hηw : HasWeakDeriv univ (e j) η (fun x => fderiv ℝ η x (e j)) :=
    hasWeakDeriv_of_contDiffOn isOpen_univ
      (hη.of_le (by exact_mod_cast le_top)).contDiffOn (e j)
  have key : ∀ {c v : Plane → ℝ}, Continuous c → LocallyIntegrableOn v univ →
      LocallyIntegrableOn (fun x => ‖c x‖ * ‖v x‖) univ := fun hc hv =>
    (hv.norm).continuousOn_mul hc.norm.continuousOn isOpen_univ.isLocallyClosed
  have hp := HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ hηw h
    (key hη1 h.1) (key hη' h.1) (key hη1 h.2.1)
  exact SobolevScalar.hasWeakPartial_complex_ofReal hp

end Magnetic.RoughC
