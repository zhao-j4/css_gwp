module

public import css_gwp.Difference.RoughEstimate.Fields

/-!
# Bounds in `L²` and `L⁴` for the estimate of the source

`NB u a` says that `u ≥ 0` with `‖u‖₂ ≤ a`, and `LB F c` that `F ≥ 0` with `∫ F ≤ c`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace Magnetic.RoughC

/-! ### Bounds for nonnegative functions -/

/-- `u ≥ 0` with `‖u‖₂ ≤ a`. -/
def NB (u : Plane → ℝ) (a : ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ (∀ x, 0 ≤ u x) ∧ 0 ≤ a ∧ eLpNorm u 2 volume ≤ ENNReal.ofReal a

/-- `F ≥ 0` with `∫ F ≤ c`. -/
def LB (F : Plane → ℝ) (c : ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧ AEMeasurable F volume ∧ 0 ≤ c ∧ ∫⁻ x, ENNReal.ofReal (F x) ≤ ENNReal.ofReal c

/-- Introduction rule for `NB`. -/
lemma NB.intro {u : Plane → ℝ} {a : ℝ} (h1 : AEStronglyMeasurable u volume) (h2 : ∀ x, 0 ≤ u x)
    (h3 : 0 ≤ a) (h4 : eLpNorm u 2 volume ≤ ENNReal.ofReal a) : NB u a :=
  ⟨h1, h2, h3, h4⟩

/-- Measurability. -/
lemma NB.aesm {u : Plane → ℝ} {a : ℝ} (h : NB u a) : AEStronglyMeasurable u volume := h.1

/-- Nonnegativity. -/
lemma NB.nonneg {u : Plane → ℝ} {a : ℝ} (h : NB u a) (x : Plane) : 0 ≤ u x := h.2.1 x

/-- The bound is nonnegative. -/
lemma NB.bound_nonneg {u : Plane → ℝ} {a : ℝ} (h : NB u a) : 0 ≤ a := h.2.2.1

/-- The norm bound. -/
lemma NB.le {u : Plane → ℝ} {a : ℝ} (h : NB u a) : eLpNorm u 2 volume ≤ ENNReal.ofReal a :=
  h.2.2.2

/-- The integral bound. -/
lemma LB.le {F : Plane → ℝ} {c : ℝ} (h : LB F c) :
    ∫⁻ x, ENNReal.ofReal (F x) ≤ ENNReal.ofReal c := h.2.2.2

/-- Nonnegativity. -/
lemma LB.nonneg {F : Plane → ℝ} {c : ℝ} (h : LB F c) (x : Plane) : 0 ≤ F x := h.1 x

/-- The bound is nonnegative. -/
lemma LB.bound_nonneg {F : Plane → ℝ} {c : ℝ} (h : LB F c) : 0 ≤ c := h.2.2.1

/-- Sum of two bounds. -/
lemma NB.add {u v : Plane → ℝ} {a b : ℝ} (hu : NB u a) (hv : NB v b) :
    NB (fun x => u x + v x) (a + b) := by
  refine ⟨hu.1.add hv.1, fun x => add_nonneg (hu.2.1 x) (hv.2.1 x),
    add_nonneg hu.2.2.1 hv.2.2.1, ?_⟩
  rw [ENNReal.ofReal_add hu.2.2.1 hv.2.2.1]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hu.2.2.2 hv.2.2.2)

/-- Monotonicity. -/
lemma NB.mono {u v : Plane → ℝ} {a b : ℝ} (hv : NB v a) (hu : AEStronglyMeasurable u volume)
    (h0 : ∀ x, 0 ≤ u x) (h : ∀ x, u x ≤ v x) (hab : a ≤ b) : NB u b := by
  refine ⟨hu, h0, hv.2.2.1.trans hab, ?_⟩
  refine (eLpNorm_mono_real hu fun x => ?_).trans (hv.2.2.2.trans (ENNReal.ofReal_le_ofReal hab))
  rw [Real.norm_of_nonneg (h0 x)]
  exact h x

/-- Multiplication by a nonnegative constant. -/
lemma NB.const_mul {u : Plane → ℝ} {a c : ℝ} (hu : NB u a) (hc : 0 ≤ c) :
    NB (fun x => c * u x) (c * a) := by
  refine ⟨hu.1.const_mul c, fun x => mul_nonneg hc (hu.2.1 x), mul_nonneg hc hu.2.2.1, ?_⟩
  have e : (fun x => c * u x) = c • u := rfl
  rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hu.2.2.2 _

/-- A bounded function is in `L²`. -/
lemma NB.memLp {u : Plane → ℝ} {a : ℝ} (hu : NB u a) : MemLp u 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hu.2.2.2.trans_lt ENNReal.ofReal_lt_top)

/-- Sum of two integral bounds. -/
lemma LB.add {F G : Plane → ℝ} {a b : ℝ} (hF : LB F a) (hG : LB G b) :
    LB (fun x => F x + G x) (a + b) := by
  refine ⟨fun x => add_nonneg (hF.1 x) (hG.1 x), hF.2.1.add hG.2.1,
    add_nonneg hF.2.2.1 hG.2.2.1, ?_⟩
  simp only [fun x => ENNReal.ofReal_add (hF.1 x) (hG.1 x)]
  rw [lintegral_add_left' hF.2.1.ennreal_ofReal, ENNReal.ofReal_add hF.2.2.1 hG.2.2.1]
  exact add_le_add hF.2.2.2 hG.2.2.2

/-- Multiplication of an integral bound by a constant. -/
lemma LB.const_mul {F : Plane → ℝ} {a c : ℝ} (hF : LB F a) (hc : 0 ≤ c) :
    LB (fun x => c * F x) (c * a) := by
  refine ⟨fun x => mul_nonneg hc (hF.1 x), hF.2.1.const_mul c, mul_nonneg hc hF.2.2.1, ?_⟩
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right hF.2.2.2 _

/-- Cauchy–Schwarz. -/
lemma LB.mul {u v : Plane → ℝ} {a b : ℝ} (hu : NB u a) (hv : NB v b) :
    LB (fun x => u x * v x) (a * b) := by
  refine ⟨fun x => mul_nonneg (hu.2.1 x) (hv.2.1 x), (hu.1.mul hv.1).aemeasurable,
    mul_nonneg hu.2.2.1 hv.2.2.1, ?_⟩
  have h : ∀ x, ENNReal.ofReal (u x * v x) = ‖u x‖ₑ * ‖v x‖ₑ := fun x => by
    rw [Real.eNorm_eq_ofReal (hu.2.1 x), Real.eNorm_eq_ofReal (hv.2.1 x),
      ENNReal.ofReal_mul (hu.2.1 x)]
  simp only [h]
  refine (lintegral_mul_le_two hu.1.eNorm hv.1.eNorm).trans ?_
  rw [eLpNorm_two_eq_rpow hu.1, eLpNorm_two_eq_rpow hv.1, ENNReal.ofReal_mul hu.2.2.1]
  exact mul_le_mul' hu.2.2.2 hv.2.2.2

/-- The squared `L²` norm. -/
lemma LB.sq {u : Plane → ℝ} {a : ℝ} (hu : NB u a) : LB (fun x => u x ^ 2) (a ^ 2) := by
  simp only [pow_two]
  exact LB.mul hu hu

/-! ### The data -/

/-- The bounds which follow from the bound `E` of the energy class. -/
structure Bounds (X : FEConfig) (M : ℝ) : Prop where
  Dφ : ∀ j, eLpNorm (X.Dφ j) 2 volume ≤ ENNReal.ofReal M
  a : ∀ k, eLpNorm (X.a k) 4 volume ≤ ENNReal.ofReal M
  da : ∀ j k, eLpNorm (X.da j k) 2 volume ≤ ENNReal.ofReal M
  charge : eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ≤ ENNReal.ofReal M

/-- The bound `E` of the energy class gives all the bounds with `M = 1 + 8E`. -/
lemma bounds_of_le {X : FEConfig} {E : ℝ≥0}
    (h : X.higgsEnergy 1 + ∑ k, eLpNorm (X.a k) 4 volume + ∑ j, ∑ k, eLpNorm (X.da j k) 2 volume ≤
      E) : Bounds X (1 + 8 * E) := by
  set M : ℝ := 1 + 8 * E with hM
  have hE : (0 : ℝ) ≤ E := E.2
  have hM1 : 1 ≤ M := by linarith
  have hEM : (E : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hH : X.higgsEnergy 1 ≤ E := (le_self_add.trans le_self_add).trans h
  have hA : ∑ k, eLpNorm (X.a k) 4 volume ≤ E :=
    (le_add_self.trans le_self_add).trans h
  have hB : ∑ j, ∑ k, eLpNorm (X.da j k) 2 volume ≤ E := le_add_self.trans h
  have h2E : ∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2 + ENNReal.ofReal (1 / 4) *
      eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2 ≤ 2 * E := by
    have h1 := hH
    rw [FEConfig.higgsEnergy, ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top] at h1
    rw [mul_comm 2]
    exact (add_le_add_left le_self_add _).trans h1
  have hsq : ∀ {x : ℝ≥0∞}, x ^ 2 ≤ 8 * E → x ≤ ENNReal.ofReal M := fun {x} hx => by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hx.trans ?_)
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_coe_nnreal,
      show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  refine ⟨fun j => hsq ?_, fun k => ?_, fun j k => ?_, hsq ?_⟩
  · refine (Finset.single_le_sum (f := fun j => eLpNorm (X.Dφ j) 2 volume ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans ((le_self_add.trans h2E).trans ?_)
    exact mul_le_mul_left (by norm_num) _
  · exact ((Finset.single_le_sum (f := fun k => eLpNorm (X.a k) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans hA).trans hEM
  · refine ((Finset.single_le_sum (f := fun k => eLpNorm (X.da j k) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans ?_).trans hEM
    exact (Finset.single_le_sum (f := fun j => ∑ k, eLpNorm (X.da j k) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans hB
  · have h1 := le_add_self.trans h2E
    have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = 1 := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have h5 := mul_le_mul_right h1 4
    rw [← mul_assoc, h4, one_mul, ← mul_assoc] at h5
    exact h5.trans_eq (by norm_num)

/-- `L²` bound of `|𝐃φ|`. -/
lemma nb_Dφ {X : FEConfig} {M : ℝ} (hX : Bounds X M) (hM : 0 ≤ M) (j : Fin 2) :
    NB (fun x => ‖X.Dφ j x‖) M :=
  ⟨(X.memLp_Dφ j).aestronglyMeasurable.norm, fun _ => norm_nonneg _, hM,
    (eLpNorm_norm _ (X.memLp_Dφ j).aestronglyMeasurable).trans_le (hX.Dφ j)⟩

/-- `L²` bound of `|∂A|`. -/
lemma nb_da {X : FEConfig} {M : ℝ} (hX : Bounds X M) (hM : 0 ≤ M) (j k : Fin 2) :
    NB (fun x => |X.da j k x|) M := by
  refine ⟨(X.memLp_da j k).aestronglyMeasurable.norm, fun _ => abs_nonneg _, hM, ?_⟩
  exact (eLpNorm_norm _ (X.memLp_da j k).aestronglyMeasurable).trans_le (hX.da j k)

/-- `L²` bound of the height. -/
lemma nb_height {X : FEConfig} {M : ℝ} (hX : Bounds X M) (hM : 0 ≤ M) : NB (height X) M :=
  ⟨aesm_height X, height_nonneg X, hM, (eLpNorm_height_le X).trans hX.charge⟩

/-- The height has weak derivatives bounded by `M`. -/
lemma height_partials {X : FEConfig} {M : ℝ} (hX : Bounds X M) :
    ∃ G : Fin 2 → Plane → ℂ, (∀ j, MemLp (G j) 2 volume) ∧
      (∀ j, HasWeakPartial j (fun x => (height X x : ℂ)) (G j)) ∧
      ∀ j, eLpNorm (G j) 2 volume ≤ ENNReal.ofReal M := by
  choose d hd hdm hdle using exists_deriv_height X
  refine ⟨fun j x => (d j x : ℂ), fun j => (hdm j).ofReal,
    fun j => SobolevScalar.hasWeakPartial_complex_ofReal (hd j), fun j => ?_⟩
  rw [SobolevScalar.eLpNorm_complex_ofReal (hdm j).aestronglyMeasurable]
  exact (hdle j).trans (hX.Dφ j)

/-! ### `L⁴` bounds -/

/-- Ladyzhenskaya's inequality for a real function with complex weak derivatives. -/
lemma exists_L4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℂ) (a b : ℝ),
    MemLp u 2 volume → (∀ j, MemLp (g j) 2 volume) →
    (∀ j, HasWeakPartial j (fun x => (u x : ℂ)) (g j)) → 0 ≤ a → 0 ≤ b →
    eLpNorm u 2 volume ≤ ENNReal.ofReal a →
    (∀ j, eLpNorm (g j) 2 volume ≤ ENNReal.ofReal b) →
    eLpNorm u 4 volume ≤ ENNReal.ofReal (C * √a * √b) := by
  obtain ⟨C, hC⟩ := ladyzhenskaya_H1
  refine ⟨√(2 * C), Real.sqrt_nonneg _, fun u g a b hu hg hw ha hb hua hgb => ?_⟩
  have h := hC _ g (SobolevScalar.memLp_complex_ofReal hu) hg hw
  rw [SobolevScalar.eLpNorm_complex_ofReal hu.aestronglyMeasurable,
    SobolevScalar.eLpNorm_complex_ofReal hu.aestronglyMeasurable] at h
  have hsum : eLpNorm (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume ≤ ENNReal.ofReal (2 * b) := by
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_norm _ (hg 0).aestronglyMeasurable, eLpNorm_norm _ (hg 1).aestronglyMeasurable,
      two_mul, ENNReal.ofReal_add hb hb]
    exact add_le_add (hgb 0) (hgb 1)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans ?_)
  refine (mul_le_mul' (mul_le_mul_right hua _) hsum).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg ha)]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha, Real.sq_sqrt hb]
  ring

/-- Hölder's inequality `‖u v‖₂ ≤ ‖u‖₄ ‖v‖₄`. -/
lemma nb_mul_of_L4 {u v : Plane → ℝ} {a b : ℝ} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) (h0u : ∀ x, 0 ≤ u x) (h0v : ∀ x, 0 ≤ v x) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hua : eLpNorm u 4 volume ≤ ENNReal.ofReal a)
    (hvb : eLpNorm v 4 volume ≤ ENNReal.ofReal b) : NB (fun x => u x * v x) (a * b) := by
  refine ⟨hu.mul hv, fun x => mul_nonneg (h0u x) (h0v x), mul_nonneg ha hb, ?_⟩
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h : eLpNorm (u • v) 2 volume ≤ eLpNorm u 4 volume * eLpNorm v 4 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hu hv
  rw [ENNReal.ofReal_mul ha]
  exact h.trans (mul_le_mul' hua hvb)

/-- The indicator of the ball of radius `4/δ` in `L^p`. -/
lemma eLpNorm_ball {δ : ℝ} (hδ : 0 < δ) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    eLpNorm ((closedBall (0 : Plane) (4 / δ)).indicator fun _ => (1 : ℝ)) p volume =
      ENNReal.ofReal (Real.pi * (4 / δ) ^ 2) ^ (1 / p.toReal) := by
  rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet hp hp',
    EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by positivity),
    mul_comm Real.pi, ENNReal.ofReal_mul (by positivity)]
  simp

/-- The `L²` norm of the indicator of the ball of radius `4/δ`. -/
lemma eLpNorm_ball_two {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm ((closedBall (0 : Plane) (4 / δ)).indicator fun _ => (1 : ℝ)) 2 volume ≤
      ENNReal.ofReal (8 / δ) := by
  rw [eLpNorm_ball hδ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by positivity)).2 ?_)
  have e : (8 / δ) ^ 2 = 4 * (4 / δ) ^ 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg _)

/-- The `L⁴` norm of the indicator of the ball of radius `4/δ`. -/
lemma eLpNorm_ball_four {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm ((closedBall (0 : Plane) (4 / δ)).indicator fun _ => (1 : ℝ)) 4 volume ≤
      ENNReal.ofReal (4 / √δ) := by
  rw [eLpNorm_ball hδ four_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.pi * (4 / δ) ^ 2 ≤ (4 / √δ) ^ 4 := by
    have e : (4 / √δ) ^ 4 = 16 * (4 / δ) ^ 2 := by
      rw [div_pow, show √δ ^ 4 = (√δ ^ 2) ^ 2 by ring, Real.sq_sqrt hδ.le]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (sq_nonneg _)
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
  rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity) four_ne_zero]

end Magnetic.RoughC
