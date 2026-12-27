module

public import css_gwp.Tension.Defs
public import css_gwp.Tension.MagneticField
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.DyadicSmoothing.Envelope
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Magnetic.Heat.HeatBounds

/-!
# Section 6: the Ampère tension field at a fixed time, auxiliary bounds

The sources of the heat equation for the Ampère tension field in `L¹_x`, and the difference
between `Amp_j` and the electric field `F_{tj}` in `L²_x`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

variable {lam S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}

/-- `|ε_{jk}| ≤ 1`. -/
theorem norm_eps_le (j k : Fin 2) : ‖eps j k‖ ≤ 1 := by
  unfold eps
  split_ifs <;> simp

/-- The spatial components of the curvature are multiples of the magnetic field. -/
theorem curv_ex_eq_eps_mul (A : HConn) (a b : Fin 2) (z : HPlane) :
    curv A (ex a) (ex b) z = eps a b * magField A z := by
  fin_cases a <;> fin_cases b <;> simp [curv, magField, eps]

/-- The components of the spatial gradient of the magnetic field, `∂_l F₁₂`. -/
theorem fderiv_curv_ex (hA : ContDiffOn ℝ ∞ A (slab S)) {z : HPlane} (hz : z ∈ slab S)
    (l k : Fin 2) :
    fderiv ℝ (curv A (ex l) (ex k)) z (ex l) =
      eps l k * fderiv ℝ (fun y : Plane => magField A (z.1, y)) z.2 (e l) := by
  have hF : DifferentiableAt ℝ (magField A) z :=
    ((contDiffOn_magField (isOpen_slab S) hA).contDiffAt
      ((isOpen_slab S).mem_nhds hz)).differentiableAt (by simp)
  have h1 : curv A (ex l) (ex k) = fun w => eps l k * magField A w :=
    funext fun w => curv_ex_eq_eps_mul A l k w
  rw [h1, fderiv_const_mul hF, fderiv_slice (f := magField A) (s := z.1) (x := z.2) hF]
  rfl

/-- The charge current of a smooth field on the slab is smooth. -/
theorem contDiffOn_current_slab (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (v : HPlane) :
    ContDiffOn ℝ ∞ (current A φ v) (slab S) :=
  Complex.imCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hφ).mul
      (contDiffOn_covD (isOpen_slab S) hA hφ v))

/-- The higher order source of the Ampère tension field is smooth. -/
theorem contDiffOn_highSource (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (highSource A φ j) (slab S) := by
  refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => contDiffOn_const.mul
    (ContDiffOn.sum fun l _ => ?_))
  have h1 := contDiffOn_covD (isOpen_slab S) hA hφ (ex l)
  have h2 := contDiffOn_covD (isOpen_slab S) hA
    (contDiffOn_covD (isOpen_slab S) hA hφ (ex k)) (ex l)
  exact Complex.imCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn h1).mul h2)

/-- The lower order source of the Ampère tension field is smooth. -/
theorem contDiffOn_lowSource (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (lowSource A φ j) (slab S) := by
  refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => contDiffOn_const.mul
    (ContDiffOn.sum fun l _ => (contDiffOn_curv (isOpen_slab S) hA _ _).mul ?_))
  exact Complex.reCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hφ).mul
      (contDiffOn_covD (isOpen_slab S) hA hφ (ex l)))

/-- Hölder's inequality `‖f g‖₁ ≤ ‖f‖₂ ‖g‖₂` for norms. -/
theorem eLpNorm_one_norm_mul_le {f g : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => ‖f x‖ * ‖g x‖) 1 volume ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume)
    (f := f) (g := g) (fun a b : ℂ => ‖a‖ * ‖b‖) 1 (by fun_prop) hf hg
    (Eventually.of_forall fun x => by simp)
  simpa using h

/-- A double sum of products bounds the `L¹` norm. -/
private lemma eLpNorm_one_le_of_le_sum {N : Plane → ℂ} {f g : Fin 2 → Fin 2 → Plane → ℂ}
    (hN : AEStronglyMeasurable N volume)
    (hf : ∀ k l, AEStronglyMeasurable (f k l) volume)
    (hg : ∀ k l, AEStronglyMeasurable (g k l) volume)
    (h : ∀ x, ‖N x‖ ≤ 2 * ∑ k, ∑ l, ‖f k l x‖ * ‖g k l x‖) {a b : ℝ≥0∞}
    (ha : ∀ k l, eLpNorm (f k l) 2 volume ≤ a) (hb : ∀ k l, eLpNorm (g k l) 2 volume ≤ b) :
    eLpNorm N 1 volume ≤ 8 * (a * b) := by
  have hm : ∀ k l, AEStronglyMeasurable (fun x => ‖f k l x‖ * ‖g k l x‖) volume :=
    fun k l => (hf k l).norm.mul (hg k l).norm
  have h1 : eLpNorm N 1 volume ≤ eLpNorm (fun x => (2 : ℝ) *
      (∑ k, ∑ l, fun x => ‖f k l x‖ * ‖g k l x‖) x) 1 volume := by
    refine eLpNorm_mono_real hN fun x => ?_
    simpa only [Finset.sum_apply] using h x
  refine h1.trans ?_
  have h2 : eLpNorm (fun x => (2 : ℝ) * (∑ k, ∑ l, fun x => ‖f k l x‖ * ‖g k l x‖) x) 1 volume =
      2 * eLpNorm (∑ k, ∑ l, fun x => ‖f k l x‖ * ‖g k l x‖) 1 volume := by
    have h3 := eLpNorm_const_smul (2 : ℝ) (∑ k, ∑ l, fun x => ‖f k l x‖ * ‖g k l x‖) 1
      (volume : Measure Plane)
    rw [show ‖(2 : ℝ)‖ₑ = 2 by
      rw [← ofReal_norm, Real.norm_ofNat, ENNReal.ofReal_ofNat]] at h3
    exact h3
  rw [h2, show (8 : ℝ≥0∞) = 2 * 4 by norm_num, mul_assoc]
  refine mul_le_mul_right ?_ 2
  refine (eLpNorm_sum_le le_rfl).trans ?_
  have h4 : ∀ k : Fin 2, eLpNorm (∑ l, fun x => ‖f k l x‖ * ‖g k l x‖) 1 volume ≤
      2 * (a * b) := by
    intro k
    refine (eLpNorm_sum_le le_rfl).trans ?_
    refine (Finset.sum_le_sum fun l _ => (eLpNorm_one_norm_mul_le (hf k l) (hg k l)).trans
      (mul_le_mul' (ha k l) (hb k l))).trans_eq ?_
    simp
  refine (Finset.sum_le_sum fun k _ => h4 k).trans_eq ?_
  simp
  ring

/-- `‖highSource(r)‖₁ ≤ 8 ‖𝐃φ(r)‖₂ ‖𝐃²φ(r)‖₂`. -/
theorem eLpNorm_highSource_le (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) {r : ℝ} (hr : r ∈ Ioo 0 S) (j : Fin 2) :
    eLpNorm (fun x : Plane => (highSource A φ j (r, x) : ℂ)) 1 volume ≤
      8 * ((∑ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 2 volume) *
        ∑ J : Fin 2 → Fin 2,
          eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) 2 volume) := by
  have hc : ∀ {U : HPlane → ℂ}, ContDiffOn ℝ ∞ U (slab S) →
      AEStronglyMeasurable (fun x : Plane => U (r, x)) volume := fun hU =>
    (continuous_slice_of_continuousOn_slab hU.continuousOn hr).aestronglyMeasurable
  have h1 : ∀ l, ContDiffOn ℝ ∞ (covD A (ex l) φ) (slab S) := fun l =>
    contDiffOn_covD (isOpen_slab S) hA hφ (ex l)
  refine eLpNorm_one_le_of_le_sum
    (f := fun _ l x => covD A (ex l) φ (r, x))
    (g := fun k l x => covD A (ex l) (covD A (ex k) φ) (r, x))
    (Complex.continuous_ofReal.comp
      (continuous_slice_of_continuousOn_slab (contDiffOn_highSource hA hφ j).continuousOn
        hr)).aestronglyMeasurable
    (fun _ l => hc (h1 l))
    (fun k l => hc (contDiffOn_covD (isOpen_slab S) hA (h1 k) (ex l))) (fun x => ?_) ?_ ?_
  · rw [Function.comp_apply, Complex.norm_real, highSource, norm_mul,
      show ‖(-2 : ℝ)‖ = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      zero_le_two
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le j k)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
    exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
  · exact fun _ l => Finset.single_le_sum
      (f := fun l => eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ l)
  · intro k l
    have h2 := Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
      eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) 2 volume)
      (a := ![l, k]) (fun _ _ => zero_le) (Finset.mem_univ ![l, k])
    simpa [iterCovD, List.ofFn_succ] using h2

/-- `‖lowSource(r)‖₁ ≤ 8 ‖φ(r)‖_∞ ‖F₁₂(r)‖₂ ‖𝐃φ(r)‖₂`. -/
theorem eLpNorm_lowSource_le (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) {r : ℝ} (hr : r ∈ Ioo 0 S) (j : Fin 2) :
    eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume ≤
      8 * ((eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume *
          eLpNorm (fun x : Plane => magField A (r, x)) 2 volume) *
        ∑ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 2 volume) := by
  have hc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : HPlane → F},
      ContDiffOn ℝ ∞ U (slab S) → Continuous (fun x : Plane => U (r, x)) := fun hU =>
    continuous_slice_of_continuousOn_slab hU.continuousOn hr
  set m := eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume with hm
  have h1 : ∀ l, ContDiffOn ℝ ∞ (covD A (ex l) φ) (slab S) := fun l =>
    contDiffOn_covD (isOpen_slab S) hA hφ (ex l)
  have hF : Continuous fun x : Plane => magField A (r, x) :=
    hc (contDiffOn_magField (isOpen_slab S) hA)
  have hφc : Continuous fun x : Plane => φ (r, x) := hc hφ
  have hmae : ∀ᵐ x : Plane, ‖φ (r, x)‖ₑ ≤ m := by
    rw [hm, eLpNorm_exponent_top hφc.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup _ _
  refine eLpNorm_one_le_of_le_sum
    (f := fun _ _ x => (magField A (r, x) : ℂ) * φ (r, x))
    (g := fun _ l x => covD A (ex l) φ (r, x))
    (Complex.continuous_ofReal.comp
      (hc (contDiffOn_lowSource hA hφ j))).aestronglyMeasurable
    (fun _ _ => ((Complex.continuous_ofReal.comp hF).mul hφc).aestronglyMeasurable)
    (fun _ l => (hc (h1 l)).aestronglyMeasurable) (fun x => ?_) (fun _ _ => ?_) ?_
  · rw [Function.comp_apply, Complex.norm_real, lowSource, norm_mul,
      show ‖(-2 : ℝ)‖ = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      zero_le_two
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le j k)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
    have h3 : ‖curv A (ex k) (ex l) (r, x)‖ ≤ ‖magField A (r, x)‖ := by
      rw [curv_ex_eq_eps_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le k l)
    have h4 : ‖(conj (φ (r, x)) * covD A (ex l) φ (r, x)).re‖ ≤
        ‖φ (r, x)‖ * ‖covD A (ex l) φ (r, x)‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    rw [norm_mul, norm_mul (magField A (r, x) : ℂ), Complex.norm_real, mul_assoc]
    exact mul_le_mul h3 h4 (norm_nonneg _) (norm_nonneg _)
  · have h2 : eLpNorm (fun x : Plane => (magField A (r, x) : ℂ) * φ (r, x)) 2 volume ≤
        m * eLpNorm (fun x : Plane => magField A (r, x)) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
        ((Complex.continuous_ofReal.comp hF).mul hφc).aestronglyMeasurable ?_
      filter_upwards [hmae] with x hx
      rw [eNorm_mul, mul_comm m]
      refine mul_le_mul' (le_of_eq ?_) hx
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    exact h2
  · exact fun _ l => Finset.single_le_sum
      (f := fun l => eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ l)

/-- `‖F₁₂(r)‖₂ ≤ ‖F̄₁₂‖₂`: the magnetic field solves the heat equation. -/
theorem eLpNorm_magField_slice_le (h : IsSmoothExt lam S X A φ) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    eLpNorm (fun x : Plane => magField A (r, x)) 2 volume ≤ eLpNorm X.F 2 volume := by
  have hf := h.toFlow
  have h1 : (fun x : Plane => magField A (r, x)) = heat r X.F :=
    funext fun x => magField_eq_heat hf.ym hf.mag X.memLp_F hr x
  rw [h1]
  exact Heat.eLpNorm_heat_le_self X.memLp_F.aestronglyMeasurable hr.1 one_le_two

/-- The heat operator `∂_s - Δ` commutes with the embedding `ℝ → ℂ`. -/
theorem heatOp_ofReal {u : HPlane → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) {z : HPlane}
    (hz : z ∈ slab S) :
    fderiv ℝ (fun w => (u w : ℂ)) z es - lap ex (fun w => (u w : ℂ)) z =
      ((fderiv ℝ u z es - lap ex u z : ℝ) : ℂ) := by
  have hd : ∀ (v : HPlane → ℝ) (w : HPlane), DifferentiableAt ℝ v w → ∀ d,
      fderiv ℝ (fun w => (v w : ℂ)) w d = (fderiv ℝ v w d : ℂ) := by
    intro v w hv d
    have h1 : HasFDerivAt (fun w => (v w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ v w)) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w hv.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hd1 : ∀ w ∈ slab S, DifferentiableAt ℝ u w := fun w hw =>
    (hu.contDiffAt ((isOpen_slab S).mem_nhds hw)).differentiableAt (by simp)
  have hd2 : ∀ d : HPlane, DifferentiableAt ℝ (fun w => fderiv ℝ u w d) z := fun d =>
    ((((hu.fderiv_of_isOpen (isOpen_slab S) (m := ∞) (by norm_num)).clm_apply
      contDiffOn_const).contDiffAt ((isOpen_slab S).mem_nhds hz))).differentiableAt (by simp)
  have h2 : ∀ j : Fin 2, fderiv ℝ (fun w => fderiv ℝ (fun y => (u y : ℂ)) w (ex j)) z (ex j) =
      (fderiv ℝ (fun w => fderiv ℝ u w (ex j)) z (ex j) : ℂ) := by
    intro j
    have h3 : (fun w => fderiv ℝ (fun y => (u y : ℂ)) w (ex j)) =ᶠ[𝓝 z]
        fun w => (fderiv ℝ u w (ex j) : ℂ) := by
      filter_upwards [(isOpen_slab S).mem_nhds hz] with w hw
      exact hd u w (hd1 w hw) _
    rw [h3.fderiv_eq]
    exact hd _ z (hd2 _) _
  simp only [lap, h2, hd u z (hd1 z hz), Complex.ofReal_sub, Complex.ofReal_sum]

/-- The difference `Amp_j - F_{tj}` in terms of the current and the gradient of `F₁₂`. -/
@[expose] def ampRest (A : HConn) (φ : HPlane → ℂ) (j : Fin 2) (z : HPlane) : ℝ :=
  ∑ k, eps j k * (current A φ (ex k) z + ∑ l, fderiv ℝ (curv A (ex l) (ex k)) z (ex l))

/-- `Amp_j = F_{tj} + ampRest_j`. -/
theorem ampField_eq_add_ampRest (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
    (j : Fin 2) (z : HPlane) : ampField A φ E j z = E j z + ampRest A φ j z := rfl

/-- `Amp_j - F_{tj}` is smooth. -/
theorem contDiffOn_ampRest (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (ampRest A φ j) (slab S) := by
  refine ContDiffOn.sum fun k _ => contDiffOn_const.mul
    ((contDiffOn_current_slab hA hφ _).add (ContDiffOn.sum fun l _ => ?_))
  exact ((contDiffOn_curv (isOpen_slab S) hA (ex l) (ex k)).fderiv_of_isOpen (isOpen_slab S)
    (by norm_num)).clm_apply contDiffOn_const

/-- `‖∇F₁₂(s)‖₂ ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹)` on `(0, S)`. -/
theorem eLpNorm_fderiv_magField_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (s : ℝ), 0 < lam → 0 < S → IsSmoothExt lam S X A φ → s ∈ Ioo 0 S →
    ∀ l : Fin 2, eLpNorm (fun x : Plane =>
        fderiv ℝ (fun y : Plane => magField A (s, y)) x (e l)) 2 volume ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨C, hC⟩ := core_magField_Lp 0
  refine ⟨C, fun lam S X A φ s hlam hS h hs l => ?_⟩
  have hf := h.toFlow
  have h1 := hC lam S X A φ s 2 hlam hS h ⟨hs.1, hs.2.le⟩ le_rfl
  rw [parNorm_magField_eq_sum hf.ym.smooth hs,
    show -((2 : ℝ≥0∞)⁻¹).toReal + ((0 + 1 : ℕ) : ℝ) / 2 = 0 by simp,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h1
  refine le_trans ?_ h1
  have hg : Differentiable ℝ fun y : Plane => magField A (s, y) :=
    (contDiff_slice (contDiffOn_magField (isOpen_slab S) hf.ym.smooth) hs).differentiable
      (by simp)
  have h2 := Finset.single_le_sum (f := fun J : Fin (0 + 1) → Fin 2 =>
    eLpNorm (iterD e (List.ofFn J) (fun x : Plane => (magField A (s, x) : ℂ))) 2 volume)
    (a := fun _ => l) (fun _ _ => zero_le) (Finset.mem_univ (fun _ => l))
  refine le_trans (le_of_eq ?_) h2
  have h3 : iterD e (List.ofFn fun _ : Fin (0 + 1) => l)
      (fun x : Plane => (magField A (s, x) : ℂ)) =
      fun x => ((fderiv ℝ (fun y : Plane => magField A (s, y)) x (e l) : ℝ) : ℂ) := by
    funext x
    have h4 : HasFDerivAt (fun x : Plane => (magField A (s, x) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y : Plane => magField A (s, y)) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hg x).hasFDerivAt
    simp [iterD, List.ofFn_succ, h4.fderiv]
  rw [h3]
  have hc : Continuous fun x : Plane => fderiv ℝ (fun y : Plane => magField A (s, y)) x (e l) :=
    ((contDiff_slice (contDiffOn_magField (isOpen_slab S) hf.ym.smooth) hs).continuous_fderiv
      (by simp)).clm_apply continuous_const
  exact eLpNorm_congr_norm_ae hc.aestronglyMeasurable
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
    (Eventually.of_forall fun x => (Complex.norm_real _).symm)

/-- `‖Amp_j(s) - F_{tj}(s)‖₂ ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹)` on `(0, S)`. -/
theorem eLpNorm_ampRest_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (s : ℝ), 0 < lam → 0 < S → IsSmoothExt lam S X A φ → s ∈ Ioo 0 S →
    ∀ j, eLpNorm (fun x : Plane => ampRest A φ j (s, x)) 2 volume ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨CD, hCD⟩ := covD_slice_le 2 le_rfl
  obtain ⟨CF, hCF⟩ := eLpNorm_fderiv_magField_le
  refine ⟨2 * CD + 4 * CF, fun lam S X A φ s hlam hS h hs j => ?_⟩
  obtain ⟨-, -, hF, -, -⟩ := h.basic hlam
  have hf := h.toFlow
  have hA := hf.ym.smooth
  have hφ := hf.smooth
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
  set W := ENNReal.ofReal S⁻¹ with hW
  have hc : ∀ {U : HPlane → ℝ}, ContDiffOn ℝ ∞ U (slab S) →
      AEStronglyMeasurable (fun x : Plane => U (s, x)) volume := fun hU =>
    (continuous_slice_of_continuousOn_slab hU.continuousOn hs).aestronglyMeasurable
  have hφc : Continuous fun x : Plane => φ (s, x) :=
    continuous_slice_of_continuousOn_slab hφ.continuousOn hs
  have hmae : ∀ᵐ x : Plane, ‖φ (s, x)‖ₑ ≤ m := by
    rw [hm, eLpNorm_exponent_top hφc.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup _ _
  have hJ : ∀ k, eLpNorm (fun x : Plane => current A φ (ex k) (s, x)) 2 volume ≤
      m * (CD * D) := by
    intro k
    have h1 : eLpNorm (fun x : Plane => current A φ (ex k) (s, x)) 2 volume ≤
        m * eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
        (hc (contDiffOn_current_slab hA hφ (ex k))) ?_
      filter_upwards [hmae] with x hx
      have h2 : ‖current A φ (ex k) (s, x)‖ ≤ ‖φ (s, x)‖ * ‖covD A (ex k) φ (s, x)‖ :=
        (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
      refine le_trans ?_ (mul_le_mul_left hx _)
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h2
    refine h1.trans (mul_le_mul_right ?_ _)
    have h3 := hCD S X A φ hS hf hF s hs k
    rwa [show (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = 0 by simp, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at h3
  have hP : ∀ k l, eLpNorm (fun x : Plane => fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l)) 2
      volume ≤ CF * (m * D + W) := by
    intro k l
    refine le_trans (eLpNorm_mono_ae (hc (((contDiffOn_curv (isOpen_slab S) hA (ex l)
      (ex k)).fderiv_of_isOpen (isOpen_slab S) (m := ∞) (by norm_num)).clm_apply
        contDiffOn_const)) (Eventually.of_forall fun x => ?_))
      (hCF lam S X A φ s hlam hS h hs l)
    rw [fderiv_curv_ex hA (z := (s, x)) ⟨hs, mem_univ x⟩, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le l k)
  have hmeas : ∀ k, AEStronglyMeasurable (fun x : Plane => current A φ (ex k) (s, x) +
      ∑ l, fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l)) volume := by
    intro k
    exact hc (U := fun z => current A φ (ex k) z + ∑ l, fderiv ℝ (curv A (ex l) (ex k)) z (ex l))
      ((contDiffOn_current_slab hA hφ _).add (ContDiffOn.sum fun l _ =>
        ((contDiffOn_curv (isOpen_slab S) hA (ex l) (ex k)).fderiv_of_isOpen (isOpen_slab S)
          (by norm_num)).clm_apply contDiffOn_const))
  have hterm : ∀ k, eLpNorm (fun x : Plane => eps j k * (current A φ (ex k) (s, x) +
      ∑ l, fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l))) 2 volume ≤
      m * (CD * D) + 2 * (CF * (m * D + W)) := by
    intro k
    refine le_trans (eLpNorm_mono_ae (aestronglyMeasurable_const.mul (hmeas k))
      (Eventually.of_forall fun x => (norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le j k)))) ?_
    have hPm : ∀ l, AEStronglyMeasurable
        (fun x : Plane => fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l)) volume := fun l =>
      hc (((contDiffOn_curv (isOpen_slab S) hA (ex l) (ex k)).fderiv_of_isOpen (isOpen_slab S)
        (m := ∞) (by norm_num)).clm_apply contDiffOn_const)
    have e1 : (fun x : Plane => current A φ (ex k) (s, x) +
        ∑ l, fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l)) =
        (fun x : Plane => current A φ (ex k) (s, x)) +
          ∑ l : Fin 2, fun x : Plane => fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l) := by
      funext x
      simp only [Pi.add_apply, Finset.sum_apply]
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add (hJ k) ?_)
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun l _ => hP k l).trans_eq ?_
    simp
  have e2 : (fun x : Plane => ampRest A φ j (s, x)) = ∑ k : Fin 2, fun x : Plane =>
      eps j k * (current A φ (ex k) (s, x) +
        ∑ l, fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l)) := by
    funext x
    simp only [ampRest, Finset.sum_apply]
  rw [e2]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  calc 2 * (m * (CD * D) + 2 * (CF * (m * D + W)))
      = 2 * CD * (m * D) + 4 * CF * (m * D + W) := by ring
    _ ≤ 2 * CD * (m * D + W) + 4 * CF * (m * D + W) := by
        gcongr
        exact le_self_add
    _ = _ := by push_cast; ring

end Magnetic
