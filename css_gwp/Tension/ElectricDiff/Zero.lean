module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
public import css_gwp.Tension.ElectricDiff.Smoothing
import css_gwp.Tension.ElectricDiff.Terms
import css_gwp.Tension.MagneticField.Basic
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.MagneticDiff
import css_gwp.Caloric.MagneticDiff.Energy
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.LowHigh
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Parabolic.DiffSource
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 6: the electric field difference bound `eq:Ftx-diff` without derivatives

The bound `‖s^{1/2} δF_{tx}‖_{L²_{ds/s} L²} ≲ log^{1/2}(S/s_*) (s_*^{1/2} + dist)`. The facts used
on the decomposition `F_{tx} = Amp - ε(J + ∇F₁₂)`, on the two parts of `Amp` and on the size of
`F_{tx}` are hypotheses of `scaleNorm_elec_diff_zero_of`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The difference of the electric fields of two tension slices is a bounded solution of the heat
equation. -/
theorem IsTensionSlice.isBoundedHeat_sub {lam S : ℝ} {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ} {Ψ Ψ' : HPlane → ℂ}
    (h : IsTensionSlice lam S X A φ E Ψ) (h' : IsTensionSlice lam S X' A' φ' E' Ψ') (j : Fin 2) :
    IsBoundedHeat S (fun z => ((E j z - E' j z : ℝ) : ℂ)) := by
  have hE := h.smooth_E j
  have hE' := h'.smooth_E j
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn (hE.sub hE'), fun z hz => ?_, ?_⟩
  · have key : ∀ F : HPlane → ℝ, ContDiffOn ℝ ∞ F (slab S) →
        fderiv ℝ (fun w => (F w : ℂ)) z es = (fderiv ℝ F z es : ℂ) ∧
          lap ex (fun w => (F w : ℂ)) z = ((lap ex F z : ℝ) : ℂ) := by
      intro F hF
      have hd : ∀ w ∈ slab S, DifferentiableAt ℝ F w := fun w hw =>
        (hF.contDiffAt ((isOpen_slab S).mem_nhds hw)).differentiableAt (by simp)
      have h1 : ∀ w ∈ slab S, ∀ v, fderiv ℝ (fun y => (F y : ℂ)) w v =
          (fderiv ℝ F w v : ℂ) := by
        intro w hw v
        have : HasFDerivAt (fun y => (F y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ F w)) w :=
          Complex.ofRealCLM.hasFDerivAt.comp w (hd w hw).hasFDerivAt
        rw [this.fderiv]
        rfl
      refine ⟨h1 z hz es, ?_⟩
      unfold lap
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (fun y => fderiv ℝ (fun w => (F w : ℂ)) y (ex j)) =ᶠ[𝓝 z]
          fun y => (fderiv ℝ F y (ex j) : ℂ) := by
        filter_upwards [(isOpen_slab S).mem_nhds hz] with y hy
        exact h1 y hy _
      have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ F y (ex j)) z :=
        (((hF.contDiffAt ((isOpen_slab S).mem_nhds hz)).fderiv_right (m := ∞)
          (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
      have h3 : HasFDerivAt (fun y => (fderiv ℝ F y (ex j) : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ F y (ex j)) z)) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z h2.hasFDerivAt
      rw [heq.fderiv_eq, h3.fderiv]
      rfl
    have hsub := hE.sub hE'
    rw [(key _ hsub).1, (key _ hsub).2]
    congr 1
    have hd : ∀ (F : HPlane → ℝ), ContDiffOn ℝ ∞ F (slab S) → ∀ w ∈ slab S,
        DifferentiableAt ℝ F w := fun F hF w hw =>
      (hF.contDiffAt ((isOpen_slab S).mem_nhds hw)).differentiableAt (by simp)
    have hd1 : ∀ (F : HPlane → ℝ), ContDiffOn ℝ ∞ F (slab S) → ∀ v,
        DifferentiableAt ℝ (fun y => fderiv ℝ F y v) z := fun F hF v =>
      (((hF.contDiffAt ((isOpen_slab S).mem_nhds hz)).fderiv_right (m := ∞)
        (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have h1 : fderiv ℝ (E j - E' j) z es = fderiv ℝ (E j) z es - fderiv ℝ (E' j) z es := by
      rw [fderiv_sub (hd _ hE z hz) (hd _ hE' z hz)]
      rfl
    have h2 : lap ex (E j - E' j) z = lap ex (E j) z - lap ex (E' j) z := by
      unfold lap
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : (fun y => fderiv ℝ (E j - E' j) y (ex k)) =ᶠ[𝓝 z]
          (fun y => fderiv ℝ (E j) y (ex k)) - fun y => fderiv ℝ (E' j) y (ex k) := by
        filter_upwards [(isOpen_slab S).mem_nhds hz] with y hy
        rw [fderiv_sub (hd _ hE y hy) (hd _ hE' y hy)]
        rfl
      rw [heq.fderiv_eq, fderiv_sub (hd1 _ hE _) (hd1 _ hE' _)]
      rfl
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [h.heat_E j z hz, h'.heat_E j z hz]
  · obtain ⟨M, hM, hb⟩ := h.bound_E
    obtain ⟨M', hM', hb'⟩ := h'.bound_E
    refine ⟨M + M', ENNReal.add_ne_top.2 ⟨hM, hM'⟩, fun s hs => ?_⟩
    have : (fun x : Plane => ((E j (s, x) - E' j (s, x) : ℝ) : ℂ)) =
        (fun x => (E j (s, x) : ℂ)) - fun x => (E' j (s, x) : ℂ) := by
      funext x
      simp
    rw [this]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · refine le_of_eq_of_le (eLpNorm_congr_norm_ae ?_ ?_ (Eventually.of_forall fun x => ?_))
        (hb s hs j)
      · exact (Complex.continuous_ofReal.comp
          (contDiff_slice hE hs).continuous).aestronglyMeasurable
      · exact (contDiff_slice hE hs).continuous.aestronglyMeasurable
      · exact Complex.norm_real _
    · refine le_of_eq_of_le (eLpNorm_congr_norm_ae ?_ ?_ (Eventually.of_forall fun x => ?_))
        (hb' s hs j)
      · exact (Complex.continuous_ofReal.comp
          (contDiff_slice hE' hs).continuous).aestronglyMeasurable
      · exact (contDiff_slice hE' hs).continuous.aestronglyMeasurable
      · exact Complex.norm_real _

/-- Summing the components of `δF_{tj} = δAmp_j - ε_{jk}(δJ_k + δ∂^l F_{lk})` in `L²_x`. -/
private lemma sum_eLpNorm_le_of_decomp {G a b : Fin 2 → Plane → ℂ} {c : Fin 2 → Plane → ℂ}
    {d : Fin 2 → Fin 2 → Plane → ℂ} {M : Fin 2 → ℝ≥0∞}
    (hG : ∀ j x, G j x = a j x + b j x - ∑ k, (eps j k : ℂ) * (c k x + ∑ l, d l k x))
    (hd : ∀ l k, eLpNorm (d l k) 2 volume ≤ M l) :
    ∑ j, eLpNorm (G j) 2 volume ≤ ∑ j, eLpNorm (a j) 2 volume + ∑ j, eLpNorm (b j) 2 volume +
      2 * ∑ k, eLpNorm (c k) 2 volume + 4 * ∑ l, M l := by
  have heps : ∀ j k : Fin 2, ‖(eps j k : ℂ)‖ₑ ≤ 1 := by
    intro j k
    rw [← ofReal_norm, Complex.norm_real]
    refine ENNReal.ofReal_le_one.2 ?_
    unfold eps
    split_ifs <;> simp
  have hj : ∀ j, eLpNorm (G j) 2 volume ≤ eLpNorm (a j) 2 volume + eLpNorm (b j) 2 volume +
      ∑ k, (eLpNorm (c k) 2 volume + ∑ l, M l) := by
    intro j
    have hfun : G j = (a j + b j) -
        ∑ k, (eps j k : ℂ) • (c k + ∑ l, d l k) := by
      funext x
      simp [hG j x]
      ring
    rw [hfun]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) ?_)
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (eLpNorm_const_smul_le (c := (eps j k : ℂ))).trans
      ((mul_le_of_le_one_left zero_le (heps j k)).trans ?_)
    refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
    exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun l _ => hd l k)
  refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
  simp only [Fin.sum_univ_two]
  ring

/-! ### The quantities -/

/-- `‖s^{1/2} δF_{tx}(s)‖_{L²_x}`, summed over the components. -/
private noncomputable def elecNorm (E E' : Fin 2 → HPlane → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑ j, parNorm 0 (1 / 2) 0 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s

/-- `s^{1/2} ‖δ ∫ e^{(s-s')Δ} f(s') ds'‖_{L²_x}`, summed over the components. -/
private noncomputable def duhamelDiff (f f' : Fin 2 → HPlane → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
    ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (f j w : ℂ)) (s, x) -
      duhamel (fun w => (f' j w : ℂ)) (s, x)) 2 volume

private theorem elecNorm_eq (E E' : Fin 2 → HPlane → ℝ) (s : ℝ) :
    elecNorm E E' s = ENNReal.ofReal (√s) *
      ∑ j, eLpNorm (fun x : Plane => ((E j (s, x) - E' j (s, x) : ℝ) : ℂ)) 2 volume := by
  simp only [elecNorm, parNorm_zero_order, Finset.mul_sum, Real.sqrt_eq_rpow]

private theorem aemeasurable_elecNorm {lam S : ℝ} {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ} {Ψ Ψ' : HPlane → ℂ}
    (h : IsTensionSlice lam S X A φ E Ψ) (h' : IsTensionSlice lam S X' A' φ' E' Ψ') :
    AEMeasurable (elecNorm E E') (volume.restrict (Ioo 0 S)) :=
  Finset.aemeasurable_fun_sum _ fun j _ =>
    aemeasurable_parNorm contDiffOn_const (h.isBoundedHeat_sub h' j).smooth _ _ _

/-! ### Heat-times below `s_*` -/

/-- The logarithm `log(S/s_*)` is at least `1` when `1000 s_* < S`. -/
private theorem one_le_log_div {S s₀ : ℝ} (hS : 0 < S) (hs₀ : 0 < s₀) (h1000 : 1000 * s₀ < S) :
    1 ≤ Real.log (S / s₀) := by
  rw [Real.le_log_iff_exp_le (div_pos hS hs₀), le_div_iff₀ hs₀]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hs₀.le) h1000.le
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- The logarithmic bound for the size of the electric field of one tension slice. -/
private theorem exists_elec_bound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    (hE : ∃ C : ℝ≥0, ∀ (S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ)
      (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (s : ℝ) (p : ℝ≥0∞), 0 < S' →
      IsTensionSlice lam S' X A φ E Ψ → s ∈ Ioo 0 S' → 2 ≤ p →
      ∑ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) 0 p (fun z => (E j z : ℂ)) s ≤
        C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S'⁻¹)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ) (E₁ : Fin 2 → HPlane → ℝ)
      (Ψ₁ : HPlane → ℂ), IsTensionSlice lam S Y B ψ E₁ Ψ₁ → ∀ s ∈ Ioo 0 S,
      ∑ j, eLpNorm (fun x : Plane => (E₁ j (s, x) : ℂ)) 2 volume ≤
        ENNReal.ofReal (K * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))) := by
  obtain ⟨CE, hCE⟩ := hE
  obtain ⟨Cs, hCs⟩ := scalar_Linfty hlam
  set a : ℝ := S ^ (-(1 / 2) : ℝ) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hS.le _
  set KE : ℝ := CE * (Cs * a * (2 * a) + S⁻¹) with hKE
  have hKE0 : 0 ≤ KE := by positivity
  refine ⟨KE, hKE0, fun Y B ψ E₁ Ψ₁ hY s hs => ?_⟩
  set l : ℝ := Real.log (S / s) ^ (1 / 2 : ℝ) with hl
  have hl0 : 0 ≤ l := Real.rpow_nonneg (Real.log_nonneg ((one_le_div hs.1).2 hs.2.le)) _
  have h1 := hCE S Y B ψ E₁ Ψ₁ s 2 hS hY hs le_rfl
  have h2 : (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal : ℝ) = 0 := by norm_num
  simp only [h2, parNorm_zero_order, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h1
  refine h1.trans ?_
  have h3 := hCs (1 / 2) S Y B ψ s le_rfl hS hY.ext.mem hY.ext.toFlow hs
  have h4 := (hY.ext.basic hlam).2.2.2.1
  refine (mul_le_mul_right (add_le_add (mul_le_mul' h3 h4) le_rfl) _).trans ?_
  rw [← ha, ← ENNReal.ofReal_coe_nnreal (p := Cs), ← ENNReal.ofReal_coe_nnreal (p := CE),
    ← ENNReal.ofReal_mul Cs.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul CE.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 0 ≤ (S⁻¹ : ℝ) := by positivity
  have h6 : (Cs : ℝ) * (a * (1 + l)) * (2 * a) + S⁻¹ ≤
      (Cs * a * (2 * a) + S⁻¹) * (1 + l) := by
    nlinarith [mul_nonneg h5 hl0]
  rw [hKE, mul_assoc (CE : ℝ)]
  exact mul_le_mul_of_nonneg_left h6 CE.coe_nonneg

/-- The part of the norm over `(0, s_*)`, from the size of each of the two electric fields. -/
private theorem scaleNorm_below {lam S : ℝ} {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ} {Ψ Ψ' : HPlane → ℂ}
    (h : IsTensionSlice lam S X A φ E Ψ) (h' : IsTensionSlice lam S X' A' φ' E' Ψ')
    {s₀ : ℝ} (hs₀ : 0 < s₀) (h1000 : 1000 * s₀ < S) {KE : ℝ} (hKE0 : 0 ≤ KE)
    (hEb : ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ) (E₁ : Fin 2 → HPlane → ℝ)
      (Ψ₁ : HPlane → ℂ), IsTensionSlice lam S Y B ψ E₁ Ψ₁ → ∀ s ∈ Ioo 0 S,
      ∑ j, eLpNorm (fun x : Plane => (E₁ j (s, x) : ℂ)) 2 volume ≤
        ENNReal.ofReal (KE * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)))) :
    scaleNorm (Ioo 0 s₀) 2 (elecNorm E E') ≤ ENNReal.ofReal (12 * (2 * KE)) *
      ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
  have hs₀S : s₀ < S := by linarith
  have hlow : ∀ s ∈ Ioo 0 s₀,
      elecNorm E E' s ≤ ENNReal.ofReal (2 * KE * √s * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))) := by
    intro s hs
    have hsS' : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans hs₀S⟩
    have htri : ∑ j, eLpNorm (fun x : Plane => ((E j (s, x) - E' j (s, x) : ℝ) : ℂ)) 2 volume ≤
        ∑ j, eLpNorm (fun x : Plane => (E j (s, x) : ℂ)) 2 volume +
          ∑ j, eLpNorm (fun x : Plane => (E' j (s, x) : ℂ)) 2 volume := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have : (fun x : Plane => ((E j (s, x) - E' j (s, x) : ℝ) : ℂ)) =
          (fun x => (E j (s, x) : ℂ)) - fun x => (E' j (s, x) : ℂ) := by
        funext x
        simp
      rw [this]
      exact eLpNorm_sub_le one_le_two
    have hb := htri.trans (add_le_add (hEb _ _ _ _ _ h s hsS') (hEb _ _ _ _ _ h' s hsS'))
    have hl0 : 0 ≤ Real.log (S / s) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.log_nonneg ((one_le_div hsS'.1).2 hsS'.2.le)) _
    have hp : 0 ≤ KE * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) := mul_nonneg hKE0 (by linarith)
    rw [elecNorm_eq]
    refine (mul_le_mul_right hb _).trans_eq ?_
    rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  exact scaleNorm_two_le_of_log hs₀ h1000 (by positivity)
    ((aemeasurable_elecNorm h h').mono_set (Ioo_subset_Ioo_right hs₀S.le)) hlow

/-! ### Heat-times above `s_*` -/

/-- The size of `φ(s)` for `s > s_*`. -/
private theorem exists_scalar_bound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ),
      IsSmoothExt lam S X A φ → ∀ s₀ s : ℝ, 0 < s₀ → s₀ < s → s < S →
      1 ≤ Real.log (S / s₀) ^ (1 / 2 : ℝ) →
      eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≤
        K * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cs, hCs⟩ := scalar_Linfty hlam
  set a : ℝ := S ^ (-(1 / 2) : ℝ) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hS.le _
  refine ⟨Cs * ENNReal.ofReal (2 * a), by finiteness, fun X A φ hext s₀ s hs₀ hs h2 hLr1 => ?_⟩
  have hs0 : 0 < s := hs₀.trans hs
  have hsI : s ∈ Ioo 0 S := ⟨hs0, h2⟩
  set Lr : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hLr
  refine (hCs (1 / 2) S X A φ s le_rfl hS hext.mem hext.toFlow hsI).trans ?_
  have hl : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ Lr :=
    Real.rpow_le_rpow (Real.log_nonneg ((one_le_div hs0).2 h2.le))
      (Real.log_le_log (div_pos hS hs0) (div_le_div_of_nonneg_left hS.le hs₀ hs.le))
      (by norm_num)
  rw [← ha, mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have : a * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ a * (2 * Lr) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  linarith

/-- The difference `δφ(s)` for `s > s_*`, in `L² + L^∞`. -/
private theorem normL2Linf_scalar_sub_le {lam S : ℝ} (N M : ℕ) {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (hext : IsSmoothExt lam S X A φ) (hext' : IsSmoothExt lam S X' A' φ')
    (hS : 0 < S) {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s) (h2 : s < S)
    (hL1 : 1 ≤ ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ))) :
    normL2Linf (fun x : Plane => φ (s, x) - φ' (s, x)) ≤
      2 * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * distE0 N M S X X' A A' φ φ' := by
  obtain ⟨T, hST, hf, hf'⟩ := hext.common_flow hext'
  have hs0 : 0 < s := hs₀.trans hs
  have hsIoc : s ∈ Ioc 0 S := ⟨hs0, h2.le⟩
  set d := distE0 N M S X X' A A' φ φ' with hd
  set L : ℝ≥0∞ := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  obtain ⟨-, hd1, -, -, hd2⟩ := le_distE0_parts N M S X X' A A' φ φ'
  refine (phi_diff hST hf hf' hsIoc).trans ?_
  have hl : ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ L :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (Real.log_nonneg ((one_le_div hs0).2 h2.le))
      (Real.log_le_log (div_pos hS hs0) (div_le_div_of_nonneg_left hS.le hs₀ hs.le))
      (by norm_num))
  have hsc : scaleNorm (Ioo s S) 2 (parNormDiff A A' 0 2 2 φ φ') ≤ d :=
    (scaleNorm_mono_set (Ioo_subset_Ioo_left hs0.le) _ _).trans hd2
  refine (add_le_add (hd1.trans (le_mul_of_one_le_left' hL1)) (mul_le_mul' hl hsc)).trans_eq ?_
  rw [two_mul, add_mul]

/-- The `L²` and `L^∞` norms of `𝐃φ` are finite when its parabolic norms are. -/
private theorem covD_norms {A : HConn} {φ : HPlane → ℂ} {s : ℝ} (hs0 : 0 < s) {c3 : ℝ≥0∞}
    (hc3t : c3 ≠ ⊤)
    (hD'b : ∀ p : ℝ≥0∞, 2 ≤ p → parNorm A (-(p⁻¹).toReal) 1 p φ s ≤ c3) :
    ∑ k, eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) 2 volume ≤ c3 ∧
      (∀ k : Fin 2, eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) 2 volume ≠ ⊤) ∧
      (∀ k : Fin 2, eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) ⊤ volume ≠ ⊤) := by
  have h2s : ∑ k, eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) 2 volume ≤ c3 := by
    have := hD'b 2 le_rfl
    have h0 : (-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2 : ℝ) = 0 := by norm_num
    rwa [parNorm_one, h0, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at this
  have htop : ∀ k : Fin 2,
      eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) ⊤ volume ≠ ⊤ := by
    intro k
    have h1 := (hD'b ⊤ le_top).trans_lt hc3t.lt_top
    have h0 : (-((⊤ : ℝ≥0∞)⁻¹).toReal + 1 / 2 : ℝ) = 1 / 2 := by simp
    rw [parNorm_one, h0] at h1
    have h2 : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs0 _)).ne'
    intro hk
    have h3 : ∑ l, eLpNorm (fun x : Plane => covD A (ex l) φ (s, x)) ⊤ volume = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩
    rw [h3, ENNReal.mul_top h2] at h1
    exact lt_irrefl _ h1
  have h2top : ∀ k : Fin 2,
      eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) 2 volume ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hc3t ((Finset.single_le_sum
      (f := fun k => eLpNorm (fun x : Plane => covD A (ex k) φ (s, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans h2s)
  exact ⟨h2s, h2top, htop⟩

/-- The difference of the currents, from the sizes of `φ` and `δφ`. -/
private theorem sum_eLpNorm_current_sub_le {S s : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (hsT : s ∈ Ioo 0 S) (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (hφ' : ContDiffOn ℝ ∞ φ' (slab S)) {P Q c3 : ℝ≥0∞}
    (hΦ : eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≤ P)
    (hN : normL2Linf (fun x : Plane => φ (s, x) - φ' (s, x)) ≤ Q) (hc3t : c3 ≠ ⊤)
    (hD'b : ∀ p : ℝ≥0∞, 2 ≤ p → parNorm A' (-(p⁻¹).toReal) 1 p φ' s ≤ c3) :
    ∑ k, eLpNorm (fun x : Plane => (current A φ (ex k) (s, x) : ℂ) -
        (current A' φ' (ex k) (s, x) : ℂ)) 2 volume ≤
      P * (∑ k, eLpNorm (fun x : Plane =>
          covD A (ex k) φ (s, x) - covD A' (ex k) φ' (s, x)) 2 volume) +
        Q * (∑ k, eLpNorm (fun x : Plane => covD A' (ex k) φ' (s, x)) ⊤ volume + c3) := by
  obtain ⟨h2s, h2top, htop⟩ := covD_norms hsT.1 hc3t hD'b
  have hcφ : Continuous fun x : Plane => φ (s, x) := (contDiff_slice hφ hsT).continuous
  have hcφ' : Continuous fun x : Plane => φ' (s, x) := (contDiff_slice hφ' hsT).continuous
  have hcD : ∀ k, Continuous fun x : Plane => covD A (ex k) φ (s, x) := fun k =>
    (contDiff_slice (contDiffOn_covD (isOpen_slab S) hA hφ (ex k)) hsT).continuous
  have hcD' : ∀ k, Continuous fun x : Plane => covD A' (ex k) φ' (s, x) := fun k =>
    (contDiff_slice (contDiffOn_covD (isOpen_slab S) hA' hφ' (ex k)) hsT).continuous
  have hk : ∀ k, eLpNorm (fun x : Plane => (current A φ (ex k) (s, x) : ℂ) -
        (current A' φ' (ex k) (s, x) : ℂ)) 2 volume ≤
      P * eLpNorm (fun x : Plane =>
          covD A (ex k) φ (s, x) - covD A' (ex k) φ' (s, x)) 2 volume +
        Q * (eLpNorm (fun x : Plane => covD A' (ex k) φ' (s, x)) ⊤ volume +
          eLpNorm (fun x : Plane => covD A' (ex k) φ' (s, x)) 2 volume) := fun k =>
    (eLpNorm_current_sub_le hcφ hcφ' (hcD k) (hcD' k) (h2top k) (htop k)).trans
      (add_le_add (mul_le_mul_left hΦ _) (mul_le_mul_left hN _))
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl h2s) _)

/-- The pointwise in `s` bound for `δF_{tx}`, from the decomposition of the Ampère tension. -/
private theorem elecNorm_le_above {lam S : ℝ}
    (hamp : ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
      (Ψ : HPlane → ℂ), IsTensionSlice lam S X A φ E Ψ → ∀ j : Fin 2, ∀ z ∈ slab S,
      (ampField A φ E j z : ℂ) = duhamel (fun w => (highSource A φ j w : ℂ)) z +
        duhamel (fun w => (lowSource A φ j w : ℂ)) z)
    {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ}
    {Ψ Ψ' : HPlane → ℂ} (h : IsTensionSlice lam S X A φ E Ψ)
    (h' : IsTensionSlice lam S X' A' φ' E' Ψ') {s : ℝ} (hsI : s ∈ Ioo 0 S) {P Q c3 : ℝ≥0∞}
    (hΦ : eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≤ P)
    (hN : normL2Linf (fun x : Plane => φ (s, x) - φ' (s, x)) ≤ Q) (hc3t : c3 ≠ ⊤)
    (hD'b : ∀ p : ℝ≥0∞, 2 ≤ p → parNorm A' (-(p⁻¹).toReal) 1 p φ' s ≤ c3) :
    elecNorm E E' s ≤ duhamelDiff (highSource A φ) (highSource A' φ') s +
      duhamelDiff (lowSource A φ) (lowSource A' φ') s +
      (2 * P * parNormDiff A A' 0 1 2 φ φ' s +
        (2 * Q * (parNorm A' (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ' s + c3 * ENNReal.ofReal (√s)) +
          4 * parNorm 0 0 1 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) s)) := by
  obtain ⟨T, hST, hf, hf'⟩ := h.ext.common_flow h'.ext
  have hslabsub : slab S ⊆ slab T := prod_mono (Ioo_subset_Ioo_right hST.le) Subset.rfl
  have hA : ContDiffOn ℝ ∞ A (slab S) := hf.ym.smooth.mono hslabsub
  have hA' : ContDiffOn ℝ ∞ A' (slab S) := hf'.ym.smooth.mono hslabsub
  have hφ : ContDiffOn ℝ ∞ φ (slab S) := hf.smooth.mono hslabsub
  have hφ' : ContDiffOn ℝ ∞ φ' (slab S) := hf'.smooth.mono hslabsub
  set G : Fin 2 → HPlane → ℂ := fun j z => ((E j z - E' j z : ℝ) : ℂ) with hG
  set R : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (√s) with hR
  set Mg : ℝ → ℝ≥0∞ :=
    parNorm 0 0 1 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) with hMg
  set c : Fin 2 → Plane → ℂ := fun k x =>
    (current A φ (ex k) (s, x) : ℂ) - (current A' φ' (ex k) (s, x) : ℂ) with hc
  have hcur := sum_eLpNorm_current_sub_le hsI hA hA' hφ hφ' hΦ hN hc3t hD'b
  have hQs : parNorm A' (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ' s =
      R s * ∑ k, eLpNorm (fun x : Plane => covD A' (ex k) φ' (s, x)) ⊤ volume := by
    have h0 : (-((⊤ : ℝ≥0∞)⁻¹).toReal + 1 / 2 : ℝ) = 1 / 2 := by simp
    simp only [hR, parNorm_one, h0, Real.sqrt_eq_rpow]
  have hdecomp := sum_eLpNorm_le_of_decomp (G := fun j x => G j (s, x))
    (a := fun j x => duhamel (fun w => (highSource A φ j w : ℂ)) (s, x) -
      duhamel (fun w => (highSource A' φ' j w : ℂ)) (s, x))
    (b := fun j x => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
      duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x))
    (c := c)
    (d := fun l k x => (fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l) : ℂ) -
      (fderiv ℝ (curv A' (ex l) (ex k)) (s, x) (ex l) : ℂ))
    (M := fun l => eLpNorm (fun x : Plane => covD 0 (ex l)
      (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (s, x)) 2 volume)
    (fun j x => by
      have hmem : ((s, x) : HPlane) ∈ slab S := mem_slab.2 hsI
      have e1 := hamp X A φ E Ψ h j _ hmem
      have e2 := hamp X' A' φ' E' Ψ' h' j _ hmem
      unfold ampField at e1 e2
      push_cast at e1 e2
      simp only [hG, hc, Complex.ofReal_sub]
      simp only [Fin.sum_univ_two] at e1 e2 ⊢
      linear_combination e1 - e2)
    (fun l k => eLpNorm_fderiv_curv_sub_le hA hA' hsI l k)
  have hMs : ENNReal.ofReal (√s) * ∑ l, eLpNorm (fun x : Plane => covD 0 (ex l)
      (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (s, x)) 2 volume = Mg s := by
    simp only [hMg, parNorm_one, zero_add, Real.sqrt_eq_rpow]
  have hP1s : parNormDiff A A' 0 1 2 φ φ' s = R s * ∑ k, eLpNorm (fun x : Plane =>
      covD A (ex k) φ (s, x) - covD A' (ex k) φ' (s, x)) 2 volume := by
    simp only [hR, parNormDiff_one_order, zero_add, Real.sqrt_eq_rpow]
  have hHs : ∀ f f' : Fin 2 → HPlane → ℝ, duhamelDiff f f' s = R s * ∑ j, eLpNorm (fun x : Plane =>
      duhamel (fun w => (f j w : ℂ)) (s, x) -
        duhamel (fun w => (f' j w : ℂ)) (s, x)) 2 volume := fun f f' => by
    simp only [duhamelDiff, hR, Real.sqrt_eq_rpow]
  rw [elecNorm_eq]
  refine (mul_le_mul_right (hdecomp.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_right hcur 2)) le_rfl)) _).trans_eq ?_
  rw [hHs, hHs, hP1s, hQs, ← hMs]
  simp only [hR]
  ring

/-- The `L²_{ds/s}` norm of a pointwise bound of the shape of `elecNorm_le_above`. -/
private theorem scaleNorm_le_of_pointwise {a b : ℝ} {F H Lo P Q R Mg : ℝ → ℝ≥0∞}
    {c1 c2 c3 h l p q r m : ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (Ioo a b)))
    (hpt : ∀ s ∈ Ioo a b, F s ≤ H s + Lo s + (c1 * P s + (c2 * (Q s + c3 * R s) + 4 * Mg s)))
    (hP : AEMeasurable P (volume.restrict (Ioo a b)))
    (hQ : AEMeasurable Q (volume.restrict (Ioo a b)))
    (hR : AEMeasurable R (volume.restrict (Ioo a b)))
    (hM : AEMeasurable Mg (volume.restrict (Ioo a b)))
    (hc1 : c1 ≠ ⊤) (hc2 : c2 ≠ ⊤) (hc3 : c3 ≠ ⊤)
    (bH : scaleNorm (Ioo a b) 2 H ≤ h) (bLo : scaleNorm (Ioo a b) 2 Lo ≤ l)
    (bP : scaleNorm (Ioo a b) 2 P ≤ p) (bQ : scaleNorm (Ioo a b) 2 Q ≤ q)
    (bR : scaleNorm (Ioo a b) 2 R ≤ r) (bM : scaleNorm (Ioo a b) 2 Mg ≤ m) :
    scaleNorm (Ioo a b) 2 F ≤ h + l + (c1 * p + (c2 * (q + c3 * r) + 4 * m)) := by
  refine (scaleNorm_mono measurableSet_Ioo hF hpt).trans ?_
  refine (scaleNorm_add_le one_le_two _ _).trans (add_le_add
    ((scaleNorm_add_le one_le_two _ _).trans (add_le_add bH bLo)) ?_)
  refine (scaleNorm_add_le one_le_two _ _).trans (add_le_add
    ((scaleNorm_const_mul_le_of_ne_top hc1 hP).trans (mul_le_mul_right bP _)) ?_)
  refine (scaleNorm_add_le one_le_two _ _).trans (add_le_add ?_ ?_)
  · refine (scaleNorm_const_mul_le_of_ne_top hc2 (hQ.add (hR.const_mul c3))).trans
      (mul_le_mul_right ?_ _)
    exact (scaleNorm_add_le one_le_two _ _).trans (add_le_add bQ
      ((scaleNorm_const_mul_le_of_ne_top hc3 hR).trans (mul_le_mul_right bR _)))
  · exact (scaleNorm_const_mul_le_of_ne_top (by simp) hM).trans (mul_le_mul_right bM _)

/-- The arithmetic which adds the bounds below and above `s_*`. -/
private theorem sum_bounds_le {L z d K0 CH CL KΦ Cst D2 CD r Cm K : ℝ≥0∞} (hL1 : 1 ≤ L)
    (hK : K = K0 + CH + CL + 2 * KΦ + 4 * (Cst * D2 + CD * D2 * r) + 4 * Cm) :
    K0 * L * z + (CH * L * (z + d) + CL * d +
        (2 * KΦ * L * d + (4 * L * d * (Cst * D2 + CD * D2 * r) + 4 * (Cm * L * (z + d))))) ≤
      (K + 1) * L * (z + d) := by
  set c2 : ℝ≥0∞ := 4 * L * d with hc2
  set W := L * (z + d) with hW
  have hzW : L * z ≤ W := mul_le_mul_right le_self_add _
  have hdW : L * d ≤ W := mul_le_mul_right le_add_self _
  have hd' : d ≤ W := (le_add_self : d ≤ z + d).trans (le_mul_of_one_le_left' hL1)
  have t1 : K0 * L * z ≤ K0 * W := by
    rw [mul_assoc]
    exact mul_le_mul_right hzW _
  have t2 : (CH : ℝ≥0∞) * L * (z + d) = CH * W := mul_assoc _ _ _
  have t3 : (CL : ℝ≥0∞) * d ≤ CL * W := mul_le_mul_right hd' _
  have t4 : 2 * KΦ * L * d ≤ 2 * KΦ * W := by
    rw [mul_assoc]
    exact mul_le_mul_right hdW _
  have t5 : c2 * (Cst * D2 + CD * D2 * r) ≤ 4 * (Cst * D2 + CD * D2 * r) * W := by
    rw [hc2, mul_assoc 4, mul_right_comm 4]
    exact mul_le_mul_right hdW _
  have t6 : 4 * ((Cm : ℝ≥0∞) * L * (z + d)) = 4 * Cm * W := by
    rw [hW]
    ring
  rw [mul_assoc (K + 1)]
  refine (add_le_add t1 (add_le_add (add_le_add t2.le t3)
    (add_le_add t4 (add_le_add t5 t6.le)))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (le_self_add : K ≤ K + 1) W)
  rw [hK]
  ring

/-! ### The bound -/

/-- **Electric field difference bound without derivatives** (`eq:Ftx-diff`, `n = 0`), from the
decomposition of the Ampère tension field, the bounds for its two parts and the pointwise bound for
the electric field. -/
theorem scaleNorm_elec_diff_zero_of {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ)
    (hamp : ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
      (Ψ : HPlane → ℂ), IsTensionSlice lam S X A φ E Ψ → ∀ j : Fin 2, ∀ z ∈ slab S,
      (ampField A φ E j z : ℂ) = duhamel (fun w => (highSource A φ j w : ℂ)) z +
        duhamel (fun w => (lowSource A φ j w : ℂ)) z)
    (hH : ∃ C : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (s₀ : ℝ),
      IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' → 0 < s₀ → s₀ < S / 1000 →
      supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
          ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (highSource A φ j w : ℂ)) (s, x) -
            duhamel (fun w => (highSource A' φ' j w : ℂ)) (s, x)) 2 volume) +
        scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
          ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (highSource A φ j w : ℂ)) (s, x) -
            duhamel (fun w => (highSource A' φ' j w : ℂ)) (s, x)) 2 volume) ≤
        C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ'))
    (hL : ∃ C : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ),
      IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
      supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
          ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
            duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x)) 2 volume) +
        scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
          ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
            duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x)) 2 volume) ≤
        C * distE0 N M S X X' A A' φ φ')
    (hE : ∃ C : ℝ≥0, ∀ (S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ)
      (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (s : ℝ) (p : ℝ≥0∞), 0 < S' →
      IsTensionSlice lam S' X A φ E Ψ → s ∈ Ioo 0 S' → 2 ≤ p →
      ∑ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) 0 p (fun z => (E j z : ℂ)) s ≤
        C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S'⁻¹)) :
    ∃ C : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ)
      (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ), IsTensionSlice lam S X A φ E Ψ →
      IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ → s₀ < S / 1000 →
      scaleNorm (Ioo 0 S) 2
          (fun s => ∑ j, parNorm 0 (1 / 2) 0 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
        C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨CH, hCH⟩ := hH
  obtain ⟨CL, hCL⟩ := hL
  obtain ⟨KE, hKE0, hEb⟩ := exists_elec_bound hlam hS hE
  obtain ⟨KΦ, hKΦt, hKΦ⟩ := exists_scalar_bound hlam hS
  obtain ⟨Cm, hCm⟩ := magField_diff (S := S) hlam 0 N M
  obtain ⟨Cst, hCst⟩ := covD_strichartz (p := ⊤) (by simp)
  obtain ⟨CD, hCD⟩ := IsSmoothExt.parNorm_scalar_le 0
  set D2 : ℝ≥0∞ := ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hD2
  set K : ℝ≥0∞ := ENNReal.ofReal (12 * (2 * KE)) + CH + CL + 2 * KΦ +
    4 * (Cst * D2 + CD * D2 * ENNReal.ofReal (√S)) + 4 * Cm with hK
  have hKt : K ≠ ⊤ := by
    rw [hK, hD2]
    finiteness
  refine ⟨(K + 1).toNNReal, fun X X' A A' φ φ' E E' Ψ Ψ' s₀ h h' hs₀ hsS => ?_⟩
  have hK1 : ((K + 1).toNNReal : ℝ≥0∞) = K + 1 :=
    ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hKt, ENNReal.one_ne_top⟩)
  rw [hK1]
  set d := distE0 N M S X X' A A' φ φ' with hd
  set Lr : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hLr
  set L : ℝ≥0∞ := ENNReal.ofReal Lr with hL
  set z : ℝ≥0∞ := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  have h1000 : 1000 * s₀ < S := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000)] at hsS
    linarith
  have hs₀S : s₀ < S := by linarith
  have hlog1 := one_le_log_div hS hs₀ h1000
  have hLr1 : 1 ≤ Lr := Real.one_le_rpow hlog1 (by norm_num)
  have hL1 : 1 ≤ L := ENNReal.one_le_ofReal.2 hLr1
  rcases eq_or_ne d ⊤ with hdt | hdt
  · have h0 : (K + 1) * L ≠ 0 :=
      mul_ne_zero (by simp) (zero_lt_one.trans_le hL1).ne'
    rw [hdt, add_top, ENNReal.mul_top h0]
    exact le_top
  have hext := h.ext
  have hext' := h'.ext
  obtain ⟨-, -, hF', hD', -⟩ := hext'.basic hlam
  have hFm := aemeasurable_elecNorm h h'
  -- Step 1: heat-times below `s₀`
  have hbelow : scaleNorm (Ioo 0 s₀) 2 (elecNorm E E') ≤
      ENNReal.ofReal (12 * (2 * KE)) * L * z :=
    scaleNorm_below h h' hs₀ h1000 hKE0 hEb
  -- Step 2: heat-times above `s₀`, pointwise in `s`
  set c3 : ℝ≥0∞ := CD * D2 with hc3
  have hc3t : c3 ≠ ⊤ := by
    rw [hc3, hD2]
    finiteness
  have hpt : ∀ s ∈ Ioo s₀ S,
      elecNorm E E' s ≤ duhamelDiff (highSource A φ) (highSource A' φ') s +
        duhamelDiff (lowSource A φ) (lowSource A' φ') s +
        (2 * KΦ * L * parNormDiff A A' 0 1 2 φ φ' s +
          (4 * L * d * (parNorm A' (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ' s +
              c3 * ENNReal.ofReal (√s)) +
            4 * parNorm 0 0 1 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) s)) := by
    intro s hs
    have hs0 : 0 < s := hs₀.trans hs.1
    have h1 := elecNorm_le_above hamp h h' ⟨hs0, hs.2⟩
      (hKΦ X A φ hext s₀ s hs₀ hs.1 hs.2 hLr1)
      (normL2Linf_scalar_sub_le N M hext hext' hS hs₀ hs.1 hs.2 hL1) hc3t
      (fun p hp => (hCD lam S X' A' φ' p s hlam hext' hp ⟨hs0, hs.2.le⟩).trans
        (mul_le_mul_right hD' _))
    rw [show 2 * KΦ * L = 2 * (KΦ * L) by ring,
      show 4 * L * d = 2 * (2 * L * d) by ring]
    exact h1
  -- Step 3: the norm of the pointwise bound
  obtain ⟨T, hST, hf, hf'⟩ := hext.common_flow hext'
  have hslabsub : slab S ⊆ slab T := prod_mono (Ioo_subset_Ioo_right hST.le) Subset.rfl
  have hA : ContDiffOn ℝ ∞ A (slab S) := hf.ym.smooth.mono hslabsub
  have hA' : ContDiffOn ℝ ∞ A' (slab S) := hf'.ym.smooth.mono hslabsub
  have hφ : ContDiffOn ℝ ∞ φ (slab S) := hf.smooth.mono hslabsub
  have hφ' : ContDiffOn ℝ ∞ φ' (slab S) := hf'.smooth.mono hslabsub
  have hIsub : Ioo s₀ S ⊆ Ioo 0 S := Ioo_subset_Ioo_left hs₀.le
  have hMm : AEMeasurable
      (parNorm 0 0 1 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ)))
      (volume.restrict (Ioo s₀ S)) := by
    refine (aemeasurable_parNorm contDiffOn_const ?_ _ _ _).mono_set hIsub
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_magField (isOpen_slab S) hA).sub (contDiffOn_magField (isOpen_slab S) hA'))
  have habove := scaleNorm_le_of_pointwise (hFm.mono_set hIsub) hpt
    ((aemeasurable_parNormDiff hA hA' hφ hφ' _ _ _).mono_set hIsub)
    ((aemeasurable_parNorm hA' hφ' _ _ _).mono_set hIsub)
    (show AEMeasurable (fun s : ℝ => ENNReal.ofReal (√s)) (volume.restrict (Ioo s₀ S)) by
      fun_prop)
    hMm (show 2 * KΦ * L ≠ ⊤ by rw [hL]; finiteness) (show 4 * L * d ≠ ⊤ by rw [hL]; finiteness)
    hc3t
    ((scaleNorm_mono_set (Ioo_subset_Ioo_left hs₀.le) _ _).trans
      (le_add_self.trans (hCH X X' A A' φ φ' s₀ hext hext' hs₀ hsS)))
    ((scaleNorm_mono_set (Ioo_subset_Ioo_left hs₀.le) _ _).trans
      (le_add_self.trans (hCL X X' A A' φ φ' hext hext')))
    ((scaleNorm_mono_set hIsub _ _).trans (le_distE0_parts N M S X X' A A' φ φ').2.2.2.1)
    ((scaleNorm_mono_set hIsub _ _).trans
      ((hCst S X' A' φ' hS hext'.toFlow hF').trans (mul_le_mul_right hD' _)))
    ((scaleNorm_mono_set hIsub _ _).trans (scaleNorm_two_sqrt hS.le).le)
    ((scaleNorm_mono_set hIsub _ _).trans
      (le_add_self.trans (hCm X X' A A' φ φ' s₀ hext hext' hs₀ hsS)))
  -- Step 4: conclusion
  refine (scaleNorm_le_split hs₀ hs₀S.le one_le_two (elecNorm E E')).trans
    ((add_le_add hbelow habove).trans ?_)
  exact sum_bounds_le hL1 hK

end Magnetic
