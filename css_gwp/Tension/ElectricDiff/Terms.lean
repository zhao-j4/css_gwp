module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.LowHigh
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import css_gwp.Tension.SchrodingerDiff.Terms
import css_gwp.Caloric.MagneticDiff.Energy

/-!
# Section 6: the terms in the difference of the electric fields

The slice estimates behind `eq:Ftx-diff`: the difference of the charge currents
`Im(φ̄ 𝐃φ)` and of `∇F₁₂`, and the contribution of the heat-times below `s_*`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A sum over the words of length one. -/
theorem sum_words_one {β : Type*} [AddCommMonoid β] (f : List (Fin 2) → β) :
    ∑ J : Fin 1 → Fin 2, f (List.ofFn J) = ∑ l, f [l] :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ (fun l => f [l]) fun J => by
    simp [List.ofFn_succ]

/-- One covariant derivative of a difference. -/
theorem parNormDiff_one_order (A A' : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (p : ℝ≥0∞)
    (U U' : HPlane → ℂ) (s : ℝ) : parNormDiff A A' α 1 p U U' s =
      ENNReal.ofReal (s ^ (α + 1 / 2)) *
        ∑ l, eLpNorm (fun x : Plane => covD A (ex l) U (s, x) - covD A' (ex l) U' (s, x)) p
          volume := by
  unfold parNormDiff
  rw [sum_words_one fun J => eLpNorm (fun x : Plane =>
    iterCovD A ex J U (s, x) - iterCovD A' ex J U' (s, x)) p volume, Nat.cast_one]
  rfl

/-- The difference of the charge currents, `δ Im(φ̄ 𝐃_vφ)`, in `L²_x`. -/
theorem eLpNorm_current_sub_le {φ φ' D D' : Plane → ℂ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (hD : Continuous D) (hD' : Continuous D') (h2 : eLpNorm D' 2 volume ≠ ⊤)
    (ht : eLpNorm D' ⊤ volume ≠ ⊤) :
    eLpNorm (fun x => (((conj (φ x) * D x).im : ℝ) : ℂ) - (((conj (φ' x) * D' x).im : ℝ) : ℂ)) 2
        volume ≤
      eLpNorm φ ⊤ volume * eLpNorm (fun x => D x - D' x) 2 volume +
        normL2Linf (fun x => φ x - φ' x) * (eLpNorm D' ⊤ volume + eLpNorm D' 2 volume) := by
  have hdD : Continuous fun x => D x - D' x := hD.sub hD'
  have hdφ : Continuous fun x => φ x - φ' x := hφ.sub hφ'
  have hle : eLpNorm (fun x => (((conj (φ x) * D x).im : ℝ) : ℂ) -
        (((conj (φ' x) * D' x).im : ℝ) : ℂ)) 2 volume ≤
      eLpNorm (fun x => ‖φ x * (D x - D' x)‖ + ‖(φ x - φ' x) * D' x‖) 2 volume := by
    refine eLpNorm_mono_real (by fun_prop) fun x => ?_
    have h : (conj (φ x) * D x).im - (conj (φ' x) * D' x).im =
        (conj (φ x) * (D x - D' x) + conj (φ x - φ' x) * D' x).im := by
      rw [← Complex.sub_im, map_sub]
      congr 1
      ring
    rw [← Complex.ofReal_sub, h, Complex.norm_real, Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans_eq ?_)
    simp only [norm_mul, RCLike.norm_conj]
  refine hle.trans ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_))
  · rw [eLpNorm_norm _ (by fun_prop)]
    exact eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2) hφ.aestronglyMeasurable
      hdD.aestronglyMeasurable
  · rw [eLpNorm_norm _ (by fun_prop)]
    exact eLpNorm_mul_le_normL2Linf _ _ hD' h2 ht

/-- `δ ∂_l F_{l'k}` is bounded by `δ ∂_l F₁₂`. -/
theorem eLpNorm_fderiv_curv_sub_le {S s : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S)) (hs : s ∈ Ioo 0 S)
    (l k : Fin 2) :
    eLpNorm (fun x : Plane => (fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l) : ℂ) -
        (fderiv ℝ (curv A' (ex l) (ex k)) (s, x) (ex l) : ℂ)) 2 volume ≤
      eLpNorm (fun x : Plane => covD 0 (ex l)
        (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (s, x)) 2 volume := by
  have hcurv : ∀ (B : HPlane → HPlane →L[ℝ] ℝ), curv B (ex l) (ex k) =
      fun z => eps l k * magField B z := fun B => funext fun z => by
    fin_cases l <;> fin_cases k <;> simp [curv, magField, eps]
  have heps : ‖eps l k‖ ≤ 1 := by
    unfold eps
    split_ifs <;> simp
  have hd : ∀ (B : HPlane → HPlane →L[ℝ] ℝ), ContDiffOn ℝ ∞ B (slab S) → ∀ x : Plane,
      DifferentiableAt ℝ (magField B) (s, x) := fun B hB x =>
    ((contDiffOn_magField (isOpen_slab S) hB).contDiffAt
      ((isOpen_slab S).mem_nhds (mem_slab.2 hs))).differentiableAt (by simp)
  have hpt : ∀ x : Plane, (fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l) : ℂ) -
      (fderiv ℝ (curv A' (ex l) (ex k)) (s, x) (ex l) : ℂ) =
      (eps l k : ℂ) * covD 0 (ex l)
        (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (s, x) := by
    intro x
    have h1 := hd A hA x
    have h2 := hd A' hA' x
    have h3 : HasFDerivAt (fun z => ((magField A z - magField A' z : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (magField A) (s, x) - fderiv ℝ (magField A') (s, x)))
        (s, x) :=
      Complex.ofRealCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.sub h2.hasFDerivAt)
    have h4 : covD 0 (ex l) (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (s, x) =
        ((fderiv ℝ (magField A) (s, x) (ex l) -
          fderiv ℝ (magField A') (s, x) (ex l) : ℝ) : ℂ) := by
      rw [covD, h3.fderiv]
      simp
    rw [h4, hcurv, hcurv, fderiv_const_mul h1, fderiv_const_mul h2]
    simp only [smul_apply, smul_eq_mul]
    push_cast
    ring
  have hfun := funext hpt
  rw [hfun]
  refine (eLpNorm_const_smul_le (c := (eps l k : ℂ))).trans (mul_le_of_le_one_left zero_le ?_)
  rw [← ofReal_norm, Complex.norm_real]
  exact ENNReal.ofReal_le_one.2 heps

/-- The heat-times below `s_*`: if `F(s) ≤ K s^{1/2} (1 + log^{1/2}(S/s))` then
`‖F‖_{L²_{ds/s}(0, s_*)} ≤ 12 K s_*^{1/2} log^{1/2}(S/s_*)`. -/
theorem scaleNorm_two_le_of_log {S s₀ K : ℝ} (hs₀ : 0 < s₀) (hS : 1000 * s₀ < S) (hK : 0 ≤ K)
    {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (Ioo 0 s₀)))
    (h : ∀ s ∈ Ioo 0 s₀,
      F s ≤ ENNReal.ofReal (K * √s * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)))) :
    scaleNorm (Ioo 0 s₀) 2 F ≤ ENNReal.ofReal (12 * K) *
      ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
  set L : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hL
  have hS0 : 0 < S := lt_trans (by positivity) hS
  have hlog1 : 1 ≤ Real.log (S / s₀) := by
    rw [Real.le_log_iff_exp_le (div_pos hS0 hs₀), le_div_iff₀ hs₀]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs₀.le) hS.le
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hL1 : 1 ≤ L := Real.one_le_rpow hlog1 (by norm_num)
  set c : ℝ := s₀ ^ (1 / 4 : ℝ) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hs₀.le _
  -- the pointwise bound by two powers of `s`
  have hpt : ∀ s ∈ Ioo 0 s₀, F s ≤ ENNReal.ofReal (2 * K * L) * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) +
      ENNReal.ofReal (2 * K * c) * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hq : 1 ≤ s₀ / s := (one_le_div hs0).2 hs.2.le
    have hsplit : Real.log (S / s) = Real.log (S / s₀) + Real.log (s₀ / s) := by
      rw [← Real.log_mul (div_pos hS0 hs₀).ne' (div_pos hs₀ hs0).ne']
      congr 1
      field_simp
    have h2 : Real.log (s₀ / s) ^ (1 / 2 : ℝ) ≤ 2 * (s₀ / s) ^ (1 / 4 : ℝ) := by
      have h3 := Real.log_le_rpow_div (div_pos hs₀ hs0).le (ε := 1 / 2) (by norm_num)
      have h4 : (s₀ / s) ^ (1 / 2 : ℝ) = ((s₀ / s) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hs₀ hs0).le]
        norm_num
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity), mul_pow]
      rw [h4] at h3
      linarith [sq_nonneg ((s₀ / s) ^ (1 / 4 : ℝ))]
    have h5 : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ L + 2 * (s₀ / s) ^ (1 / 4 : ℝ) := by
      rw [hsplit]
      refine le_trans ?_ (add_le_add le_rfl h2)
      exact Real.rpow_add_le_add_rpow (zero_le_one.trans hlog1) (Real.log_nonneg hq)
        (by norm_num) (by norm_num)
    have h6 : √s * (s₀ / s) ^ (1 / 4 : ℝ) = c * s ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hs₀.le hs0.le, hc,
        show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hs0]
      field_simp
    refine (h s hs).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show s ^ (1 / 2 : ℝ) = √s from (Real.sqrt_eq_rpow s).symm]
    calc K * √s * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))
        ≤ K * √s * (2 * L + 2 * (s₀ / s) ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = 2 * K * L * √s + 2 * K * (√s * (s₀ / s) ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [h6]; ring
  have hm : ∀ β : ℝ, AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ β))
      (volume.restrict (Ioo 0 s₀)) := fun β =>
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ β)).aemeasurable
  have hb : ∀ {β a : ℝ}, 0 < β → 0 ≤ a →
      scaleNorm (Ioo 0 s₀) 2 (fun s => ENNReal.ofReal a * ENNReal.ofReal (s ^ β)) ≤
        ENNReal.ofReal a * (ENNReal.ofReal (max 1 β⁻¹) * ENNReal.ofReal (s₀ ^ β)) :=
    fun {β a} hβ _ => (scaleNorm_const_mul_le (Real.toNNReal a) (hm β)).trans
      (mul_le_mul_right (scaleNorm_rpow_le hβ hs₀ one_le_two) _)
  refine (scaleNorm_mono measurableSet_Ioo hF hpt).trans
    ((scaleNorm_add_le one_le_two _ _).trans ((add_le_add
      (hb (by norm_num) (by positivity)) (hb (by norm_num) (by positivity))).trans ?_))
  have hcc : c * s₀ ^ (1 / 4 : ℝ) = s₀ ^ (1 / 2 : ℝ) := by
    rw [hc, ← Real.rpow_add hs₀]
    norm_num
  have h2m : max (1 : ℝ) (1 / 2)⁻¹ = 2 := by norm_num
  have h4m : max (1 : ℝ) (1 / 4)⁻¹ = 4 := by norm_num
  rw [h2m, h4m]
  have hz : (0 : ℝ) ≤ s₀ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs₀.le _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : 2 * K * c * (4 * s₀ ^ (1 / 4 : ℝ)) = 8 * K * s₀ ^ (1 / 2 : ℝ) := by
    rw [← hcc]
    ring
  rw [h7]
  have h8 : 0 ≤ K * s₀ ^ (1 / 2 : ℝ) := mul_nonneg hK hz
  nlinarith [mul_le_mul_of_nonneg_left hL1 h8]

end Magnetic
