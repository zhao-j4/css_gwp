module

public import css_gwp.Difference.Defs
public import css_gwp.Strichartz.Defs
public import css_gwp.Caloric.ExtDefs
import css_gwp.Difference.RoughEstimate
import css_gwp.Difference.RoughDifference
import css_gwp.Difference.GaussTransport
import css_gwp.Difference.Gronwall
import css_gwp.Difference.Uniqueness.Tools

/-!
# Unconditional uniqueness (Theorem 10.8)

Two solutions of (CSS-DT) in `C_t 𝔈` with equivalent data are equivalent. The localised distance
`y(t) = ∫ η² (|φ - φ'|² + |A - A'|²)` satisfies `y' ≤ C (1 + |log(y + δ)|) (y + δ)` while `y ≤ 1`,
and the non-linear Gronwall inequality gives `y → 0` as `δ → 0`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open RoughC

/-- Equivalent initial data have the same Gauss tension field. -/
private lemma gauss_eq_of_equiv {X X' : FEConfig} (h : X.Equiv X') : X.G =ᵐ[volume] X'.G := by
  have hda : ∀ j k, X.da j k =ᵐ[volume] X'.da j k := fun j k => by
    have h1 := (X.weak_da j k).congr_ae (f' := X'.a k) (g' := X.da j k)
      (by rw [Measure.restrict_univ]; exact h.1 k) EventuallyEq.rfl
    have h2 := h1.ae_unique isOpen_univ (X'.weak_da j k)
    rwa [Measure.restrict_univ] at h2
  filter_upwards [h.2, hda 0 1, hda 1 0] with x h1 h2 h3
  simp only [FEConfig.G, gaussTension, FEConfig.F, h1, h2, h3]

/-- The differential inequality for the localised distance, with a constant which does not depend
on the cut-off. -/
private lemma exists_deriv_le {lam T : ℝ} (hT : 0 ≤ T) {X X' : ℝ → FEConfig}
    (h : IsSolutionDT lam (Icc 0 T) X) (h' : IsSolutionDT lam (Icc 0 T) X')
    (h0 : (X 0).Equiv (X' 0)) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (η : Plane → ℝ) (δ : ℝ), ContDiff ℝ ∞ η →
      HasCompactSupport η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 < δ → δ ≤ 1 →
      (∀ x, ‖fderiv ℝ η x‖ ≤ δ) → (∀ x, 4 / δ ≤ ‖x‖ → η x = 0) →
      ∀ t ∈ Ioo 0 T, cutSq η (X t) (X' t) ≤ 1 →
        ∃ D : ℝ, HasDerivAt (fun r => cutSq η (X r) (X' r)) D t ∧
          D ≤ κ * ((1 + |Real.log (cutSq η (X t) (X' t) + δ)|) *
            (cutSq η (X t) (X' t) + δ)) := by
  obtain ⟨E, hE⟩ := exists_energy_le hT h.continuousOn
  obtain ⟨E', hE'⟩ := exists_energy_le hT h'.continuousOn
  obtain ⟨C1, hC1⟩ := cutSq_deriv lam
  obtain ⟨C2, hC2⟩ := cutSq_source_le (max E E')
  have hG : ∀ r ∈ Icc 0 T, (X r).G =ᵐ[volume] (X' r).G := fun r hr =>
    (h.gauss_eq hr).trans ((gauss_eq_of_equiv h0).trans (h'.gauss_eq hr).symm)
  refine ⟨C2 * (1 + C1) ^ 2, by positivity,
    fun η δ hη hηc h01 hδ hδ1 hgrad hsupp t ht hy => ?_⟩
  obtain ⟨D, hD, hle⟩ := hC1 T X X' η t h h' hG hη hηc (fun x => (h01 x).1) ht
  refine ⟨D, hD, ?_⟩
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsrc := hC2 (X t) (X' t) η δ ((hE t htI).trans (by exact_mod_cast le_max_left E E'))
    ((hE' t htI).trans (by exact_mod_cast le_max_right E E')) hη h01 hδ hδ1 hgrad hsupp hy C1
  set y := cutSq η (X t) (X' t) with hydef
  have hy0 : 0 ≤ y := integral_nonneg fun x => by
    have : 0 ≤ ∑ k, ((X t).a k x - (X' t).a k x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  set Z := (1 + |Real.log (y + δ)|) * (y + δ) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (by positivity) (by linarith)
  set Q : ℝ≥0∞ := ∑ j, ∑ k,
    eLpNorm (fun x => η x * ((X t).da j k x - (X' t).da j k x)) 2 volume ^ 2 with hQ
  have hQt : Q ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun k _ => ENNReal.pow_ne_top ?_
    have hd : MemLp (fun x => (X t).da j k x - (X' t).da j k x) 2 volume :=
      ((X t).memLp_da j k).sub ((X' t).memLp_da j k)
    refine ((eLpNorm_mono (g := fun x => (X t).da j k x - (X' t).da j k x)
      (hη.continuous.aestronglyMeasurable.fun_mul hd.aestronglyMeasurable) fun x => ?_).trans_lt
      hd.eLpNorm_lt_top).ne
    rw [norm_mul, Real.norm_of_nonneg (h01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2
  have h1 := hle.trans hsrc
  clear_value Z
  have e : Q / 2 + (C2 : ℝ≥0∞) * (1 + C1) ^ 2 * ENNReal.ofReal Z =
      ENNReal.ofReal (Q.toReal / 2 + C2 * (1 + C1) ^ 2 * Z) := by
    have h2 : (1 + (C1 : ℝ≥0∞)) = ENNReal.ofReal (1 + (C1 : ℝ)) := by
      rw [ENNReal.ofReal_add zero_le_one C1.coe_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_coe_nnreal]
    have h3 : 0 ≤ (C2 : ℝ) * (1 + C1) ^ 2 := by positivity
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg h3 hZ0),
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hQt, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul h3, ENNReal.ofReal_mul C2.coe_nonneg,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, h2]
  rw [e, ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (by positivity) (mul_nonneg (by positivity) hZ0))] at h1
  have h3 : 0 ≤ Q.toReal := ENNReal.toReal_nonneg
  linarith

/-- The bound for the localised distance, which tends to zero with `δ`. -/
private lemma cutSq_le {T κ δ : ℝ} (hT : 0 ≤ T) (hκ : 0 ≤ κ) {y : ℝ → ℝ}
    (hc : ContinuousOn y (Icc 0 T)) (hy : ∀ t, 0 ≤ y t) (hy0 : y 0 = 0) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hsmall : κ * T < Real.log (Real.log (1 / (δ * Real.exp (-1)))))
    (hd : ∀ t ∈ Ioo 0 T, y t ≤ 1 → ∃ D, HasDerivAt y D t ∧
      D ≤ κ * ((1 + |Real.log (y t + δ)|) * (y t + δ))) :
    ∀ t ∈ Icc 0 T, y t ≤ Real.exp 1 * (δ * Real.exp (-1)) ^ Real.exp (-(κ * T)) := by
  set e := Real.exp (-1) with he
  have he0 : 0 < e := Real.exp_pos _
  set f : ℝ → ℝ := fun t => (y t + δ) * e with hf
  have hfp : ∀ t, 0 < f t := fun t => mul_pos (by linarith [hy t]) he0
  have hfc : ContinuousOn f (Icc 0 T) := (hc.add continuousOn_const).mul continuousOn_const
  have hf0 : f 0 = δ * e := by simp [hf, hy0]
  set F : ℝ → ℝ := fun r => κ * Real.log (1 / f r) * f r with hF
  have hFc : ContinuousOn F (Icc 0 T) := by
    refine (continuousOn_const.mul ?_).mul hfc
    exact (continuousOn_const.div hfc fun t _ => (hfp t).ne').log
      fun t _ => (one_div_pos.2 (hfp t)).ne'
  have hG := nonlinear_gronwall_local hT (f := f) (k := fun _ => κ) hfc (fun t _ => (hfp t).le)
    (fun _ _ => hκ) intervalIntegrable_const (fun t ht hle => ?_) ?_ (fun _ => ?_)
  · intro t ht
    have h1 := hG t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hf0] at h1
    have h2 : (δ * e) ^ Real.exp (-(t * κ)) ≤ (δ * e) ^ Real.exp (-(κ * T)) := by
      refine Real.rpow_le_rpow_of_exponent_ge (mul_pos hδ he0) ?_ (Real.exp_le_exp.2 ?_)
      · exact (mul_le_mul hδ1.le (Real.exp_le_one_iff.2 (by norm_num)) he0.le
          zero_le_one).trans_eq (one_mul 1)
      · have := mul_le_mul_of_nonneg_left ht.2 hκ
        linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos 1).le
    have h4 : Real.exp 1 * f t = y t + δ := by
      have h5 : Real.exp 1 * e = 1 := by
        rw [he, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      simp only [hf]
      linear_combination (y t + δ) * h5
    linarith
  · have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hint : ∀ r ∈ Icc 0 t, IntervalIntegrable F volume 0 r := fun r hr =>
      ((hFc.mono hsub).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hprim : ContinuousOn (fun r => ∫ x in (0 : ℝ)..r, F x) (Icc 0 t) := by
      have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := F) (a := 0)
        (b₁ := 0) (b₂ := t) (hint t (right_mem_Icc.2 ht.1)) left_mem_uIcc
      rwa [uIcc_of_le ht.1] at this
    have hanti : AntitoneOn (fun r => f r - ∫ x in (0 : ℝ)..r, F x) (Icc 0 t) := by
      have key : ∀ r ∈ interior (Icc 0 t), ∃ D, HasDerivAt
          (fun r => f r - ∫ x in (0 : ℝ)..r, F x) D r ∧ D ≤ 0 := by
        intro r hr
        rw [interior_Icc] at hr
        have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
        have hfr := hle r (Ioo_subset_Icc_self hr)
        have hY1 : y r + δ ≤ 1 := le_of_mul_le_mul_right (by simpa [hf] using hfr) he0
        obtain ⟨D, hD, hDle⟩ := hd r hrT (by linarith)
        have hY0 : 0 < y r + δ := by linarith [hy r]
        have hlog : 1 + |Real.log (y r + δ)| = Real.log (1 / f r) := by
          rw [abs_of_nonpos (Real.log_nonpos hY0.le hY1), one_div, Real.log_inv]
          simp only [hf]
          rw [Real.log_mul hY0.ne' he0.ne', he, Real.log_exp]
          ring
        have hFr : HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, F x) (F r) r := by
          have hn : Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hrT.1 hrT.2
          exact intervalIntegral.integral_hasDerivAt_right (hint r (Ioo_subset_Icc_self hr))
            ((hFc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hrT)
            (hFc.continuousAt hn)
        refine ⟨_, ((hD.add_const δ).mul_const e).sub hFr, ?_⟩
        have h1 := mul_le_mul_of_nonneg_right hDle he0.le
        have h2 : κ * ((1 + |Real.log (y r + δ)|) * (y r + δ)) * e = F r := by
          rw [hlog]
          simp only [hF, hf]
          ring
        linarith
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ((hfc.mono hsub).sub hprim)
        (fun r hr => ?_) (fun r hr => ?_)
      · obtain ⟨D, hD, _⟩ := key r hr
        exact hD.differentiableAt.differentiableWithinAt
      · obtain ⟨D, hD, hD0⟩ := key r hr
        rw [hD.deriv]
        exact hD0
    have h1 := hanti (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
    simp only [intervalIntegral.integral_same, sub_zero] at h1
    simp only [hF] at h1
    linarith
  · rw [hf0]
    exact mul_lt_of_lt_one_left he0 hδ1
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, hf0]
    exact hsmall

/-- **Theorem 10.8** (`thm:unique`), unconditional uniqueness in `𝔈` for (CSS) in DeTurck gauge,
on a compact time interval. It is not necessary that the data are in Coulomb gauge. -/
theorem unconditional_uniqueness {lam T : ℝ} (hT : 0 ≤ T) {X X' : ℝ → FEConfig}
    (h : IsSolutionDT lam (Icc 0 T) X) (h' : IsSolutionDT lam (Icc 0 T) X')
    (h0 : (X 0).Equiv (X' 0)) : ∀ t ∈ Icc 0 T, (X t).Equiv (X' t) := by
  intro t ht
  obtain ⟨κ, hκ, hderiv⟩ := exists_deriv_le hT h h' h0
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hδdef
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδ1 : ∀ n, δ n < 1 := fun n => by
    rw [hδdef]
    exact (div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    simp only [hδdef, one_div]
    exact tendsto_inv_atTop_zero.comp h2
  choose η hη hηc h01 hgrad hsupp hone using fun n => exists_wideCutoff (hδ0 n) (hδ1 n).le
  have hcont : ∀ n, ContinuousOn (fun r => cutSq (η n) (X r) (X' r)) (Icc 0 T) := fun n =>
    continuousOn_cutSq h.continuousOn h'.continuousOn (hη n).continuous (h01 n) (R := 4 / δ n)
      fun x hx => hsupp n x (by
        rw [mem_closedBall_zero_iff, not_le] at hx
        exact hx.le)
  have hy0 : ∀ n r, 0 ≤ cutSq (η n) (X r) (X' r) := fun n r => integral_nonneg fun x => by
    have : 0 ≤ ∑ k, ((X r).a k x - (X' r).a k x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hinit : ∀ n, cutSq (η n) (X 0) (X' 0) = 0 := fun n => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0.2, h0.1 0, h0.1 1] with x h1 h2 h3
    simp [h1, h2, h3, Fin.sum_univ_two]
  -- the smallness condition holds for large `n`
  have hsmall : ∀ᶠ n in atTop,
      κ * T < Real.log (Real.log (1 / (δ n * Real.exp (-1)))) := by
    have h1 : Tendsto (fun n => δ n * Real.exp (-1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
        mul_pos (hδ0 n) (Real.exp_pos _)⟩
      simpa using hδlim.mul_const (Real.exp (-1))
    have h2 := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero.comp h1))
    simp only [one_div]
    exact h2.eventually_gt_atTop _
  have hbound : ∀ᶠ n in atTop, cutSq (η n) (X t) (X' t) ≤
      Real.exp 1 * (δ n * Real.exp (-1)) ^ Real.exp (-(κ * T)) := by
    filter_upwards [hsmall] with n hn
    exact cutSq_le hT hκ (hcont n) (hy0 n) (hinit n) (hδ0 n) (hδ1 n) hn
      (fun r hr hy => hderiv (η n) (δ n) (hη n) (hηc n) (h01 n) (hδ0 n) (hδ1 n).le (hgrad n)
        (hsupp n) r hr hy) t ht
  have hlim : Tendsto (fun n => Real.exp 1 * (δ n * Real.exp (-1)) ^ Real.exp (-(κ * T)))
      atTop (𝓝 0) := by
    have h1 := (hδlim.mul_const (Real.exp (-1))).rpow_const
      (p := Real.exp (-(κ * T))) (Or.inr (Real.exp_pos _).le)
    rw [zero_mul, Real.zero_rpow (Real.exp_pos _).ne'] at h1
    simpa using h1.const_mul (Real.exp 1)
  -- the difference vanishes on every ball
  have hball : ∀ m : ℕ, ∀ᵐ x, x ∈ closedBall (0 : Plane) m →
      ‖(X t).φ x - (X' t).φ x‖ ^ 2 + ∑ k, ((X t).a k x - (X' t).a k x) ^ 2 = 0 := by
    intro m
    set s := closedBall (0 : Plane) m with hs
    have hsv : volume s ≠ ⊤ := measure_closedBall_lt_top.ne
    have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hsv
    set q : Plane → ℝ := fun x =>
      ‖(X t).φ x - (X' t).φ x‖ ^ 2 + ∑ k, ((X t).a k x - (X' t).a k x) ^ 2 with hq
    have hq0 : ∀ x, 0 ≤ q x := fun x =>
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hφ2 : ∀ Z : FEConfig, MemLp Z.φ 2 (volume.restrict s) := fun Z =>
      (Z.memLp_φ_four hsv Z.aestronglyMeasurable_φ).mono_exponent (by norm_num)
    have ha2 : ∀ (Z : FEConfig) (k : Fin 2), MemLp (Z.a k) 2 (volume.restrict s) := fun Z k =>
      ((Z.memLp_a k).restrict s).mono_exponent (by norm_num)
    have hqi : IntegrableOn q s := by
      have h1 := (memLp_two_iff_integrable_sq_norm
        ((hφ2 (X t)).sub (hφ2 (X' t))).aestronglyMeasurable).1 ((hφ2 (X t)).sub (hφ2 (X' t)))
      have h2 : ∀ k, Integrable (fun x => ((X t).a k x - (X' t).a k x) ^ 2)
          (volume.restrict s) := fun k =>
        MemLp.integrable_sq ((ha2 (X t) k).sub (ha2 (X' t) k))
      exact h1.add (integrable_finsetSum _ fun k _ => h2 k)
    have hle : ∀ᶠ n in atTop, ∫ x in s, q x ≤ cutSq (η n) (X t) (X' t) := by
      have h1 : ∀ᶠ n : ℕ in atTop, m + 1 ≤ n := eventually_ge_atTop _
      filter_upwards [h1] with n hn
      have hη1 : ∀ x ∈ s, η n x = 1 := fun x hx => by
        refine hone n x ((mem_closedBall_zero_iff.1 hx).trans ?_)
        have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
        rw [hδdef, one_div_one_div]
        linarith
      have hint : Integrable fun x => η n x ^ 2 * q x := by
        set S := closedBall (0 : Plane) (4 / δ n) with hS
        have hSv : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
        have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSv
        have hφS : ∀ Z : FEConfig, MemLp Z.φ 2 (volume.restrict S) := fun Z =>
          (Z.memLp_φ_four hSv Z.aestronglyMeasurable_φ).mono_exponent (by norm_num)
        have haS : ∀ (Z : FEConfig) (k : Fin 2), MemLp (Z.a k) 2 (volume.restrict S) := fun Z k =>
          ((Z.memLp_a k).restrict S).mono_exponent (by norm_num)
        have h0S : ∀ x, x ∉ S → η n x = 0 := fun x hx => hsupp n x (by
          rw [hS, mem_closedBall_zero_iff, not_le] at hx
          exact hx.le)
        have hw := MemLp.integrable_sq (memLp_cutoff_mul measurableSet_closedBall
          (hη n).continuous (h01 n) h0S ((hφS (X t)).sub (hφS (X' t))).norm).1
        have hB : ∀ k, Integrable fun x => (η n x * ((X t).a k x - (X' t).a k x)) ^ 2 := fun k =>
          MemLp.integrable_sq (memLp_cutoff_mul measurableSet_closedBall
            (hη n).continuous (h01 n) h0S ((haS (X t) k).sub (haS (X' t) k))).1
        refine (hw.add (integrable_finsetSum Finset.univ fun k _ => hB k)).congr
          (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply, Pi.sub_apply, hq, Fin.sum_univ_two]
        ring
      calc ∫ x in s, q x = ∫ x in s, η n x ^ 2 * q x := by
            refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
            rw [hη1 x hx, one_pow, one_mul]
        _ ≤ ∫ x, η n x ^ 2 * q x :=
            setIntegral_le_integral hint
              (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hq0 x))
        _ = _ := rfl
    have hz : ∫ x in s, q x = 0 := by
      refine le_antisymm (ge_of_tendsto hlim ?_) (integral_nonneg hq0)
      filter_upwards [hle, hbound] with n h1 h2
      exact h1.trans h2
    have h3 := (integral_eq_zero_iff_of_nonneg hq0 hqi).1 hz
    exact (ae_restrict_iff' measurableSet_closedBall).1 h3
  have hall : ∀ᵐ x, ‖(X t).φ x - (X' t).φ x‖ ^ 2 +
      ∑ k, ((X t).a k x - (X' t).a k x) ^ 2 = 0 := by
    filter_upwards [ae_all_iff.2 hball] with x hx
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    exact hx m (mem_closedBall_zero_iff.2 hm)
  have hzero : ∀ᵐ x, (∀ k, (X t).a k x = (X' t).a k x) ∧ (X t).φ x = (X' t).φ x := by
    filter_upwards [hall] with x hx
    have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 hx
    refine ⟨fun k => ?_, ?_⟩
    · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1.2 k
        (Finset.mem_univ k)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    · exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.1))
  exact ⟨fun k => hzero.mono fun x hx => hx.1 k, hzero.mono fun x hx => hx.2⟩

/-- The uniqueness part of **Theorem 1.2** (`thm:gwp`), for solutions on `[0, ∞)`. -/
theorem unconditional_uniqueness_global {lam : ℝ} {X X' : ℝ → FEConfig}
    (h : IsSolutionDT lam (Ici 0) X) (h' : IsSolutionDT lam (Ici 0) X')
    (h0 : (X 0).Equiv (X' 0)) : ∀ t ≥ 0, (X t).Equiv (X' t) := by
  intro t ht
  have hres : ∀ {Y : ℝ → FEConfig}, IsSolutionDT lam (Ici 0) Y →
      IsSolutionDT lam (Icc 0 t) Y := fun {Y} hY => by
    have hi : interior (Icc 0 t) ⊆ interior (Ici (0 : ℝ)) := interior_mono Icc_subset_Ici_self
    exact ⟨hY.continuousOn.mono Icc_subset_Ici_self,
      fun ψ hψ hc r hr => hY.schrodinger ψ hψ hc r (hi hr),
      fun j ψ hψ hc r hr => hY.heat j ψ hψ hc r (hi hr)⟩
  exact unconditional_uniqueness ht (hres h) (hres h') h0 t (right_mem_Icc.2 ht)

end Magnetic
