module

public import css_gwp.Picard.Contraction.Basic
import css_gwp.Picard.Fields
import css_gwp.Picard.Fields.Calc
import css_gwp.Magnetic.MaximumPrinciple
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.Heat.HeatBounds

/-!
# A sup norm bound for the potential of an iterate

`Â` solves a heat equation with a bounded source, hence `‖Â(t)‖_∞ ≤ ‖aI‖_∞ + C t` by the parabolic
maximum principle.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- `(∂_t - Δ) Â_j = K_j + ∂_j G + ε_{lj} (Re(φ̄ 𝐃_l φ) + ∂_l G)`. -/
theorem slabHeat_hat (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hV : SolvesPrev T a φ)
    (j : Fin 2) : ∀ z ∈ slab T,
    slabHeat (hat adf acf j) z = fluxK a φ j z + fderiv ℝ (gaussI aI φI) z.2 (e j) +
      ∑ l, eps l j * (moment a φ l z + fderiv ℝ (gaussI aI φI) z.2 (e l)) := by
  intro z hz
  have hΩ := isOpen_slab_picard T
  have hA := h.contDiffOn_hat
  have hφ := differentiableAt_of_isOpen hΩ h.contDiffOn_old hz
  have hG : Differentiable ℝ (gaussI aI φI) :=
    (h.datum.hinf_gaussI h.back).1.differentiable (by simp)
  have hGz : DifferentiableAt ℝ (fun w : HPlane => gaussI aI φI w.2) z :=
    (hG _).comp z differentiableAt_snd
  have hρ : DifferentiableAt ℝ (chargeField φ) z := by
    have : chargeField φ = fun w => (1 - ‖φ w‖ ^ 2) / 2 := rfl
    rw [this]
    simp only [div_eq_mul_inv]
    exact ((hφ.norm_sq ℝ).const_sub (1 : ℝ)).mul_const _
  have hdiv : sdiv (hat adf acf) =ᶠ[𝓝 z] fun y =>
      fderiv ℝ (hat adf acf 0) y (ex 0) + fderiv ℝ (hat adf acf 1) y (ex 1) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    rw [sdiv_eq_sum_fderiv fun k => differentiableAt_of_isOpen hΩ (hA k) hy, Fin.sum_univ_two]
  have hcurl : (fun y => fderiv ℝ (hat adf acf 1) y (ex 0) -
      fderiv ℝ (hat adf acf 0) y (ex 1)) =ᶠ[𝓝 z]
      fun y => chargeField φ y - gaussI aI φI y.2 := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    have h1 := iterate_curv h y hy
    rw [magField, congrFun (curv_spConn_ex _ 0 1) y] at h1
    exact h1
  have hlap := lap_eq_grad_div_add_rot_curl hΩ hA hz j
  rw [hcurl.fderiv_eq, ← hdiv.fderiv_eq, fderiv_fun_sub hρ hGz] at hlap
  have hsd : DifferentiableAt ℝ (sdiv (hat adf acf)) z := by
    refine differentiableAt_of_isOpen hΩ (f := sdiv (hat adf acf)) ?_ hz
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (hat adf acf 0) y (ex 0) +
        fderiv ℝ (hat adf acf 1) y (ex 1)) (slab T) :=
      (((hA 0).fderiv_of_isOpen hΩ (m := ∞) le_rfl).clm_apply contDiffOn_const).add
        (((hA 1).fderiv_of_isOpen hΩ (m := ∞) le_rfl).clm_apply contDiffOn_const)
    refine h1.congr fun y hy => ?_
    rw [sdiv_eq_sum_fderiv fun k => differentiableAt_of_isOpen hΩ (hA k) hy, Fin.sum_univ_two]
  have hcurv : curv (dtConn (hat adf acf)) es (ex j) z =
      fderiv ℝ (hat adf acf j) z es - fderiv ℝ (sdiv (hat adf acf)) z (ex j) := by
    have e1 : (fun y => dtConn (hat adf acf) y (ex j)) = hat adf acf j := by
      funext y
      rw [dtConn_ex]
    have e2 : (fun y => dtConn (hat adf acf) y es) = sdiv (hat adf acf) := by
      funext y
      rw [dtConn_es]
    rw [curv, e1, e2]
  rw [iterate_electric h hV z hz j] at hcurv
  have hmom : ∀ l, fderiv ℝ (chargeField φ) z (ex l) - fderiv ℝ (fun w : HPlane =>
      gaussI aI φI w.2) z (ex l) = -(moment a φ l z + fderiv ℝ (gaussI aI φI) z.2 (e l)) := by
    intro l
    have h1 : fderiv ℝ (chargeField φ) z (ex l) = -moment a φ l z := by
      have h := ((hφ.hasFDerivAt.norm_sq).const_sub 1).const_smul (2⁻¹ : ℝ)
      have e1 : chargeField φ = (2⁻¹ : ℝ) • fun y => 1 - ‖φ y‖ ^ 2 := by
        funext y
        simp only [chargeField, Pi.smul_apply, smul_eq_mul]
        ring
      have h2 : inner ℝ (φ z) (fderiv ℝ φ z (ex l)) = moment a φ l z := by
        have h3 : (conj (φ z) * (Complex.I * (spConn a z (ex l) : ℂ) * φ z)).re = 0 := by
          have : conj (φ z) * (Complex.I * (spConn a z (ex l) : ℂ) * φ z) =
              Complex.I * ((spConn a z (ex l) * Complex.normSq (φ z) : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
            ring
          rw [this, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
        rw [moment, covD, mul_sub, Complex.sub_re, h3, sub_zero, Complex.inner, mul_comm]
      rw [e1, h.fderiv]
      simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, h2,
        smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [h1, fderiv_comp_snd_ex (hG _)]
    ring
  simp only [sub_apply, hmom] at hlap
  unfold slabHeat
  rw [hlap]
  simp only [mul_neg, Finset.sum_neg_distrib] at hlap ⊢
  linarith

/-- `‖Â(t)‖_∞ ≤ K + S t` if `‖aI‖_∞ ≤ K` and the source of the heat equation is bounded by `S`. -/
theorem norm_hat_le (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hV : SolvesPrev T a φ)
    (hT : 0 < T) {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) (hI : ∀ k x, |aI k x| ≤ K)
    (j : Fin 2)
    (hsrc : ∀ z ∈ slab T, |fluxK a φ j z + fderiv ℝ (gaussI aI φI) z.2 (e j) +
      ∑ l, eps l j * (moment a φ l z + fderiv ℝ (gaussI aI φI) z.2 (e l))| ≤ S)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) : |hat adf acf j (t, x)| ≤ K + S * T := by
  have hfields := h.path_hat.fields hT h.back
  set Φ : HPlane → ℂ := fun z => (hat adf acf j z : ℂ) with hΦ
  set Φ₀ : Plane → ℂ := fun y => (aI j y : ℂ) with hΦ₀
  have hΩ := isOpen_slab_picard T
  have hA := h.contDiffOn_hat j
  have hΦs : ContDiffOn ℝ ∞ Φ (slab T) := Complex.ofRealCLM.contDiff.comp_contDiffOn hA
  have hgrowth : ExpGrowth T Φ := by
    obtain ⟨B, hB⟩ := (hfields.1 j).2 []
    refine expGrowth_of_eLpNorm (p := ⊤) le_top
      (hΦs.continuousOn.aestronglyMeasurable hΩ.measurableSet) ?_
    have hb : ∀ s ∈ Ioo 0 T, eLpNorm (fun y => Φ (s, y)) ⊤ volume ≤ ENNReal.ofReal B := by
      intro s hs
      have hc : Continuous fun y : Plane => Φ (s, y) :=
        (contDiff_slice_slab hΦs hs).continuous
      rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun y => ?_)
      have := hB (s, y) ⟨hs, mem_univ _⟩
      simpa only [hΦ, Complex.norm_real, iterD] using this
    refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ hb))) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have htrace : HasTrace 1 Φ Φ₀ := by
    intro Kc hKc
    obtain ⟨L, hL⟩ := HinfPath.lipschitz hT (h.path_hat.a j) 0
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    set c := volume Kc ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hc
    have hcfin : c ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKc.measure_lt_top.ne
    have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), eLpNorm (fun y => Φ (s, y) - Φ₀ y) 1
        (volume.restrict Kc) ≤ L * ENNReal.ofReal |s - 0| * c := by
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs
      have hsc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      have hd := hL 0 h0T s hsc
      have e0 : ∀ f : Plane → ℝ, hNorm 0 f = eLpNorm f 2 volume := fun f => by
        simp [hNorm, gradNorm_zero']
      rw [e0] at hd
      have eq : (fun y => Φ (s, y) - Φ₀ y) = fun y =>
          (((hat adf acf j (s, y) - X₀.a j y) - (hat adf acf j (0, y) - X₀.a j y) : ℝ) : ℂ) := by
        funext y
        simp only [hΦ, hΦ₀, (h.init hT).1 j y]
        push_cast
        ring
      rw [eq]
      have hm : AEStronglyMeasurable (fun y => (hat adf acf j (s, y) - X₀.a j y) -
          (hat adf acf j (0, y) - X₀.a j y)) volume :=
        (((HinfPath.slice hT (h.path_hat.a j) s hsc).1.continuous).sub
          ((HinfPath.slice hT (h.path_hat.a j) 0 h0T).1.continuous)).aestronglyMeasurable
      have hmc : AEStronglyMeasurable (fun y => (((hat adf acf j (s, y) - X₀.a j y) -
          (hat adf acf j (0, y) - X₀.a j y) : ℝ) : ℂ)) (volume.restrict Kc) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hm).restrict
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hmc).trans ?_
      rw [Measure.restrict_apply_univ]
      refine mul_le_mul_left ?_ _
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_trans ?_ hd)
      exact (eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
        (ae_of_all _ fun y => Complex.norm_real _)).le
    have hlim : Tendsto (fun s : ℝ => L * ENNReal.ofReal |s - 0| * c) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - 0|) (𝓝 0) (𝓝 0) := by
        have : Continuous fun s : ℝ => ENNReal.ofReal |s - 0| :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        simpa using this.tendsto 0
      have h1 := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) h0 (Or.inr ENNReal.coe_ne_top)
      have h2 := ENNReal.Tendsto.mul_const (b := c) h1 (Or.inr hcfin)
      rw [mul_zero, zero_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) hbound
  have hpar : ∀ z ∈ slab T, ‖parOp (fun _ => 0) Φ z‖ ≤ S := by
    intro z hz
    have hn := hΩ.mem_nhds hz
    have hd : ∀ y ∈ slab T, ∀ v, fderiv ℝ Φ y v = (fderiv ℝ (hat adf acf j) y v : ℂ) := by
      intro y hy v
      have h1 := (differentiableAt_of_isOpen hΩ hA hy).hasFDerivAt
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp y h1
      rw [show Φ = Complex.ofRealCLM ∘ hat adf acf j from rfl, h2.fderiv]
      rfl
    have e0 : ∀ (v : HPlane) (f : HPlane → ℂ), covD (fun _ => (0 : HPlane →L[ℝ] ℝ)) v f =
        fun y => fderiv ℝ f y v := fun v f => by
      funext y
      simp [covD]
    have hsec : ∀ k : Fin 2, fderiv ℝ (fun y => fderiv ℝ Φ y (ex k)) z (ex k) =
        (fderiv ℝ (fun y => fderiv ℝ (hat adf acf j) y (ex k)) z (ex k) : ℂ) := by
      intro k
      have heq : (fun y => fderiv ℝ Φ y (ex k)) =ᶠ[𝓝 z]
          Complex.ofRealCLM ∘ fun y => fderiv ℝ (hat adf acf j) y (ex k) := by
        filter_upwards [hn] with y hy
        exact hd y hy (ex k)
      have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ (hat adf acf j) y (ex k)) z :=
        differentiableAt_of_isOpen hΩ
          ((hA.fderiv_of_isOpen hΩ (m := ∞) le_rfl).clm_apply contDiffOn_const) hz
      rw [heq.fderiv_eq, (Complex.ofRealCLM.hasFDerivAt.comp z h1.hasFDerivAt).fderiv]
      rfl
    have e1 : parOp (fun _ => 0) Φ z = (slabHeat (hat adf acf j) z : ℂ) := by
      unfold parOp covLap slabHeat lap
      simp only [e0, hsec, hd z hz]
      push_cast
      ring
    rw [e1, Complex.norm_real, slabHeat_hat h hV j z hz]
    exact hsrc z hz
  have hmax := parabolic_maximum_principle (S := T) (A := fun _ => 0) (Φ := Φ) (Φ₀ := Φ₀)
    contDiffOn_const (hΦs.of_le (by exact WithTop.coe_le_coe.2 le_top)) hgrowth htrace ht x
  have h1 : heatL t (fun y => ‖Φ₀ y‖ₑ) x ≤ ENNReal.ofReal K := by
    refine Heat.heatL_le_of_ae_le ht.1 (ae_of_all _ fun y => ?_) x
    rw [← ofReal_norm, hΦ₀, Complex.norm_real]
    exact ENNReal.ofReal_le_ofReal (hI j y)
  have h2 : ∫⁻ s in Ioo 0 t, heatL (t - s) (fun y => ‖parOp (fun _ => 0) Φ (s, y)‖ₑ) x ≤
      ENNReal.ofReal (S * T) := by
    have hb : ∀ s ∈ Ioo 0 t, heatL (t - s) (fun y => ‖parOp (fun _ => 0) Φ (s, y)‖ₑ) x ≤
        ENNReal.ofReal S := by
      intro s hs
      refine Heat.heatL_le_of_ae_le (sub_pos.2 hs.2) (ae_of_all _ fun y => ?_) x
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hpar (s, y) ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩)
    refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hb))).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_mul hS]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ht.2.le) _
  have h3 := hmax.trans (add_le_add h1 h2)
  rw [← ofReal_norm, ← ENNReal.ofReal_add hK (mul_nonneg hS hT.le),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hK (mul_nonneg hS hT.le)), hΦ,
    Complex.norm_real] at h3
  exact h3

end Magnetic.Contraction
