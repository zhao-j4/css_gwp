module

public import css_gwp.Configurations.Defs
import css_gwp.Configurations.ConnSmooth.L4
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Conservation.WeakVorticity
import css_gwp.Magnetic.HelmholtzLp
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx

/-!
# The `L⁴` bound of the magnetic potential in Coulomb gauge

`‖A‖_{L⁴}` is bounded by the norms of `½(1 - |φ|²)`, `F₁₂`, `∇F₁₂`, `𝐃φ` and `𝐃^{(2)} φ`. The
argument is the one of `css_gwp.Configurations.ConnSmooth`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

lemma eLpNorm_one_sub_eq_two_mul (f : Plane → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => 1 - f x) p volume = 2 * eLpNorm (fun x => (1 - f x) / 2) p volume := by
  have : (fun x => 1 - f x) = (2 : ℝ) • fun x => (1 - f x) / 2 := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  conv_lhs => rw [this]
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by norm_num)]
  norm_num

/-- `‖A‖_{L⁴} ≤ C(M)` in Coulomb gauge (the case `n = 0` of Proposition B.4). -/
theorem eLpNorm_four_coulomb_le : ∃ E : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0) (X : FEConfig)
    (U : List (Fin 2) → Plane → ℂ) (V : List (Fin 2) → Plane → ℝ),
    X.IsCoulomb → IsCovJet (conn X.a) 2 X.φ U → V [] = X.F →
    (∀ j, HasWeakDeriv univ (e j) (V []) (V [j])) →
    eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) / 2) 2 volume ≤ M →
    eLpNorm (V []) 2 volume ≤ M → (∀ j, eLpNorm (V [j]) 2 volume ≤ M) →
    wordNorm U 1 2 + wordNorm U 2 2 ≤ M → ∀ k, eLpNorm (X.a k) 4 volume ≤ E M := by
  obtain ⟨Ci, hi⟩ := magnetic_sobolev_Linfty
  obtain ⟨Cg, hg⟩ := magnetic_gagliardo_nirenberg (n := 2) (j := 1) le_rfl one_le_two
  obtain ⟨K, hK⟩ := exists_isHelmholtz (p := 4) (by norm_num) (by norm_num)
  obtain ⟨C4, h4⟩ := eLpNorm_four_le_of_weak
  obtain ⟨Cc, hc⟩ := eLpNorm_four_le_curl_of_div_free
  -- the constants
  set Φ : ℝ≥0 → ℝ≥0 := fun M => Ci * (1 + (2 * M) ^ (1 / 3 : ℝ) * M ^ (1 / 3 : ℝ)) with hΦ
  set D : ℝ≥0 → ℝ≥0 := fun M => Cg * M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) with hD
  set J4 : ℝ≥0 → ℝ≥0 := fun M => Φ M * D M with hJ4
  set P4 : ℝ≥0 → ℝ≥0 := fun M => K * (J4 M + J4 M) with hP4
  set F4 : ℝ≥0 → ℝ≥0 := fun M => C4 * (M + (M + M)) with hF4
  set v43 : ℝ≥0 → ℝ≥0 := fun M => (2 * M) * F4 M + 2 * (D M * M) with hv43
  refine ⟨fun M => Cc * v43 M + P4 M, fun M X U V hC hU hV0 hVw hq hF0 hF1 hUM k => ?_⟩
  have h43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  have hH1 : ENNReal.HolderTriple 4 2 (4 / 3) := by
    refine ⟨?_⟩
    have h : ((4 : ℝ≥0)⁻¹ + 2⁻¹ : ℝ≥0) = 3 / 4 := by
      rw [← NNReal.coe_inj]; push_cast; norm_num
    have h' := congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) h
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    simpa [ENNReal.coe_inv, ENNReal.coe_div] using h'
  have hU1 : wordNorm U 1 2 ≤ M := le_self_add.trans hUM
  have hU2 : wordNorm U 2 2 ≤ M := le_add_self.trans hUM
  have hUfin : ∀ n, 1 ≤ n → n ≤ 2 → jetNorm U n 2 < ⊤ := by
    intro n h1 h2
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact hU1.trans_lt ENNReal.coe_lt_top
    · exact hU2.trans_lt ENNReal.coe_lt_top
  have hAloc : MemLpLoc (conn X.a) 2 := by
    intro S hS
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
    have h1 : ∀ i, MemLp (fun x => X.a i x • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) 2
        (volume.restrict S) := by
      intro i
      have h2 : MemLp (X.a i) 2 (volume.restrict S) :=
        ((X.memLp_a i).restrict S).mono_exponent (by norm_num)
      have h3 := (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)).comp_memLp' h2
      exact h3.ae_eq (Eventually.of_forall fun x => by simp)
    exact memLp_finsetSum Finset.univ fun i _ => h1 i
  -- the scalar field
  have hq2 : eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ≤ (2 * M : ℝ≥0) := by
    rw [eLpNorm_one_sub_eq_two_mul _ 2]
    push_cast
    exact mul_le_mul_right hq _
  have hsup : eLpNorm X.φ ⊤ volume ≤ Φ M := by
    have h := hi (conn X.a) X.φ U hAloc hU (hUfin 1 le_rfl one_le_two)
      (hUfin 2 one_le_two le_rfl) X.memLp_charge
    refine h.trans ?_
    rw [hΦ]
    push_cast
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 3),
      ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    refine mul_le_mul_right (add_le_add le_rfl (mul_le_mul' ?_ ?_)) _
    · exact ENNReal.rpow_le_rpow (hq2.trans_eq (by push_cast; rfl)) (by norm_num)
    · exact ENNReal.rpow_le_rpow hU2 (by norm_num)
  have hD4 : ∀ j : Fin 2, eLpNorm (U [j]) 4 volume ≤ D M := by
    intro j
    have h := hg (conn X.a) X.φ U hAloc hU hUfin
    have e4 : ENNReal.ofReal (2 * ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 4 := by
      norm_num
    rw [e4] at h
    have e5 : (1 - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    have e6 : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [e5, e6] at h
    have h1 : eLpNorm (U [j]) 4 volume ≤ jetNorm U 1 4 := by
      have := Finset.single_le_sum (f := fun J : Fin 1 →
          Fin 2 => eLpNorm (U (List.ofFn J)) 4 volume)
        (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ (fun _ => j))
      simpa [jetNorm, List.ofFn_succ] using this
    refine h1.trans (h.trans ?_)
    rw [hD]
    push_cast
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hU1 (by norm_num)) _)
      (ENNReal.rpow_le_rpow hU2 (by norm_num))
  have hD2 : ∀ j : Fin 2, eLpNorm (U [j]) 2 volume ≤ M := by
    intro j
    refine le_trans ?_ hU1
    have := Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 => eLpNorm (U (List.ofFn J)) 2 volume)
      (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ (fun _ => j))
    simpa [wordNorm, List.ofFn_succ] using this
  have hDφ : ∀ j, X.Dφ j =ᵐ[volume] U [j] := by
    intro j
    have h1 := (X.weak_Dφ j).2
    have h2 := (hU.cons j [] (by simp)).2
    rw [hU.nil] at h2
    have h3 := h1.ae_unique isOpen_univ h2
    rw [Measure.restrict_univ] at h3
    filter_upwards [h3] with x hx
    exact add_right_cancel hx
  have hφm : AEStronglyMeasurable X.φ volume := by
    have h1 := (X.weak_Dφ 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at h1
  -- the current
  have hUm : ∀ j : Fin 2, AEStronglyMeasurable (U [j]) volume := by
    intro j
    have h1 := (hU.cons j [] (by simp)).2.2.1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h1
    have h2 : AEStronglyMeasurable (fun x => (conn X.a x (e j) : ℂ) * U [] x) volume := by
      have h3 := (hU.cons j [] (by simp)).1.aestronglyMeasurable
      rwa [Measure.restrict_univ] at h3
    refine (h1.sub (h2.const_mul Complex.I)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have hJ : ∀ k, MemLp (X.current k) 4 volume ∧ eLpNorm (X.current k) 4 volume ≤ J4 M := by
    intro k
    have hcm : AEStronglyMeasurable (X.current k) volume := by
      have h1 : AEStronglyMeasurable (fun x => conj (X.φ x) * X.Dφ k x) volume :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hφm).mul
          (X.memLp_Dφ k).aestronglyMeasurable
      exact Complex.continuous_im.comp_aestronglyMeasurable h1
    have hb : eLpNorm (X.current k) 4 volume ≤ Φ M * eLpNorm (U [k]) 4 volume := by
      have hφ1 : ∀ᵐ x, ‖X.φ x‖ₑ ≤ Φ M := by
        have h1 := hsup
        rw [eLpNorm_exponent_top hφm] at h1
        filter_upwards [ae_le_eLpNormEssSup (f := X.φ) (μ := volume)] with x hx
        exact hx.trans h1
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (p := 4) hcm ?_
      filter_upwards [hφ1, hDφ k] with x h1 h2
      refine le_trans ?_ (mul_le_mul_left h1 _)
      have h3 : ‖X.current k x‖ ≤ ‖X.φ x‖ * ‖U [k] x‖ := by
        rw [FEConfig.current, h2, Real.norm_eq_abs]
        refine (Complex.abs_im_le_norm _).trans_eq ?_
        rw [norm_mul, RCLike.norm_conj]
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h3
    have hb' : eLpNorm (X.current k) 4 volume ≤ J4 M := by
      refine hb.trans ?_
      rw [hJ4]
      push_cast
      exact mul_le_mul_right (hD4 k) _
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hb'.trans_lt ENNReal.coe_lt_top), hb'⟩
  obtain ⟨P, Q, hPQ, hPb⟩ := hK X.current fun k => (hJ k).1
  have hP : ∀ k, eLpNorm (P k) 4 volume ≤ P4 M := by
    intro k
    refine (hPb k).1.trans ?_
    rw [hP4, Fin.sum_univ_two]
    push_cast
    exact mul_le_mul_right (add_le_add (hJ 0).2 (hJ 1).2) _
  -- the field `W = a + P`
  set W : Fin 2 → Plane → ℝ := fun k x => X.a k x + P k x with hW
  have hWm : ∀ k, MemLp (W k) 4 volume := fun k => (X.memLp_a k).add (hPQ.memLp_df k)
  have hal : ∀ k, LocallyIntegrable (X.a k) := fun k => (X.memLp_a k).locallyIntegrable
    (by norm_num)
  have hPl : ∀ k, LocallyIntegrable (P k) := fun k => (hPQ.memLp_df k).locallyIntegrable
    (by norm_num)
  have hQl : ∀ k, LocallyIntegrable (Q k) := fun k => (hPQ.memLp_cf k).locallyIntegrable
    (by norm_num)
  have hcl : ∀ k, LocallyIntegrable (X.current k) := fun k => (hJ k).1.locallyIntegrable
    (by norm_num)
  have hdiv : HasWeakDiv W 0 := by
    refine ⟨locallyIntegrable_zero, fun η hη hηc => ?_⟩
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]
    have iP : ∀ i k, Integrable fun x => fderiv ℝ η x (e i) * P k x := fun i k =>
      integrable_dirD_mul hη hηc (hPl k) _
    have ia : ∀ i k, Integrable fun x => fderiv ℝ η x (e i) * X.a k x := fun i k =>
      integrable_dirD_mul hη hηc (hal k) _
    have hηw : ∀ i k, ∫ x, fderiv ℝ η x (e i) * X.a k x = -∫ x, η x * X.da i k x := fun i k =>
      (X.weak_da i k).2.2 η hη hηc (subset_univ _)
    have hηd : ∀ i k, Integrable fun x => η x * X.da i k x := fun i k =>
      ((X.memLp_da i k).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        hη.continuous hηc
    have h0 : ∫ x, (fderiv ℝ η x (e 0) * X.a 0 x + fderiv ℝ η x (e 1) * X.a 1 x) = 0 := by
      rw [integral_add (ia 0 0) (ia 1 1), hηw, hηw, ← neg_add, ← integral_add (hηd 0 0) (hηd 1 1),
        neg_eq_zero]
      refine integral_eq_zero_of_ae (hC.mono fun x hx => ?_)
      simp only [Pi.zero_apply, ← mul_add, hx, mul_zero]
    have e1 : (fun x => fderiv ℝ η x (e 0) * W 0 x + fderiv ℝ η x (e 1) * W 1 x) =
        fun x => (fderiv ℝ η x (e 0) * X.a 0 x + fderiv ℝ η x (e 1) * X.a 1 x) +
          (fderiv ℝ η x (e 0) * P 0 x + fderiv ℝ η x (e 1) * P 1 x) := by
      funext x; simp only [hW]; ring
    have i1 : Integrable fun x => fderiv ℝ η x (e 0) * X.a 0 x + fderiv ℝ η x (e 1) * X.a 1 x :=
      (ia 0 0).add (ia 1 1)
    have i2 : Integrable fun x => fderiv ℝ η x (e 0) * P 0 x + fderiv ℝ η x (e 1) * P 1 x :=
      (iP 0 0).add (iP 1 1)
    rw [e1, integral_add i1 i2, h0, hPQ.div_free η hη hηc, add_zero]
  obtain ⟨hvi, hvc⟩ := vorticity_identity X
  have hcurl : HasWeakCurl W X.vort := by
    refine ⟨hvc.1, fun η hη hηc => ?_⟩
    rw [← hvc.2 η hη hηc]
    have i : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (Z k)) →
        Integrable fun x => fderiv ℝ η x (e 0) * Z 1 x - fderiv ℝ η x (e 1) * Z 0 x :=
      fun Z hZ => (integrable_dirD_mul hη hηc (hZ 1) _).sub (integrable_dirD_mul hη hηc (hZ 0) _)
    have e1 : (fun x => fderiv ℝ η x (e 0) * (X.a 1 x + X.current 1 x) -
        fderiv ℝ η x (e 1) * (X.a 0 x + X.current 0 x)) =ᵐ[volume]
        fun x => (fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x) +
          (fderiv ℝ η x (e 0) * Q 1 x - fderiv ℝ η x (e 1) * Q 0 x) := by
      filter_upwards [hPQ.add 0, hPQ.add 1] with x h0 h1
      rw [h0, h1]; simp only [hW]; ring
    have hWl : ∀ k, LocallyIntegrable (W k) := fun k => (hWm k).locallyIntegrable (by norm_num)
    rw [integral_congr_ae e1, integral_add (i W hWl) (i Q hQl), hPQ.curl_free η hη hηc, add_zero]
  -- the vorticity in `L^{4/3}`
  have hF4' : MemLp (V []) 4 volume ∧ eLpNorm (V []) 4 volume ≤ F4 M := by
    have hm0 : MemLp (V []) 2 volume :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hF0.trans_lt ENNReal.coe_lt_top)
    have hm1 : ∀ j, MemLp (V [j]) 2 volume := fun j =>
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hF1 j).trans_lt ENNReal.coe_lt_top)
    have h := h4 (V []) (fun j => V [j]) hm0 hm1 hVw
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hF4, Fin.sum_univ_two]
    push_cast
    exact mul_le_mul_right (add_le_add hF0 (add_le_add (hF1 0) (hF1 1))) _
  have hvort : eLpNorm X.vort (4 / 3) volume ≤ v43 M := by
    set w1 : Plane → ℝ := fun x => (1 - ‖X.φ x‖ ^ 2) * V [] x with hw1
    set w2 : Plane → ℝ := fun x => ‖U [0] x‖ * ‖U [1] x‖ with hw2
    have hm1 : AEStronglyMeasurable w1 volume :=
      X.memLp_charge.aestronglyMeasurable.mul hF4'.1.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable w2 volume := (hUm 0).norm.mul (hUm 1).norm
    have hvm : AEStronglyMeasurable X.vort volume := hvi.aestronglyMeasurable
    have h1 : eLpNorm X.vort (4 / 3) volume ≤
        eLpNorm (fun x => ‖w1 x‖ + (w2 x + w2 x)) (4 / 3) volume := by
      refine eLpNorm_mono_ae hvm ?_
      filter_upwards [hDφ 0, hDφ 1] with x h0 h1
      have h2 : 0 ≤ w2 x := by positivity
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖w1 x‖ + (w2 x + w2 x)), FEConfig.vort]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [hw1, hV0, le_refl]
      · have h3 : ‖(conj (X.Dφ 0 x) * X.Dφ 1 x).im‖ ≤ w2 x := by
          rw [Real.norm_eq_abs, hw2]
          refine (Complex.abs_im_le_norm _).trans_eq ?_
          rw [norm_mul, RCLike.norm_conj, h0, h1]
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
    have hb1 : eLpNorm w1 (4 / 3) volume ≤ (2 * M : ℝ≥0) * F4 M := by
      have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 4) (r := 4 / 3)
        (f := V []) (φ := fun x => 1 - ‖X.φ x‖ ^ 2) (hpqr := by
          have := hH1.symm
          exact this)
        X.memLp_charge.aestronglyMeasurable hF4'.1.aestronglyMeasurable
      exact h.trans (mul_le_mul' hq2 hF4'.2)
    have hb2 : eLpNorm w2 (4 / 3) volume ≤ D M * M := by
      have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 2) (r := 4 / 3)
        (f := fun x => ‖U [1] x‖) (φ := fun x => ‖U [0] x‖) (hpqr := hH1)
        (hUm 0).norm (hUm 1).norm
      rw [eLpNorm_norm _ (hUm 0), eLpNorm_norm _ (hUm 1)] at h
      exact h.trans (mul_le_mul' (hD4 0) (hD2 1))
    refine h1.trans ((eLpNorm_add_le (f := fun x => ‖w1 x‖) (g := fun x => w2 x + w2 x)
      h43).trans ?_)
    refine (add_le_add le_rfl (eLpNorm_add_le (f := w2) (g := w2) h43)).trans ?_
    rw [eLpNorm_norm _ hm1, hv43]
    push_cast
    rw [two_mul (_ * (M : ℝ≥0∞))]
    refine add_le_add (hb1.trans_eq ?_) (add_le_add hb2 hb2)
    push_cast
    rfl
  have hvm43 : MemLp X.vort (4 / 3) volume := by
    have h0 : (4 / 3 : ℝ≥0∞) ≠ 0 := by simp [ENNReal.div_eq_zero_iff]
    exact (memLp_iff_eLpNorm_of_ne_zero h0).2 (hvort.trans_lt ENNReal.coe_lt_top)
  have hWb := hc W X.vort hWm hdiv hcurl hvm43 k
  have e1 : X.a k = W k - P k := by
    funext x; simp [hW]
  have h4' : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  rw [e1]
  refine (eLpNorm_sub_le h4').trans ?_
  push_cast
  exact add_le_add (hWb.trans (mul_le_mul_right hvort _)) (hP k)

end Magnetic
