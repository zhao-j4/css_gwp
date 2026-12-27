module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.GeneralMetric.Jets
import css_gwp.Caloric.TraceMap
import css_gwp.Caloric.CoulombGauge
import css_gwp.Caloric.TraceMap.Square
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.GaussDiff
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Auxiliary difference bounds for general caloric extensions

The estimates at positive heat-times and for the Gauss tension field, for `CaloricExt`, obtained from
those for smooth representatives by mollifying the gauge functions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam S : ℝ}

private lemma ax_scalar_ne_top (E : CaloricExt lam S) (hlam : 0 < lam) {s : ℝ}
    (hs : s ∈ Ioc 0 S) : eLpNorm (fun x : Plane => E.ψ (s, x)) ⊤ volume ≠ ⊤ := by
  rcases hs.2.lt_or_eq with h | h
  · have hS := E.approx_pos hlam
    obtain ⟨C, hC⟩ := scalar_weighted_Linfty (lam := lam) (γ := 1 / 8) hlam (by norm_num)
    have h1 := hC (1 / 2) S E.Y E.B E.ψ le_rfl hS E.smoothExt.mem E.smoothExt.toFlow
    have h2 : ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
        eLpNorm (fun x : Plane => E.ψ (s, x)) ⊤ volume ≤
          C * ENNReal.ofReal (S ^ ((1 / 8 : ℝ) - 1 / 2)) :=
      le_trans (le_supNorm (I := Ioo 0 S) (g := fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
        eLpNorm (fun x : Plane => E.ψ (s, x)) ⊤ volume) ⟨hs.1, h⟩) h1
    intro htop
    rw [htop, ENNReal.mul_top (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.rpow_pos_of_pos hs.1 _)] at h2
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  · rw [h]
    exact E.eLpNorm_scalar_top_ne hlam

private lemma ax_parNorm_zero (A : HConn) (U : HPlane → ℂ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    parNorm A 0 n 2 U s =
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * parNorm A (-(1 / 2)) n 2 U s := by
  unfold parNorm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs]
  congr 3
  ring

private lemma ax_F (E E' : CaloricExt lam S) (n : ℕ) :
    eLpNorm (fun x => (E.approxX n).F x - (E'.approxX n).F x) 2 volume =
      eLpNorm (fun x => E.X.F x - E'.X.F x) 2 volume := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [E.approxX_F n, E'.approxX_F n] with x h h'
  rw [h, h']

/-! ### Positive heat-times -/

/-- Scalar field difference at positive heat-times. -/
theorem CaloricExt.phi_diff {lam S : ℝ} (hlam : 0 < lam) (E E' : CaloricExt lam S) {s : ℝ}
    (hs : s ∈ Ioc 0 S) :
    normL2Linf (fun x => E.scalar s x - E'.scalar s x) ≤
      eLpNorm (fun x => E.scalar S x - E'.scalar S x) ⊤ volume +
        ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) *
          scaleNorm (Ioo s S) 2 (E.parDiff E' 0 2 2) := by
  obtain ⟨T, -, hT, hf⟩ := E.approx_exists_flow hlam
  obtain ⟨T', -, hT', hf'⟩ := E'.approx_exists_flow hlam
  have hIS : Ioo s S ⊆ Ioo 0 S := Ioo_subset_Ioo_left hs.1.le
  -- the left side
  have hl : Near (normL2Linf (fun x => E.scalar s x - E'.scalar s x)) fun n =>
      normL2Linf (fun x => E.approxψ n (s, x) - E'.approxψ n (s, x)) := by
    have herr : ∀ (F : CaloricExt lam S), Tendsto
        (fun n => F.g.err n * eLpNorm (fun x : Plane => F.ψ (s, x)) ⊤ volume) atTop (𝓝 0) := by
      intro F
      have h := ENNReal.Tendsto.mul_const (b := eLpNorm (fun x : Plane => F.ψ (s, x)) ⊤ volume)
        F.g.tendsto_err (Or.inr (ax_scalar_ne_top F hlam hs))
      rwa [zero_mul] at h
    have hsmall : ∀ (F : CaloricExt lam S) (TF : ℝ), S < TF → IsCaloricFlow TF F.Y F.B F.ψ →
        ∀ n, normL2Linf (fun x => F.approxψ n (s, x) - F.scalar s x) ≤
          F.g.err n * eLpNorm (fun x : Plane => F.ψ (s, x)) ⊤ volume := by
      intro F TF hTF hfF n
      have hc : Continuous fun x : Plane => F.ψ (s, x) :=
        continuous_slice_of_continuousOn_slab hfF.smooth.continuousOn ⟨hs.1, hs.2.trans_lt hTF⟩
      refine le_trans (iInf_le _ 0) ?_
      simp only [Pi.zero_apply, sub_zero, eLpNorm_zero, zero_add]
      exact F.g.eLpNorm_cphase_sub_le n hc.aestronglyMeasurable ⊤
    have ht := (herr E).add (herr E')
    rw [add_zero] at ht
    refine ⟨_, ht, fun n => ?_⟩
    have h1 := hsmall E T hT hf n
    have h2 := hsmall E' T' hT' hf' n
    set f := E.scalar s
    set f' := E'.scalar s
    set g := fun x => E.approxψ n (s, x)
    set g' := fun x => E'.approxψ n (s, x)
    change normL2Linf (fun x => g x - f x) ≤ _ at h1
    change normL2Linf (fun x => g' x - f' x) ≤ _ at h2
    refine ⟨?_, ?_⟩ <;> beta_reduce
    · have e : (fun x => g x - g' x) =
          fun x => (f x - f' x) + ((g x - f x) + (f' x - g' x)) := by
        funext x
        ring
      rw [e]
      refine (normL2Linf_add_le _ _).trans (add_le_add le_rfl ((normL2Linf_add_le _ _).trans ?_))
      rw [normL2Linf_sub_comm f' g']
      exact add_le_add h1 h2
    · have e : (fun x => f x - f' x) =
          fun x => (g x - g' x) + ((f x - g x) + (g' x - f' x)) := by
        funext x
        ring
      rw [e]
      refine (normL2Linf_add_le _ _).trans (add_le_add le_rfl ((normL2Linf_add_le _ _).trans ?_))
      rw [normL2Linf_sub_comm f g]
      exact add_le_add h1 h2
  -- the integral term
  have hfin : ∀ (F : CaloricExt lam S), ∀ r ∈ Ioo s S, parNorm F.B 0 2 2 F.ψ r ≠ ⊤ := by
    intro F r hr
    rw [ax_parNorm_zero _ _ _ (hs.1.trans hr.1)]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ne_top_of_le_ne_top (F.supNorm_parNorm_ne_top hlam 1)
      (le_supNorm (I := Ioc 0 S) (g := parNorm F.B (-(1 / 2)) 2 2 F.ψ)
        ⟨(hIS hr).1, hr.2.le⟩)
  have hNf : ∀ (F : CaloricExt lam S), scaleNorm (Ioo s S) 2 (parNorm F.B 0 2 2 F.ψ) ≠ ⊤ := by
    intro F
    have hfl := F.smoothExt.toFlow
    have hm : ∀ α : ℝ, AEMeasurable (parNorm F.B α 2 2 F.ψ) (volume.restrict (Ioo s S)) :=
      fun α => (aemeasurable_parNorm hfl.ym.smooth hfl.smooth α _ _).mono_set hIS
    set c : ℝ≥0 := (S ^ (1 / 2 : ℝ)).toNNReal with hc
    have h1 : scaleNorm (Ioo s S) 2 (parNorm F.B 0 2 2 F.ψ) ≤
        c * scaleNorm (Ioo s S) 2 (parNorm F.B (-(1 / 2)) 2 2 F.ψ) := by
      refine (scaleNorm_mono (g := fun r => c * parNorm F.B (-(1 / 2)) 2 2 F.ψ r)
        measurableSet_Ioo (hm 0) fun r hr => ?_).trans (scaleNorm_const_mul_le c (hm _))
      rw [ax_parNorm_zero _ _ _ (hs.1.trans hr.1)]
      refine mul_le_mul_left ?_ _
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hs.1.trans hr.1).le hr.2.le (by norm_num))
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) h1
    exact ne_top_of_le_ne_top (F.scaleNorm_parNorm_ne_top hlam 0)
      (scaleNorm_mono_set hIS _ _)
  have hr := CaloricExt.near_scaleNorm_parDiff_of E E' hlam 0 2 measurableSet_Ioo hIS hNf hfin
  have h := hl.le_const_mul ((CaloricExt.near_scalarDiff E E' hlam).add
      (hr.const_mul (c := ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)))
        ENNReal.ofReal_ne_top)) 1 (Eventually.of_forall fun n => ?_)
  · rwa [ENNReal.coe_one, one_mul] at h
  obtain ⟨T₁, hT₁, hf₁⟩ := (E.isSmoothExt_approx hlam n).flow
  obtain ⟨T₂, hT₂, hf₂⟩ := (E'.isSmoothExt_approx hlam n).flow
  rw [ENNReal.coe_one, one_mul]
  exact Magnetic.phi_diff (lt_min hT₁ hT₂) (hf₁.mono (min_le_left _ _))
    (hf₂.mono (min_le_right _ _)) hs

/-- Covariant gradient difference at positive heat-times, with a logarithmic loss. -/
theorem CaloricExt.covD_diff_log : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (E E' : CaloricExt lam S) (s : ℝ),
    0 < lam → s ∈ Ioc 0 S →
    E.jetDiff E' 1 2 s ≤ C * (E.jetDiff E' 1 2 S +
      ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) *
        scaleNorm (Ioo s S) 2 (E.parDiff E' (-(1 / 2)) 3 2) +
      eLpNorm (fun x => E.X.F x - E'.X.F x) 2 volume) := by
  obtain ⟨C, hC⟩ := Magnetic.covD_diff_log
  refine ⟨C, fun lam S E E' s hlam hs => ?_⟩
  have hIS : Ioo s S ⊆ Ioo 0 S := Ioo_subset_Ioo_left hs.1.le
  have hr := CaloricExt.near_scaleNorm_parDiff_of E E' hlam (-(1 / 2)) 3 measurableSet_Ioo hIS
    (fun F => ne_top_of_le_ne_top (F.scaleNorm_parNorm_ne_top hlam 1)
      (scaleNorm_mono_set hIS _ _))
    (fun F r hr => ne_top_of_le_ne_top (F.supNorm_parNorm_ne_top hlam 2)
      (le_supNorm (I := Ioc 0 S) (g := parNorm F.B (-(1 / 2)) 3 2 F.ψ)
        ⟨(hIS hr).1, hr.2.le⟩))
  refine (CaloricExt.near_jetDiff_at E E' hlam 0 hs).le_const_mul
    (((CaloricExt.near_jetDiff E E' hlam 0).add
      (hr.const_mul (c := ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)))
        ENNReal.ofReal_ne_top)).add (Near.refl _)) C (Eventually.of_forall fun n => ?_)
  have h := hC lam S _ _ _ _ _ _ s hlam (E.isSmoothExt_approx hlam n)
    (E'.isSmoothExt_approx hlam n) hs
  rwa [ax_F E E' n] at h

/-! ### The integral of the covariant Laplacian -/

/-- `∑_l 𝐃_l 𝐃_l 𝐃_j ψ` for the smooth representative. -/
private noncomputable def axG (E : CaloricExt lam S) (j : Fin 2) (z : HPlane) : ℂ :=
  ∑ l, iterCovD E.B ex [l, l, j] E.ψ z

private lemma ax_G_cont (E : CaloricExt lam S) {T : ℝ} (hf : IsCaloricFlow T E.Y E.B E.ψ)
    (j : Fin 2) : ContinuousOn (axG E j) (slab T) :=
  continuousOn_finsetSum _ fun l _ =>
    (contDiffOn_iterCovD (isOpen_slab T) hf.ym.smooth hf.smooth ex [l, l, j]).continuousOn

private lemma ax_G_int (E : CaloricExt lam S) {T σ : ℝ} (hf : IsCaloricFlow T E.Y E.B E.ψ)
    (hσ : 0 < σ) (hT : S < T) (j : Fin 2) (x : Plane) :
    IntegrableOn (fun r => axG E j (r, x)) (Ioo σ S) volume := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
  exact (ax_G_cont E hf j).comp (Continuous.prodMk_left x).continuousOn
    fun r hr => mem_slab.2 ⟨hσ.trans_le hr.1, hr.2.trans_lt hT⟩

private lemma ax_G_meas (E : CaloricExt lam S) {T σ : ℝ} (hf : IsCaloricFlow T E.Y E.B E.ψ)
    (hσ : 0 < σ) (hT : S < T) (j : Fin 2) :
    AEStronglyMeasurable (fun x : Plane => ∫ r in Ioo σ S, axG E j (r, x)) volume := by
  have h := aestronglyMeasurable_of_continuousOn_slab (ax_G_cont E hf j)
  rw [volume_restrict_slab] at h
  have h' : AEStronglyMeasurable (axG E j)
      (((volume : Measure ℝ).restrict (Ioo σ S)).prod (volume : Measure Plane)) :=
    h.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioo hσ.le hT.le) le_rfl) le_rfl)
  exact h'.prod_swap.integral_prod_right'

/-- A bound for `‖∫_σ^S ∑_l 𝐃_{llj} ψ‖₂` which is uniform in `σ ∈ [s, S)`. -/
private lemma ax_G_bound (E : CaloricExt lam S) (hlam : 0 < lam) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ σ ∈ Ico s S, ∀ j,
      eLpNorm (fun x : Plane => ∫ r in Ioo σ S, axG E j (r, x)) 2 volume ≤ M := by
  obtain ⟨T, hS, hT, hf⟩ := E.approx_exists_flow hlam
  set N := supNorm (Ioc 0 S) (parNorm E.B (-(1 / 2)) 3 2 E.ψ) with hN
  have hNt : N ≠ ⊤ := E.supNorm_parNorm_ne_top hlam 2
  set W : ℝ≥0∞ := 2 * (N / ENNReal.ofReal s) with hW
  have hWt : W ≠ ⊤ := ENNReal.mul_ne_top (by simp)
    (ENNReal.div_ne_top hNt (by simpa using hs))
  set V : ℝ≥0∞ := 2 * (W * W * ENNReal.ofReal S * ENNReal.ofReal S) with hV
  have hVt : V ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hWt hWt) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)
  refine ⟨V ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVt, fun σ hσ j => ?_⟩
  have hσ0 : 0 < σ := hs.trans_le hσ.1
  have hbd : ∀ t ∈ Ico σ S, eLpNorm (fun x : Plane => axG E j (t, x)) 2 volume ≤ W := by
    intro t ht
    have ht0 : 0 < t := hσ0.trans_le ht.1
    have hword : ∀ l : Fin 2,
        eLpNorm (fun x : Plane => iterCovD E.B ex [l, l, j] E.ψ (t, x)) 2 volume ≤
          N / ENNReal.ofReal s := by
      intro l
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hs)) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      refine le_trans ?_ (le_supNorm (I := Ioc 0 S) (g := parNorm E.B (-(1 / 2)) 3 2 E.ψ)
        (s := t) ⟨ht0, ht.2.le⟩)
      have e : (-(1 / 2) : ℝ) + ((3 : ℕ) : ℝ) / 2 = 1 := by norm_num
      unfold parNorm
      rw [e, Real.rpow_one]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hσ.1.trans ht.1)) ?_
      have h1 := Finset.single_le_sum (f := fun J : Fin 3 → Fin 2 =>
        eLpNorm (fun x : Plane => iterCovD E.B ex (List.ofFn J) E.ψ (t, x)) 2 volume)
        (a := ![l, l, j]) (fun _ _ => zero_le) (Finset.mem_univ ![l, l, j])
      have e2 : List.ofFn ![l, l, j] = [l, l, j] := by simp [List.ofFn_succ]
      rw [e2] at h1
      exact h1
    have e : (fun x : Plane => axG E j (t, x)) =
        ∑ l : Fin 2, fun x : Plane => iterCovD E.B ex [l, l, j] E.ψ (t, x) := by
      funext x
      simp [axG, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [Fin.sum_univ_two, hW, two_mul]
    exact add_le_add (hword 0) (hword 1)
  have hsq := sq_eLpNorm_intervalIntegral_le (ax_G_cont E hf j) hσ0 hσ.2.le hT hWt hbd
  have hpair : ∀ r ∈ Ioo σ S,
      ‖∫ x : Plane, conj (∫ t in r..S, axG E j (t, x)) * axG E j (r, x)‖ₑ ≤
        W * W * ENNReal.ofReal S := by
    intro r hr
    have hrT : r ∈ Ioo 0 T := ⟨hσ0.trans hr.1, hr.2.trans hT⟩
    refine (hsq.2 r hr _ (continuous_slice_of_continuousOn_slab (ax_G_cont E hf j) hrT)
      (ne_top_of_le_ne_top hWt (hbd r ⟨hr.1.le, hr.2⟩))).trans ?_
    have h1 : ∀ t ∈ Ioo r S,
        ‖∫ x : Plane, conj (axG E j (t, x)) * axG E j (r, x)‖ₑ ≤ W * W := by
      intro t ht
      have htT : t ∈ Ioo 0 T := ⟨hrT.1.trans ht.1, ht.2.trans hT⟩
      have hct := continuous_slice_of_continuousOn_slab (ax_G_cont E hf j) htT
      have hcr := continuous_slice_of_continuousOn_slab (ax_G_cont E hf j) hrT
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
        ((lintegral_enorm_mul_le_two hct.aestronglyMeasurable hcr.aestronglyMeasurable).trans
          (mul_le_mul' (hbd t ⟨hr.1.le.trans ht.1.le, ht.2⟩) (hbd r ⟨hr.1.le, hr.2⟩)))
      rw [eNorm_mul, RCLike.eNorm_conj]
    refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
    rw [setLIntegral_const, Real.volume_Ioo]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [hr.1, hσ0])) _
  have h2 : eLpNorm (fun x : Plane => ∫ t in σ..S, axG E j (t, x)) 2 volume ^ 2 ≤ V := by
    refine hsq.1.trans (mul_le_mul_right ?_ _)
    refine (setLIntegral_mono' measurableSet_Ioo hpair).trans ?_
    rw [setLIntegral_const, Real.volume_Ioo]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [hσ0])) _
  have e : (fun x : Plane => ∫ r in Ioo σ S, axG E j (r, x)) =
      fun x : Plane => ∫ t in σ..S, axG E j (t, x) := by
    funext x
    rw [intervalIntegral.integral_of_le hσ.2.le, integral_Ioc_eq_integral_Ioo]
  rw [e]
  have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at h3

/-- The integral of the covariant Laplacian term, for the `n`-th approximation and for the general
extensions. -/
private lemma ax_covLap (E E' : CaloricExt lam S) (hlam : 0 < lam) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (j : Fin 2) :
    let a := eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
      (covLap (E.approxB n) ex (covD (E.approxB n) (ex j) (E.approxψ n)) (r, x) -
        covLap (E'.approxB n) ex (covD (E'.approxB n) (ex j) (E'.approxψ n)) (r, x))) 2 volume
    let b := eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
      ((∑ l, E.jet [l, l, j] r x) - ∑ l, E'.jet [l, l, j] r x)) 2 volume
    let c := E.g.err n * eLpNorm (fun x : Plane => ∫ r in Ioo σ S, axG E j (r, x)) 2 volume +
      E'.g.err n * eLpNorm (fun x : Plane => ∫ r in Ioo σ S, axG E' j (r, x)) 2 volume
    a ≤ b + c ∧ b ≤ a + c := by
  intro a b c
  obtain ⟨T, -, hT, hf⟩ := E.approx_exists_flow hlam
  obtain ⟨T', -, hT', hf'⟩ := E'.approx_exists_flow hlam
  set H : Plane → ℂ := fun x => ∫ r in Ioo σ S, axG E j (r, x) with hH
  set H' : Plane → ℂ := fun x => ∫ r in Ioo σ S, axG E' j (r, x) with hH'
  have happ : ∀ (F : CaloricExt lam S) (TF : ℝ), S < TF → IsCaloricFlow TF F.Y F.B F.ψ →
      ∀ r ∈ Ioo σ S, ∀ x : Plane,
        covLap (F.approxB n) ex (covD (F.approxB n) (ex j) (F.approxψ n)) (r, x) =
          cphase (moll n F.g.χ) x * axG F j (r, x) := by
    intro F TF hTF hfF r hr x
    have hz : ((r, x) : HPlane) ∈ slab TF := mem_slab.2 ⟨hσ.trans hr.1, hr.2.trans hTF⟩
    unfold axG covLap
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ =>
      iterCovD_gaugeA (F.g.isSmoothGauge_moll n).smooth hfF.ym.smooth hfF.smooth [l, l, j] hz
  have hgen : ∀ (F : CaloricExt lam S) (r : ℝ) (x : Plane),
      ∑ l, F.jet [l, l, j] r x = F.g.phase x * axG F j (r, x) := by
    intro F r x
    unfold axG
    rw [Finset.mul_sum]
    rfl
  have ea : (fun x : Plane => ∫ r in Ioo σ S,
      (covLap (E.approxB n) ex (covD (E.approxB n) (ex j) (E.approxψ n)) (r, x) -
        covLap (E'.approxB n) ex (covD (E'.approxB n) (ex j) (E'.approxψ n)) (r, x))) =
        (fun x => cphase (moll n E.g.χ) x * H x) - fun x => cphase (moll n E'.g.χ) x * H' x := by
    funext x
    rw [Pi.sub_apply, hH, hH']
    simp only
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((ax_G_int E hf hσ hT j x).const_mul _)
        ((ax_G_int E' hf' hσ hT' j x).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [happ E T hT hf r hr x, happ E' T' hT' hf' r hr x]
  have eb : (fun x : Plane => ∫ r in Ioo σ S,
      ((∑ l, E.jet [l, l, j] r x) - ∑ l, E'.jet [l, l, j] r x)) =
        (fun x => E.g.phase x * H x) - fun x => E'.g.phase x * H' x := by
    funext x
    rw [Pi.sub_apply, hH, hH']
    simp only
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((ax_G_int E hf hσ hT j x).const_mul _)
        ((ax_G_int E' hf' hσ hT' j x).const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ => by simp only [hgen]
  have h1 := E.g.eLpNorm_cphase_sub_le n (ax_G_meas E hf hσ hT j) 2
  have h2 := E'.g.eLpNorm_cphase_sub_le n (ax_G_meas E' hf' hσ hT' j) 2
  simp only [a, b, c, ea, eb]
  change eLpNorm (fun x => cphase (moll n E.g.χ) x * H x - E.g.phase x * H x) 2 volume ≤
    E.g.err n * eLpNorm H 2 volume at h1
  change eLpNorm (fun x => cphase (moll n E'.g.χ) x * H' x - E'.g.phase x * H' x) 2 volume ≤
    E'.g.err n * eLpNorm H' 2 volume at h2
  set p := fun x => cphase (moll n E.g.χ) x * H x
  set p' := fun x => cphase (moll n E'.g.χ) x * H' x
  set q := fun x => E.g.phase x * H x
  set q' := fun x => E'.g.phase x * H' x
  change eLpNorm (p - q) 2 volume ≤ _ at h1
  change eLpNorm (p' - q') 2 volume ≤ _ at h2
  refine ⟨?_, ?_⟩
  · have e : p - p' = (q - q') + ((p - q) - (p' - q')) := by abel
    rw [e]
    exact (eLpNorm_add_le one_le_two).trans
      (add_le_add le_rfl ((eLpNorm_sub_le one_le_two).trans (add_le_add h1 h2)))
  · have e : q - q' = (p - p') - ((p - q) - (p' - q')) := by abel
    rw [e]
    exact (eLpNorm_sub_le one_le_two).trans
      (add_le_add le_rfl ((eLpNorm_sub_le one_le_two).trans (add_le_add h1 h2)))

/-- Covariant gradient difference at positive heat-times, with the supremum over the lower limit of
the integral. -/
theorem CaloricExt.covD_diff_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (E E' : CaloricExt lam S) (s : ℝ),
    0 < lam → s ∈ Ioc 0 S →
    E.jetDiff E' 1 2 s ≤ C * (E.jetDiff E' 1 2 S +
      (⨆ σ ∈ Ico s S, ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
        ((∑ l, E.jet [l, l, j] r x) - ∑ l, E'.jet [l, l, j] r x)) 2 volume) +
      eLpNorm (fun x => E.X.F x - E'.X.F x) 2 volume) := by
  obtain ⟨C, hC⟩ := Magnetic.covD_diff_le
  refine ⟨C, fun lam S E E' s hlam hs => ?_⟩
  obtain ⟨M, hM, hMb⟩ := ax_G_bound E hlam hs.1
  obtain ⟨M', hM', hMb'⟩ := ax_G_bound E' hlam hs.1
  have hsup : Near (⨆ σ ∈ Ico s S, ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
        ((∑ l, E.jet [l, l, j] r x) - ∑ l, E'.jet [l, l, j] r x)) 2 volume) fun n =>
      ⨆ σ ∈ Ico s S, ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
        (covLap (E.approxB n) ex (covD (E.approxB n) (ex j) (E.approxψ n)) (r, x) -
          covLap (E'.approxB n) ex (covD (E'.approxB n) (ex j) (E'.approxψ n)) (r, x)))
          2 volume := by
    have ht : Tendsto (fun n => ∑ _j : Fin 2, (E.g.err n * M + E'.g.err n * M')) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.mul_const (b := M) E.g.tendsto_err (Or.inr hM)
      have h2 := ENNReal.Tendsto.mul_const (b := M') E'.g.tendsto_err (Or.inr hM')
      rw [zero_mul] at h1 h2
      have h3 := h1.add h2
      rw [add_zero] at h3
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun _ _ => h3
    refine ⟨_, ht, fun n => ⟨iSup₂_le fun σ hσ => ?_, iSup₂_le fun σ hσ => ?_⟩⟩
    all_goals
      have hσ0 : 0 < σ := hs.1.trans_le hσ.1
      have hc : ∀ j : Fin 2,
          E.g.err n * eLpNorm (fun x : Plane => ∫ r in Ioo σ S, axG E j (r, x)) 2 volume +
            E'.g.err n * eLpNorm (fun x : Plane => ∫ r in Ioo σ S, axG E' j (r, x)) 2 volume ≤
              E.g.err n * M + E'.g.err n * M' := fun j =>
        add_le_add (mul_le_mul_right (hMb σ hσ j) _) (mul_le_mul_right (hMb' σ hσ j) _)
    · refine le_trans (Finset.sum_le_sum fun j _ =>
        (ax_covLap E E' hlam hσ0 n j).1.trans (add_le_add le_rfl (hc j))) ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add (le_iSup₂ (f := fun σ (_ : σ ∈ Ico s S) => ∑ j : Fin 2,
        eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
          ((∑ l, E.jet [l, l, j] r x) - ∑ l, E'.jet [l, l, j] r x)) 2 volume) σ hσ) le_rfl
    · refine le_trans (Finset.sum_le_sum fun j _ =>
        (ax_covLap E E' hlam hσ0 n j).2.trans (add_le_add le_rfl (hc j))) ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add (le_iSup₂ (f := fun σ (_ : σ ∈ Ico s S) => ∑ j : Fin 2,
        eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
          (covLap (E.approxB n) ex (covD (E.approxB n) (ex j) (E.approxψ n)) (r, x) -
            covLap (E'.approxB n) ex (covD (E'.approxB n) (ex j) (E'.approxψ n)) (r, x)))
            2 volume) σ hσ) le_rfl
  refine (CaloricExt.near_jetDiff_at E E' hlam 0 hs).le_const_mul
    (((CaloricExt.near_jetDiff E E' hlam 0).add hsup).add (Near.refl _)) C
    (Eventually.of_forall fun n => ?_)
  have h := hC lam S _ _ _ _ _ _ s hlam (E.isSmoothExt_approx hlam n)
    (E'.isSmoothExt_approx hlam n) hs
  rwa [ax_F E E' n] at h

/-! ### The Gauss tension field -/

private lemma ax_Dφ (E : CaloricExt lam S) (n : ℕ) (j : Fin 2) :
    eLpNorm ((E.approxX n).Dφ j) 2 volume = eLpNorm (E.X.Dφ j) 2 volume := by
  have hm := (E.Y.memLp_Dφ j).aestronglyMeasurable
  have h1 : eLpNorm ((E.approxX n).Dφ j) 2 volume = eLpNorm (E.Y.Dφ j) 2 volume :=
    eLpNorm_cphase_mul (E.g.isSmoothGauge_moll n).smooth.continuous hm 2
  rw [h1, ← E.g.eLpNorm_phase_mul hm 2]
  refine eLpNorm_congr_ae ?_
  filter_upwards [E.gauge.fields.2.2.2.2 j] with x hx
  exact hx.symm

/-- Gauss tension field difference bound. -/
theorem CaloricExt.gauss_diff : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (E E' : CaloricExt lam S), 0 < lam →
    supNorm (Ioc 0 S) (fun s => eLpNorm (fun x : Plane =>
        gaussField E.B E.ψ (s, x) - gaussField E'.B E'.ψ (s, x)) 2 volume) +
      scaleNorm (Ioo 0 S) 2 (parNorm 0 0 1 2
        (fun z => ((gaussField E.B E.ψ z - gaussField E'.B E'.ψ z : ℝ) : ℂ))) ≤
      C * (eLpNorm (fun x => E.X.G x - E'.X.G x) 2 volume +
        (∑ j, eLpNorm (E.X.Dφ j) 2 volume + ∑ j, eLpNorm (E'.X.Dφ j) 2 volume) *
          scaleNorm (Ioo 0 S) 2 (E.parDiff E' 0 1 2)) := by
  obtain ⟨C, hC⟩ := Magnetic.gauss_diff
  refine ⟨C, fun lam S E E' hlam => ?_⟩
  obtain ⟨T, hS, hT, hf⟩ := E.approx_exists_flow hlam
  obtain ⟨T', -, hT', hf'⟩ := E'.approx_exists_flow hlam
  -- finiteness for the gradient term
  have hfin : ∀ (F : CaloricExt lam S), ∀ r ∈ Ioo 0 S, parNorm F.B 0 1 2 F.ψ r ≠ ⊤ := by
    intro F r hr
    rw [ax_parNorm_zero _ _ _ hr.1]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ne_top_of_le_ne_top (F.supNorm_parNorm_ne_top hlam 0)
      (le_supNorm (I := Ioc 0 S) (g := parNorm F.B (-(1 / 2)) 1 2 F.ψ) ⟨hr.1, hr.2.le⟩)
  have hNf : ∀ (F : CaloricExt lam S), scaleNorm (Ioo 0 S) 2 (parNorm F.B 0 1 2 F.ψ) ≠ ⊤ := by
    intro F
    have hfl := F.smoothExt.toFlow
    set M := supNorm (Ioc 0 S) (parNorm F.B (-(1 / 2)) 1 2 F.ψ) with hM
    have hMt : M ≠ ⊤ := F.supNorm_parNorm_ne_top hlam 0
    rw [scaleNorm_two_eq (aemeasurable_parNorm hfl.ym.smooth hfl.smooth _ _ _)]
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
      (b := ∫⁻ _r in Ioo 0 S, M ^ 2) ?_ (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_))
    · rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hMt) ENNReal.ofReal_ne_top
    have h1 : parNorm F.B 0 1 2 F.ψ r ≤ ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * M := by
      rw [ax_parNorm_zero _ _ _ hr.1]
      exact mul_le_mul_right (le_supNorm (I := Ioc 0 S)
        (g := parNorm F.B (-(1 / 2)) 1 2 F.ψ) ⟨hr.1, hr.2.le⟩) _
    refine (mul_le_mul_left (pow_le_pow_left' h1 2) _).trans (le_of_eq ?_)
    have h2 : ENNReal.ofReal (r ^ (1 / 2 : ℝ)) ^ 2 * ENNReal.ofReal r⁻¹ = 1 := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hr.1.le _),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]
      norm_num [hr.1.ne']
    rw [mul_pow, mul_right_comm, h2, one_mul]
  have hr := CaloricExt.near_scaleNorm_parDiff_of E E' hlam 0 1 measurableSet_Ioo Subset.rfl
    hNf hfin
  have hD : ∑ j, eLpNorm (E.X.Dφ j) 2 volume + ∑ j, eLpNorm (E'.X.Dφ j) 2 volume ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => (E.X.memLp_Dφ j).eLpNorm_ne_top,
      ENNReal.sum_ne_top.2 fun j _ => (E'.X.memLp_Dφ j).eLpNorm_ne_top⟩
  refine (Near.refl _).le_const_mul ((Near.refl _).add (hr.const_mul hD)) C
    (Eventually.of_forall fun n => ?_)
  have h := hC lam S _ _ _ _ _ _ hlam (E.isSmoothExt_approx hlam n)
    (E'.isSmoothExt_approx hlam n)
  have eG : eLpNorm (fun x => (E.approxX n).G x - (E'.approxX n).G x) 2 volume =
      eLpNorm (fun x => E.X.G x - E'.X.G x) 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [E.approxX_G n, E'.approxX_G n] with x h1 h2
    rw [h1, h2]
  simp only [eG, ax_Dφ] at h
  have hgauss : ∀ (F : CaloricExt lam S) (TF : ℝ), IsCaloricFlow TF F.Y F.B F.ψ →
      EqOn (gaussField (F.approxB n) (F.approxψ n)) (gaussField F.B F.ψ) (slab TF) :=
    fun F TF hfF => gaussField_gaugeA (F.g.isSmoothGauge_moll n).smooth hfF.ym.smooth
  have hsm : S < min T T' := lt_min hT hT'
  have hboth : EqOn (fun z => ((gaussField (E.approxB n) (E.approxψ n) z -
        gaussField (E'.approxB n) (E'.approxψ n) z : ℝ) : ℂ))
      (fun z => ((gaussField E.B E.ψ z - gaussField E'.B E'.ψ z : ℝ) : ℂ))
      (slab (min T T')) := by
    intro z hz
    have hz1 : z ∈ slab T := mem_slab.2 ⟨(mem_slab.1 hz).1,
      (mem_slab.1 hz).2.trans_le (min_le_left _ _)⟩
    have hz2 : z ∈ slab T' := mem_slab.2 ⟨(mem_slab.1 hz).1,
      (mem_slab.1 hz).2.trans_le (min_le_right _ _)⟩
    simp only [hgauss E T hf hz1, hgauss E' T' hf' hz2]
  have e1 : supNorm (Ioc 0 S) (fun s => eLpNorm (fun x : Plane =>
        gaussField E.B E.ψ (s, x) - gaussField E'.B E'.ψ (s, x)) 2 volume) =
      supNorm (Ioc 0 S) (fun s => eLpNorm (fun x : Plane =>
        gaussField (E.approxB n) (E.approxψ n) (s, x) -
          gaussField (E'.approxB n) (E'.approxψ n) (s, x)) 2 volume) := by
    refine iSup_congr fun s => iSup_congr fun hs => ?_
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    have hz1 : ((s, x) : HPlane) ∈ slab T := mem_slab.2 ⟨hs.1, hs.2.trans_lt hT⟩
    have hz2 : ((s, x) : HPlane) ∈ slab T' := mem_slab.2 ⟨hs.1, hs.2.trans_lt hT'⟩
    simp only [hgauss E T hf hz1, hgauss E' T' hf' hz2]
  have e2 : scaleNorm (Ioo 0 S) 2 (parNorm 0 0 1 2
        (fun z => ((gaussField E.B E.ψ z - gaussField E'.B E'.ψ z : ℝ) : ℂ))) =
      scaleNorm (Ioo 0 S) 2 (parNorm 0 0 1 2 (fun z =>
        ((gaussField (E.approxB n) (E.approxψ n) z -
          gaussField (E'.approxB n) (E'.approxψ n) z : ℝ) : ℂ))) := by
    refine eLpNorm_congr_ae ((ae_heatMeasure_iff measurableSet_Ioo
      (fun r hr => hr.1)).2 (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_))
    unfold parNorm
    refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    have hz : ((s, x) : HPlane) ∈ slab (min T T') := mem_slab.2 ⟨hs.1, hs.2.trans hsm⟩
    exact (iterCovD_congr (isOpen_slab _) hboth (List.ofFn J) hz).symm
  rw [e1, e2]
  exact h

end Magnetic
