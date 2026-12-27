module

public import css_gwp.Caloric.MagneticPotential.Basic
import css_gwp.Caloric.MagneticPotential.Linfty
import css_gwp.Caloric.DivCurl
import css_gwp.Caloric.GradientSmoothing.Tools
import Mathlib.Analysis.Complex.ExponentialBounds
import css_gwp.Caloric.LowHigh
import css_gwp.Magnetic.Parabolic.DiffConnection.Basic
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz

/-!
# The magnetic potential difference bounds

`eq:Ax-diff`, `eq:Ax-diff-linfty` and `cor:converge-low`: in caloric gauge the difference of the
magnetic potentials is obtained from its value at heat-time `S` by integrating
`∂_s δA_k = ∂^ℓ δF_{ℓk}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- **Magnetic potential `L⁴`-difference bound**, including `s = 0` (paper: `eq:Ax-diff`). -/
theorem conn_diff_L4 {lam S : ℝ} (hlam : 0 < lam) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    ∑ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume +
        supNorm (Ioc 0 S) (fun s =>
          ∑ k, eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) 4 volume) ≤
      C * distE0 N M S X X' A A' φ φ' := by
  obtain ⟨c, hc⟩ := magField_diff_weighted (S := S) hlam N M
  refine ⟨2 * (1 + 64 * c), fun X X' A A' φ φ' h h' => ?_⟩
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  obtain ⟨hS, hS1, -⟩ := h.basic hlam
  have hT : 0 < T := hS.trans hST
  set d := distE0 N M S X X' A A' φ φ' with hd
  set F₀ : Plane → ℝ := fun x => X.F x - X'.F x with hF₀def
  have hF₀ : MemLp F₀ 2 volume := X.memLp_F.sub X'.memLp_F
  have hadm := Heat.heatAdm_of_memLp one_le_two hF₀
  -- the weighted bound for `δF(t)`
  have hF : ∀ t ∈ Ioo 0 S, eLpNorm (heat t F₀) 2 volume ≤
      ENNReal.ofReal (t ^ (-(1 / 8) : ℝ)) * (c * d) := by
    intro t ht
    have h1 := (le_supNorm (g := fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
        eLpNorm (fun x : Plane => magField A (s, x) - magField A' (s, x)) 2 volume)
      (I := Ioc 0 S) ⟨ht.1, ht.2.le⟩).trans (hc X X' A A' φ φ' h h')
    rw [magField_sub_eq_heat hf hf' hT ⟨ht.1, ht.2.trans hST⟩] at h1
    have h2 : ENNReal.ofReal (t ^ (-(1 / 8) : ℝ)) * ENNReal.ofReal (t ^ (1 / 8 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← Real.rpow_add ht.1,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc eLpNorm (heat t F₀) 2 volume
        = ENNReal.ofReal (t ^ (-(1 / 8) : ℝ)) *
            (ENNReal.ofReal (t ^ (1 / 8 : ℝ)) * eLpNorm (heat t F₀) 2 volume) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h1
  -- the integrated bound
  set Mk : Fin 2 → ℝ≥0∞ := fun k =>
    eLpNorm (fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k)) 4 volume + 32 * (c * d) with hMk
  have hcont : ∀ (k : Fin 2), ∀ s ∈ Ioc 0 S,
      Continuous fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k) := by
    intro k s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hST⟩
    exact (continuous_slice_of_continuousOn_slab
        (hf.ym.smooth.continuousOn.clm_apply continuousOn_const) hsT).sub
      (continuous_slice_of_continuousOn_slab
        (hf'.ym.smooth.continuousOn.clm_apply continuousOn_const) hsT)
  have hbound : ∀ (k : Fin 2), ∀ s ∈ Ioc 0 S,
      eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) 4 volume ≤ Mk k := by
    intro k s hs
    set f : Plane → ℝ := fun x => (A (s, x) (ex k) - A' (s, x) (ex k)) -
      (A (S, x) (ex k) - A' (S, x) (ex k)) with hfdef
    have hfc : Continuous f := (hcont k s hs).sub (hcont k S ⟨hS, le_rfl⟩)
    set W : ℝ → Plane → ℝ := fun r x => fderiv ℝ (heat r F₀) x (e k.rev) with hW
    have hmain : eLpNorm f 4 volume ≤ 32 * (c * d) := by
      refine eLpNorm_le_of_forall_closedBall_plane hfc.aestronglyMeasurable fun n => ?_
      set K : Set Plane := Metric.closedBall 0 n with hK
      have hKc : IsCompact K := isCompact_closedBall _ _
      have : IsFiniteMeasure (volume.restrict K : Measure Plane) :=
        isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
      have hfL : MemLp f 4 (volume.restrict K) := by
        obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hfc.continuousOn
        exact MemLp.of_bound hfc.aestronglyMeasurable B
          ((ae_restrict_mem hKc.measurableSet).mono hB)
      have hWm : AEMeasurable (fun q : ℝ × Plane => ‖W q.1 q.2‖ₑ)
          ((volume.restrict (Ioo s S)).prod (volume.restrict K)) := by
        rw [Measure.prod_restrict]
        refine AEMeasurable.eNorm (ContinuousOn.aemeasurable ?_
          (measurableSet_Ioo.prod hKc.measurableSet))
        refine (Heat.contDiffOn_dheat hadm k.rev).continuousOn.mono
          (Set.prod_mono (fun r (hr : r ∈ Ioo s S) => hs.1.trans hr.1) (subset_univ _)) |>.congr fun q hq => ?_
        exact Heat.fderiv_heat_apply hadm (hs.1.trans hq.1.1) q.2 k.rev
      have hWt : ∀ᵐ r ∂(volume.restrict (Ioo s S)),
          AEStronglyMeasurable (W r) (volume.restrict K) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
        exact (((Heat.contDiff_heat hadm (hs.1.trans hr.1)).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable
      refine (Heat.eLpNorm_le_lintegral_eLpNorm (by norm_num) (by norm_num) hfL hWm hWt
        (Eventually.of_forall fun x => enorm_conn_sub_le hf hf' hST hs x k)).trans ?_
      have hpt : ∀ r ∈ Ioo s S, eLpNorm (W r) 4 (volume.restrict K) ≤
          (4 * (c * d)) * ENNReal.ofReal (r ^ (-(7 / 8) : ℝ)) := by
        intro r hr
        have hr0 : 0 < r := hs.1.trans hr.1
        have h2 : 0 < r / 2 := by positivity
        refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
        refine (eLpNorm_fderiv_heat_F_le X X' hr0 (p := 4) (by norm_num) k.rev).trans ?_
        refine (mul_le_mul' le_rfl (hF (r / 2) ⟨h2, (half_lt_self hr0).trans hr.2⟩)).trans ?_
        have he : -(1 / 2) - (((2 : ℝ≥0∞)⁻¹).toReal - ((4 : ℝ≥0∞)⁻¹).toReal) = -(3 / 4 : ℝ) := by
          norm_num
        have hle : 2 * (r / 2) ^ (-(3 / 4) : ℝ) * (r / 2) ^ (-(1 / 8) : ℝ) ≤
            4 * r ^ (-(7 / 8) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add h2,
            show (-(3 / 4) : ℝ) + -(1 / 8) = -(7 / 8) by norm_num, Real.div_rpow hr0.le zero_le_two,
            Real.rpow_neg zero_le_two, div_inv_eq_mul]
          have h3 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
            conv_rhs => rw [← Real.rpow_one 2]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hr0.le (-(7 / 8) : ℝ))
          linarith only [h4]
        rw [he, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring
      refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
      rw [lintegral_const_mul'' _ (by fun_prop)]
      have hint : ∫⁻ r in Ioo s S, ENNReal.ofReal (r ^ (-(7 / 8) : ℝ)) ≤ 8 := by
        refine (lintegral_mono_set (Ioo_subset_Ioo hs.1.le le_rfl)).trans ?_
        rw [lintegral_Ioo_rpow_neg hS.le (by norm_num), ← ENNReal.ofReal_ofNat]
        refine ENNReal.ofReal_le_ofReal ?_
        have := Real.rpow_le_one hS.le hS1.le (show (0 : ℝ) ≤ 1 - 7 / 8 by norm_num)
        rw [div_le_iff₀ (by norm_num)]
        linarith only [this]
      refine (mul_le_mul' le_rfl hint).trans_eq ?_
      ring
    have he : (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) =
        (fun x => A (S, x) (ex k) - A' (S, x) (ex k)) + f := by
      funext x
      simp only [hfdef, Pi.add_apply]
      ring
    rw [he]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl hmain)
  have htrace : ∀ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume ≤ Mk k := fun k =>
    eLpNorm_four_trace_le hf hf' hS hST k fun s hs => hbound k s ⟨hs.1, hs.2.le⟩
  have hsum : ∑ k, Mk k ≤ (1 + 64 * c : ℝ≥0) * d := by
    have hAS : ∑ k, eLpNorm (fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k)) 4 volume ≤ d :=
      le_self_add.trans (le_distE0_parts N M S X X' A A' φ φ').1
    simp only [hMk, Finset.sum_add_distrib]
    refine (add_le_add hAS le_rfl).trans_eq ?_
    rw [Fin.sum_univ_two]
    push_cast
    ring
  refine (add_le_add ((Finset.sum_le_sum fun k _ => htrace k).trans hsum)
    (supNorm_le fun s hs => (Finset.sum_le_sum fun k _ => hbound k s hs).trans hsum)).trans_eq ?_
  push_cast
  ring

private lemma one_le_log_div {S s₀ : ℝ} (hS : 0 < S) (hs₀ : 0 < s₀) (h : s₀ < S / 1000) :
    1 ≤ Real.log (S / s₀) := by
  rw [Real.le_log_iff_exp_le (div_pos hS hs₀)]
  have h2 : (1000 : ℝ) ≤ S / s₀ := by
    rw [le_div_iff₀ hs₀]
    rw [lt_div_iff₀ (by norm_num)] at h
    linarith only [h]
  have h3 := Real.exp_one_lt_three
  linarith only [h2, h3]

/-- **Convergence of the low-frequency part**, quantitative form (paper: `cor:converge-low`). -/
theorem distA_le_distE0 {lam S : ℝ} (hlam : 0 < lam) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (s₀ : ℝ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' → 0 < s₀ → s₀ < S / 1000 →
    distA X X' ≤ C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
      (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨K1, h1⟩ := conn_diff_L4 (S := S) hlam N M
  obtain ⟨K2, h2⟩ := magField_diff (S := S) hlam 0 N M
  obtain ⟨Cd, hCd⟩ := eLpNorm_grad_le_div_curl
  refine ⟨K1 + Cd * (K2 + 2), fun X X' A A' φ φ' s₀ h h' hs₀ hsS => ?_⟩
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  obtain ⟨hS, -⟩ := h.basic hlam
  have hT : 0 < T := hS.trans hST
  obtain ⟨hB, hm, hF⟩ := diff_flow hf hf' hT
  have hF₀ : MemLp (fun x => X.F x - X'.F x) 2 volume := X.memLp_F.sub X'.memLp_F
  set d := distE0 N M S X X' A A' φ φ' with hd
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  have hL1 : 1 ≤ L := by
    rw [hL, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow (one_le_log_div hS hs₀ hsS) (by norm_num))
  have hdLzd : d ≤ L * (z + d) := le_add_self.trans (le_mul_of_one_le_left' hL1)
  have hL4 : ∑ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume ≤ K1 * d :=
    le_self_add.trans (h1 X X' A A' φ φ' h h')
  -- the curl
  have hcurl : eLpNorm (fun x => X.F x - X'.F x) 2 volume ≤ K2 * L * (z + d) := by
    refine data_le hB hm hF₀ hS hST fun s hs => ?_
    have h3 := (le_supNorm (I := Ioc 0 S) (g := parNorm 0 0 0 2
      (fun z => ((magField A z - magField A' z : ℝ) : ℂ))) ⟨hs.1, hs.2.le⟩).trans
      (le_self_add.trans (h2 X X' A A' φ φ' s₀ h h' hs₀ hsS))
    rw [parNorm_zero_two] at h3
    have he : (fun x : Plane => ((magField A (s, x) - magField A' (s, x) : ℝ) : ℂ)) =
        fun x => ((magField (fun z => A z - A' z) (s, x) : ℝ) : ℂ) := by
      funext x
      rw [hF (mem_slab.2 ⟨hs.1, hs.2.trans hST⟩ : ((s, x) : HPlane) ∈ slab T)]
    have hm' : AEStronglyMeasurable
        (fun x : Plane => magField (fun z => A z - A' z) (s, x)) volume :=
      (continuous_slice_of_continuousOn_slab
        (contDiffOn_magField (isOpen_slab T) hB.smooth).continuousOn
        ⟨hs.1, hs.2.trans hST⟩).aestronglyMeasurable
    rwa [he, eLpNorm_ofReal_comp hm'] at h3
  -- the divergence
  have hdiv : eLpNorm (fun x => (X.da 0 0 x - X'.da 0 0 x) + (X.da 1 1 x - X'.da 1 1 x)) 2
      volume ≤ 2 * d := by
    have hae := DiffConnection.div_sub_ae hf.ym hf'.ym hf.caloric hf'.caloric hf.trace_a
      hf'.trace_a (g := fun j k x => X.da j k x - X'.da j k x)
      (fun j k => (X.weak_da j k).sub (X'.weak_da j k)) (s := S) ⟨hS, hST⟩
    rw [← eLpNorm_congr_ae hae]
    have hsm : ∀ l : Fin 2, ContDiffOn ℝ ∞ (fun w => A w (ex l) - A' w (ex l)) (slab T) :=
      fun l => (hf.ym.smooth.clm_apply contDiffOn_const).sub
        (hf'.ym.smooth.clm_apply contDiffOn_const)
    have hbd : ∀ l : Fin 2, eLpNorm (fun x : Plane =>
        fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (S, x) (ex l)) 2 volume ≤ d := by
      intro l
      have h3 := eLpNorm_iterD_le_distAS (M := M) (m := 0) (Nat.succ_pos M) S A A' l ![l]
      exact h3.trans (le_distE0_parts N M S X X' A A' φ φ').1
    have he : (fun x : Plane => ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (S, x) (ex l)) =
        ∑ l : Fin 2, fun x : Plane =>
          fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (S, x) (ex l) := by
      funext x
      rw [Finset.sum_apply]
    rw [he]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hbd 0) (hbd 1)
  have hda := hCd (fun k x => X.a k x - X'.a k x) (fun j k x => X.da j k x - X'.da j k x)
    (fun k => (X.memLp_a k).sub (X'.memLp_a k)) (fun j k => (X.weak_da j k).sub (X'.weak_da j k))
  have hcurl' : (fun x => (X.da 0 1 x - X'.da 0 1 x) - (X.da 1 0 x - X'.da 1 0 x)) =
      fun x => X.F x - X'.F x := by
    funext x
    simp only [FEConfig.F]
    ring
  rw [hcurl'] at hda
  have hd2 : 2 * d ≤ 2 * (L * (z + d)) := mul_le_mul' le_rfl hdLzd
  refine (add_le_add (hL4.trans (mul_le_mul' le_rfl hdLzd))
    (hda.trans (mul_le_mul' le_rfl (add_le_add hcurl (hdiv.trans hd2))))).trans_eq ?_
  push_cast
  ring

/-- **Convergence of the low-frequency part** (paper: `cor:converge-low`): convergence in
`dist_{𝓔⁰}` implies convergence of the magnetic potentials in `L⁴ ∩ Ḣ¹`. -/
theorem converge_low {lam S : ℝ} (hlam : 0 < lam) (N M : ℕ) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) {Xn : ℕ → FEConfig} {An : ℕ → HConn}
    {φn : ℕ → HPlane → ℂ} (hn : ∀ n, IsSmoothExt lam S (Xn n) (An n) (φn n))
    (hlim : Tendsto (fun n => distE0 N M S X (Xn n) A (An n) φ (φn n)) atTop (𝓝 0)) :
    Tendsto (fun n => distA X (Xn n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := distA_le_distE0 (S := S) hlam N M
  obtain ⟨hS, -⟩ := h.basic hlam
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set g : ℝ → ℝ := fun t => Real.sqrt (2 * Real.sqrt (S * t)) with hg
  have hg0 : Tendsto (fun t => (C : ℝ≥0∞) * 2 * ENNReal.ofReal (g t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous g := by fun_prop
    have h2 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have := h1.tendsto 0
      simp only [hg, mul_zero, Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    have h4 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) * 2) h3
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofNat_ne_top))
    rwa [mul_zero] at h4
  have hS1000 : (0 : ℝ) < S / 1000 := by positivity
  obtain ⟨s₀, h1, hs₀⟩ := ((hg0.eventually_lt_const hε).and (Ioo_mem_nhdsGT hS1000)).exists
  have hz : 0 < ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) :=
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs₀.1 _)
  have hle : Real.log (S / s₀) ^ (1 / 2 : ℝ) * s₀ ^ (1 / 2 : ℝ) ≤ g s₀ := by
    have hlog : 0 ≤ Real.log (S / s₀) :=
      zero_le_one.trans (one_le_log_div hS hs₀.1 hs₀.2)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hlog]
    refine Real.sqrt_le_sqrt ?_
    have h2 := Real.log_le_rpow_div (div_pos hS hs₀.1).le (ε := 1 / 2) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h2
    have h3 : Real.sqrt (S / s₀) * s₀ = Real.sqrt (S * s₀) := by
      calc Real.sqrt (S / s₀) * s₀ = Real.sqrt (S / s₀) * Real.sqrt (s₀ ^ 2) := by
            rw [Real.sqrt_sq hs₀.1.le]
        _ = Real.sqrt (S * s₀) := by
            rw [← Real.sqrt_mul (div_pos hS hs₀.1).le]
            congr 1
            have := hs₀.1.ne'
            field_simp
    refine (mul_le_mul_of_nonneg_right h2 hs₀.1.le).trans_eq ?_
    rw [← h3]
    ring
  filter_upwards [hlim.eventually_lt_const hz] with n hdn
  refine (hC X (Xn n) A (An n) φ (φn n) s₀ h (hn n) hs₀.1 hs₀.2).trans (le_trans ?_ h1.le)
  refine (mul_le_mul' le_rfl (add_le_add le_rfl hdn.le)).trans ?_
  rw [← two_mul]
  have he : ∀ a b : ℝ≥0∞, (C : ℝ≥0∞) * a * (2 * b) = C * 2 * (a * b) := fun a b => by ring
  rw [he, ← ENNReal.ofReal_mul (Real.rpow_nonneg
    (zero_le_one.trans (one_le_log_div hS hs₀.1 hs₀.2)) _)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hle)

/-- **Magnetic potential `L^∞`-difference bound** (paper: `eq:Ax-diff-linfty`). The constant
depends on `S`. -/
theorem conn_diff_Linfty {lam S : ℝ} (hlam : 0 < lam) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (s₀ : ℝ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' → 0 < s₀ → s₀ < S / 1000 →
    supNorm (Ioc 0 S) (fun s =>
        ∑ k, eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) ⊤ volume) ≤
      C * ENNReal.ofReal (Real.log (S / s₀)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨c, hc⟩ := magDiffGrad_bounds (S := S) hlam N M
  obtain ⟨K, hK⟩ := conn_slice_top hM
  refine ⟨1 + 2 * (K + 64 * c), fun X X' A A' φ φ' s₀ h h' hs₀ hsS => supNorm_le fun s hs => ?_⟩
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  obtain ⟨hS, hS1, -⟩ := h.basic hlam
  have hT : 0 < T := hS.trans hST
  set d := distE0 N M S X X' A A' φ φ' with hd
  set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  set ℓ := Real.log (S / s₀) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log_div hS hs₀ hsS
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ1
  set L := ENNReal.ofReal ℓ with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hℓ1
  have hs₀S : s₀ < S := hsS.trans (div_lt_self hS (by norm_num))
  rcases eq_or_ne d ⊤ with hdt | hdt
  · have h1 : ((1 + 2 * (K + 64 * c) : ℝ≥0) : ℝ≥0∞) * L ≠ 0 := by
      refine mul_ne_zero ?_ (zero_lt_one.trans_le hL1).ne'
      rw [ENNReal.coe_ne_zero]
      positivity
    rw [hdt, add_top, ENNReal.mul_top h1]
    exact le_top
  have hdAS : distAS M S A A' ≤ d := (le_distE0_parts N M S X X' A A' φ φ').1
  have htop := hK S T A A' d hS hST hf.ym.smooth hf'.ym.smooth hdAS hdt
  obtain ⟨hpt, hlow, -⟩ := hc X X' A A' φ φ' h h'
  -- the integral `∫₀^S ‖(s^{1/2}∇)δF(s)‖₂ ds/s`
  set f := magDiffGrad A A' with hfdef
  have hfm : AEMeasurable f (volume.restrict (Ioo 0 S)) := by
    have hW : ContDiffOn ℝ ∞ (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (slab T) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiffOn_magField (isOpen_slab T) hf.ym.smooth).sub
          (contDiffOn_magField (isOpen_slab T) hf'.ym.smooth))
    exact (aemeasurable_parNorm (A := 0) contDiffOn_const hW 0 1 2).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hST.le) le_rfl)
  have hJ1 : ∫⁻ t in Ioo 0 s₀, f t * ENNReal.ofReal t⁻¹ ≤ (16 * c : ℝ≥0) * L * z := by
    set a := (3 + ℓ ^ (1 / 2 : ℝ)) * s₀ ^ (1 / 4 : ℝ) with ha
    have ha0 : 0 ≤ a := mul_nonneg (add_nonneg (by norm_num) (Real.rpow_nonneg hℓ0 _))
      (Real.rpow_nonneg hs₀.le _)
    have h1 : ∀ t ∈ Ioo 0 s₀, f t * ENNReal.ofReal t⁻¹ ≤
        (c * ENNReal.ofReal a) * ENNReal.ofReal (t ^ (-(3 / 4) : ℝ)) := by
      intro t ht
      refine (mul_le_mul' (hpt t ⟨ht.1, ht.2.trans hs₀S⟩) le_rfl).trans ?_
      rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul' (inv_nonneg.2 ht.1.le),
        ← ENNReal.ofReal_mul ha0]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      have h2 := one_add_sqrt_log_le (S := S) ht.1 ht.2.le hs₀S.le
      refine (mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 ht.1.le)).trans_eq ?_
      have h3 : t ^ (1 / 4 : ℝ) * t⁻¹ = t ^ (-(3 / 4) : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht.1]
        norm_num
      rw [← h3, ha]
      ring
    refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
    rw [lintegral_const_mul'' _ (by fun_prop), lintegral_Ioo_rpow_neg hs₀.le (by norm_num),
      mul_assoc, ← ENNReal.ofReal_mul ha0]
    have h2 : a * (s₀ ^ (1 - 3 / 4 : ℝ) / (1 - 3 / 4)) ≤ 16 * ℓ * s₀ ^ (1 / 2 : ℝ) := by
      have h3 : s₀ ^ (1 / 4 : ℝ) * s₀ ^ (1 / 4 : ℝ) = s₀ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hs₀]; norm_num
      have h4 : ℓ ^ (1 / 2 : ℝ) ≤ ℓ := by
        conv_rhs => rw [← Real.rpow_one ℓ]
        exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
      have h5 : a * (s₀ ^ (1 - 3 / 4 : ℝ) / (1 - 3 / 4)) =
          4 * (3 + ℓ ^ (1 / 2 : ℝ)) * s₀ ^ (1 / 2 : ℝ) := by
        rw [ha, ← h3, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
        ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right (by linarith only [h4, hℓ1])
        (Real.rpow_nonneg hs₀.le _)
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h2)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    push_cast
    ring
  have hJ2 : ∫⁻ t in Ico s₀ S, f t * ENNReal.ofReal t⁻¹ ≤ (2 * c : ℝ≥0) * L * d := by
    have hfm' : AEMeasurable f (volume.restrict (Ioo s₀ S)) :=
      hfm.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hs₀.le le_rfl) le_rfl)
    have hfh : AEStronglyMeasurable f (heatMeasure (Ioo s₀ S)) :=
      (hfm'.mono_ac (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable
    have h1 : ∫⁻ t in Ico s₀ S, f t * ENNReal.ofReal t⁻¹ =
        eLpNorm f 1 (heatMeasure (Ioo s₀ S)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hfh]
      change _ = ∫⁻ t, f t ∂heatMeasure (Ioo s₀ S)
      rw [lintegral_heatMeasure hfm']
      exact setLIntegral_congr Ioo_ae_eq_Ico.symm
    have h2 : scaleNorm (Ioo s₀ S) 2 f ≤
        c * ENNReal.ofReal (1 + ℓ ^ (1 / 2 : ℝ)) * d :=
      (scaleNorm_mono_set Ioo_subset_Ico_self _ _).trans (hlow s₀ ⟨hs₀, hs₀S⟩)
    rw [h1]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hfh).trans ?_
    rw [heatMeasure_Ioo_univ hs₀ hs₀S.le, ← hℓ, show (1 / (1 : ℝ≥0∞).toReal -
      1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num, ENNReal.ofReal_rpow_of_nonneg hℓ0
        (by norm_num)]
    refine (mul_le_mul' h2 le_rfl).trans ?_
    have h3 : ENNReal.ofReal (1 + ℓ ^ (1 / 2 : ℝ)) * ENNReal.ofReal (ℓ ^ (1 / 2 : ℝ)) ≤
        2 * L := by
      rw [hL, ← ENNReal.ofReal_mul' (Real.rpow_nonneg hℓ0 _), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : ℓ ^ (1 / 2 : ℝ) * ℓ ^ (1 / 2 : ℝ) = ℓ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hℓ1), add_halves, Real.rpow_one]
      have h5 : ℓ ^ (1 / 2 : ℝ) ≤ ℓ := by
        conv_rhs => rw [← Real.rpow_one ℓ]
        exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
      rw [add_mul, one_mul, h4]
      linarith only [h5]
    calc c * ENNReal.ofReal (1 + ℓ ^ (1 / 2 : ℝ)) * d * ENNReal.ofReal (ℓ ^ (1 / 2 : ℝ))
        = (c * d) * (ENNReal.ofReal (1 + ℓ ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (ℓ ^ (1 / 2 : ℝ))) := by ring
      _ ≤ (c * d) * (2 * L) := mul_le_mul' le_rfl h3
      _ = (2 * c : ℝ≥0) * L * d := by push_cast; ring
  have hJ : ∫⁻ t in Ioo 0 S, f t * ENNReal.ofReal t⁻¹ ≤ (16 * c : ℝ≥0) * L * (z + d) := by
    have hsub : Ioo 0 S ⊆ Ioo 0 s₀ ∪ Ico s₀ S := fun t ht =>
      (lt_or_ge t s₀).imp (fun h => ⟨ht.1, h⟩) fun h => ⟨h, ht.2⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [mul_add]
    refine add_le_add hJ1 (hJ2.trans (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl))
    exact ENNReal.coe_le_coe.2 (mul_le_mul' (by norm_num) le_rfl)
  -- the pointwise bound
  have hk : ∀ k, eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) ⊤ volume ≤
      K * d + (32 * c : ℝ≥0) * L * (z + d) := by
    intro k
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hST⟩
    have hcont : ∀ r ∈ Ioo 0 T, Continuous fun x : Plane => A (r, x) (ex k) - A' (r, x) (ex k) :=
      fun r hr => (continuous_slice_of_continuousOn_slab
          (hf.ym.smooth.continuousOn.clm_apply continuousOn_const) hr).sub
        (continuous_slice_of_continuousOn_slab
          (hf'.ym.smooth.continuousOn.clm_apply continuousOn_const) hr)
    rw [eLpNorm_exponent_top (hcont s hsT).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x => ?_)
    have h1 := enorm_conn_sub_le hf hf' hST hs x k
    have h2 : ∫⁻ r in Ioo s S,
        ‖fderiv ℝ (heat r (fun x => X.F x - X'.F x)) x (e k.rev)‖ₑ ≤
          (32 * c : ℝ≥0) * L * (z + d) := by
      have h3 : ∀ r ∈ Ioo s S,
          ‖fderiv ℝ (heat r (fun x => X.F x - X'.F x)) x (e k.rev)‖ₑ ≤
            2 * (f (r / 2) * ENNReal.ofReal r⁻¹) := fun r hr =>
        have hr0 := hs.1.trans hr.1
        enorm_fderiv_F_le hf hf' hr0 ((half_lt_self hr0).trans (hr.2.trans hST)) x k.rev
      refine (setLIntegral_mono' measurableSet_Ioo h3).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      have h4 : ∫⁻ r in Ioo s S, f (r / 2) * ENNReal.ofReal r⁻¹ ≤
          (16 * c : ℝ≥0) * L * (z + d) := by
        refine (lintegral_mono_set (Ioo_subset_Ioo hs.1.le le_rfl)).trans ?_
        rw [lintegral_half]
        exact (lintegral_mono_set (Ioo_subset_Ioo le_rfl (half_le_self hS.le))).trans hJ
      refine (mul_le_mul' le_rfl h4).trans_eq ?_
      push_cast
      ring
    have h5 : ‖A (S, x) (ex k) - A' (S, x) (ex k)‖ₑ ≤ K * d :=
      (eNorm_le_eLpNorm_top_of_continuous (hcont S ⟨hS, hST⟩) x).trans (htop k)
    have h6 := eNorm_add_le (A (S, x) (ex k) - A' (S, x) (ex k))
      ((A (s, x) (ex k) - A' (s, x) (ex k)) - (A (S, x) (ex k) - A' (S, x) (ex k)))
    rw [add_sub_cancel] at h6
    exact h6.trans (add_le_add h5 (h1.trans h2))
  have hdL : d ≤ L * (z + d) := le_add_self.trans (le_mul_of_one_le_left' hL1)
  rw [Fin.sum_univ_two]
  refine (add_le_add (hk 0) (hk 1)).trans ?_
  have h1 : (K : ℝ≥0∞) * d + (32 * c : ℝ≥0) * L * (z + d) ≤ (K + 32 * c : ℝ≥0) * (L * (z + d)) := by
    refine (add_le_add (mul_le_mul' le_rfl hdL) (le_of_eq (mul_assoc _ _ _))).trans_eq ?_
    push_cast
    ring
  refine (add_le_add h1 h1).trans ?_
  rw [← add_mul, mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  linarith only [c.coe_nonneg]

end Magnetic
