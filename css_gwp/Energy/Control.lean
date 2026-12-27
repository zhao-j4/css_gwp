module

public import css_gwp.Energy.Defs
import css_gwp.Energy.Envelope
import css_gwp.Energy.Control.Pointwise
import css_gwp.Energy.Control.Time
import css_gwp.Tension.Main.Slices
public import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.SmoothExt
import css_gwp.Paradifferential.Box.Slices
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Section 9: the control parameter bound

`∫_0^T 𝒞^♯(t, 0) dt` is controlled by the `L⁴_{t,x}` Strichartz bound of the covariant Hessian.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

variable {lam T S s t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The point `(s, (t, x))`, with `s` and `t` clamped to the closed box. -/
public def controlClamp (T S : ℝ) (p : (ℝ × ℝ) × Plane) : DSpace :=
  (max 0 (min p.1.1 S), (max 0 (min p.1.2 T), p.2))

/-- `‖𝐃^{(n)}φ(t, s)‖_{L⁴}`, continued to all `(s, t)`. -/
public noncomputable def controlN (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (n : ℕ) (s t : ℝ) :
    ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2, eLpNorm
    (fun x : Plane => boxDs T S A (List.ofFn J) φ (controlClamp T S ((s, t), x))) 4 volume

/-- The covariant derivatives of `φ`, at the clamped point, are continuous in `(s, t, x)`. -/
public theorem control_clamp_continuous (hT : 0 < T) (hS : 0 < S)
    (h : IsSmoothDP lam T S A φ X) (J : List (Fin 2)) :
    Continuous fun p : (ℝ × ℝ) × Plane => boxDs T S A J φ (controlClamp T S p) := by
  refine (contDiffOn_boxDs hT hS h.smooth_A h.smooth_φ J).continuousOn.comp_continuous
    (by unfold controlClamp; fun_prop) fun p => ?_
  exact ⟨⟨le_max_left _ _, max_le hS.le (min_le_right _ _)⟩,
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩, mem_univ _⟩

private theorem control_slice_continuous (hT : 0 < T) (hS : 0 < S)
    (h : IsSmoothDP lam T S A φ X) (J : List (Fin 2)) (s t : ℝ) :
    Continuous fun x : Plane => boxDs T S A J φ (controlClamp T S ((s, t), x)) :=
  (control_clamp_continuous hT hS h J).comp (continuous_const.prodMk continuous_id)

private theorem control_eLpNorm_measurable (hT : 0 < T) (hS : 0 < S)
    (h : IsSmoothDP lam T S A φ X) (J : List (Fin 2)) :
    Measurable fun p : ℝ × ℝ => eLpNorm
      (fun x : Plane => boxDs T S A J φ (controlClamp T S (p, x))) 4 volume := by
  have he : (fun p : ℝ × ℝ => eLpNorm
      (fun x : Plane => boxDs T S A J φ (controlClamp T S (p, x))) 4 volume) =
      fun p => (∫⁻ x : Plane, ‖boxDs T S A J φ (controlClamp T S (p, x))‖ₑ ^ (4 : ℝ)) ^
        (1 / 4 : ℝ) := by
    funext p
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (control_slice_continuous hT hS h J p.1 p.2).aestronglyMeasurable]
    norm_num
  rw [he]
  exact ((control_clamp_continuous hT hS h J).measurable.eNorm.pow_const _).lintegral_prod_right'
    |>.pow_const _

/-- `controlN` is measurable in `(s, t)`. -/
public theorem control_N_measurable (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (n : ℕ) : Measurable fun p : ℝ × ℝ => controlN T S A φ n p.1 p.2 :=
  Finset.measurable_sum _ fun _ _ => control_eLpNorm_measurable hT hS h _

/-- Inside the box, the continued slices are the covariant derivatives of the slices. -/
private theorem control_slice_eq (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (J : List (Fin 2)) :
    iterCovD (A.slice t s) e J (dslice φ t s) =
      fun x => boxDs T S A J φ (controlClamp T S ((s, t), x)) := by
  rw [iterCovD_slice_eq hT hS h.smooth_A h.smooth_φ hs ht J]
  funext x
  simp only [controlClamp, min_eq_left hs.2, max_eq_right hs.1, min_eq_left ht.2.le,
    max_eq_right ht.1.le]

/-- Inside the box, clamping does nothing. -/
public theorem control_clamp_of_mem (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (x : Plane) :
    controlClamp T S ((s, t), x) = (s, (t, x)) := by
  simp only [controlClamp, min_eq_left hs.2, max_eq_right hs.1, min_eq_left ht.2.le,
    max_eq_right ht.1.le]

/-- The covariant derivatives of positive order of the slices are in `L⁴`. -/
public theorem memLp_four_iterCovD_dslice (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) {J : List (Fin 2)} (hJ : J ≠ []) :
    MemLp (iterCovD (A.slice t s) e J (dslice φ t s)) 4 volume := by
  obtain ⟨M, hM, hb⟩ := h.exists_jetNorm_le J.length
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_boxDs_le hS J
  have hlen : 1 ≤ J.length := List.length_pos_iff.2 hJ
  have h2 := (hb t (Ioo_subset_Icc_self ht) s hs).2 J.length (Finset.mem_Icc.2 ⟨hlen, le_rfl⟩)
  have h2' : eLpNorm (iterCovD (A.slice t s) e J (dslice φ t s)) 2 volume ≠ ⊤ := by
    refine ne_top_of_le_ne_top hM (le_trans ?_ h2)
    unfold jetNorm
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ J.get))
    rw [List.ofFn_get]
  have hc : Continuous (iterCovD (A.slice t s) e J (dslice φ t s)) := by
    rw [control_slice_eq hT hS h hs ht J]
    exact control_slice_continuous hT hS h J s t
  have hbd : ∀ x, ‖iterCovD (A.slice t s) e J (dslice φ t s) x‖ ≤ B := by
    intro x
    rw [iterCovD_slice_eq hT hS h.smooth_A h.smooth_φ hs ht J]
    exact hB s hs t ht x
  set v := iterCovD (A.slice t s) e J (dslice φ t s) with hv
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hc.aestronglyMeasurable]
  have h3 : ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hc.aestronglyMeasurable).1 h2'.lt_top
    simpa using this
  have h4 : ∀ x, ‖v x‖ₑ ^ (4 : ℝ) ≤ ENNReal.ofReal B ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [show (4 : ℝ) = 2 + 2 by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbd x)
  have h5 : ∫⁻ x, ‖v x‖ₑ ^ (4 : ℝ) < ⊤ := by
    refine (lintegral_mono h4).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top) h3
  simpa using h5

/-- `‖φ(t, S/2)‖_∞` is bounded by a constant which only depends on `lam` and `S`. -/
private theorem control_low (hlam : 0 < lam) (hS : 0 < S) : ∃ B : ℝ≥0, ∀ (T : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig), 0 < T → IsSmoothDP lam T S A φ X →
    ∀ t ∈ Ioo 0 T, ∀ x : Plane, ‖φ (S / 2, (t, x))‖ ≤ B := by
  obtain ⟨C, hC⟩ := scalar_Linfty hlam
  set B : ℝ≥0∞ := C * ENNReal.ofReal
    (S ^ (-(1 / 2) : ℝ) * (1 + Real.log (S / (S / 2)) ^ (1 / 2 : ℝ))) with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine ⟨B.toNNReal, fun T A φ X hT h t ht x => ?_⟩
  obtain ⟨Bf, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS (Ioo_subset_Icc_self ht)
  have hs : S / 2 ∈ Ioo 0 S := ⟨half_pos hS, half_lt_self hS⟩
  have h1 := hC (1 / 2) S (X t 0) Bf ψ (S / 2) le_rfl hS hext.mem hext.toFlow hs
  rw [hg.eLpNorm_eq (Ioo_subset_Ioc_self hs) ⊤, ← hB] at h1
  have hc : Continuous (dslice φ t (S / 2)) :=
    h.smooth_φ.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      fun y => ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self ht, mem_univ _⟩
  have hae : ∀ᵐ y ∂(volume : Measure Plane), ‖dslice φ t (S / 2) y‖ₑ ≤ B := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (dslice φ t (S / 2)) volume] with y hy
    exact hy.trans (by rwa [← eLpNorm_exponent_top hc.aestronglyMeasurable])
  have hcl : IsClosed {y | ‖dslice φ t (S / 2) y‖ₑ ≤ B} :=
    isClosed_le hc.eNorm continuous_const
  have h2 : ‖dslice φ t (S / 2) x‖ₑ ≤ B :=
    hcl.closure_subset_iff.2 Subset.rfl (Measure.dense_of_ae hae x)
  have h3 := ENNReal.toReal_mono hBt h2
  rwa [toReal_eNorm] at h3

/-- At an interior point, `𝐃_s φ = ∑_l 𝐃_l 𝐃_l φ` in terms of the covariant derivatives on the
box. -/
public theorem covD_ds_eq_sum_boxDs (h : IsSmoothDP lam T S A φ X) {z : DSpace}
    (hz : z ∈ dbox T S) :
    covD A ds φ z = ∑ l, boxDs T S A [l, l] φ z := by
  have hbox : ∀ (l : Fin 2) (f : DSpace → ℂ), ∀ y ∈ dbox T S,
      covD A (dx l) f y = boxD T S A l f y := by
    intro l f y hy
    unfold boxD covD
    rw [dBox_eq _ hy]
    rfl
  have h1 : covD A ds φ z = covLap A dx φ z := sub_eq_zero.1 (h.heat z hz).scalar
  rw [h1]
  unfold covLap
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : covD A (dx l) φ =ᶠ[𝓝 z] boxD T S A l φ := by
    filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy using hbox l φ y hy
  rw [covD_congr_of_eventuallyEq he]
  exact hbox l _ z hz

/-- Sobolev bound of `∑_l 𝐃_l 𝐃_l φ` at a point, by the `L⁴` norms of the covariant derivatives
of orders two and three. -/
public theorem control_hessian_le : ∃ C : ℝ≥0, ∀ (lam T S : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig), 0 < T → 0 < S → IsSmoothDP lam T S A φ X →
    ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo 0 T, ∀ x : Plane,
    ENNReal.ofReal ‖∑ l : Fin 2, boxDs T S A [l, l] φ (controlClamp T S ((s, t), x))‖ ≤
      C * (controlN T S A φ 2 s t * controlN T S A φ 3 s t) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := control_sobolev
  refine ⟨4 * C, fun lam T S A φ X hT hS h s hsS t ht x => ?_⟩
  have hN : ∀ (n : ℕ) (J : List (Fin 2)), J.length = n →
      eLpNorm (iterCovD (A.slice t s) e J (dslice φ t s)) 4 volume ≤
        controlN T S A φ n s t := by
    intro n J hJ
    subst hJ
    unfold controlN
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ J.get))
    rw [List.ofFn_get, control_slice_eq hT hS h hsS ht J]
  set X2 := controlN T S A φ 2 s t with hX2
  set X3 := controlN T S A φ 3 s t with hX3
  have hterm : ∀ l : Fin 2, ‖boxDs T S A [l, l] φ (controlClamp T S ((s, t), x))‖ₑ ≤
      (2 * C : ℝ≥0) * (X2 * X3) ^ (1 / 2 : ℝ) := by
    intro l
    have hsm : ContDiff ℝ ∞ (iterCovD (A.slice t s) e [l, l] (dslice φ t s)) :=
      contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ
        (h.contDiff_connSlice hsS (Ioo_subset_Icc_self ht)).contDiffOn
        (h.contDiff_dslice hsS (Ioo_subset_Icc_self ht)).contDiffOn e [l, l])
    have h1 := hC (A.slice t s) _ hsm (h.contDiff_connSlice hsS (Ioo_subset_Icc_self ht))
      (memLp_four_iterCovD_dslice hT hS h hsS ht (by simp))
      (fun j => memLp_four_iterCovD_dslice hT hS h hsS ht (J := j :: [l, l]) (by simp)) x
    rw [congrFun (control_slice_eq hT hS h hsS ht [l, l]) x] at h1
    refine h1.trans ?_
    have h2 : ∑ j, eLpNorm (covD (A.slice t s) (e j)
        (iterCovD (A.slice t s) e [l, l] (dslice φ t s))) 4 volume ≤ 2 * X3 := by
      refine (Finset.sum_le_sum fun j _ => hN 3 (j :: [l, l]) rfl).trans_eq ?_
      rw [Fin.sum_univ_two, two_mul]
    have h3 : (2 * X3) ^ (1 / 2 : ℝ) ≤ 2 * X3 ^ (1 / 2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      refine mul_le_mul' ?_ le_rfl
      exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (ENNReal.rpow_one 2)
    refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hN 2 [l, l] rfl)
      (by norm_num))) ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans h3)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.coe_mul,
      ENNReal.coe_ofNat]
    ring
  rw [ofReal_norm]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans_eq ?_)
  rw [Fin.sum_univ_two, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
    ENNReal.coe_ofNat]
  ring

/-- The pointwise bound of `|φ(t, 0)|` by the fundamental theorem of calculus in heat-time. -/
private theorem control_pointwise (hlam : 0 < lam) (hS : 0 < S) : ∃ B C : ℝ≥0, ∀ (T : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig), 0 < T → IsSmoothDP lam T S A φ X →
    ∀ t ∈ Ioo 0 T, ∀ x : Plane, ‖φ (0, (t, x))‖ₑ ≤
      B + C * ∫⁻ s in Ioo 0 (S / 2),
        (controlN T S A φ 2 s t * controlN T S A φ 3 s t) ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB⟩ := control_low hlam hS
  obtain ⟨C, hC⟩ := control_hessian_le
  refine ⟨B, C, fun T A φ X hT h t ht x => ?_⟩
  have hhalf : S / 2 ≤ S := half_le_self hS.le
  set m : ℝ → ℝ := fun s => ‖∑ l : Fin 2, boxDs T S A [l, l] φ (controlClamp T S ((s, t), x))‖
    with hm
  have hmc : Continuous m := by
    refine (continuous_finsetSum _ fun l _ => ?_).norm
    exact (control_clamp_continuous hT hS h [l, l]).comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hftc : ‖φ (0, (t, x))‖ ≤ ‖φ (S / 2, (t, x))‖ + ∫ s in (0 : ℝ)..S / 2, m s := by
    refine control_ftc (f := fun s => φ (s, (t, x)))
      (f' := fun s => fderiv ℝ φ (s, (t, x)) ds) (a := fun s => A (s, (t, x)) ds)
      (half_pos hS).le ?_ hmc ?_ ?_
    · exact h.smooth_φ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨⟨hs.1, hs.2.trans hhalf⟩, Ioo_subset_Icc_self ht, mem_univ _⟩
    · intro s hs
      have hz : ((s, (t, x)) : DSpace) ∈ dbox T S :=
        ⟨⟨hs.1, hs.2.trans_le hhalf⟩, ht, mem_univ _⟩
      have hd := ((h.smooth_φ.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
      have hc : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s ((t, x) : HPlane))
      exact hd.comp_hasDerivAt s hc
    · intro s hs
      have hsS : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans_le hhalf⟩
      have hz : ((s, (t, x)) : DSpace) ∈ dbox T S := ⟨hsS, ht, mem_univ _⟩
      have h1 := covD_ds_eq_sum_boxDs h hz
      unfold covD at h1
      rw [h1, hm]
      dsimp only
      rw [control_clamp_of_mem (Ioo_subset_Icc_self hsS) ht]
  have hm0 : ∀ s, 0 ≤ m s := fun s => norm_nonneg _
  have hint : ENNReal.ofReal (∫ s in (0 : ℝ)..S / 2, m s) =
      ∫⁻ s in Ioo 0 (S / 2), ENNReal.ofReal (m s) := by
    rw [intervalIntegral.integral_of_le (half_pos hS).le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (hmc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall hm0)]
  have hbound : ∀ s ∈ Ioo 0 (S / 2), ENNReal.ofReal (m s) ≤
      C * (controlN T S A φ 2 s t * controlN T S A φ 3 s t) ^ (1 / 2 : ℝ) := fun s hs =>
    hC lam T S A φ X hT hS h s ⟨hs.1.le, hs.2.le.trans hhalf⟩ t ht x
  have h1 : ‖φ (0, (t, x))‖ₑ ≤
      ENNReal.ofReal ‖φ (S / 2, (t, x))‖ + ENNReal.ofReal (∫ s in (0 : ℝ)..S / 2, m s) := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hftc).trans ENNReal.ofReal_add_le
  refine h1.trans (add_le_add ?_ ?_)
  · exact (ENNReal.ofReal_le_ofReal (hB T A φ X hT h t ht x)).trans_eq ENNReal.ofReal_coe_nnreal
  · rw [hint, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo hbound

/-- The product of the `L⁴_t` norms of `controlN 2` and `controlN 3` is integrable enough. -/
public theorem control_weights (hS : 0 < S) (K C₁ : ℝ≥0) : ∃ D : ℝ≥0, ∀ (T : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞), 0 < T → IsSmoothDP lam T S A φ X →
    IsPathEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c →
    (∀ s ∈ Ioc 0 S, ∑ m ∈ Finset.range 2,
      hessMixed (Ioo 0 T) 4 4 (1 / 8 - 1 / 2) m A φ s ≤ C₁ * c s) →
    ∀ s ∈ Ioo 0 (S / 2),
      eLpNorm (controlN T S A φ 2 s) 4 (volume.restrict (Ioo 0 T)) *
        eLpNorm (controlN T S A φ 3 s) 4 (volume.restrict (Ioo 0 T)) ≤
      (D * ENNReal.ofReal (s ^ (-(7 / 8 + 1 / 1000) : ℝ))) ^ 2 := by
  set E : ℝ≥0∞ := C₁ * (ENNReal.ofReal (S ^ (1 / 1000 : ℝ)) *
    (K * ENNReal.ofReal (1 / 2 / S) ^ (1 / 2 : ℝ))) with hE
  have hEt : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
  refine ⟨E.toNNReal, fun T A φ X c hT h henv hstr s hs => ?_⟩
  rw [ENNReal.coe_toNNReal hEt]
  have hsS : s ∈ Ioc 0 S := ⟨hs.1, hs.2.le.trans (half_le_self hS.le)⟩
  have hs' : s ∈ Icc 0 S := Ioc_subset_Icc_self hsS
  have hcS : c S ≤ K * ENNReal.ofReal (1 / 2 / S) ^ (1 / 2 : ℝ) := by
    refine henv.low_le.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    have h1 := h.mem 0 ⟨le_rfl, hT.le⟩
    unfold MemE at h1
    refine le_trans ?_ h1.le
    unfold FEConfig.fullEnergy
    rw [add_assoc]
    exact le_add_self
  have hcs : C₁ * c s ≤ E * ENNReal.ofReal (s ^ (-(1 / 1000) : ℝ)) := by
    have h1 := henv.slow s hsS S (right_mem_Ioc.2 hS)
    have h2 : max ((S / s) ^ (1 / 1000 : ℝ)) ((s / S) ^ (1 / 1000 : ℝ)) =
        S ^ (1 / 1000 : ℝ) * s ^ (-(1 / 1000) : ℝ) := by
      rw [max_eq_left, Real.div_rpow hS.le hs.1.le, Real.rpow_neg hs.1.le, div_eq_mul_inv]
      refine Real.rpow_le_rpow (div_nonneg hs.1.le hS.le) ?_ (by norm_num)
      exact ((div_le_one hS).2 hsS.2).trans ((one_le_div hs.1).2 hsS.2)
    rw [h2, ENNReal.ofReal_mul (Real.rpow_nonneg hS.le _)] at h1
    refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl hcS))).trans_eq ?_
    rw [hE]
    ring
  -- the two norms
  have hmixed : ∀ n : ℕ, eLpNorm (controlN T S A φ n s) 4 (volume.restrict (Ioo 0 T)) ≤
      ∑ J : Fin n → Fin 2, mixedNorm (Ioo 0 T) 4 4 (covPath A φ s (List.ofFn J)) := by
    intro n
    have hmeas : ∀ J : Fin n → Fin 2, AEStronglyMeasurable (fun t => eLpNorm
        (fun x : Plane => boxDs T S A (List.ofFn J) φ (controlClamp T S ((s, t), x))) 4 volume)
        (volume.restrict (Ioo 0 T)) := fun J =>
      ((control_eLpNorm_measurable hT hS h (List.ofFn J)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have he : controlN T S A φ n s = ∑ J : Fin n → Fin 2, fun t => eLpNorm
        (fun x : Plane => boxDs T S A (List.ofFn J) φ (controlClamp T S ((s, t), x))) 4
          volume := by
      funext t
      rw [Finset.sum_apply]
      rfl
    rw [he]
    refine (eLpNorm_sum_le (by norm_num)).trans_eq
      (Finset.sum_congr rfl fun J _ => ?_)
    unfold mixedNorm
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← control_slice_eq hT hS h hs' ht]
    rfl
  have hbound : ∀ m ∈ Finset.range 2, ENNReal.ofReal (s ^ (1 / 8 - 1 / 2 + (m : ℝ) / 2 + 1)) *
      eLpNorm (controlN T S A φ (m + 2) s) 4 (volume.restrict (Ioo 0 T)) ≤
        E * ENNReal.ofReal (s ^ (-(1 / 1000) : ℝ)) := by
    intro m hm
    refine le_trans (mul_le_mul' le_rfl (hmixed (m + 2))) (le_trans ?_ ((hstr s hsS).trans hcs))
    exact Finset.single_le_sum (f := fun m => hessMixed (Ioo 0 T) 4 4 (1 / 8 - 1 / 2) m A φ s)
      (fun _ _ => zero_le) hm
  have hsolve : ∀ (a : ℝ) (Y : ℝ≥0∞), ENNReal.ofReal (s ^ a) * Y ≤
      E * ENNReal.ofReal (s ^ (-(1 / 1000) : ℝ)) →
      Y ≤ E * ENNReal.ofReal (s ^ (-(a + 1 / 1000))) := by
    intro a Y hY
    have h1 : ENNReal.ofReal (s ^ (-a)) * ENNReal.ofReal (s ^ a) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    have h2 := mul_le_mul' (le_refl (ENNReal.ofReal (s ^ (-a)))) hY
    rw [← mul_assoc, h1, one_mul] at h2
    refine h2.trans_eq ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
      ← Real.rpow_add hs.1, neg_add]
  have h2 := hsolve _ _ (hbound 0 (by simp))
  have h3 := hsolve _ _ (hbound 1 (by simp))
  refine (mul_le_mul' h2 h3).trans_eq ?_
  rw [sq, mul_mul_mul_comm, mul_mul_mul_comm E _ E,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1,
    ← Real.rpow_add hs.1]
  norm_num

public section

/-- **Control parameter bound** (the last step of the proof of `thm:dP-est`, giving
`eq:covar-control`): the integral of the control parameter is controlled by the `L⁴` Strichartz
bound of the covariant Hessian, `∫_0^T 𝒞^♯(t, 0) dt ≤ T (M + S⁻¹) + C T^{1/2}`. -/
theorem control_of_strichartz {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (K C₁ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (T M : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞),
    0 < T → T ≤ 1 → 0 ≤ M → IsSmoothDP lam T S A φ X →
    eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M →
    IsPathEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c →
    (∀ s ∈ Ioc 0 S, ∑ m ∈ Finset.range 2,
      hessMixed (Ioo 0 T) 4 4 (1 / 8 - 1 / 2) m A φ s ≤ C₁ * c s) →
    ∫⁻ t in Ioo 0 T, cSharp S X φ t 0 ≤
      ENNReal.ofReal (T * (M + S⁻¹)) + C * ENNReal.ofReal (T ^ (1 / 2 : ℝ)) := by
  obtain ⟨B, Cp, hp⟩ := control_pointwise hlam hS
  obtain ⟨D, hD⟩ := control_weights (lam := lam) hS K C₁
  set w : ℝ → ℝ≥0∞ := fun s => D * ENNReal.ofReal (s ^ (-(7 / 8 + 1 / 1000) : ℝ)) with hw
  set W : ℝ≥0∞ := ∫⁻ s in Ioo 0 (S / 2), w s with hW
  have hwm : Measurable w := by fun_prop
  have hWt : W ≠ ⊤ := by
    have h1 : IntegrableOn (fun s : ℝ => s ^ (-(7 / 8 + 1 / 1000) : ℝ)) (Ioo 0 (S / 2)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hS)).2 (by norm_num)
    rw [hW, hw, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top h1.lintegral_lt_top.ne
  set Q : ℝ≥0∞ := 2 * (B : ℝ≥0∞) ^ 2 + 2 * (Cp : ℝ≥0∞) ^ 2 * W ^ 2 with hQ
  have hQt : Q ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (ENNReal.pow_ne_top hWt)
  refine ⟨Q.toNNReal, fun T M A φ X c hT hT1 hM h hG henv hstr => ?_⟩
  rw [ENNReal.coe_toNNReal hQt]
  set I : ℝ → ℝ≥0∞ := fun t => ∫⁻ s in Ioo 0 (S / 2),
    (controlN T S A φ 2 s t * controlN T S A φ 3 s t) ^ (1 / 2 : ℝ) with hI
  have hIm : Measurable I := by
    have h1 : Measurable fun z : ℝ × ℝ =>
        (controlN T S A φ 2 z.2 z.1 * controlN T S A φ 3 z.2 z.1) ^ (1 / 2 : ℝ) :=
      (((control_N_measurable hT hS h 2).comp measurable_swap).mul
        ((control_N_measurable hT hS h 3).comp measurable_swap)).pow_const _
    exact h1.lintegral_prod_right'
  have hI2 : ∫⁻ t in Ioo 0 T, I t ^ 2 ≤ ENNReal.ofReal T ^ (1 / 2 : ℝ) * W ^ 2 :=
    control_time measurableSet_Ioo (control_N_measurable hT hS h 2)
      (control_N_measurable hT hS h 3) hwm (hD T A φ X c hT h henv hstr)
  -- the pointwise bound of the control parameter
  have hpt : ∀ t ∈ Ioo 0 T, cSharp S X φ t 0 ≤
      ENNReal.ofReal (M + S⁻¹) + (2 * (B : ℝ≥0∞) ^ 2 + 2 * (Cp : ℝ≥0∞) ^ 2 * I t ^ 2) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h1 : eLpNorm (X t 0).G ⊤ volume ≤ ENNReal.ofReal M := by
      rw [eLpNorm_congr_ae (h.G_ae_eq hT hS ht')]
      exact hG
    have hc : Continuous (dslice φ t 0) :=
      h.smooth_φ.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        fun y => ⟨⟨le_rfl, hS.le⟩, ht', mem_univ _⟩
    have h2 : eLpNorm (dslice φ t 0) ⊤ volume ≤ B + Cp * I t := by
      rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound
        (Eventually.of_forall fun x => hp T A φ X hT h t ht x)
    have h3 : eLpNorm (dslice φ t 0) ⊤ volume ^ 2 ≤
        2 * (B : ℝ≥0∞) ^ 2 + 2 * (Cp : ℝ≥0∞) ^ 2 * I t ^ 2 := by
      refine (pow_le_pow_left₀ zero_le h2 2).trans ?_
      have h4 := ENNReal.rpow_add_le_mul_rpow_add_rpow (B : ℝ≥0∞) (Cp * I t)
        (p := 2) (by norm_num)
      norm_num [ENNReal.rpow_two] at h4
      refine h4.trans_eq ?_
      ring
    unfold cSharp
    rw [ENNReal.ofReal_add hM (inv_nonneg.2 hS.le), add_right_comm]
    exact add_le_add (add_le_add h1 le_rfl) h3
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  have hTo : ENNReal.ofReal T ≤ ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
    refine le_trans (le_of_eq (ENNReal.rpow_one _).symm)
      (ENNReal.rpow_le_rpow_of_exponent_ge ?_ (by norm_num))
    exact ENNReal.ofReal_le_one.2 hT1
  have hvol : volume (Ioo (0 : ℝ) T) = ENNReal.ofReal T := by rw [Real.volume_Ioo, sub_zero]
  rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
    lintegral_const_mul _ (hIm.pow_const 2), setLIntegral_const, setLIntegral_const, hvol,
    ← ENNReal.ofReal_mul (add_nonneg hM (inv_nonneg.2 hS.le)), mul_comm (M + S⁻¹),
    ← ENNReal.ofReal_rpow_of_pos hT]
  refine add_le_add le_rfl ?_
  rw [hQ, add_mul]
  refine add_le_add (mul_le_mul' le_rfl hTo) ?_
  refine (mul_le_mul' le_rfl hI2).trans_eq ?_
  ring

end

end Magnetic
