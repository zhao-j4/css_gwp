module

public import css_gwp.Gauge.GaugeTransform.Regular
public import css_gwp.Caloric.GeneralMetric.Transform
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Paradifferential.Box.Sup
import css_gwp.Picard.Path.Slices
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The time dependence of a regular gauge function

The slices `χ(s, t, ·)` of a regular gauge function are smooth gauge functions on the plane, and at
`s = 0` their differences `η = χ(0, r, ·) - χ(0, t, ·)` satisfy `‖η‖_∞, ‖∇η‖_{L⁴}, ‖∇²η‖_{L²}`
`≤ K |r - t|`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {T S : ℝ} {χ : DSpace → ℝ}

/-- The second derivatives of a slice. -/
theorem fderiv_fderiv_slice_box (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T)
    (x : Plane) (j k : Fin 2) :
    fderiv ℝ (fun y => fderiv ℝ (fun w : Plane => f (s, (t, w))) y (e k)) x (e j) =
      dBox T S (some (some j)) (dBox T S (some (some k)) f) (s, (t, x)) := by
  rw [funext fun y => fderiv_slice_box hf hs ht y k]
  exact fderiv_slice_box (contDiffOn_dBox hT hS hf _) hs ht x j

/-- The slices of a regular gauge function are smooth gauge functions on the plane. -/
theorem IsRegularGauge.isSmoothGauge_slice (h : IsRegularGauge T S χ) (hT : 0 < T) (hS : 0 < S)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    IsSmoothGauge fun x : Plane => χ (s, (t, x)) := by
  refine ⟨contDiff_slice_box h.smooth hs ht, h.deriv_x t ht s hs, fun j k => ?_⟩
  rw [funext fun x => fderiv_fderiv_slice_box hT hS h.smooth hs ht x j k]
  exact (((h.hinfBox_dxx hT hS j k).slice hT hS).1 s hs t ht).2 []

/-- A function of `C^∞_{t,s} H^∞_x` is bounded on the closed box. -/
theorem HinfBox.exists_abs_le (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ} (hf : HinfBox T S f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ dboxClosed T S, |f z| ≤ M := by
  obtain ⟨M, hM⟩ := (hf.cb hT hS).2 []
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have hsub : dboxClosed T S ⊆ closure (dbox T S) := by
    unfold dboxClosed dbox slab
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]
  have h1 := le_on_closure (s := dbox T S) (f := fun z => |f z|) (g := fun _ => max M 0)
    (fun w hw => by
      have h2 := hM w hw
      rw [iterD_nil, Real.norm_eq_abs] at h2
      exact h2.trans (le_max_left _ _))
    ((hf.1.continuousOn.mono (closure_minimal (dbox_subset_closed T S)
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ)))).abs) continuousOn_const
  exact h1 (hsub hz)

/-- `‖u(r) - u(t)‖_{L²} ≤ M |r - t|` at `s = 0`, if `‖∂_t u‖_{L²} ≤ M`. -/
theorem eLpNorm_slice_sub_le_of_dBox (hT : 0 < T) (hS : 0 < S) {u : DSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u (dboxClosed T S)) {M : ℝ≥0}
    (hM : ∀ τ ∈ Icc 0 T,
      eLpNorm (fun x : Plane => dBox T S (some none) u (0, (τ, x))) 2 volume ≤ M)
    {r t : ℝ} (hr : r ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    eLpNorm (fun x : Plane => u (0, (r, x)) - u (0, (t, x))) 2 volume ≤
      M * ENNReal.ofReal |r - t| := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  wlog hrt : t ≤ r generalizing r t
  · have h1 := this ht hr (le_of_not_ge hrt)
    rw [abs_sub_comm] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← eLpNorm_neg]
    congr 1
    funext x
    simp
  rw [abs_of_nonneg (sub_nonneg.2 hrt)]
  have hsub : Icc t r ⊆ Icc 0 T := Icc_subset_Icc ht.1 hr.2
  have hm : MapsTo (fun w : HPlane => ((0, w) : DSpace)) (Icc t r ×ˢ univ) (dboxClosed T S) :=
    fun w hw => ⟨h0, hsub hw.1, mem_univ _⟩
  have hcd : ContinuousOn (fun w : HPlane => dBox T S (some none) u (0, w)) (Icc t r ×ˢ univ) :=
    (contDiffOn_dBox hT hS hu _).continuousOn.comp (by fun_prop) hm
  refine eLpNorm_two_le_of_le_lintegral (h := fun w => dBox T S (some none) u (0, w)) hcd ?_
    (fun x => ?_) (fun τ hτ => hM τ (hsub (Ioo_subset_Icc_self hτ)))
  · exact (((contDiff_slice_box hu h0 hr).continuous.sub
      (contDiff_slice_box hu h0 ht).continuous)).aestronglyMeasurable
  have hc : ContinuousOn (fun τ => dBox T S (some none) u (0, (τ, x))) (Icc t r) :=
    hcd.comp (f := fun τ : ℝ => ((τ, x) : HPlane)) (by fun_prop)
      fun τ hτ => ⟨hτ, mem_univ x⟩
  have hftc : ∫ τ in t..r, dBox T S (some none) u (0, (τ, x)) =
      u (0, (r, x)) - u (0, (t, x)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun τ => u (0, (τ, x))) hrt ?_ (fun τ hτ => ?_) (hc.intervalIntegrable_of_Icc hrt)
    · exact fun τ hτ => ((hasDerivWithinAt_time_box hu h0 (hsub hτ) x).continuousWithinAt).mono
        hsub
    · have hτT : τ ∈ Ioo 0 T := ⟨ht.1.trans_lt hτ.1, hτ.2.trans_le hr.2⟩
      exact (hasDerivWithinAt_time_box hu h0 (Ioo_subset_Icc_self hτT) x).hasDerivAt
        (Icc_mem_nhds hτT.1 hτT.2)
  rw [intervalIntegral.integral_of_le hrt] at hftc
  rw [← hftc]
  exact eNorm_integral_le_lintegral_eNorm _

/-- A uniform bound in `L²` of the slices of `∂_t u` at `s = 0` gives a Lipschitz bound in time. -/
private lemma exists_lipschitz_two (hT : 0 < T) (hS : 0 < S) {u : DSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u (dboxClosed T S)) (hd : HinfBox T S (dBox T S (some none) u)) :
    ∃ M : ℝ≥0, ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => u (0, (r, x)) - u (0, (t, x))) 2 volume ≤
        M * ENNReal.ofReal |r - t| := by
  obtain ⟨M, hM⟩ := (hd.slice hT hS).2 []
  exact ⟨M, fun r hr t ht => eLpNorm_slice_sub_le_of_dBox hT hS hu
    (fun τ hτ => hM 0 ⟨le_rfl, hS.le⟩ τ hτ) hr ht⟩

/-- The differences in time of `χ` at `s = 0` are Lipschitz in `r - t` in `L^∞`, their gradients in
`L⁴` and their second derivatives in `L²`. -/
theorem IsRegularGauge.exists_time_bounds (h : IsRegularGauge T S χ) (hT : 0 < T) (hS : 0 < S) :
    ∃ M : ℝ≥0, ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (∀ x : Plane, |χ (0, (r, x)) - χ (0, (t, x))| ≤ M * |r - t|) ∧
      (∑ k, eLpNorm (fun x =>
        fderiv ℝ (fun y : Plane => χ (0, (r, y)) - χ (0, (t, y))) x (e k)) 4 volume ≤
          M * ENNReal.ofReal |r - t|) ∧
      ∑ j, ∑ k, eLpNorm (fun x => fderiv ℝ (fun y =>
        fderiv ℝ (fun w : Plane => χ (0, (r, w)) - χ (0, (t, w))) y (e k)) x (e j)) 2 volume ≤
          M * ENNReal.ofReal |r - t| := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hχ := h.smooth
  have hdt := h.hinfBox_dt hT hS
  set v : Fin 2 → DSpace → ℝ := fun k => dBox T S (some (some k)) χ with hv
  have hvc : ∀ k, ContDiffOn ℝ ∞ (v k) (dboxClosed T S) := fun k => contDiffOn_dBox hT hS hχ _
  obtain ⟨C0, hC0, hsup⟩ := hdt.exists_abs_le hT hS
  have h1 : ∀ k, ∃ M : ℝ≥0, ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => v k (0, (r, x)) - v k (0, (t, x))) 2 volume ≤
        M * ENNReal.ofReal |r - t| := fun k =>
    exists_lipschitz_two hT hS (hvc k)
      ((hdt.dBox hT hS (some (some k))).congr (dBox_comm_eqOn hT hS hχ _ _))
  have h2 : ∀ j k, ∃ M : ℝ≥0, ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => dBox T S (some (some j)) (v k) (0, (r, x)) -
        dBox T S (some (some j)) (v k) (0, (t, x))) 2 volume ≤ M * ENNReal.ofReal |r - t| :=
    fun j k => exists_lipschitz_two hT hS (contDiffOn_dBox hT hS (hvc k) _)
      ((h.hinfBox_dxx hT hS j k).dBox hT hS (some none))
  choose M1 hM1 using h1
  choose M2 hM2 using h2
  obtain ⟨CL, hCL⟩ := eLpNorm_four_le_of_weak
  set N : ℝ≥0 := C0.toNNReal + ∑ k, CL * (M1 k + ∑ j, M2 j k) + ∑ j, ∑ k, M2 j k with hN
  refine ⟨N, fun r hr t ht => ?_⟩
  have hsm : ∀ τ ∈ Icc 0 T, ContDiff ℝ ∞ fun y : Plane => χ (0, (τ, y)) := fun τ hτ =>
    contDiff_slice_box hχ h0 hτ
  have hd1 : ∀ k, (fun x => fderiv ℝ (fun y : Plane => χ (0, (r, y)) - χ (0, (t, y))) x (e k)) =
      fun x => v k (0, (r, x)) - v k (0, (t, x)) := by
    intro k
    funext x
    rw [fderiv_fun_sub ((hsm r hr).differentiable (by simp) x)
      ((hsm t ht).differentiable (by simp) x), sub_apply,
      fderiv_slice_box hχ h0 hr, fderiv_slice_box hχ h0 ht]
  have hd2 : ∀ j k, (fun x => fderiv ℝ (fun y =>
        fderiv ℝ (fun w : Plane => χ (0, (r, w)) - χ (0, (t, w))) y (e k)) x (e j)) =
      fun x => dBox T S (some (some j)) (v k) (0, (r, x)) -
        dBox T S (some (some j)) (v k) (0, (t, x)) := by
    intro j k
    funext x
    have hr' := contDiff_slice_box (hvc k) h0 hr
    have ht' := contDiff_slice_box (hvc k) h0 ht
    rw [hd1 k, fderiv_fun_sub (hr'.differentiable (by simp) x) (ht'.differentiable (by simp) x),
      sub_apply, fderiv_slice_box (hvc k) h0 hr, fderiv_slice_box (hvc k) h0 ht]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := C0)
      (f := fun τ => χ (0, (τ, x))) (s := Icc 0 T)
      (fun τ hτ => hasDerivWithinAt_time_box hχ h0 hτ x)
      (fun τ hτ => by
        rw [Real.norm_eq_abs]
        exact hsup _ ⟨h0, hτ, mem_univ x⟩)
      (convex_Icc 0 T) ht hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    refine (Real.le_coe_toNNReal C0).trans (NNReal.coe_le_coe.2 ?_)
    exact le_self_add.trans le_self_add
  · have h4 : ∀ k, eLpNorm (fun x => v k (0, (r, x)) - v k (0, (t, x))) 4 volume ≤
        (CL * (M1 k + ∑ j, M2 j k) : ℝ≥0) * ENNReal.ofReal |r - t| := by
      intro k
      have hr' := contDiff_slice_box (hvc k) h0 hr
      have ht' := contDiff_slice_box (hvc k) h0 ht
      have hdiff := hr'.sub ht'
      have hg : ∀ j, (fun x => fderiv ℝ (fun y : Plane => v k (0, (r, y)) - v k (0, (t, y))) x
          (e j)) = fun x => dBox T S (some (some j)) (v k) (0, (r, x)) -
            dBox T S (some (some j)) (v k) (0, (t, x)) := by
        intro j
        funext x
        rw [fderiv_fun_sub (hr'.differentiable (by simp) x) (ht'.differentiable (by simp) x),
          sub_apply, fderiv_slice_box (hvc k) h0 hr, fderiv_slice_box (hvc k) h0 ht]
      have hfin : ∀ (a : ℝ≥0), (a : ℝ≥0∞) * ENNReal.ofReal |r - t| < ⊤ := fun a =>
        ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
      have hf2 : MemLp (fun x => v k (0, (r, x)) - v k (0, (t, x))) 2 volume :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        ((hM1 k r hr t ht).trans_lt (hfin _))
      have hg2 : ∀ j, MemLp (fun x => dBox T S (some (some j)) (v k) (0, (r, x)) -
          dBox T S (some (some j)) (v k) (0, (t, x))) 2 volume := fun j =>
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        ((hM2 j k r hr t ht).trans_lt (hfin _))
      have hw : ∀ j, HasWeakDeriv univ (e j) (fun x => v k (0, (r, x)) - v k (0, (t, x)))
          (fun x => dBox T S (some (some j)) (v k) (0, (r, x)) -
            dBox T S (some (some j)) (v k) (0, (t, x))) := fun j => by
        rw [← hg j]
        exact hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
          (hdiff.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
      refine (hCL _ _ hf2 hg2 hw).2.trans ?_
      rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum,
        Finset.sum_mul]
      exact mul_le_mul' le_rfl (add_le_add (hM1 k r hr t ht)
        (Finset.sum_le_sum fun j _ => hM2 j k r hr t ht))
    rw [Finset.sum_congr rfl fun k _ => by rw [hd1 k]]
    refine (Finset.sum_le_sum fun k _ => h4 k).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add)) le_rfl
  · rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hd2 j k]]
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hM2 j k r hr t ht).trans ?_
    simp only [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl

end Magnetic
