module

public import css_gwp.Tension.TimeRegularity.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Paradifferential.Tension
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Caloric.TraceMap.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The electric field of a smooth solution of (dP-CSS)

The electric field `F_{tj}` is the function `elecBox`, smooth on the closed box. Its heat-time
derivative belongs to `C^∞([0, S] × [0, T]; H^∞)` by (dP-A), and at `s = 0` it is given by (CSS).
This gives uniform `L²_x` and `L^∞` bounds.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {T S lam : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The spatial components `A_j` on heat-time × time × space. -/
@[expose] noncomputable def connX (A : DConn) (j : Fin 2) (z : DSpace) : ℝ := A z (dx j)

/-- The time component `A_t` on heat-time × time × space. -/
@[expose] noncomputable def connT (A : DConn) (z : DSpace) : ℝ := A z dt

/-- `∂_a A_b` on the closed box. -/
@[expose] noncomputable def dConn (T S : ℝ) (A : DConn) (a b : Fin 2) : DSpace → ℝ :=
  dBox T S (some (some a)) (connX A b)

/-- `∂_l F_{lk}` on the closed box. -/
@[expose] noncomputable def dCurv (T S : ℝ) (A : DConn) (l k : Fin 2) : DSpace → ℝ :=
  dBox T S (some (some l)) fun z => dConn T S A l k z - dConn T S A k l z

/-- The electric field `F_{tj} = ∂_t A_j - ∂_j A_t` on the closed box. -/
@[expose] noncomputable def elecBox (T S : ℝ) (A : DConn) (j : Fin 2) (z : DSpace) : ℝ :=
  dBox T S (some none) (connX A j) z - dBox T S (some (some j)) (connT A) z

/-- `∂_s A_j` according to (dP-A). -/
@[expose] noncomputable def heatX (T S : ℝ) (A : DConn) (j : Fin 2) (z : DSpace) : ℝ :=
  dBox T S (some (some j)) (fun w => A w ds) z + (dCurv T S A 0 j z + dCurv T S A 1 j z)

/-- `∂_s F_{tj}` according to (dP-A). -/
@[expose] noncomputable def elecSrc (T S : ℝ) (A : DConn) (j : Fin 2) (z : DSpace) : ℝ :=
  dBox T S (some none) (heatX T S A j) z -
    dBox T S (some (some j)) (dBox T S none (connT A)) z

/-! ### Regularity -/

/-- `A_j` is smooth on the closed box. -/
theorem IsSmoothDP.smooth_connX (h : IsSmoothDP lam T S A φ X) (j : Fin 2) :
    ContDiffOn ℝ ∞ (connX A j) (dboxClosed T S) :=
  h.smooth_A.clm_apply contDiffOn_const

/-- `A_t ∈ C^∞([0, S] × [0, T]; H^∞)`. -/
theorem IsSmoothDP.hinf_connT (h : IsSmoothDP lam T S A φ X) : HinfBox T S (connT A) :=
  ⟨h.smooth_A.clm_apply contDiffOn_const, h.potential_t⟩

/-- `A_s ∈ C^∞([0, S] × [0, T]; H^∞)`. -/
theorem IsSmoothDP.hinf_connS (h : IsSmoothDP lam T S A φ X) : HinfBox T S fun z => A z ds :=
  ⟨h.smooth_A.clm_apply contDiffOn_const, h.potential_s⟩

/-- `∇A_x ∈ C^∞([0, S] × [0, T]; H^∞)`. -/
theorem IsSmoothDP.hinf_dConn (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (a b : Fin 2) : HinfBox T S (dConn T S A a b) := by
  refine ⟨contDiffOn_dBox hT hS (h.smooth_connX b) _, fun J => ?_⟩
  obtain ⟨M, hM, hb⟩ := h.potential_x a b J
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have heq : (fun x : Plane => iterD dstx J (dConn T S A a b) (s, (t, x))) =
      fun x => iterD dstx J (fun z => fderiv ℝ (fun w => A w (dx b)) z (dx a)) (s, (t, x)) := by
    funext x
    refine iterD_congr (isOpen_dbox T S) (fun z hz => ?_) J ⟨hs, ht, mem_univ x⟩
    exact dBox_eq _ hz
  rw [heq]
  exact hb s hs t ht

/-- `∂^l F_{lk} ∈ C^∞([0, S] × [0, T]; H^∞)`. -/
theorem IsSmoothDP.hinf_dCurv (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (l k : Fin 2) : HinfBox T S (dCurv T S A l k) :=
  ((h.hinf_dConn hT hS l k).sub (h.hinf_dConn hT hS k l)).dBox hT hS _

private theorem IsSmoothDP.hinf_heatX (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (j : Fin 2) : HinfBox T S (heatX T S A j) :=
  (h.hinf_connS.dBox hT hS _).add ((h.hinf_dCurv hT hS 0 j).add (h.hinf_dCurv hT hS 1 j))

/-- `∂_s F_{tj} ∈ C^∞([0, S] × [0, T]; H^∞)`. -/
theorem IsSmoothDP.hinf_elecSrc (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (j : Fin 2) : HinfBox T S (elecSrc T S A j) :=
  ((h.hinf_heatX hT hS j).dBox hT hS _).sub
    ((h.hinf_connT.dBox hT hS _).dBox hT hS _)

/-- The electric field is smooth on the closed box. -/
theorem IsSmoothDP.smooth_elecBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (j : Fin 2) : ContDiffOn ℝ ∞ (elecBox T S A j) (dboxClosed T S) :=
  (contDiffOn_dBox hT hS (h.smooth_connX j) _).sub (contDiffOn_dBox hT hS h.hinf_connT.1 _)

/-! ### Identities -/

/-- (dP-A): `∂_s A_j = ∂_j A_s + ∂^l F_{lj}` on the open box. -/
theorem IsSmoothDP.dBox_s_connX (h : IsSmoothDP lam T S A φ X) (j : Fin 2) {z : DSpace}
    (hz : z ∈ dbox T S) : dBox T S none (connX A j) z = heatX T S A j z := by
  have hg := (h.heat z hz).gauge (some j)
  have hO := (isOpen_dbox T S).mem_nhds hz
  have hcurv : ∀ l, fderiv ℝ (curv A (dx l) (dx j)) z (dx l) = dCurv T S A l j z := by
    intro l
    have he : curv A (dx l) (dx j) =ᶠ[𝓝 z]
        fun w => dConn T S A l j w - dConn T S A j l w := by
      filter_upwards [hO] with y hy
      rw [curv_apply]
      exact congrArg₂ (· - ·) (dBox_eq (some (some l)) hy).symm
        (dBox_eq (some (some j)) hy).symm
    rw [he.fderiv_eq]
    exact (dBox_eq (some (some l)) hz).symm
  have h1 : curv A ds (dtx (some j)) z =
      dBox T S none (connX A j) z - dBox T S (some (some j)) (fun w => A w ds) z := by
    rw [curv_apply]
    exact congrArg₂ (· - ·) (dBox_eq none hz).symm (dBox_eq (some (some j)) hz).symm
  have h2 : ∑ l, fderiv ℝ (curv A (dx l) (dtx (some j))) z (dx l) =
      dCurv T S A 0 j z + dCurv T S A 1 j z := by
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (hcurv 0) (hcurv 1)
  rw [h1, h2] at hg
  rw [heatX]
  linear_combination hg

/-- `∂_s F_{tj}` is `elecSrc` on the open box. -/
theorem IsSmoothDP.dBox_s_elecBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (j : Fin 2) {z : DSpace} (hz : z ∈ dbox T S) :
    dBox T S none (elecBox T S A j) z = elecSrc T S A j z := by
  have hu := uniqueDiffOn_dboxClosed hT hS z (dbox_subset_closed T S hz)
  have h1 := contDiffOn_dBox hT hS (h.smooth_connX j) (some none)
  have h2 := contDiffOn_dBox hT hS h.hinf_connT.1 (some (some j))
  have hsub : dBox T S none (elecBox T S A j) z =
      dBox T S none (dBox T S (some none) (connX A j)) z -
        dBox T S none (dBox T S (some (some j)) (connT A)) z := by
    have := fderivWithin_fun_sub hu
      (h1.differentiableOn (by simp) z (dbox_subset_closed T S hz))
      (h2.differentiableOn (by simp) z (dbox_subset_closed T S hz))
    exact DFunLike.congr_fun this (dstx none)
  have hc : dBox T S (some none) (dBox T S none (connX A j)) z =
      dBox T S (some none) (heatX T S A j) z := by
    have he : dBox T S none (connX A j) =ᶠ[𝓝 z] heatX T S A j := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy using h.dBox_s_connX j hy
    rw [dBox_eq _ hz, dBox_eq _ hz, he.fderiv_eq]
  rw [hsub, dBox_comm (h.smooth_connX j) none (some none) hz, hc,
    dBox_comm h.hinf_connT.1 none (some (some j)) hz]
  rfl

/-- The electric field of the statement is `elecBox`. -/
theorem IsSmoothDP.elec_eq (h : IsSmoothDP lam T S A φ X) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (j : Fin 2) (x : Plane) :
    A.elec t s j x = elecBox T S A j (s, (t, x)) := by
  have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  change curv (A.atS s) es (ex j) (t, x) = _
  rw [curv_apply]
  exact congrArg₂ (· - ·) (fderiv_slice_time_space (h.smooth_connX j) hs hw es)
    (fderiv_slice_time_space h.hinf_connT.1 hs hw (ex j))

/-- The Ampère tension field on the closed box. -/
theorem IsSmoothDP.ampSlice_eq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (j : Fin 2) (x : Plane) :
    ampSlice A φ t s j x = elecBox T S A j (s, (t, x)) +
      ∑ k, eps j k * ((conj (φ (s, (t, x))) * boxD T S A k φ (s, (t, x))).im +
        ∑ l, dCurv T S A l k (s, (t, x))) := by
  have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hcurv : ∀ l k : Fin 2, fderiv ℝ (curv (A.atS s) (ex l) (ex k)) (t, x) (ex l) =
      dCurv T S A l k (s, (t, x)) := by
    intro l k
    have he : curv (A.atS s) (ex l) (ex k) =ᶠ[𝓝 (t, x)]
        fun w => dConn T S A l k (s, w) - dConn T S A k l (s, w) := by
      filter_upwards [hslab.mem_nhds hw] with y hy
      rw [curv_apply]
      exact congrArg₂ (· - ·) (fderiv_slice_time_space (h.smooth_connX k) hs hy (ex l))
        (fderiv_slice_time_space (h.smooth_connX l) hs hy (ex k))
    rw [he.fderiv_eq]
    exact fderiv_slice_time_space
      (((h.hinf_dConn hT hS l k).sub (h.hinf_dConn hT hS k l)).1) hs hw (ex l)
  unfold ampSlice ampTension
  refine congrArg₂ (· + ·) (h.elec_eq hs ht j x) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg _ (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => hcurv l k))
  unfold current
  rw [covD_atS_eq h.smooth_φ hs hw]

/-- At `s = 0` the electric field is given by (CSS). -/
theorem IsSmoothDP.elecBox_zero (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (j : Fin 2) (x : Plane) :
    elecBox T S A j (0, (t, x)) =
      -∑ k, eps j k * ((conj (φ (0, (t, x))) * boxD T S A k φ (0, (t, x))).im +
        ∑ l, dCurv T S A l k (0, (t, x))) := by
  have h0 := (solvesCSS_iff_tension.1 (h.css (t, x) ⟨ht, mem_univ x⟩)).2 j
  have h1 := h.ampSlice_eq hT hS ⟨le_rfl, hS.le⟩ ht j x
  have h2 : ampSlice A φ t 0 j x = 0 := h0
  rw [h2] at h1
  linear_combination -h1

/-- The fundamental theorem of calculus in heat-time for the electric field. -/
theorem IsSmoothDP.elecBox_sub (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (j : Fin 2) (x : Plane) :
    elecBox T S A j (s, (t, x)) - elecBox T S A j (0, (t, x)) =
      ∫ r in (0 : ℝ)..s, elecSrc T S A j (r, (t, x)) := by
  have ht' := Ioo_subset_Icc_self ht
  have hmaps : MapsTo (fun r : ℝ => ((r, (t, x)) : DSpace)) (Icc 0 s) (dboxClosed T S) :=
    fun r hr => ⟨⟨hr.1, hr.2.trans hs.2⟩, ht', mem_univ x⟩
  have hc : ∀ f : DSpace → ℝ, ContinuousOn f (dboxClosed T S) →
      ContinuousOn (fun r => f (r, (t, x))) (Icc 0 s) := fun f hf =>
    hf.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r => elecBox T S A j (r, (t, x))) hs.1
    (hc _ (h.smooth_elecBox hT hS j).continuousOn) (fun r hr => ?_)
    ((hc _ (h.hinf_elecSrc hT hS j).1.continuousOn).intervalIntegrable_of_Icc hs.1)).symm
  have hz : ((r, (t, x)) : DSpace) ∈ dbox T S :=
    ⟨⟨hr.1, hr.2.trans_le hs.2⟩, ht, mem_univ x⟩
  have hd : DifferentiableAt ℝ (elecBox T S A j) (r, (t, x)) :=
    ((h.smooth_elecBox hT hS j).contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r (t, x))
  have h2 := hd.hasFDerivAt.comp_hasDerivAt r h1
  rw [← h.dBox_s_elecBox hT hS j hz, dBox_eq none hz]
  exact h2

/-! ### Bounds -/

private theorem abs_eps_le (j k : Fin 2) : ‖(eps j k : ℝ)‖ ≤ 1 := by
  fin_cases j <;> fin_cases k <;> simp [eps]

/-- The electric field is bounded on `[0, S] × (0, T) × ℝ²`. -/
theorem IsSmoothDP.exists_norm_elecBox_le (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) (j : Fin 2) :
    ∃ M : ℝ, ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo 0 T, ∀ x, ‖elecBox T S A j (s, (t, x))‖ ≤ M := by
  obtain ⟨MR, hMR0, hR⟩ :=
    ((h.hinf_elecSrc hT hS j).cb hT hS).exists_bound_closed hT hS
  obtain ⟨B0, hB0, hφ⟩ := h.exists_norm_boxDs_le hS []
  choose B1 hB1 hD using fun k : Fin 2 => h.exists_norm_boxDs_le hS [k]
  choose C _ hC using fun l k : Fin 2 =>
    ((h.hinf_dCurv hT hS l k).cb hT hS).exists_bound_closed hT hS
  refine ⟨(∑ k, (B0 * B1 k + ∑ l, C l k)) + MR * S, fun s hs t ht x => ?_⟩
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hz : ((0, (t, x)) : DSpace) ∈ dboxClosed T S :=
    ⟨h0S, Ioo_subset_Icc_self ht, mem_univ x⟩
  have h0 : ‖elecBox T S A j (0, (t, x))‖ ≤ ∑ k, (B0 * B1 k + ∑ l, C l k) := by
    rw [h.elecBox_zero hT hS ht j x, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_eps_le j k)).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hφ 0 h0S t ht x) (hD k 0 h0S t ht x) (norm_nonneg _) hB0
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hC l k _ hz)
  have hI : ‖∫ r in (0 : ℝ)..s, elecSrc T S A j (r, (t, x))‖ ≤ MR * S := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MR) fun r hr => ?_).trans ?_
    · rw [uIoc_of_le hs.1] at hr
      exact hR _ ⟨⟨hr.1.le, hr.2.trans hs.2⟩, Ioo_subset_Icc_self ht, mem_univ x⟩
    · rw [sub_zero, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hs.2 hMR0
  rw [← h.elecBox_sub hT hS hs ht j x] at hI
  calc ‖elecBox T S A j (s, (t, x))‖
      = ‖elecBox T S A j (0, (t, x)) +
          (elecBox T S A j (s, (t, x)) - elecBox T S A j (0, (t, x)))‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h0 hI)

/-- The increment in heat-time of the electric field is bounded in `L²_x`. -/
private theorem IsSmoothDP.exists_eLpNorm_elecBox_sub_le (h : IsSmoothDP lam T S A φ X)
    (hT : 0 < T) (hS : 0 < S) (j : Fin 2) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => elecBox T S A j (s, (t, x)) - elecBox T S A j (0, (t, x))) 2
        volume ≤ M := by
  obtain ⟨MR, hR⟩ := (h.hinf_elecSrc hT hS j).slice hT hS |>.2 []
  refine ⟨MR * ENNReal.ofReal S, ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    fun t ht s hs => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have hsI := Ioo_subset_Icc_self hs
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  set W : HPlane → ℂ := fun w => (elecSrc T S A j (w.1, (t, w.2)) : ℂ) with hW
  have hWc : ContinuousOn W (slab S) := by
    refine Complex.continuous_ofReal.comp_continuousOn
      ((h.hinf_elecSrc hT hS j).1.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        fun w hw => ?_)
    exact ⟨Ioo_subset_Icc_self hw.1, ht', mem_univ _⟩
  set g : Plane → ℂ := fun x =>
    ((elecBox T S A j (s, (t, x)) - elecBox T S A j (0, (t, x)) : ℝ) : ℂ) with hg
  have hsl : ∀ r ∈ Icc 0 S, Continuous fun x : Plane => elecBox T S A j (r, (t, x)) :=
    fun r hr => (contDiff_slice_box (h.smooth_elecBox hT hS j) hr ht').continuous
  have hgc : Continuous g := Complex.continuous_ofReal.comp ((hsl s hsI).sub (hsl 0 h0S))
  have hpt : ∀ x, ‖g x‖ₑ ≤ ∫⁻ r in Ioo 0 s, ‖W (r, x)‖ₑ := by
    intro x
    have : g x = ∫ r in Ioo 0 s, W (r, x) := by
      simp only [hg, hW]
      rw [h.elecBox_sub hT hS hsI ht j x, ← intervalIntegral.integral_ofReal,
        intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    rw [this]
    exact eNorm_integral_le_lintegral_eNorm _
  have hmink := eLpNorm_two_le_lintegral_slices hWc le_rfl hs.2.le hgc hpt
  refine (eLpNorm_mono_ae (hsl s hsI |>.sub (hsl 0 h0S)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)).trans (hmink.trans ?_)
  · exact (Complex.norm_real _).ge
  · refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun _ => (MR : ℝ≥0∞)) fun r hr => ?_).trans ?_
    · refine (eLpNorm_congr_norm_ae (g := fun x : Plane => elecSrc T S A j (r, (t, x)))
        (hWc.comp_continuous (Continuous.prodMk_right r) fun x =>
          ⟨⟨hr.1, hr.2.trans hs.2⟩, mem_univ x⟩).aestronglyMeasurable
        (contDiff_slice_box (h.hinf_elecSrc hT hS j).1 ⟨hr.1.le, (hr.2.trans hs.2).le⟩
          ht').continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => Complex.norm_real _)).le.trans ?_
      exact hR r ⟨hr.1.le, (hr.2.trans hs.2).le⟩ t ht'
    · rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hs.2.le) _

/-- The electric field is bounded in `L²_x`, uniformly in `(t, s)`. -/
theorem IsSmoothDP.exists_eLpNorm_elecBox_le (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) (j : Fin 2) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => elecBox T S A j (s, (t, x))) 2 volume ≤ M := by
  obtain ⟨MI, hMI, hI⟩ := h.exists_eLpNorm_elecBox_sub_le hT hS j
  obtain ⟨B0, hB0, hφ⟩ := h.exists_norm_boxDs_le hS []
  obtain ⟨M1, hM1, hD⟩ := h.exists_jetNorm_le 1
  choose C hC using fun l k : Fin 2 => (h.hinf_dCurv hT hS l k).slice hT hS |>.2 []
  refine ⟨(∑ k : Fin 2, (ENNReal.ofReal B0 * M1 + ∑ l : Fin 2, (C l k : ℝ≥0∞))) + MI,
    ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM1,
        ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top⟩, hMI⟩, fun t ht s hs => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have hsI := Ioo_subset_Icc_self hs
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  set D : Fin 2 → Plane → ℂ := fun k x => boxD T S A k φ (0, (t, x)) with hDdef
  set H : Fin 2 → Fin 2 → Plane → ℝ := fun l k x => dCurv T S A l k (0, (t, x)) with hHdef
  have cD : ∀ k, Continuous (D k) := fun k =>
    (contDiff_slice_box (contDiffOn_boxD hT hS h.smooth_A h.smooth_φ k) h0S ht').continuous
  have cH : ∀ l k, Continuous (H l k) := fun l k =>
    (contDiff_slice_box (h.hinf_dCurv hT hS l k).1 h0S ht').continuous
  set P : Fin 2 → Plane → ℝ := fun k x => B0 * ‖D k x‖ + ∑ l, ‖H l k x‖ with hP
  have cP : ∀ k, Continuous (P k) := fun k =>
    (continuous_const.mul (cD k).norm).add (continuous_finsetSum _ fun l _ => (cH l k).norm)
  have hDb : ∀ k, eLpNorm (D k) 2 volume ≤ M1 := by
    intro k
    have h1 := (hD t ht' 0 h0S).2 1 (by simp)
    have h2 := (Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 =>
      eLpNorm (iterCovD (A.slice t 0) e (List.ofFn J) (dslice φ t 0)) 2 volume)
      (a := fun _ => k) (fun _ _ => zero_le) (Finset.mem_univ fun _ => k)).trans h1
    rwa [iterCovD_slice_eq hT hS h.smooth_A h.smooth_φ h0S ht] at h2
  have hPb : ∀ k, eLpNorm (P k) 2 volume ≤
      ENNReal.ofReal B0 * M1 + ∑ l : Fin 2, (C l k : ℝ≥0∞) := by
    intro k
    have e1 : P k = (fun x => B0 * ‖D k x‖) + ∑ l, fun x => ‖H l k x‖ := by
      funext x
      simp [hP]
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := B0)
        (continuous_const.mul (cD k).norm).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_) 2).trans (mul_le_mul_right (hDb k) _)
      simp [abs_of_nonneg hB0]
    · refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [eLpNorm_norm _ (cH l k).aestronglyMeasurable]
      exact hC l k 0 h0S t ht'
  have hsl : ∀ r ∈ Icc 0 S, Continuous fun x : Plane => elecBox T S A j (r, (t, x)) :=
    fun r hr => (contDiff_slice_box (h.smooth_elecBox hT hS j) hr ht').continuous
  set G : Plane → ℝ := fun x =>
    elecBox T S A j (s, (t, x)) - elecBox T S A j (0, (t, x)) with hG
  have cG : Continuous G := (hsl s hsI).sub (hsl 0 h0S)
  have hpt : ∀ x, ‖elecBox T S A j (s, (t, x))‖ ≤ (∑ k, P k x) + ‖G x‖ := by
    intro x
    have h0 : ‖elecBox T S A j (0, (t, x))‖ ≤ ∑ k, P k x := by
      rw [h.elecBox_zero hT hS ht j x, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (abs_eps_le j k)).trans ?_
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hφ 0 h0S t ht x) (norm_nonneg _)
    calc ‖elecBox T S A j (s, (t, x))‖
        = ‖elecBox T S A j (0, (t, x)) + G x‖ := by rw [hG, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h0 le_rfl)
  have cS : Continuous fun x => ∑ k, P k x := continuous_finsetSum _ fun k _ => cP k
  refine (eLpNorm_mono_real (hsl s hsI).aestronglyMeasurable hpt).trans ?_
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · have e2 : (fun x => ∑ k, P k x) = ∑ k, P k := by
      funext x
      simp
    rw [e2]
    exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ => hPb k)
  · rw [eLpNorm_norm _ cG.aestronglyMeasurable]
    exact hI t ht s hs

end Magnetic
