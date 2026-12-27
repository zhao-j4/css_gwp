module

public import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Magnetic.MaximumPrinciple
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.DifferenceIdentities
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Paradifferential.Tension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The time derivative of the scalar field of a smooth solution of (dP-CSS)

The difference quotients in time of `φ` solve a covariant heat equation with a bounded source and
bounded initial data, so the parabolic maximum principle bounds them uniformly.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {T S lam : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The Schrödinger tension field on the closed box. -/
theorem IsSmoothDP.schrSlice_eq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (x : Plane) :
    schrSlice lam A φ t s x =
      Complex.I * (dBox T S (some none) φ (s, (t, x)) -
          Complex.I * (connT A (s, (t, x)) : ℂ) * φ (s, (t, x))) +
        (∑ j, boxD T S A j (boxD T S A j φ) (s, (t, x))) +
        ((lam / 2 * (1 - ‖φ (s, (t, x))‖ ^ 2) : ℝ) : ℂ) * φ (s, (t, x)) := by
  have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  unfold schrSlice schrTension
  rw [covLap_atS_eq hT hS h.smooth_A h.smooth_φ hs hw, covD_apply,
    fderiv_slice_time_space h.smooth_φ hs hw]
  rfl

/-- The mean value theorem in time. -/
private theorem norm_sub_le_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s : ℝ} (hs : s ∈ Icc 0 S)
    (x : Plane) {K : ℝ} (hK : ∀ t ∈ Ioo 0 T, ‖dBox T S (some none) f (s, (t, x))‖ ≤ K)
    {t t' : ℝ} (ht : t ∈ Ioo 0 T) (ht' : t' ∈ Ioo 0 T) :
    ‖f (s, (t', x)) - f (s, (t, x))‖ ≤ K * ‖t' - t‖ :=
  (convex_Ioo (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => f (s, (r, x)))
    (fun _ hr => (hasDerivAt_time hf hs hr x).hasDerivWithinAt) hK ht ht'

/-- `∂_t φ` is bounded at `s = 0`, by (CSS). -/
private theorem IsSmoothDP.exists_norm_dt_zero_le (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) :
    ∃ K : ℝ, ∀ t ∈ Ioo 0 T, ∀ x, ‖dBox T S (some none) φ (0, (t, x))‖ ≤ K := by
  obtain ⟨Ka, hKa0, hKa⟩ := (h.hinf_connT.cb hT hS).exists_bound_closed hT hS
  obtain ⟨B0, hB0, hφ⟩ := h.exists_norm_boxDs_le hS []
  choose B2 _ hD2 using fun j : Fin 2 => h.exists_norm_boxDs_le hS [j, j]
  refine ⟨(∑ j, B2 j) + |lam / 2| * (1 + B0 ^ 2) * B0 + Ka * B0, fun t ht x => ?_⟩
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have h0 : ‖φ (0, (t, x))‖ ≤ B0 := hφ 0 h0S t ht x
  have hz : ((0, (t, x)) : DSpace) ∈ dboxClosed T S :=
    ⟨h0S, Ioo_subset_Icc_self ht, mem_univ x⟩
  have hcss : schrSlice lam A φ t 0 x = 0 :=
    (solvesCSS_iff_tension.1 (h.css (t, x) ⟨ht, mem_univ x⟩)).1
  rw [h.schrSlice_eq hT hS h0S ht x, add_assoc] at hcss
  set d := dBox T S (some none) φ (0, (t, x)) with hd
  set a := Complex.I * (connT A (0, (t, x)) : ℂ) * φ (0, (t, x)) with ha
  have h1 : ‖d - a‖ ≤ (∑ j, B2 j) + |lam / 2| * (1 + B0 ^ 2) * B0 := by
    have e1 := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hcss)
    simp only [norm_mul, Complex.norm_I, one_mul, norm_neg] at e1
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hD2 j 0 h0S t ht x)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h0 (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (by positivity))
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_of_nonneg (sq_nonneg _)]
      gcongr
  have h2 : ‖a‖ ≤ Ka * B0 := by
    rw [ha, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul (hKa _ hz) h0 (norm_nonneg _) hKa0
  calc ‖d‖ = ‖d - a + a‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The restriction of `φ` to a fixed time is smooth. -/
private theorem contDiffOn_atTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiffOn ℝ ∞ (atTime f t) (slab S) :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self ht, mem_univ _⟩

/-- The restriction of `A` to a fixed time is smooth. -/
private theorem IsSmoothDP.contDiffOn_atT (h : IsSmoothDP lam T S A φ X) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : ContDiffOn ℝ ∞ (A.atT t) (slab S) :=
  ((ContinuousLinearMap.compL ℝ HPlane DSpace ℝ).flip
    ((ContinuousLinearMap.id ℝ ℝ).prodMap
      (ContinuousLinearMap.inr ℝ ℝ Plane))).contDiff.comp_contDiffOn
    (contDiffOn_atTime h.smooth_A ht)

/-- `𝐃_j` of the restriction to a fixed time. -/
private theorem covD_atT {f : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {z : HPlane} (hz : z ∈ slab S) (j : Fin 2) :
    covD (A.atT t) (ex j) (atTime f t) z = boxD T S A j f (z.1, (t, z.2)) := by
  have hmem : (z.1, (t, z.2)) ∈ dbox T S := ⟨hz.1, ht, mem_univ _⟩
  rw [covD_apply, fderiv_atTime hf ht hz, boxD, dBox_eq _ hmem]
  rfl

/-- The covariant Laplacian of the restriction to a fixed time. -/
private theorem IsSmoothDP.covLap_atT (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {z : HPlane} (hz : z ∈ slab S) :
    covLap (A.atT t) ex (atTime φ t) z =
      ∑ j, boxD T S A j (boxD T S A j φ) (z.1, (t, z.2)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : covD (A.atT t) (ex j) (atTime φ t) =ᶠ[𝓝 z] atTime (boxD T S A j φ) t := by
    filter_upwards [(isOpen_slab_path S).mem_nhds hz] with y hy
      using covD_atT h.smooth_φ ht hy j
  rw [covD_congr_of_eventuallyEq he]
  exact covD_atT (contDiffOn_boxD hT hS h.smooth_A h.smooth_φ j) ht hz j

/-- (dP-φ) at a fixed time. -/
private theorem IsSmoothDP.parOp_atT (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {z : HPlane} (hz : z ∈ slab S) :
    parOp (A.atT t) (atTime φ t) z = 0 := by
  have hmem : (z.1, (t, z.2)) ∈ dbox T S := ⟨hz.1, ht, mem_univ _⟩
  have h1 : covD (A.atT t) es (atTime φ t) z = covD A ds φ (z.1, (t, z.2)) := by
    rw [covD_apply, fderiv_atTime h.smooth_φ ht hz]
    rfl
  have h2 : covLap (A.atT t) ex (atTime φ t) z = covLap A dx φ (z.1, (t, z.2)) := by
    rw [h.covLap_atT hT hS ht hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : boxD T S A j φ =ᶠ[𝓝 (z.1, (t, z.2))] covD A (dx j) φ := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hmem] with y hy
      rw [boxD, dBox_eq _ hy]
      rfl
    rw [boxD, dBox_eq _ hmem, he.fderiv_eq, he.eq_of_nhds]
    rfl
  rw [parOp, h1, h2]
  exact (h.heat _ hmem).scalar

/-- The heat operator applied to a difference quotient in time. -/
private theorem IsSmoothDP.parOp_quot (h : IsSmoothDP lam T S A φ X) {t t' : ℝ}
    (ht : t ∈ Ioo 0 T) (ht' : t' ∈ Ioo 0 T) (c : ℂ) {z : HPlane} (hz : z ∈ slab S) :
    parOp (A.atT t) (fun y => c * (atTime φ t' y - atTime φ t y)) z =
      c * (parOp (A.atT t) (atTime φ t') z - parOp (A.atT t) (atTime φ t) z) := by
  have hO := isOpen_slab_path S
  have h1 := contDiffOn_atTime h.smooth_φ ht'
  have h2 := contDiffOn_atTime h.smooth_φ ht
  have hB := h.contDiffOn_atT ht
  have d1 : ∀ y ∈ slab S, DifferentiableAt ℝ (atTime φ t') y := fun y hy =>
    (h1.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have d2 : ∀ y ∈ slab S, DifferentiableAt ℝ (atTime φ t) y := fun y hy =>
    (h2.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have key : ∀ (v : HPlane) (f g : HPlane → ℂ), (∀ y ∈ slab S, DifferentiableAt ℝ f y) →
      (∀ y ∈ slab S, DifferentiableAt ℝ g y) → ∀ y ∈ slab S,
      covD (A.atT t) v (fun w => c * (f w - g w)) y =
        c * (covD (A.atT t) v f y - covD (A.atT t) v g y) := by
    intro v f g hf hg y hy
    rw [covD_const_mul c ((hf y hy).fun_sub (hg y hy)), covD_sub (hf y hy) (hg y hy)]
  have dD : ∀ (v : HPlane) (f : HPlane → ℂ), ContDiffOn ℝ ∞ f (slab S) → ∀ y ∈ slab S,
      DifferentiableAt ℝ (covD (A.atT t) v f) y := fun v f hf y hy =>
    ((contDiffOn_covD hO hB hf v).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hL : covLap (A.atT t) ex (fun y => c * (atTime φ t' y - atTime φ t y)) z =
      c * (covLap (A.atT t) ex (atTime φ t') z - covLap (A.atT t) ex (atTime φ t) z) := by
    unfold covLap
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : covD (A.atT t) (ex j) (fun y => c * (atTime φ t' y - atTime φ t y)) =ᶠ[𝓝 z]
        fun y => c * (covD (A.atT t) (ex j) (atTime φ t') y -
          covD (A.atT t) (ex j) (atTime φ t) y) := by
      filter_upwards [hO.mem_nhds hz] with y hy using key _ _ _ d1 d2 y hy
    rw [covD_congr_of_eventuallyEq he]
    exact key _ _ _ (dD _ _ h1) (dD _ _ h2) z hz
  unfold parOp
  rw [key es _ _ d1 d2 z hz, hL]
  ring

/-- The source of the equation for the difference quotients is bounded. -/
private theorem IsSmoothDP.exists_norm_parOp_le (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) :
    ∃ C : ℝ, ∀ t ∈ Ioo 0 T, ∀ t' ∈ Ioo 0 T, ∀ z ∈ slab S,
      ‖parOp (A.atT t) (atTime φ t') z‖ ≤ C * ‖t' - t‖ := by
  obtain ⟨K1, hK10, hK1⟩ :=
    ((h.hinf_connS.cb hT hS).dBox hT hS (some none)).exists_bound_closed hT hS
  choose K2 hK20 hK2 using fun j : Fin 2 =>
    (((h.hinf_dConn hT hS j j).cb hT hS).dBox hT hS (some none)).exists_bound_closed hT hS
  obtain ⟨B0, hB0, hφ⟩ := h.exists_norm_boxDs_le hS []
  choose B1 hB10 hD using fun k : Fin 2 => h.exists_norm_boxDs_le hS [k]
  choose E hE using fun j => h.exists_norm_elecBox_le hT hS j
  choose Ka _ hKa using fun j : Fin 2 =>
    ((h.hinf_connT.cb hT hS).dBox hT hS (some (some j))).exists_bound_closed hT hS
  set K3 : Fin 2 → ℝ := fun j => max (E j + Ka j) 0 with hK3
  have hK30 : ∀ j, 0 ≤ K3 j := fun j => le_max_right _ _
  refine ⟨K1 * B0 + 2 * (∑ j, K3 j * B1 j) + (∑ j, K2 j) * B0 + (∑ j, K3 j ^ 2 * T) * B0,
    fun t ht t' ht' z hz => ?_⟩
  obtain ⟨s, x⟩ := z
  have hs : s ∈ Ioo 0 S := hz.1
  have hsI := Ioo_subset_Icc_self hs
  have hmem : ∀ r ∈ Ioo 0 T, ((s, (r, x)) : DSpace) ∈ dboxClosed T S := fun r hr =>
    ⟨hsI, Ioo_subset_Icc_self hr, mem_univ x⟩
  set δ := ‖t' - t‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hδT : δ ≤ T := by
    rw [hδ, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht'.1, ht.2], by linarith [ht'.2, ht.1]⟩
  -- the differences of the potentials
  have hS1 : ‖A (s, (t', x)) ds - A (s, (t, x)) ds‖ ≤ K1 * δ :=
    norm_sub_le_time h.hinf_connS.1 hsI x (fun r hr => hK1 _ (hmem r hr)) ht ht'
  have hX : ∀ j, ‖connX A j (s, (t', x)) - connX A j (s, (t, x))‖ ≤ K3 j * δ := by
    intro j
    refine norm_sub_le_time (h.smooth_connX j) hsI x (fun r hr => ?_) ht ht'
    have e1 : dBox T S (some none) (connX A j) (s, (r, x)) =
        elecBox T S A j (s, (r, x)) + dBox T S (some (some j)) (connT A) (s, (r, x)) := by
      rw [elecBox, sub_add_cancel]
    rw [e1]
    exact ((norm_add_le _ _).trans (add_le_add (hE j s hsI r hr x)
      (hKa j _ (hmem r hr)))).trans (le_max_left _ _)
  have hG : ∀ j, ‖dConn T S A j j (s, (t', x)) - dConn T S A j j (s, (t, x))‖ ≤ K2 j * δ :=
    fun j => norm_sub_le_time (h.hinf_dConn hT hS j j).1 hsI x
      (fun r hr => hK2 j _ (hmem r hr)) ht ht'
  -- the equation
  have hsm : ∀ r ∈ Ioo 0 T, ∀ (v : HPlane),
      DifferentiableAt ℝ (fun y => A.atT r y v) (s, x) := fun r hr v =>
    (((h.contDiffOn_atT hr).clm_apply contDiffOn_const).contDiffAt
      ((isOpen_slab_path S).mem_nhds hz)).differentiableAt (by simp)
  have hB : ∀ r ∈ Ioo 0 T, DifferentiableAt ℝ (A.atT r) (s, x) := fun r hr =>
    ((h.contDiffOn_atT hr).contDiffAt ((isOpen_slab_path S).mem_nhds hz)).differentiableAt
      (by simp)
  have hΦ : ContDiffAt ℝ 2 (atTime φ t') (s, x) :=
    ((contDiffOn_atTime h.smooth_φ ht').contDiffAt ((isOpen_slab_path S).mem_nhds hz)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hlap := covLap_sub_covLap (hB t ht) (hB t' ht') hΦ ex
  have hzero := h.parOp_atT hT hS ht' hz
  have hdiv : ∀ j, fderiv ℝ (fun y => A.atT t y (ex j) - A.atT t' y (ex j)) (s, x) (ex j) =
      dConn T S A j j (s, (t, x)) - dConn T S A j j (s, (t', x)) := by
    intro j
    have e1 : ∀ r ∈ Ioo 0 T, fderiv ℝ (fun y => A.atT r y (ex j)) (s, x) (ex j) =
        dConn T S A j j (s, (r, x)) := by
      intro r hr
      have e2 : (fun y => A.atT r y (ex j)) = atTime (connX A j) r := rfl
      rw [e2, fderiv_atTime (h.smooth_connX j) hr hz, dConn,
        dBox_eq _ (show ((s, (r, x)) : DSpace) ∈ dbox T S from ⟨hs, hr, mem_univ x⟩)]
      rfl
    rw [fderiv_fun_sub (hsm t ht _) (hsm t' ht' _), sub_apply, e1 t ht,
      e1 t' ht']
  have hD' : ∀ j, covD (A.atT t') (ex j) (atTime φ t') (s, x) =
      boxD T S A j φ (s, (t', x)) := fun j => covD_atT h.smooth_φ ht' hz j
  have hpar : parOp (A.atT t) (atTime φ t') (s, x) =
      -Complex.I * ((A (s, (t, x)) ds - A (s, (t', x)) ds : ℝ) : ℂ) * φ (s, (t', x)) -
        (-2 * Complex.I * ∑ j, ((connX A j (s, (t, x)) - connX A j (s, (t', x)) : ℝ) : ℂ) *
            boxD T S A j φ (s, (t', x))
          - Complex.I * ((∑ j, (dConn T S A j j (s, (t, x)) -
              dConn T S A j j (s, (t', x))) : ℝ) : ℂ) * φ (s, (t', x))
          - ((∑ j, (connX A j (s, (t, x)) - connX A j (s, (t', x))) ^ 2 : ℝ) : ℂ) *
              φ (s, (t', x))) := by
    have e1 : parOp (A.atT t) (atTime φ t') (s, x) =
        parOp (A.atT t) (atTime φ t') (s, x) - parOp (A.atT t') (atTime φ t') (s, x) := by
      rw [hzero, sub_zero]
    have e2 : ∀ r v, A.atT r (s, x) v = A (s, (r, x)) (v.1, (0, v.2)) := fun _ _ => rfl
    have e3 : ∀ r j, A.atT r (s, x) (ex j) = connX A j (s, (r, x)) := fun _ _ => rfl
    have e4 : ∀ r, A.atT r (s, x) es = A (s, (r, x)) ds := fun _ => rfl
    have e5 : atTime φ t' (s, x) = φ (s, (t', x)) := rfl
    simp only [hdiv, hD', e3, e5] at hlap
    rw [e1, ← hlap]
    unfold parOp
    rw [covD_apply (A.atT t) es, covD_apply (A.atT t') es, e4, e4]
    change _ = _ - (covLap (A.atT t) ex (atTime φ t') (s, x) -
      covLap (A.atT t') ex (atTime φ t') (s, x))
    rw [e5]
    push_cast
    ring
  have h0 : ‖φ (s, (t', x))‖ ≤ B0 := hφ s hsI t' ht' x
  have hreal : ∀ a b : ℝ, ‖((a - b : ℝ) : ℂ)‖ = ‖b - a‖ := fun a b => by
    rw [Complex.norm_real, norm_sub_rev]
  have t1 : ‖-Complex.I * ((A (s, (t, x)) ds - A (s, (t', x)) ds : ℝ) : ℂ) * φ (s, (t', x))‖ ≤
      K1 * δ * B0 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hreal]
    exact mul_le_mul hS1 h0 (norm_nonneg _) (mul_nonneg hK10 hδ0)
  have t2 : ‖-2 * Complex.I * ∑ j, ((connX A j (s, (t, x)) - connX A j (s, (t', x)) : ℝ) : ℂ) *
      boxD T S A j φ (s, (t', x))‖ ≤ 2 * ∑ j, K3 j * δ * B1 j := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) two_pos.le
    rw [norm_mul, hreal]
    exact mul_le_mul (hX j) (hD j s hsI t' ht' x) (norm_nonneg _) (mul_nonneg (hK30 j) hδ0)
  have t3 : ‖Complex.I * ((∑ j, (dConn T S A j j (s, (t, x)) -
      dConn T S A j j (s, (t', x))) : ℝ) : ℂ) * φ (s, (t', x))‖ ≤ (∑ j, K2 j * δ) * B0 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) h0
      (norm_nonneg _) (Finset.sum_nonneg fun j _ => mul_nonneg (hK20 j) hδ0)
    rw [norm_sub_rev]
    exact hG j
  have t4 : ‖((∑ j, (connX A j (s, (t, x)) - connX A j (s, (t', x))) ^ 2 : ℝ) : ℂ) *
      φ (s, (t', x))‖ ≤ (∑ j, K3 j ^ 2 * T * δ) * B0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    refine mul_le_mul (Finset.sum_le_sum fun j _ => ?_) h0 (norm_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (sq_nonneg _) hT.le) hδ0)
    have h1 := hX j
    rw [norm_sub_rev, Real.norm_eq_abs] at h1
    calc _ = |connX A j (s, (t, x)) - connX A j (s, (t', x))| ^ 2 := (sq_abs _).symm
      _ ≤ (K3 j * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = K3 j ^ 2 * δ * δ := by ring
      _ ≤ K3 j ^ 2 * T * δ := by gcongr
  rw [hpar]
  refine (norm_sub_le _ _).trans ((add_le_add t1 ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add t2 t3)) t4))).trans_eq ?_)
  simp only [Fin.sum_univ_two]
  ring

/-- `∂_t φ` is bounded on `[0, S] × (0, T) × ℝ²` (the interior heat-times). -/
private theorem IsSmoothDP.exists_norm_dt_interior_le (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) :
    ∃ K : ℝ, ∀ s ∈ Ioo 0 S, ∀ t ∈ Ioo 0 T, ∀ x,
      ‖dBox T S (some none) φ (s, (t, x))‖ ≤ K := by
  obtain ⟨K0, hK0⟩ := h.exists_norm_dt_zero_le hT hS
  obtain ⟨C, hC⟩ := h.exists_norm_parOp_le hT hS
  obtain ⟨B0, hB0, hφ⟩ := h.exists_norm_boxDs_le hS []
  set C0 : ℝ := max K0 0 with hC0
  set C1 : ℝ := max C 0 with hC1
  refine ⟨C0 + C1 * S, fun s hs t ht x => ?_⟩
  have hsI := Ioo_subset_Icc_self hs
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hlim := (hasDerivAt_time h.smooth_φ hsI ht x).tendsto_slope_zero
  refine le_of_tendsto hlim.norm ?_
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), t + r ∈ Ioo 0 T := by
    have : Tendsto (fun r : ℝ => t + r) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const_add t).tendsto (0 : ℝ)
    exact (this.mono_left nhdsWithin_le_nhds).eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hev, self_mem_nhdsWithin] with r ht' hr
  have hr0 : r ≠ 0 := hr
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ) with hc
  set w : HPlane → ℂ := fun y => c * (atTime φ (t + r) y - atTime φ t y) with hw
  have e0 : r⁻¹ • (φ (s, (t + r, x)) - φ (s, (t, x))) = w (s, x) := by
    rw [Complex.real_smul]
    rfl
  rw [e0]
  have hcn : ‖c‖ = ‖r‖⁻¹ := by rw [hc, Complex.norm_real, norm_inv]
  have hwsm : ContDiffOn ℝ ∞ w (slab S) := contDiffOn_const.mul
    ((contDiffOn_atTime h.smooth_φ ht').sub (contDiffOn_atTime h.smooth_φ ht))
  have hwb : ∀ y ∈ slab S, ‖w y‖ ≤ ‖c‖ * (B0 + B0) := by
    intro y hy
    rw [hw]
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hφ y.1 (Ioo_subset_Icc_self hy.1) _ ht' y.2)
        (hφ y.1 (Ioo_subset_Icc_self hy.1) _ ht y.2))) (norm_nonneg _)
  have hgrowth : ExpGrowth S w := by
    refine expGrowth_of_eLpNorm (p := ⊤) le_top
      (hwsm.continuousOn.aestronglyMeasurable (isOpen_slab_path S).measurableSet) ?_
    refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun _ => ENNReal.ofReal (‖c‖ * (B0 + B0))) fun σ hσ => ?_).trans_lt ?_
    · have hsl : Continuous fun y : Plane => w (σ, y) :=
        hwsm.continuousOn.comp_continuous (Continuous.prodMk_right σ) fun y => ⟨hσ, mem_univ y⟩
      refine (eLpNorm_le_of_ae_bound (C := ‖c‖ * (B0 + B0)) hsl.aestronglyMeasurable
        (Eventually.of_forall fun y => hwb (σ, y) ⟨hσ, mem_univ y⟩)).trans ?_
      simp
    · rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have htr : HasTrace 1 w fun y => w (0, y) := by
    refine hasTrace_of_continuousOn hS 1 (continuousOn_const.mul (ContinuousOn.sub ?_ ?_))
    all_goals
      refine h.smooth_φ.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        fun y hy => ⟨hy.1, Ioo_subset_Icc_self ?_, mem_univ _⟩
    exacts [ht', ht]
  have hmax := parabolic_maximum_principle
    ((h.contDiffOn_atT ht).of_le (WithTop.coe_le_coe.2 le_top))
    (hwsm.of_le (WithTop.coe_le_coe.2 le_top)) hgrowth htr hs x
  have hrn : (0 : ℝ) < ‖r‖ := norm_pos_iff.2 hr0
  have hinit : ∀ y : Plane, ‖w (0, y)‖ ≤ C0 := by
    intro y
    have h1 : ‖φ (0, (t + r, y)) - φ (0, (t, y))‖ ≤ C0 * ‖t + r - t‖ :=
      norm_sub_le_time h.smooth_φ h0S y
        (fun τ hτ => (hK0 τ hτ y).trans (le_max_left _ _)) ht ht'
    rw [add_sub_cancel_left] at h1
    change ‖c * (φ (0, (t + r, y)) - φ (0, (t, y)))‖ ≤ C0
    rw [norm_mul, hcn, inv_mul_le_iff₀ hrn, mul_comm]
    exact h1
  have hsrc : ∀ σ ∈ Ioo 0 s, ∀ y : Plane, ‖parOp (A.atT t) w (σ, y)‖ ≤ C1 := by
    intro σ hσ y
    have hy : ((σ, y) : HPlane) ∈ slab S := ⟨⟨hσ.1, hσ.2.trans hs.2⟩, mem_univ y⟩
    rw [hw, h.parOp_quot ht ht' c hy, h.parOp_atT hT hS ht hy, sub_zero, norm_mul, hcn,
      inv_mul_le_iff₀ hrn, mul_comm]
    have h1 := hC t ht _ ht' (σ, y) hy
    rw [add_sub_cancel_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hfin : ‖w (s, x)‖ₑ ≤ ENNReal.ofReal C0 + ENNReal.ofReal C1 * ENNReal.ofReal S := by
    refine hmax.trans (add_le_add ?_ ?_)
    · refine Heat.heatL_le_of_ae_le hs.1 (Eventually.of_forall fun y => ?_) x
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hinit y)
    · refine (setLIntegral_mono' measurableSet_Ioo
        (g := fun _ => ENNReal.ofReal C1) fun σ hσ => ?_).trans ?_
      · refine Heat.heatL_le_of_ae_le (sub_pos.2 hσ.2) (Eventually.of_forall fun y => ?_) x
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hsrc σ hσ y)
      · rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hs.2.le) _
  have hC00 : 0 ≤ C0 := le_max_right _ _
  have hC10 : 0 ≤ C1 := le_max_right _ _
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hC10, ← ENNReal.ofReal_add hC00
    (mul_nonneg hC10 hS.le)] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hC00 (mul_nonneg hC10 hS.le))).1 hfin

/-- `∂_t φ` is bounded on `[0, S] × (0, T) × ℝ²`. -/
theorem IsSmoothDP.exists_norm_dt_le (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) :
    ∃ K : ℝ, ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo 0 T, ∀ x,
      ‖dBox T S (some none) φ (s, (t, x))‖ ≤ K := by
  obtain ⟨K, hK⟩ := h.exists_norm_dt_interior_le hT hS
  refine ⟨K, fun s hs t ht x => ?_⟩
  have hc : ContinuousOn (fun r => dBox T S (some none) φ (r, (t, x))) (Icc 0 S) :=
    (contDiffOn_dBox hT hS h.smooth_φ (some none)).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr, Ioo_subset_Icc_self ht, mem_univ x⟩
  have hcl : s ∈ closure (Ioo 0 S) := by rwa [closure_Ioo hS.ne]
  have : (𝓝[Ioo 0 S] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine le_of_tendsto ((hc s hs).mono Ioo_subset_Icc_self).norm ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using hK r hr t ht x

end Magnetic
