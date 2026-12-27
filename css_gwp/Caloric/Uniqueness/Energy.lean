module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.ScalarData
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Uniqueness for the covariant heat equation with a given connection

A localised `L²` energy estimate, which uses only the `L^∞_s L²_x` bound for `𝐃φ` and the
initial trace in `L²_loc`; no growth condition on `φ` is needed.

## Main statements

* `eq_of_parOp_eq_zero`: uniqueness for the scalar field with a given connection.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

public section

namespace Magnetic

/-! ### The scalar field -/

/-- One integration by parts for `∫ η² ⟨ψ, 𝐃_v 𝐃_v ψ⟩`. -/
private lemma integral_cutoff_covD {η a : Plane → ℝ} {f g : Plane → ℂ} {v : Plane}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfg : ∀ x, g x = fderiv ℝ f x v - Complex.I * (a x : ℂ) * f x) :
    ∫ x, η x ^ 2 * ⟪f x, fderiv ℝ g x v - Complex.I * (a x : ℂ) * g x⟫ =
      -(∫ x, 2 * η x * fderiv ℝ η x v * ⟪f x, g x⟫) - ∫ x, η x ^ 2 * ‖g x‖ ^ 2 := by
  have hη1 : ContDiff ℝ 1 η := contDiff_infty.1 hη 1
  set P : Plane → ℝ := fun x => η x ^ 2 with hP
  have hPd : ContDiff ℝ 1 P := hη1.pow 2
  have hPc : HasCompactSupport P :=
    hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  set h : Plane → ℝ := fun x => ⟪f x, g x⟫ with hh
  have hhd : ContDiff ℝ 1 h := hf.inner ℝ hg
  have hPf : ∀ x, fderiv ℝ P x v = 2 * η x * fderiv ℝ η x v := by
    intro x
    have h1 := ((hη1.differentiable one_ne_zero x).hasFDerivAt).pow 2
    rw [hP, h1.fderiv]
    simp
  have hhf : ∀ x, fderiv ℝ h x v =
      ⟪f x, fderiv ℝ g x v - Complex.I * (a x : ℂ) * g x⟫ + ‖g x‖ ^ 2 := by
    intro x
    rw [hh, fderiv_inner_apply ℝ (hf.differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x)]
    have e1 : fderiv ℝ f x v = g x + Complex.I * (a x : ℂ) * f x := by
      rw [hfg x]; ring
    rw [e1, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪f x, Complex.I * (a x : ℂ) * g x⟫ + ⟪Complex.I * (a x : ℂ) * f x, g x⟫ = 0 := by
      simp only [Complex.inner, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
      ring
    linarith
  have hcont : ∀ u : Plane → ℝ, Continuous u → Integrable (fun x => P x * u x) := fun u hu =>
    (hPd.continuous.mul hu).integrable_of_hasCompactSupport hPc.mul_right
  have hdP : Continuous fun x => fderiv ℝ P x v :=
    (hPd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi1 : Integrable fun x => fderiv ℝ P x v * h x :=
    (hdP.mul hhd.continuous).integrable_of_hasCompactSupport (hPc.fderiv_apply ℝ v).mul_right
  have hdh : Continuous fun x => fderiv ℝ h x v :=
    (hhd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := P) (g := h) hi1 (hcont _ hdh) (hcont _ hhd.continuous)
    (fun x _ => hPd.differentiable one_ne_zero x) (fun x _ => hhd.differentiable one_ne_zero x)
  have hg2 : Integrable fun x => P x * ‖g x‖ ^ 2 := hcont _ (hg.continuous.norm.pow 2)
  have hA : (fun x => η x ^ 2 * ⟪f x, fderiv ℝ g x v - Complex.I * (a x : ℂ) * g x⟫) =
      fun x => P x * fderiv ℝ h x v - P x * ‖g x‖ ^ 2 := by
    funext x
    rw [hhf]
    simp only [hP]
    ring
  rw [hA, integral_sub (hcont _ hdh) hg2, ibp]
  simp only [hPf]
  simp only [hP, hh]

/-- A function smooth on the slab is differentiable at each of its points. -/
private lemma differentiableAt_slab {S : ℝ} {f : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab S))
    {z : HPlane} (hz : z ∈ slab S) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt (by simp)

/-- The time slices of a function smooth on the slab are smooth. -/
private lemma contDiff_slice_slab {S : ℝ} {f : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab S))
    {s : ℝ} (hs : s ∈ Ioo 0 S) : ContDiff ℝ ∞ (fun x : Plane => f (s, x)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  exact (hf.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)).comp x
    (contDiff_prodMk_right s).contDiffAt

/-- The spatial derivative of a time slice. -/
private lemma fderiv_slice_slab {S : ℝ} {f : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab S))
    {s : ℝ} (hs : s ∈ Ioo 0 S) (x : Plane) (j : Fin 2) :
    fderiv ℝ (fun y : Plane => f (s, y)) x (e j) = fderiv ℝ f (s, x) (ex j) := by
  have h1 := (differentiableAt_slab hf (z := (s, x)) ⟨hs, mem_univ _⟩).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
  rw [show (fun y : Plane => f (s, y)) = f ∘ (Prod.mk s) from rfl, h1.fderiv]
  rfl

/-- In caloric gauge the difference of two solutions solves
`∂_s ψ = Σ_j 𝐃_j 𝐃_j ψ`. -/
private lemma fderiv_sub_eq_sum_covD {S : ℝ} {A : HConn} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hcal : IsCaloric S A) {φ₁ φ₂ : HPlane → ℂ} (h₁ : ContDiffOn ℝ ∞ φ₁ (slab S))
    (h₂ : ContDiffOn ℝ ∞ φ₂ (slab S)) (e₁ : ∀ z ∈ slab S, parOp A φ₁ z = 0)
    (e₂ : ∀ z ∈ slab S, parOp A φ₂ z = 0) : ∀ z ∈ slab S,
    fderiv ℝ (fun z => φ₁ z - φ₂ z) z es =
      ∑ j, covD A (ex j) (covD A (ex j) (fun z => φ₁ z - φ₂ z)) z := by
  intro z hz
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hcovs : ∀ (f : HPlane → ℂ), ContDiffOn ℝ ∞ f (slab S) → ∀ v,
      ContDiffOn ℝ ∞ (covD A v f) (slab S) := fun f hf v => contDiffOn_covD hopen hA hf v
  have hsub : ∀ v, ∀ y ∈ slab S, covD A v (fun z => φ₁ z - φ₂ z) y =
      covD A v φ₁ y - covD A v φ₂ y := fun v y hy =>
    covD_sub (differentiableAt_slab h₁ hy) (differentiableAt_slab h₂ hy) v
  have h2 : ∀ j, covD A (ex j) (covD A (ex j) (fun z => φ₁ z - φ₂ z)) z =
      covD A (ex j) (covD A (ex j) φ₁) z - covD A (ex j) (covD A (ex j) φ₂) z := by
    intro j
    have hev : covD A (ex j) (fun z => φ₁ z - φ₂ z) =ᶠ[𝓝 z]
        fun y => covD A (ex j) φ₁ y - covD A (ex j) φ₂ y := by
      filter_upwards [hopen.mem_nhds hz] with y hy using hsub _ y hy
    have hc : covD A (ex j) (covD A (ex j) (fun z => φ₁ z - φ₂ z)) z =
        covD A (ex j) (fun y => covD A (ex j) φ₁ y - covD A (ex j) φ₂ y) z := by
      rw [covD_apply, covD_apply A (ex j) (fun y => covD A (ex j) φ₁ y - covD A (ex j) φ₂ y),
        hev.fderiv_eq, hev.eq_of_nhds]
    rw [hc]
    exact covD_sub (differentiableAt_slab (hcovs _ h₁ _) hz)
      (differentiableAt_slab (hcovs _ h₂ _) hz) _
  have hs : ∀ f : HPlane → ℂ, parOp A f z = 0 →
      fderiv ℝ f z es = ∑ j, covD A (ex j) (covD A (ex j) f) z := by
    intro f hf
    rw [parOp, covD_apply, hcal z hz] at hf
    simpa [covLap, sub_eq_zero] using hf
  have h3 : fderiv ℝ (fun z => φ₁ z - φ₂ z) z es = fderiv ℝ φ₁ z es - fderiv ℝ φ₂ z es := by
    rw [fderiv_fun_sub (differentiableAt_slab h₁ hz) (differentiableAt_slab h₂ hz)]
    rfl
  rw [h3, hs _ (e₁ z hz), hs _ (e₂ z hz), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (h2 j).symm

/-- The `L²` bounds on `𝐃φ₁` and `𝐃φ₂` give a uniform bound `N` on `‖𝐃_j(φ₁ - φ₂)(s)‖_{L²}`. -/
private lemma exists_bound_covD_sub {S : ℝ} {A : HConn} {φ₁ φ₂ : HPlane → ℂ}
    (h₁ : ContDiffOn ℝ ∞ φ₁ (slab S)) (h₂ : ContDiffOn ℝ ∞ φ₂ (slab S))
    (b₁ : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => covD A (ex j) φ₁ (s, x)) 2 volume ≤ M)
    (b₂ : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => covD A (ex j) φ₂ (s, x)) 2 volume ≤ M) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ j, ∀ s ∈ Ioo 0 S,
      MemLp (fun x : Plane => covD A (ex j) (fun z => φ₁ z - φ₂ z) (s, x)) 2 volume ∧
      (eLpNorm (fun x : Plane => covD A (ex j) (fun z => φ₁ z - φ₂ z) (s, x)) 2
        volume).toReal ≤ N := by
  obtain ⟨M₁, hM₁, hb₁⟩ := b₁
  obtain ⟨M₂, hM₂, hb₂⟩ := b₂
  refine ⟨(M₁ + M₂).toReal, ENNReal.toReal_nonneg, fun j s hs => ?_⟩
  have h0 : (fun x : Plane => covD A (ex j) (fun z => φ₁ z - φ₂ z) (s, x)) =
      (fun x => covD A (ex j) φ₁ (s, x)) - fun x => covD A (ex j) φ₂ (s, x) := by
    funext x
    have hz : ((s, x) : HPlane) ∈ slab S := ⟨hs, mem_univ _⟩
    exact covD_sub (differentiableAt_slab h₁ hz) (differentiableAt_slab h₂ hz) _
  have h1 : eLpNorm (fun x : Plane => covD A (ex j) (fun z => φ₁ z - φ₂ z) (s, x)) 2 volume ≤
      M₁ + M₂ := by
    rw [h0]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hb₁ s hs j) (hb₂ s hs j))
  have hfin : M₁ + M₂ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hM₁, hM₂⟩
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h1.trans_lt hfin.lt_top),
    ENNReal.toReal_mono hfin h1⟩

/-- Differentiation under the integral sign:
`d/ds ∫ η² |ψ(s)|² = ∫ η² 2⟨ψ, ∂_s ψ⟩` for a compactly supported cut-off `η`. -/
private lemma hasDerivAt_localEnergy {S s : ℝ} {ψ : HPlane → ℂ}
    (hψs : ContDiffOn ℝ ∞ ψ (slab S)) {η : Plane → ℝ} (hηs : Continuous η)
    (hηc : HasCompactSupport η) (hs : s ∈ Ioo 0 S) :
    HasDerivAt (fun t => ∫ x, η x ^ 2 * ‖ψ (t, x)‖ ^ 2)
      (∫ x, η x ^ 2 * (2 * ⟪ψ (s, x), fderiv ℝ ψ (s, x) es⟫)) s := by
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  set F' : ℝ → Plane → ℝ := fun t x =>
    η x ^ 2 * (2 * ⟪ψ (t, x), fderiv ℝ ψ (t, x) es⟫) with hF'
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, Icc (s - δ) (s + δ) ⊆ Ioo 0 S := by
    refine ⟨min s (S - s) / 2, by have := lt_min hs.1 (sub_pos.2 hs.2); positivity, ?_⟩
    intro t ht
    have h1 := min_le_left s (S - s)
    have h2 := min_le_right s (S - s)
    have h3 := hs.1
    have h4 := hs.2
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbox : Icc (s - δ) (s + δ) ×ˢ tsupport η ⊆ slab S := fun q hq =>
    ⟨hδs hq.1, mem_univ _⟩
  have hdψc : ContinuousOn (fun z => fderiv ℝ ψ z es) (slab S) :=
    (hψs.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hηc).exists_bound_of_continuousOn
    (f := fun z => 2 * ⟪ψ z, fderiv ℝ ψ z es⟫)
    ((continuousOn_const.mul (hψs.continuousOn.inner hdψc)).mono hbox)
  have hP : HasCompactSupport (fun x => η x ^ 2) :=
    hηc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hcontψ : ∀ t ∈ Ioo 0 S, Continuous fun x : Plane => ψ (t, x) := fun t ht =>
    (contDiff_slice_slab hψs ht).continuous
  have hFint : ∀ t ∈ Ioo 0 S, Integrable fun x => η x ^ 2 * ‖ψ (t, x)‖ ^ 2 := fun t ht =>
    ((hηs.pow 2).mul ((hcontψ t ht).norm.pow 2)).integrable_of_hasCompactSupport
      hP.mul_right
  have hcontd : Continuous fun x : Plane => fderiv ℝ ψ (s, x) es :=
    hdψc.comp_continuous (Continuous.prodMk_right s) fun x => ⟨hs, mem_univ _⟩
  have hF'c : Continuous (F' s) :=
    (hηs.pow 2).mul (continuous_const.mul ((hcontψ s hs).inner hcontd))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Plane)) (s := Ioo (s - δ) (s + δ))
    (bound := fun x => B * η x ^ 2) (F := fun t x => η x ^ 2 * ‖ψ (t, x)‖ ^ 2)
    (F' := F') (x₀ := s) (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact (hFint t ht).aestronglyMeasurable)
    (hFint s hs) hF'c.aestronglyMeasurable
    (Eventually.of_forall fun x t ht => by
      have ht' : t ∈ Icc (s - δ) (s + δ) := Ioo_subset_Icc_self ht
      by_cases hx : x ∈ tsupport η
      · simp only [hF']
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB (t, x) ⟨ht', hx⟩) (sq_nonneg _)
      · have : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hF', this])
    (((hηs.pow 2).integrable_of_hasCompactSupport hP).const_mul B)
    (Eventually.of_forall fun x t ht => by
      have htS : t ∈ Ioo 0 S := hδs (Ioo_subset_Icc_self ht)
      have hz : ((t, x) : HPlane) ∈ slab S := ⟨htS, mem_univ _⟩
      have h0 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have h1 := (differentiableAt_slab hψs hz).hasFDerivAt.comp_hasDerivAt t h0
      exact (h1.norm_sq).const_mul (η x ^ 2))).2

/-- The cross term of the localised energy, by the Cauchy–Schwarz inequality:
`-∫ 2 η ∂η ⟨f, g⟩ ≤ 2 c ‖η f‖_{L²} ‖g‖_{L²}` if `|∂η| ≤ c`. -/
private lemma neg_cross_term_le {η dη : Plane → ℝ} {f g : Plane → ℂ} {c N : ℝ}
    (hηs : Continuous η) (hηc : HasCompactSupport η) (hη0 : ∀ x, 0 ≤ η x) (hc : 0 ≤ c)
    (hdη : ∀ x, |dη x| ≤ c) (hf : Continuous f) (hg : MemLp g 2 volume)
    (hgN : (eLpNorm g 2 volume).toReal ≤ N) :
    -(∫ x, 2 * η x * dη x * ⟪f x, g x⟫) ≤
      2 * c * (Real.sqrt (∫ x, η x ^ 2 * ‖f x‖ ^ 2) * N) := by
  have hf' : MemLp (fun x => η x * ‖f x‖) 2 volume :=
    (hηs.mul hf.norm).memLp_of_hasCompactSupport hηc.mul_right
  have hg' : MemLp (fun x => ‖g x‖) 2 volume := hg.norm
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure Plane))
    (p := 2) (q := 2) (f := fun x => η x * ‖f x‖) (g := fun x => ‖g x‖)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => mul_nonneg (hη0 x) (norm_nonneg _))
    (Eventually.of_forall fun x => norm_nonneg _)
    (by simpa using hf') (by simpa using hg')
  have e1 : (∫ x, (η x * ‖f x‖) ^ (2 : ℝ)) = ∫ x, η x ^ 2 * ‖f x‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Real.rpow_two, mul_pow]
  have e2 : (∫ x, ‖g x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ N := by
    have h1 := hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    rw [h1, ENNReal.toReal_ofReal (by positivity)] at hgN
    simpa [one_div] using hgN
  rw [e1, ← Real.sqrt_eq_rpow] at hCS
  have h3 : ∫ x, (η x * ‖f x‖) * ‖g x‖ ≤
      Real.sqrt (∫ x, η x ^ 2 * ‖f x‖ ^ 2) * N :=
    hCS.trans (mul_le_mul_of_nonneg_left e2 (Real.sqrt_nonneg _))
  have hint : Integrable fun x => (η x * ‖f x‖) * ‖g x‖ := hf'.integrable_mul hg'
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hint.const_mul (2 * c))
    (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul, norm_mul, norm_mul, Real.norm_two, Real.norm_of_nonneg (hη0 x),
      Real.norm_eq_abs (dη x)]
    have h4 := hdη x
    have h5 := norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)
    have h6 := hη0 x
    calc 2 * η x * |dη x| * ‖⟪f x, g x⟫‖
        ≤ 2 * η x * c * (‖f x‖ * ‖g x‖) := by gcongr
      _ = 2 * c * ((η x * ‖f x‖) * ‖g x‖) := by ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The energy inequality at a fixed time: integrating by parts, the term `-∫ η² |𝐃f|²` has a
sign, and the cross term is controlled by `|∂η| ≤ c` and `‖𝐃f‖_{L²} ≤ N`. -/
private lemma integral_energy_le {η : Plane → ℝ} {a : Fin 2 → Plane → ℝ} {f : Plane → ℂ}
    {w : Fin 2 → Plane → ℂ} {c N : ℝ} (hηs : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∀ x, 0 ≤ η x) (hc : 0 ≤ c) (hdη : ∀ (j : Fin 2) x, |fderiv ℝ η x (e j)| ≤ c)
    (ha : ∀ j, Continuous (a j)) (hf : ContDiff ℝ 1 f) (hw : ∀ j, ContDiff ℝ 1 (w j))
    (hfw : ∀ j x, w j x = fderiv ℝ f x (e j) - Complex.I * (a j x : ℂ) * f x)
    (hN : ∀ j, MemLp (w j) 2 volume ∧ (eLpNorm (w j) 2 volume).toReal ≤ N) :
    ∫ x, η x ^ 2 * (2 * ⟪f x, ∑ j, (fderiv ℝ (w j) x (e j) -
        Complex.I * (a j x : ℂ) * w j x)⟫) ≤
      8 * c * N * Real.sqrt (∫ x, η x ^ 2 * ‖f x‖ ^ 2) := by
  set G : Fin 2 → Plane → ℝ := fun j x => η x ^ 2 * ⟪f x,
    fderiv ℝ (w j) x (e j) - Complex.I * (a j x : ℂ) * w j x⟫ with hG
  have hP : HasCompactSupport (fun x => η x ^ 2) :=
    hηc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hGint : ∀ j, Integrable (G j) := by
    intro j
    have hc1 : Continuous fun x => fderiv ℝ (w j) x (e j) :=
      ((hw j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine Continuous.integrable_of_hasCompactSupport ?_ hP.mul_right
    exact (hηs.continuous.pow 2).mul (hf.continuous.inner (hc1.sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp (ha j))).mul
        (hw j).continuous)))
  have h0 : (fun x => η x ^ 2 * (2 * ⟪f x, ∑ j, (fderiv ℝ (w j) x (e j) -
      Complex.I * (a j x : ℂ) * w j x)⟫)) = fun x => ∑ j, 2 * G j x := by
    funext x
    simp only [hG]
    rw [inner_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h7 : ∀ j, 2 * ∫ x, G j x ≤
      4 * c * (Real.sqrt (∫ x, η x ^ 2 * ‖f x‖ ^ 2) * N) := by
    intro j
    have hGI := integral_cutoff_covD hηs hηc hf (hw j) (hfw j)
    have hcross := neg_cross_term_le (dη := fun x => fderiv ℝ η x (e j)) hηs.continuous hηc
      hη0 hc (hdη j) hf.continuous (hN j).1 (hN j).2
    have hJ0 : 0 ≤ ∫ x, η x ^ 2 * ‖w j x‖ ^ 2 := integral_nonneg fun x => by positivity
    simp only [hG]
    rw [hGI]
    linarith
  rw [h0, integral_finsetSum _ fun j _ => (hGint j).const_mul 2]
  simp only [integral_const_mul]
  refine (Finset.sum_le_sum fun j _ => h7 j).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_two]
  ring

/-- The derivative of the localised energy `y(s) = ∫ η² |ψ(s)|²` of a solution of
`∂_s ψ = Σ_j 𝐃_j 𝐃_j ψ` satisfies `y' ≤ 8 c N √y`. -/
private lemma exists_hasDerivAt_localEnergy_le {S s : ℝ} {A : HConn}
    (hA : ContDiffOn ℝ ∞ A (slab S)) {ψ : HPlane → ℂ} (hψs : ContDiffOn ℝ ∞ ψ (slab S))
    (heq : ∀ z ∈ slab S, fderiv ℝ ψ z es = ∑ j, covD A (ex j) (covD A (ex j) ψ) z)
    {η : Plane → ℝ} {c N : ℝ} (hηs : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∀ x, 0 ≤ η x) (hc : 0 ≤ c) (hdη : ∀ (j : Fin 2) x, |fderiv ℝ η x (e j)| ≤ c)
    (hs : s ∈ Ioo 0 S)
    (hN : ∀ j, MemLp (fun x : Plane => covD A (ex j) ψ (s, x)) 2 volume ∧
      (eLpNorm (fun x : Plane => covD A (ex j) ψ (s, x)) 2 volume).toReal ≤ N) :
    ∃ d, HasDerivAt (fun t => ∫ x, η x ^ 2 * ‖ψ (t, x)‖ ^ 2) d s ∧
      d ≤ 8 * c * N * Real.sqrt (∫ x, η x ^ 2 * ‖ψ (s, x)‖ ^ 2) := by
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hcovs : ∀ j : Fin 2, ContDiffOn ℝ ∞ (covD A (ex j) ψ) (slab S) := fun j =>
    contDiffOn_covD hopen hA hψs _
  set w : Fin 2 → Plane → ℂ := fun j x => covD A (ex j) ψ (s, x) with hw
  refine ⟨_, hasDerivAt_localEnergy hψs hηs.continuous hηc hs, ?_⟩
  have hF : (fun x => η x ^ 2 * (2 * ⟪ψ (s, x), fderiv ℝ ψ (s, x) es⟫)) =
      fun x => η x ^ 2 * (2 * ⟪ψ (s, x), ∑ j, (fderiv ℝ (w j) x (e j) -
        Complex.I * ((A (s, x) (ex j) : ℝ) : ℂ) * w j x)⟫) := by
    funext x
    have h1 : ∀ j : Fin 2, fderiv ℝ (w j) x (e j) -
        Complex.I * ((A (s, x) (ex j) : ℝ) : ℂ) * w j x =
        covD A (ex j) (covD A (ex j) ψ) (s, x) := by
      intro j
      rw [hw, fderiv_slice_slab (hcovs j) hs]
      rfl
    simp only [h1]
    rw [heq (s, x) ⟨hs, mem_univ _⟩]
  rw [hF]
  refine integral_energy_le (a := fun j x => A (s, x) (ex j)) hηs hηc hη0 hc hdη
    (fun j => ?_) (contDiff_infty.1 (contDiff_slice_slab hψs hs) 1)
    (fun j => contDiff_infty.1 (contDiff_slice_slab (hcovs j) hs) 1) (fun j x => ?_) hN
  · exact (hA.continuousOn.clm_apply continuousOn_const).comp_continuous
      (Continuous.prodMk_right s) fun x => ⟨hs, mem_univ _⟩
  · rw [fderiv_slice_slab hψs hs]
    rfl

/-- The localised energy of a function with vanishing trace in `L²_loc` tends to `0`. -/
private lemma tendsto_localEnergy_zero {S : ℝ} (hS : 0 < S) {ψ : HPlane → ℂ}
    (hψ : ∀ s ∈ Ioo 0 S, Continuous fun x : Plane => ψ (s, x))
    (htr : ∀ K : Set Plane, IsCompact K →
      Tendsto (fun s : ℝ => eLpNorm (fun x => ψ (s, x)) 2 (volume.restrict K))
        (𝓝[>] 0) (𝓝 0))
    {η : Plane → ℝ} (hηs : Continuous η) (hηc : HasCompactSupport η) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) :
    Tendsto (fun s => ∫ x, η x ^ 2 * ‖ψ (s, x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set K := tsupport η with hK
  have h1 : Tendsto (fun s => ((eLpNorm (fun x => ψ (s, x)) 2 (volume.restrict K)).toReal) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (htr K hηc)
    simpa [Function.comp_def] using this.pow 2
  refine squeeze_zero' (Eventually.of_forall fun s =>
    integral_nonneg fun x => by positivity) ?_ h1
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have hm : MemLp (fun x => ψ (s, x)) 2 (volume.restrict K) :=
    memLp_restrict_of_continuous (hψ s hs) hηc
  rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  have h2 : ((∫ x in K, ‖ψ (s, x)‖ ^ (2 : ℝ≥0∞).toReal) ^ (2 : ℝ≥0∞).toReal⁻¹) ^ 2 =
      ∫ x in K, ‖ψ (s, x)‖ ^ 2 := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => sq_nonneg _)]
    norm_num
  rw [h2]
  have h3 : ∫ x, η x ^ 2 * ‖ψ (s, x)‖ ^ 2 = ∫ x in K, η x ^ 2 * ‖ψ (s, x)‖ ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [this]
  rw [h3]
  have hP : HasCompactSupport (fun x => η x ^ 2) :=
    hηc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hcs : Continuous fun x => ‖ψ (s, x)‖ ^ 2 := (hψ s hs).norm.pow 2
  refine setIntegral_mono
    (((hηs.pow 2).mul hcs).integrable_of_hasCompactSupport hP.mul_right).integrableOn
    (hcs.continuousOn.integrableOn_compact hηc) fun x => ?_
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  exact pow_le_one₀ (hη0 x) (hη1 x)

/-- A differential inequality: if `y ≥ 0`, `y' ≤ k √y` on `(0, S)` and `y(0+) = 0`, then
`√y(s) ≤ k s`. -/
private lemma sqrt_le_of_deriv_le {S k : ℝ} (hk0 : 0 ≤ k) {y : ℝ → ℝ} (hy0 : ∀ s, 0 ≤ y s)
    (hder : ∀ s ∈ Ioo 0 S, ∃ d, HasDerivAt y d s ∧ d ≤ k * Real.sqrt (y s))
    (hinit : Tendsto y (𝓝[>] 0) (𝓝 0)) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    Real.sqrt (y s) ≤ k * s := by
  have hε : ∀ ε > (0 : ℝ), Real.sqrt (y s) ≤ k * s + Real.sqrt ε := by
    intro ε hε
    set q : ℝ → ℝ := fun t => Real.sqrt (y t + ε) - k * t with hq
    have hqd : ∀ t ∈ Ioo 0 S, ∃ d, HasDerivAt q d t ∧ d ≤ 0 := by
      intro t ht
      obtain ⟨d, hd, hdb⟩ := hder t ht
      have hpos : 0 < y t + ε := add_pos_of_nonneg_of_pos (hy0 t) hε
      refine ⟨_, ((hd.add_const ε).sqrt hpos.ne').sub ((hasDerivAt_id t).const_mul k), ?_⟩
      rw [mul_one, sub_nonpos, div_le_iff₀ (by have := Real.sqrt_pos.2 hpos; positivity)]
      refine hdb.trans ?_
      have h1 : Real.sqrt (y t) ≤ Real.sqrt (y t + ε) := Real.sqrt_le_sqrt (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hk0
      have h3 := Real.sqrt_nonneg (y t + ε)
      nlinarith [mul_nonneg hk0 h3]
    have hanti : AntitoneOn q (Ioo 0 S) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 S) (fun t ht => ?_) (fun t ht => ?_)
        fun t ht => ?_
      · obtain ⟨d, hd, -⟩ := hqd t ht
        exact hd.continuousAt.continuousWithinAt
      · rw [interior_Ioo] at ht
        obtain ⟨d, hd, -⟩ := hqd t ht
        exact hd.differentiableAt.differentiableWithinAt
      · rw [interior_Ioo] at ht
        obtain ⟨d, hd, hd0⟩ := hqd t ht
        rw [hd.deriv]
        exact hd0
    have hlim : Tendsto q (𝓝[>] 0) (𝓝 (Real.sqrt (0 + ε) - k * 0)) :=
      ((hinit.add_const ε).sqrt).sub
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul k)
    rw [zero_add, mul_zero, sub_zero] at hlim
    have h1 : q s ≤ Real.sqrt ε := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
      exact hanti ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2.le
    have h2 : Real.sqrt (y s) ≤ Real.sqrt (y s + ε) := Real.sqrt_le_sqrt (by linarith)
    simp only [hq] at h1
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := hε (δ ^ 2) (by positivity)
  rwa [Real.sqrt_sq hδ.le] at this

/-- A continuous function whose energies localised by cut-offs `χ_n`, equal to `1` on `B(0, n + 1)`,
are bounded by `(K / (n + 1))²` vanishes identically. -/
private lemma eq_zero_of_localEnergy_le {χ : ℕ → Plane → ℝ} {f : Plane → ℂ} {K : ℝ}
    (hχs : ∀ n, Continuous (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχ1 : ∀ (n : ℕ) (x : Plane), ‖x‖ ≤ n + 1 → χ n x = 1) (hf : Continuous f)
    (h : ∀ n : ℕ, ∫ x, χ n x ^ 2 * ‖f x‖ ^ 2 ≤ (K * (1 / ((n : ℝ) + 1))) ^ 2) (x₀ : Plane) :
    f x₀ = 0 := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ‖x₀‖ < R := exists_nat_gt _
  set B := closedBall (0 : Plane) R with hB
  have hint : IntegrableOn (fun x => ‖f x‖ ^ 2) B :=
    (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hle : ∀ n : ℕ, R ≤ n → ∫ x in B, ‖f x‖ ^ 2 ≤ (K * (1 / ((n : ℝ) + 1))) ^ 2 := by
    intro n hn
    refine le_trans ?_ (h n)
    have h4 : ∫ x in B, ‖f x‖ ^ 2 = ∫ x in B, χ n x ^ 2 * ‖f x‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      rw [hB, mem_closedBall_zero_iff] at hx
      have : (R : ℝ) ≤ n := by exact_mod_cast hn
      have h5 : χ n x = 1 := hχ1 n x (by linarith)
      simp [h5]
    rw [h4]
    have hP : HasCompactSupport (fun x => χ n x ^ 2) :=
      (hχc n).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    exact setIntegral_le_integral
      ((((hχs n).pow 2).mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
        hP.mul_right) (Eventually.of_forall fun x => by positivity)
  have hzero : ∫ x in B, ‖f x‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => sq_nonneg _)
    have h1 : Tendsto (fun n : ℕ => (K * (1 / ((n : ℝ) + 1))) ^ 2) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
      simpa using h2.pow 2
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop R] with n hn
    exact hle n hn
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg _) hint).1 hzero
  have hae' : (fun x => ‖f x‖ ^ 2) =ᵐ[volume.restrict (ball (0 : Plane) R)] 0 :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae
  have heqOn : EqOn (fun x => ‖f x‖ ^ 2) 0 (ball (0 : Plane) R) :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Plane)) hae' isOpen_ball
      (hf.norm.pow 2).continuousOn continuousOn_const
  have h9 := heqOn (mem_ball_zero_iff.2 hR)
  simp only [Pi.zero_apply] at h9
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h9)

/-- Uniqueness for the covariant heat equation with a given connection in caloric gauge: two
solutions with bounded `‖𝐃φ(s)‖_{L²}` and the same initial data in `L²_loc` agree. -/
theorem eq_of_parOp_eq_zero {S : ℝ} {A : HConn} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hcal : IsCaloric S A) {φ₁ φ₂ : HPlane → ℂ} (h₁ : ContDiffOn ℝ ∞ φ₁ (slab S))
    (h₂ : ContDiffOn ℝ ∞ φ₂ (slab S)) (e₁ : ∀ z ∈ slab S, parOp A φ₁ z = 0)
    (e₂ : ∀ z ∈ slab S, parOp A φ₂ z = 0)
    (b₁ : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => covD A (ex j) φ₁ (s, x)) 2 volume ≤ M)
    (b₂ : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => covD A (ex j) φ₂ (s, x)) 2 volume ≤ M)
    (htr : ∀ K : Set Plane, IsCompact K →
      Tendsto (fun s : ℝ => eLpNorm (fun x => φ₁ (s, x) - φ₂ (s, x)) 2 (volume.restrict K))
        (𝓝[>] 0) (𝓝 0)) : ∀ z ∈ slab S, φ₁ z = φ₂ z := by
  rcases le_or_gt S 0 with hS | hS
  · exact fun z hz => absurd (hz.1.1.trans hz.1.2) (not_lt.2 hS)
  set ψ : HPlane → ℂ := fun z => φ₁ z - φ₂ z with hψ
  have hψs : ContDiffOn ℝ ∞ ψ (slab S) := h₁.sub h₂
  have hψc : ∀ s ∈ Ioo 0 S, Continuous fun x : Plane => ψ (s, x) := fun s hs =>
    (contDiff_slice_slab hψs hs).continuous
  -- Step 1: the difference `ψ` solves the equation, and `𝐃ψ` is bounded in `L²`
  have heq := fderiv_sub_eq_sum_covD hA hcal h₁ h₂ e₁ e₂
  obtain ⟨N, hN0, hN⟩ := exists_bound_covD_sub h₁ h₂ b₁ b₂
  obtain ⟨χ, C, hC, hχ⟩ := exists_spaceCutoff
  set y : ℕ → ℝ → ℝ := fun n s => ∫ x, χ n x ^ 2 * ‖ψ (s, x)‖ ^ 2 with hy
  have hy0 : ∀ n s, 0 ≤ y n s := fun n s => integral_nonneg fun x => by positivity
  set L : ℝ := 8 * C * N with hL
  have hL0 : 0 ≤ L := by positivity
  -- Step 2: the derivative of the localised energy `y n`
  have hder : ∀ n, ∀ s ∈ Ioo 0 S, ∃ d, HasDerivAt (y n) d s ∧
      d ≤ L / (n + 1) * Real.sqrt (y n s) := by
    intro n s hs
    obtain ⟨hχs, hχc, hχ0, -, -, hχd, -⟩ := hχ n
    obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_localEnergy_le (c := C / (n + 1)) hA hψs heq hχs
      hχc hχ0 (by positivity) hχd hs fun j => hN j s hs
    refine ⟨d, hd, hdb.trans (le_of_eq ?_)⟩
    simp only [hy, hL]
    ring
  -- Step 3: the localised energy vanishes initially
  have hinit : ∀ n, Tendsto (y n) (𝓝[>] 0) (𝓝 0) := by
    intro n
    obtain ⟨hχs, hχc, hχ0, hχ1, -, -, -⟩ := hχ n
    exact tendsto_localEnergy_zero hS hψc (fun K hK => by simpa only [hψ] using htr K hK)
      hχs.continuous hχc hχ0 hχ1
  -- Step 4: integrate the differential inequality and let the cut-off grow
  rintro ⟨s, x₀⟩ ⟨hs, -⟩
  have hle : ∀ n : ℕ, y n s ≤ (L * s * (1 / ((n : ℝ) + 1))) ^ 2 := by
    intro n
    have h2 := sqrt_le_of_deriv_le (by positivity) (hy0 n) (hder n) (hinit n) hs
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (hy0 n s)] at h3
    refine h3.trans_eq ?_
    ring
  have h10 : ψ (s, x₀) = 0 :=
    eq_zero_of_localEnergy_le (fun n => (hχ n).1.continuous) (fun n => (hχ n).2.1)
      (fun n => (hχ n).2.2.2.2.1) (hψc s hs) hle x₀
  exact sub_eq_zero.1 h10

end Magnetic
