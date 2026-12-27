module

public import css_gwp.Conclusion.Defs
public import css_gwp.Tension.Main.Transfer
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.Slice
import css_gwp.Gauge.Bounds.ConnUniform
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.MagneticDiff.Energy
import css_gwp.Caloric.SmoothExt
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.Energy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 11: the scalar field at a fixed positive heat-time

`‖δφ(t, r)‖_∞` is controlled by the weak distance: `δφ(r)` is small in `L² + L^∞`, and `φ(t, r)`
has a uniform Lipschitz bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

variable {lam T S s t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- An `L^∞` bound of a continuous function holds everywhere. -/
private theorem fixed_eNorm_le {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) {B : ℝ≥0∞} (h : eLpNorm f ⊤ volume ≤ B) (x : Plane) : ‖f x‖ₑ ≤ B := by
  have hae : ∀ᵐ y ∂(volume : Measure Plane), ‖f y‖ₑ ≤ B := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with y hy
    exact hy.trans (by rwa [← eLpNorm_exponent_top hf.aestronglyMeasurable])
  have hcl : IsClosed {y | ‖f y‖ₑ ≤ B} := isClosed_le hf.eNorm continuous_const
  exact hcl.closure_subset_iff.2 Subset.rfl (Measure.dense_of_ae hae x)

private theorem fixed_norm_le {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B) (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal B)
    (x : Plane) : ‖f x‖ ≤ B := by
  have h1 := fixed_eNorm_le hf h x
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h1

public section

/-- A Lipschitz function which is small in `L² + L^∞` is small in `L^∞`. -/
theorem scalar_lipschitz_sup (f : Plane → ℂ) (hf : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x j, ‖fderiv ℝ f x (e j)‖ ≤ L) {ρ : ℝ} (hρ : 0 < ρ) (x : Plane) :
    ‖f x‖ₑ ≤ ENNReal.ofReal (1 + 1 / ρ) * normL2Linf f + ENNReal.ofReal (2 * L * ρ) := by
  have hop : ∀ y, ‖fderiv ℝ f y‖ ≤ 2 * L := by
    intro y
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ j : Fin 2, v j • e j := by
      have := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
      simpa [e, EuclideanSpace.basisFun_apply] using this.symm
    have h1 : fderiv ℝ f y v = ∑ j : Fin 2, v j • fderiv ℝ f y (e j) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [map_smul]
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ j : Fin 2, ‖v j • fderiv ℝ f y (e j)‖ ≤ ‖v‖ * L := by
      intro j
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v j) (hb y j) (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum fun j _ => h2 j).trans_eq ?_
    rw [Fin.sum_univ_two]
    ring
  have hlip : ∀ y ∈ Metric.ball x ρ, ‖f x‖ ≤ ‖f y‖ + 2 * L * ρ := by
    intro y hy
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := 2 * L) (s := univ)
      (fun z _ => hf z) (fun z _ => hop z) convex_univ (mem_univ y) (mem_univ x)
    have h2 : ‖x - y‖ ≤ ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.1 hy).le
    have h3 := norm_le_norm_add_norm_sub' (f x) (f y)
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    linarith
  have key : ∀ g : Plane → ℂ, ‖f x‖ₑ ≤ ENNReal.ofReal (1 + 1 / ρ) *
      (eLpNorm g 2 volume + eLpNorm (fun y => f y - g y) ⊤ volume) +
        ENNReal.ofReal (2 * L * ρ) := by
    intro g
    set a := eLpNorm g 2 volume with ha
    set b := eLpNorm (fun y => f y - g y) ⊤ volume with hb'
    have h1ρ : ENNReal.ofReal (1 + 1 / ρ) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    by_cases hab : a = ⊤ ∨ b = ⊤
    · have : a + b = ⊤ := by
        rcases hab with h | h <;> simp [h]
      rw [this, ENNReal.mul_top h1ρ, top_add]
      exact le_top
    rw [not_or] at hab
    obtain ⟨haT, hbT⟩ := hab
    have hgm : AEStronglyMeasurable g volume := by
      by_contra h
      exact haT (eLpNorm_of_not_aestronglyMeasurable h)
    have hfg : AEStronglyMeasurable (fun y => f y - g y) volume :=
      hf.continuous.aestronglyMeasurable.sub hgm
    set c : ℝ := ‖f x‖ - 2 * L * ρ - b.toReal with hc
    have hfx : ‖f x‖ ≤ a.toReal / ρ + b.toReal + 2 * L * ρ := by
      rcases le_or_gt c 0 with h0 | h0
      · have : 0 ≤ a.toReal / ρ := div_nonneg ENNReal.toReal_nonneg hρ.le
        linarith
      have hae : ∀ᵐ y ∂(volume.restrict (Metric.ball x ρ)), ‖c‖ₑ ≤ ‖g y‖ₑ := by
        have h1 : ∀ᵐ y ∂(volume : Measure Plane), ‖f y - g y‖ₑ ≤ b := by
          filter_upwards [eNorm_ae_le_eLpNormEssSup (fun y => f y - g y) volume] with y hy
          exact hy.trans_eq (eLpNorm_exponent_top hfg).symm
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_ball] with y hy hyb
        have h2 : ‖f y - g y‖ ≤ b.toReal := by
          have := ENNReal.toReal_mono hbT hy
          rwa [toReal_eNorm] at this
        have h3 := hlip y hyb
        have h4 := norm_le_norm_add_norm_sub' (f y) (g y)
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg h0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hc]
        linarith
      have h5 : eLpNorm (fun _ : Plane => c) 2 (volume.restrict (Metric.ball x ρ)) ≤ a := by
        refine (eLpNorm_mono_eNorm_ae aestronglyMeasurable_const hae).trans ?_
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
      have hv : volume (Metric.ball x ρ) = ENNReal.ofReal ρ ^ 2 * ENNReal.ofReal Real.pi := by
        rw [EuclideanSpace.volume_ball_fin_two]
      have h6 : ENNReal.ofReal (c * ρ) ≤ a := by
        refine le_trans ?_ h5
        rw [eLpNorm_const _ (by norm_num) (by
          rw [Ne, Measure.restrict_eq_zero]
          exact (Metric.measure_ball_pos volume x hρ).ne'), Measure.restrict_apply_univ, hv,
          Real.eNorm_of_nonneg h0.le, ENNReal.ofReal_mul h0.le]
        refine mul_le_mul' le_rfl ?_
        have h7 : ENNReal.ofReal ρ = (ENNReal.ofReal ρ ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          rw [← ENNReal.rpow_natCast_mul]
          norm_num
        refine h7.le.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
        refine le_mul_of_one_le_right' ?_
        rw [ENNReal.one_le_ofReal]
        linarith [Real.two_le_pi]
      have h8 : c * ρ ≤ a.toReal := by
        have := ENNReal.toReal_mono haT h6
        rwa [ENNReal.toReal_ofReal (mul_nonneg h0.le hρ.le)] at this
      have h9 : c ≤ a.toReal / ρ := (le_div_iff₀ hρ).2 h8
      linarith
    have h10 : ‖f x‖ ≤ (1 + 1 / ρ) * (a.toReal + b.toReal) + 2 * L * ρ := by
      refine hfx.trans (add_le_add ?_ le_rfl)
      have h11 : 0 ≤ b.toReal / ρ := div_nonneg ENNReal.toReal_nonneg hρ.le
      have h12 : (1 + 1 / ρ) * (a.toReal + b.toReal) =
          a.toReal / ρ + b.toReal + (a.toReal + b.toReal / ρ) := by ring
      rw [h12]
      exact le_add_of_nonneg_right (add_nonneg ENNReal.toReal_nonneg h11)
    have h13 : (0 : ℝ) ≤ 1 + 1 / ρ := by positivity
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal haT, ← ENNReal.ofReal_toReal hbT,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul h13, ← ENNReal.ofReal_add
        (mul_nonneg h13 (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (by positivity)]
    exact ENNReal.ofReal_le_ofReal h10
  unfold normL2Linf
  rw [ENNReal.mul_iInf_of_ne (by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity) ENNReal.ofReal_ne_top, ENNReal.iInf_add]
  exact le_iInf key

/-- At a fixed positive heat-time, the slices of the solutions have uniform Lipschitz bounds. -/
theorem scalar_slice_bounds {lam S r : ℝ} (hlam : 0 < lam) (hS : 0 < S) (hr : r ∈ Ioo 0 S) :
    ∃ L : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig), 0 < T →
    IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    ∀ t ∈ Icc 0 T, Differentiable ℝ (dslice φ t r) ∧
      ∀ x j, ‖fderiv ℝ (dslice φ t r) x (e j)‖ ≤ L * (1 + T) := by
  obtain ⟨Ks, hKs⟩ := scalar_Linfty hlam
  obtain ⟨Kd, hKd⟩ := covD_smoothing 0
  obtain ⟨Ka, hKa⟩ := conn_uniform hlam hS
  set M : ℝ := Ks * (S ^ (-(1 / 2) : ℝ) * (1 + Real.log (S / r) ^ (1 / 2 : ℝ))) with hM
  set D : ℝ := Kd * (2 * S ^ (-(1 / 2) : ℝ)) / r ^ (1 / 2 : ℝ) with hD
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ Real.log (S / r) := Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)
    exact mul_nonneg Ks.coe_nonneg (mul_nonneg (Real.rpow_nonneg hS.le _)
      (add_nonneg zero_le_one (Real.rpow_nonneg h1 _)))
  have hD0 : 0 ≤ D := div_nonneg (mul_nonneg Kd.coe_nonneg
    (mul_nonneg zero_le_two (Real.rpow_nonneg hS.le _))) (Real.rpow_nonneg hr.1.le _)
  refine ⟨(D + Ka * M).toNNReal, fun T A φ X hT h hA hdiv t ht => ?_⟩
  rw [Real.coe_toNNReal _ (add_nonneg hD0 (mul_nonneg Ka.coe_nonneg hM0))]
  have hrS : r ∈ Icc 0 S := Ioo_subset_Icc_self hr
  have hsm : ContDiff ℝ ∞ (dslice φ t r) := h.contDiff_dslice hrS ht
  have hsa : ContDiff ℝ ∞ (A.slice t r) := h.contDiff_connSlice hrS ht
  refine ⟨hsm.differentiable (by simp), fun x j => ?_⟩
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS ht
  have hflow := hext.toFlow
  -- the scalar field
  have hφ : ‖dslice φ t r x‖ ≤ M := by
    refine fixed_norm_le hsm.continuous hM0 ?_ x
    have h1 := hKs (1 / 2) S (X t 0) B ψ r le_rfl hS hext.mem hflow hr
    rw [hg.eLpNorm_eq (Ioo_subset_Ioc_self hr) ⊤] at h1
    refine h1.trans_eq ?_
    rw [hM, ENNReal.ofReal_mul Ks.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  -- the covariant derivative
  have hDφ : ‖covD (A.slice t r) (e j) (dslice φ t r) x‖ ≤ D := by
    have hc : Continuous (covD (A.slice t r) (e j) (dslice φ t r)) :=
      (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ hsa.contDiffOn hsm.contDiffOn e
        [j])).continuous
    refine fixed_norm_le hc hD0 ?_ x
    obtain ⟨-, hF, hDd, -, -⟩ := MemE.bounds le_rfl hlam hS hext.mem
    have h1 := hKd S (X t 0) B ψ ⊤ hS hflow hF le_top
    have h2 := le_self_add.trans h1
    unfold supNorm at h2
    have h3 := (le_iSup₂ (f := fun s (_ : s ∈ Ioo 0 S) =>
      parNorm B (-((⊤ : ℝ≥0∞)⁻¹).toReal) (0 + 1) ⊤ ψ s) r hr).trans h2
    rw [hg.parNorm_eq (Ioo_subset_Ioc_self hr)] at h3
    have he : -((⊤ : ℝ≥0∞)⁻¹).toReal + (((0 + 1 : ℕ)) : ℝ) / 2 = 1 / 2 := by norm_num
    unfold pathNorm at h3
    rw [he] at h3
    have h4 : eLpNorm (covD (A.slice t r) (e j) (dslice φ t r)) ⊤ volume ≤
        planeNorm (A.slice t r) (0 + 1) ⊤ (dslice φ t r) := by
      unfold planeNorm
      exact Finset.single_le_sum (f := fun J : Fin (0 + 1) → Fin 2 =>
        eLpNorm (iterCovD (A.slice t r) e (List.ofFn J) (dslice φ t r)) ⊤ volume)
        (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j)
    have h5 : ∑ i, eLpNorm ((X t 0).Dφ i) 2 volume ≤
        ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
      rw [Fin.sum_univ_two, two_mul,
        ENNReal.ofReal_add (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hS.le _)]
      exact add_le_add (hDd 0) (hDd 1)
    have h6 := (mul_le_mul' le_rfl h4).trans (h3.trans (mul_le_mul' le_rfl h5))
    have h7 : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr.1 _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Kd.coe_nonneg] at h6
    rw [hD, ENNReal.ofReal_div_of_pos h7, ENNReal.le_div_iff_mul_le
      (Or.inl (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact h7))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h6
  -- the potential
  have ha : |A.slice t r x (e j)| ≤ Ka * (1 + T) := by
    have he : (fun y => A.slice t r y (e j)) = A.pot t r j := by
      funext y
      simp [DConn.slice, DConn.pot, DConn.atS, sliceA, dx, ex]
    have hc : Continuous (A.pot t r j) := by
      rw [← he]
      exact (hsa.clm_apply contDiff_const).continuous
    have h1 := hKa T A φ X t r hT h hA hdiv ht hrS
    have h2 : eLpNorm (A.pot t r j) ⊤ volume ≤ ENNReal.ofReal (Ka * (1 + T)) := by
      rw [ENNReal.ofReal_mul Ka.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact ((Finset.single_le_sum (f := fun k => eLpNorm (A.pot t r k) ⊤ volume)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_self_add).trans h1
    have h3 := fixed_norm_le hc (mul_nonneg Ka.coe_nonneg (by linarith)) h2 x
    rw [congrFun he x]
    simpa [Real.norm_eq_abs] using h3
  have hsplit : fderiv ℝ (dslice φ t r) x (e j) = covD (A.slice t r) (e j) (dslice φ t r) x +
      Complex.I * (A.slice t r x (e j) : ℂ) * dslice φ t r x := by
    unfold covD
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := mul_le_mul ha hφ (norm_nonneg _) (mul_nonneg Ka.coe_nonneg (by linarith))
  have h2 : D ≤ D * (1 + T) := le_mul_of_one_le_right hD0 (by linarith)
  have h3 := add_le_add (hDφ.trans h2) h1
  refine h3.trans_eq ?_
  ring

/-- At a fixed positive heat-time, `δφ(r)` is controlled in `L² + L^∞` by the weak distance. -/
theorem scalar_slice_diff {lam S r : ℝ} (hlam : 0 < lam) (hS : 0 < S) (hr : r ∈ Ioo 0 S) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig), 0 < T →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' → IsCaloricTemporal T S A →
    IsCaloricTemporal T S A' → ∀ t ∈ Icc 0 T,
    normL2Linf (fun x => dslice φ t r x - dslice φ' t r x) ≤
      C * distPathE0 2 1 S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
        (dslice φ' t) := by
  set ℓ : ℝ≥0 := (Real.log (S / r) ^ (1 / 2 : ℝ)).toNNReal with hℓ
  refine ⟨1 + ℓ, fun T A A' φ φ' X X' hT h h' hA hA' t ht => ?_⟩
  obtain ⟨B, ψ, hext, -, he⟩ := h.exists_sliceGauge hlam hT hS ht
  obtain ⟨B', ψ', hext', -, he'⟩ := h'.exists_sliceGauge hlam hT hS ht
  have hg := he hA.caloric
  have hg' := he' hA'.caloric
  have hrS : r ∈ Ioc 0 S := Ioo_subset_Ioc_self hr
  have hSS : S ∈ Ioc 0 S := right_mem_Ioc.2 hS
  obtain ⟨T', hT', hf, hf'⟩ := hext.common_flow hext'
  have h1 := phi_diff hT' hf hf' hrS
  have e1 : ∀ s ∈ Ioc 0 S, ∀ x, ψ (s, x) = dslice φ t s x := fun s hs => congrFun (hg.eq_u s hs)
  have e2 : ∀ s ∈ Ioc 0 S, ∀ x, ψ' (s, x) = dslice φ' t s x := fun s hs =>
    congrFun (hg'.eq_u s hs)
  simp only [e1 r hrS, e2 r hrS, e1 S hSS, e2 S hSS] at h1
  refine h1.trans ?_
  set d := distPathE0 2 1 S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hd
  have h2 : eLpNorm (fun x => dslice φ t S x - dslice φ' t S x) ⊤ volume ≤ d := by
    rw [hd]
    unfold distPathE0
    exact le_add_self
  have h3 : scaleNorm (Ioo r S) 2 (parNormDiff B B' 0 2 2 ψ ψ') ≤ d := by
    have h4 : scaleNorm (Ioo r S) 2 (parNormDiff B B' 0 2 2 ψ ψ') ≤
        scaleNorm (Ioo 0 S) 2 (pathNormDiff (A.slice t) (A'.slice t) 0 (1 + 1) 2 (dslice φ t)
          (dslice φ' t)) := by
      refine le_trans (scaleNorm_mono measurableSet_Ioo ?_ fun s hs => le_of_eq
        (hg.parNormDiff_eq hg' ⟨hr.1.trans hs.1, hs.2.le⟩ 0 2 2))
        (scaleNorm_mono_set (Ioo_subset_Ioo_left hr.1.le) 2 _)
      exact (aemeasurable_parNormDiff hf.ym.smooth hf'.ym.smooth
        hf.smooth hf'.smooth _ _ _).mono_set
        (Ioo_subset_Ioo hr.1.le hT'.le)
    refine h4.trans ?_
    rw [hd]
    unfold distPathE0
    refine le_trans ?_ le_self_add
    refine le_trans ?_ le_self_add
    refine le_trans ?_ le_self_add
    refine le_trans ?_ le_self_add
    exact Finset.single_le_sum (f := fun m => scaleNorm (Ioo 0 S) 2 (pathNormDiff (A.slice t)
      (A'.slice t) 0 (m + 1) 2 (dslice φ t) (dslice φ' t))) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by norm_num : 1 < 2 + 2))
  rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  refine add_le_add h2 (mul_le_mul' (le_of_eq ?_) h3)
  rw [hℓ]
  rfl

end

end Magnetic
