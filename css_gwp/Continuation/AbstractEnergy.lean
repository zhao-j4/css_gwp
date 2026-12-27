module

public import css_gwp.Continuation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import css_gwp.Continuation.AbstractEnergy.Flux
import css_gwp.Conservation.Transport
import css_gwp.Conservation.Conservation.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import css_gwp.Magnetic.ParabolicBochner

/-!
# Lemma 4.5: the energy estimate for the electromagnetic Schrödinger equation

For `(i𝐃_t + 𝐃^j 𝐃_j + V) u = f` with `V` real,
`d/dt ‖u(t)‖²_{L²} = 2 ∫ Im(ū f) dx`. The proof is `∂_t |u|² = -2 ∂^j Im(ū 𝐃_j u) + 2 Im(ū f)`
and `hasDerivAt_integral_slice_of_flux`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `2 |ū f|` is integrable with `‖·‖_{L¹} ≤ 2 ‖u‖_{L²} ‖f‖_{L²}`, for functions bounded by it. -/
private theorem eLpNorm_one_le_two_mul {w : Plane → ℝ} {u f : Plane → ℂ}
    (hw : AEStronglyMeasurable w volume) (hu : AEStronglyMeasurable u volume)
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖w x‖ ≤ 2 * (‖u x‖ * ‖f x‖)) :
    eLpNorm w 1 volume ≤ 2 * (eLpNorm u 2 volume * eLpNorm f 2 volume) := by
  have h1 := eLpNorm_one_le_of_norm_le_mul (u := w) (f := (2 : ℂ) • u) (g := f) hw
    (hu.const_smul _) hf fun x => by
      rw [Pi.smul_apply, norm_smul, RCLike.norm_ofNat, mul_assoc]
      exact h x
  rw [eLpNorm_const_smul, show ‖(2 : ℂ)‖ₑ = 2 by
    rw [← ofReal_norm, RCLike.norm_ofNat, ENNReal.ofReal_ofNat], mul_assoc] at h1
  exact h1

/-- Lemma 4.5: the energy estimate for the electromagnetic Schrödinger equation
`(i𝐃_t + 𝐃^j 𝐃_j + V) u = f`. The factor `2` is missing in the paper. -/
theorem abstract_energy {T : ℝ} {A : HConn} {V : HPlane → ℝ} {u f : HPlane → ℂ}
    (hA : ContDiffOn ℝ 1 A (slab T)) (hu : ContDiffOn ℝ 2 u (slab T))
    (h : ∀ z ∈ slab T, Complex.I * covD A es u z + covLap A ex u z + ((V z : ℝ) : ℂ) * u z = f z)
    (hu2 : ∀ t ∈ Ioo 0 T, MemLp (fun x : Plane => u (t, x)) 2 volume)
    (hf2 : ∀ t ∈ Ioo 0 T, MemLp (fun x : Plane => f (t, x)) 2 volume)
    (hDu : ∀ t ∈ Ioo 0 T, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ s in 𝓝 t, ∀ j,
      eLpNorm (fun x : Plane => covD A (ex j) u (s, x)) 2 volume ≤ M)
    (huc : ∀ t ∈ Ioo 0 T,
      Tendsto (fun s => eLpNorm (fun x : Plane => u (s, x) - u (t, x)) 2 volume) (𝓝 t) (𝓝 0))
    (hfc : ∀ t ∈ Ioo 0 T,
      Tendsto (fun s => eLpNorm (fun x : Plane => f (s, x) - f (t, x)) 2 volume) (𝓝 t) (𝓝 0)) :
    ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ∫ x : Plane, ‖u (s, x)‖ ^ 2)
        (2 * ∫ x : Plane, (conj (u (t, x)) * f (t, x)).im) t ∧
      |deriv (fun s => ∫ x : Plane, ‖u (s, x)‖ ^ 2) t| ≤
        2 * (eLpNorm (fun x : Plane => u (t, x)) 2 volume).toReal *
          (eLpNorm (fun x : Plane => f (t, x)) 2 volume).toReal := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hz : ∀ z ∈ slab T, slab T ∈ 𝓝 z := fun z hz => hopen.mem_nhds hz
  -- the density, the flux and the source
  set ρ : HPlane → ℝ := fun z => ‖u z‖ ^ 2 with hρ
  set g : Fin 2 → HPlane → ℝ := fun j z => -2 * current A u (ex j) z with hg
  set σ : HPlane → ℝ := fun z => 2 * (conj (u z) * f z).im with hσ
  have hρc : ContDiffOn ℝ 1 ρ (slab T) := (hu.of_le one_le_two).norm_sq ℝ
  have hDc : ∀ j, ContDiffOn ℝ 1 (covD A (ex j) u) (slab T) := fun j z hz' =>
    (contDiffAt_covD (n := 1) (m := 2) (hA.contDiffAt (hz z hz')) (hu.contDiffAt (hz z hz'))
      (by norm_num) (ex j)).contDiffWithinAt
  have hgc : ∀ j, ContDiffOn ℝ 1 (g j) (slab T) := by
    intro j
    have h1 : ContDiffOn ℝ 1 (fun z => conj (u z) * covD A (ex j) u z) (slab T) :=
      (Complex.conjCLE.contDiff.comp_contDiffOn (hu.of_le one_le_two)).mul (hDc j)
    exact contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn h1)
  have heq : ∀ z ∈ slab T, fderiv ℝ ρ z es = (∑ j, fderiv ℝ (g j) z (ex j)) + σ z := by
    intro z hz'
    have hAz : DifferentiableAt ℝ A z :=
      (hA.contDiffAt (hz z hz')).differentiableAt one_ne_zero
    have huz : ContDiffAt ℝ 2 u z := hu.contDiffAt (hz z hz')
    have hud : DifferentiableAt ℝ u z := huz.differentiableAt two_ne_zero
    have h1 : fderiv ℝ ρ z es =
        (conj (covD A es u z) * u z + conj (u z) * covD A es u z).re := by
      rw [← fderiv_re_conj_mul (A := A) hud hud]
      congr 2
      funext y
      rw [hρ]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    have h2 : ∀ j, fderiv ℝ (g j) z (ex j) =
        -2 * (conj (u z) * covD A (ex j) (covD A (ex j) u) z).im := by
      intro j
      rw [hg]
      simp only
      rw [fderiv_const_mul (differentiableAt_current hAz huz _), smul_apply, smul_eq_mul,
        fderiv_current hAz huz]
      congr 1
      rw [Complex.add_im]
      have : (conj (covD A (ex j) u z) * covD A (ex j) u z).im = 0 := by
        rw [mul_comm, Complex.mul_conj]
        exact Complex.ofReal_im _
      rw [this, zero_add]
    have h3 : covD A es u z = -Complex.I * (f z - covLap A ex u z - (V z : ℂ) * u z) := by
      rw [← h z hz']
      linear_combination (covD A es u z) * Complex.I_mul_I
    rw [h1, Finset.sum_congr rfl fun j _ => h2 j, Fin.sum_univ_two, hσ, h3]
    simp only [covLap, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, map_mul, map_neg, map_sub, Complex.conj_I,
      Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_ofReal, Complex.add_im]
    ring
  -- integrability
  have hum : ∀ t ∈ Ioo 0 T, AEStronglyMeasurable (fun x : Plane => u (t, x)) volume :=
    fun t ht => (hu2 t ht).aestronglyMeasurable
  have hfm : ∀ t ∈ Ioo 0 T, AEStronglyMeasurable (fun x : Plane => f (t, x)) volume :=
    fun t ht => (hf2 t ht).aestronglyMeasurable
  have hu2' : ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => u (t, x)) 2 volume ≠ ⊤ :=
    fun t ht => (hu2 t ht).eLpNorm_lt_top.ne
  have hf2' : ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => f (t, x)) 2 volume ≠ ⊤ :=
    fun t ht => (hf2 t ht).eLpNorm_lt_top.ne
  have hσm : ∀ t ∈ Ioo 0 T, AEStronglyMeasurable (fun x : Plane => σ (t, x)) volume :=
    fun t ht => (Complex.continuous_im.comp_aestronglyMeasurable
      ((Complex.continuous_conj.comp_aestronglyMeasurable (hum t ht)).mul (hfm t ht))).const_mul 2
  have hσle : ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => σ (t, x)) 1 volume ≤
      2 * (eLpNorm (fun x : Plane => u (t, x)) 2 volume *
        eLpNorm (fun x : Plane => f (t, x)) 2 volume) := by
    intro t ht
    refine eLpNorm_one_le_two_mul (hσm t ht) (hum t ht) (hfm t ht) fun x => ?_
    rw [hσ]
    simp only
    rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs, ← RCLike.norm_conj (u (t, x)), ← norm_mul]
    gcongr
    exact Complex.abs_im_le_norm _
  have hσi : ∀ t ∈ Ioo 0 T, Integrable (fun x : Plane => σ (t, x)) := fun t ht =>
    memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 <|
      (hσle t ht).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
        (ENNReal.mul_lt_top (hu2' t ht).lt_top (hf2' t ht).lt_top))
  have hρi : ∀ t ∈ Ioo 0 T, Integrable (fun x : Plane => ρ (t, x)) := fun t ht => by
    exact (memLp_two_iff_integrable_sq_norm (hum t ht)).1 (hu2 t ht)
  -- local bounds
  have hbd : ∀ (w : HPlane → ℂ), (∀ t ∈ Ioo 0 T, AEStronglyMeasurable
      (fun x : Plane => w (t, x)) volume) → ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => w (t, x)) 2 volume ≠ ⊤ →
      Tendsto (fun s => eLpNorm (fun x : Plane => w (s, x) - w (t, x)) 2 volume) (𝓝 t) (𝓝 0) →
      ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T ∧ eLpNorm (fun x : Plane => w (s, x)) 2 volume ≤
        eLpNorm (fun x : Plane => w (t, x)) 2 volume + 1 := by
    intro w hwm t ht _ hwc
    filter_upwards [isOpen_Ioo.mem_nhds ht, hwc.eventually (Iic_mem_nhds zero_lt_one)]
      with s hs h1
    refine ⟨hs, ?_⟩
    have h2 : (fun x : Plane => w (s, x)) =
        (fun x : Plane => w (t, x)) + fun x : Plane => w (s, x) - w (t, x) := by
      funext x
      simp
    rw [h2]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl h1)
  have hgL : ∀ t ∈ Ioo 0 T, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ s in 𝓝 t, ∀ j,
      eLpNorm (fun x : Plane => g j (s, x)) 1 volume ≤ M := by
    intro t ht
    obtain ⟨M, hM, hMb⟩ := hDu t ht
    refine ⟨2 * ((eLpNorm (fun x : Plane => u (t, x)) 2 volume + 1) * M),
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top
        (ENNReal.add_ne_top.2 ⟨hu2' t ht, ENNReal.one_ne_top⟩) hM), ?_⟩
    filter_upwards [hMb, hbd u hum t ht (hu2' t ht) (huc t ht)] with s hs hs' j
    have hcD : Continuous fun x : Plane => covD A (ex j) u (s, x) :=
      (hDc j).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun x => ⟨hs'.1, mem_univ x⟩
    have hcg : Continuous fun x : Plane => g j (s, x) :=
      (hgc j).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun x => ⟨hs'.1, mem_univ x⟩
    refine (eLpNorm_one_le_two_mul hcg.aestronglyMeasurable (hum s hs'.1)
      hcD.aestronglyMeasurable fun x => ?_).trans ?_
    · rw [hg]
      simp only [current]
      rw [norm_mul, norm_neg, Real.norm_ofNat, Real.norm_eq_abs,
        ← RCLike.norm_conj (u (s, x)), ← norm_mul]
      gcongr
      exact Complex.abs_im_le_norm _
    · gcongr
      exacts [hs'.2, hs j]
  have hσc : ∀ t ∈ Ioo 0 T,
      Tendsto (fun s => eLpNorm (fun x : Plane => σ (s, x) - σ (t, x)) 1 volume) (𝓝 t) (𝓝 0) := by
    intro t ht
    set F : ℝ≥0∞ := eLpNorm (fun x : Plane => f (t, x)) 2 volume + 1 with hF
    set U : ℝ≥0∞ := eLpNorm (fun x : Plane => u (t, x)) 2 volume with hU
    have hFt : F ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hf2' t ht, ENNReal.one_ne_top⟩
    have hlim : Tendsto (fun s =>
        2 * (eLpNorm (fun x : Plane => u (s, x) - u (t, x)) 2 volume * F) +
        2 * (U * eLpNorm (fun x : Plane => f (s, x) - f (t, x)) 2 volume)) (𝓝 t) (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const (huc t ht) (Or.inr hFt))
        (a := 2) (Or.inr ENNReal.ofNat_ne_top)
      have h2 := ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.const_mul (hfc t ht) (a := U) (Or.inr (hu2' t ht))) (a := 2)
        (Or.inr ENNReal.ofNat_ne_top)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hbd f hfm t ht (hf2' t ht) (hfc t ht)] with s hs
    have hdu := (hum s hs.1).sub (hum t ht)
    have hdf := (hfm s hs.1).sub (hfm t ht)
    set w₁ : Plane → ℝ := fun x => 2 * (conj (u (s, x) - u (t, x)) * f (s, x)).im with hw₁
    set w₂ : Plane → ℝ := fun x => 2 * (conj (u (t, x)) * (f (s, x) - f (t, x))).im with hw₂
    have hsplit : (fun x : Plane => σ (s, x) - σ (t, x)) = w₁ + w₂ := by
      funext x
      simp only [hσ, hw₁, hw₂, Pi.add_apply, map_sub, sub_mul, mul_sub, Complex.sub_im]
      ring
    have hle : ∀ a b : ℂ, ‖2 * (conj a * b).im‖ ≤ 2 * (‖a‖ * ‖b‖) := by
      intro a b
      rw [norm_mul, Real.norm_ofNat, Real.norm_eq_abs, ← RCLike.norm_conj a, ← norm_mul]
      gcongr
      exact Complex.abs_im_le_norm _
    have hm₁ : AEStronglyMeasurable w₁ volume :=
      (Complex.continuous_im.comp_aestronglyMeasurable
        ((Complex.continuous_conj.comp_aestronglyMeasurable hdu).mul (hfm s hs.1))).const_mul 2
    have hm₂ : AEStronglyMeasurable w₂ volume :=
      (Complex.continuous_im.comp_aestronglyMeasurable
        ((Complex.continuous_conj.comp_aestronglyMeasurable (hum t ht)).mul hdf)).const_mul 2
    rw [hsplit]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_one_le_two_mul hm₁ hdu (hfm s hs.1) fun x => hle _ _).trans ?_
      exact mul_le_mul_right (mul_le_mul_right hs.2 _) _
    · exact eLpNorm_one_le_two_mul hm₂ (hum t ht) hdf fun x => hle _ _
  intro t ht
  have hder := hasDerivAt_integral_slice_of_flux hρc hgc heq hρi hgL hσi hσc t ht
  have hval : ∫ x : Plane, σ (t, x) = 2 * ∫ x : Plane, (conj (u (t, x)) * f (t, x)).im :=
    integral_const_mul _ _
  rw [hval] at hder
  refine ⟨hder, ?_⟩
  rw [hder.deriv, ← hval, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have h1 : ∫⁻ x : Plane, ENNReal.ofReal ‖σ (t, x)‖ =
      eLpNorm (fun x : Plane => σ (t, x)) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hσm t ht)]
    simp only [ofReal_norm]
  rw [h1, mul_assoc]
  refine (ENNReal.toReal_mono ?_ (hσle t ht)).trans_eq ?_
  · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.mul_ne_top (hu2' t ht) (hf2' t ht))
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

end Magnetic
