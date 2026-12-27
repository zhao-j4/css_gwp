module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Tension.HighDiff.Basic
import css_gwp.Tension.HighDiff.Pointwise
import css_gwp.Tension.HeatTools.DuhamelNorm
import css_gwp.Tension.HeatTools.Source
import css_gwp.Caloric.MagneticPotential
import css_gwp.Caloric.MagneticDiff.Energy
import css_gwp.Caloric.GradientSmoothing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 6: the difference of the higher order term of the Ampère tension field

`HOT_j = (∂_s - Δ)⁻¹(-2 ε_{jk} Im(conj(𝐃^ℓφ) 𝐃_ℓ𝐃^kφ))`. The theorem `core_high_diff` bounds
`s^{1/2}‖δHOT(s)‖₂` in `L^∞_s` and `L²_{ds/s}` by `log^{1/2}(S/s₀) (s₀^{1/2} + dist)`.

For `s' < s/2` the source difference is written as a divergence plus a remainder, and the
derivative is moved onto the heat propagator; for `s' > s/2` one uses Cauchy–Schwarz in `ds/s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

open HighDiffAux

/-- `𝔈`-caloric extensions restrict to shorter intervals of heat-times. -/
private theorem restrictExt {lam S S' : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) (hS' : 0 < S') (hle : S' ≤ S) : IsSmoothExt lam S' X A φ := by
  refine ⟨?_, ?_⟩
  · have h1 := h.mem
    unfold MemE at h1 ⊢
    refine h1.trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_left (by norm_num) hS' hle
  · obtain ⟨T, hT, hf⟩ := h.flow
    exact ⟨T, hle.trans_lt hT, hf⟩

private theorem continuousOn_source {T : ℝ} {A : HConn} {φ : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hφ : ContDiffOn ℝ ∞ φ (slab T)) (j : Fin 2) :
    ContinuousOn (fun w => (highSource A φ j w : ℂ)) (slab T) := by
  have he : (fun w => (highSource A φ j w : ℂ)) =
      fun w => ((-2 * ∑ k, eps j k * (srcP A φ k w).im : ℝ) : ℂ) :=
    funext fun w => by rw [highSource_eq]
  rw [he]
  refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
    (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
      (Complex.continuous_im.comp_continuousOn ?_)))
  unfold srcP
  exact continuousOn_finsetSum _ fun l _ =>
    (Complex.continuous_conj.comp_continuousOn (contDiffOn_d1 hA hφ l).continuousOn).mul
      (contDiffOn_d2 hA hφ l k).continuousOn

/-- The `L¹` bounds of the source of one solution. -/
private theorem source_L1 {T r : ℝ} {A : HConn} {φ : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hr : r ∈ Ioo 0 T)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (h1 : ∀ k, sn r 2 (d1 A φ k) ≤ B)
    (h2 : ∀ l k, sn r 2 (d2 A φ l k) ≤ ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * B) :
    (∀ k, MemLp (fun x : Plane => srcP A φ k (r, x)) 1 volume) ∧
      ∀ j, eLpNorm (fun x : Plane => (highSource A φ j (r, x) : ℂ)) 1 volume ≤
        16 * B ^ 2 * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
  set q := ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) with hq
  have m1 : ∀ l, AEStronglyMeasurable (fun x : Plane => d1 A φ l (r, x)) volume :=
    fun l => aesm_slice hr (contDiffOn_d1 hA hφ l).continuousOn
  have m2 : ∀ l k, AEStronglyMeasurable (fun x : Plane => d2 A φ l k (r, x)) volume :=
    fun l k => aesm_slice hr (contDiffOn_d2 hA hφ l k).continuousOn
  have mt : ∀ l k, AEStronglyMeasurable
      (fun x : Plane => conj (d1 A φ l (r, x)) * d2 A φ l k (r, x)) volume := fun l k =>
    (Complex.continuous_conj.comp_aestronglyMeasurable (m1 l)).mul (m2 l k)
  have he : ∀ k, (fun x : Plane => srcP A φ k (r, x)) =
      ∑ l, fun x : Plane => conj (d1 A φ l (r, x)) * d2 A φ l k (r, x) := by
    intro k
    funext x
    rw [Finset.sum_apply]
    rfl
  have hP : ∀ k, eLpNorm (fun x : Plane => srcP A φ k (r, x)) 1 volume ≤ 2 * (B * (q * B)) := by
    intro k
    rw [he k]
    refine (eLpNorm_sum_le le_rfl).trans ?_
    have h : ∀ l, eLpNorm (fun x : Plane => conj (d1 A φ l (r, x)) * d2 A φ l k (r, x)) 1
        volume ≤ B * (q * B) := by
      intro l
      refine (eLpNorm_mul_le' (Complex.continuous_conj.comp_aestronglyMeasurable (m1 l)) (m2 l k)
        2 2 1).trans ?_
      rw [eLpNorm_conj (m1 l)]
      exact mul_le_mul' (h1 l) (h2 l k)
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (h 0) (h 1)
  have hPm : ∀ k, MemLp (fun x : Plane => srcP A φ k (r, x)) 1 volume := fun k =>
    memLp_of_ne_top one_ne_zero (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.mul_ne_top hB (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB))) (hP k))
  refine ⟨hPm, fun j => ?_⟩
  have hm : AEStronglyMeasurable (fun x : Plane => (highSource A φ j (r, x) : ℂ)) volume :=
    aesm_slice hr (continuousOn_source hA hφ j)
  have hn : AEStronglyMeasurable
      (fun x : Plane => ‖srcP A φ 0 (r, x)‖ + ‖srcP A φ 1 (r, x)‖) volume :=
    (hPm 0).aestronglyMeasurable.norm.add (hPm 1).aestronglyMeasurable.norm
  have hle : eLpNorm (fun x : Plane => (highSource A φ j (r, x) : ℂ)) 1 volume ≤
      ENNReal.ofReal 2 * eLpNorm (fun x : Plane => ‖srcP A φ 0 (r, x)‖ + ‖srcP A φ 1 (r, x)‖) 1
        volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun x => ?_) 1
    have hb : ∀ k, |eps j k * (srcP A φ k (r, x)).im| ≤ ‖srcP A φ k (r, x)‖ := by
      intro k
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_eps_le j k)).trans
        (Complex.abs_im_le_norm _)
    rw [Complex.norm_real, highSource_eq, Real.norm_eq_abs, abs_mul, abs_neg, abs_two,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), Fin.sum_univ_two]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hb 0) (hb 1)))
      zero_le_two
  refine hle.trans ?_
  have hadd := eLpNorm_add_le (μ := (volume : Measure Plane)) (p := 1)
    (f := fun x : Plane => ‖srcP A φ 0 (r, x)‖) (g := fun x : Plane => ‖srcP A φ 1 (r, x)‖) le_rfl
  rw [eLpNorm_norm _ (hPm 0).aestronglyMeasurable,
    eLpNorm_norm _ (hPm 1).aestronglyMeasurable] at hadd
  refine (mul_le_mul_right (hadd.trans (add_le_add (hP 0) (hP 1))) _).trans ?_
  rw [ENNReal.ofReal_ofNat]
  refine le_trans (le_of_eq (by ring : (2 : ℝ≥0∞) * (2 * (B * (q * B)) + 2 * (B * (q * B))) =
    8 * B ^ 2 * q)) ?_
  exact mul_le_mul_left (mul_le_mul_left (by norm_num) _) _

/-- The sources are integrable on `(0, S') × ℝ²`. -/
private theorem source_integrable {S' : ℝ} (hS' : 0 ≤ S') {N : HPlane → ℂ} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (h : ∀ r ∈ Ioo 0 S', eLpNorm (fun x : Plane => N (r, x)) 1 volume ≤
      M * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) :
    ∫⁻ r in Ioo 0 S', eLpNorm (fun x : Plane => N (r, x)) 1 volume < ⊤ := by
  refine (setLIntegral_mono' measurableSet_Ioo h).trans_lt ?_
  rw [lintegral_const_mul' _ _ hM, lintegral_Ioo_rpow_neg hS' (by norm_num)]
  exact ENNReal.mul_lt_top hM.lt_top ENNReal.ofReal_lt_top

/-- The pointwise bound of the Duhamel integral of one source. -/
private theorem duhamel_one_bound {C : ℝ≥0} (hC : ∀ (q : ℝ≥0∞) (S s : ℝ) (N : HPlane → ℂ),
      1 ≤ q → q ≤ 2 → ContinuousOn N (slab S) → s ∈ Ioc 0 S →
      eLpNorm (fun x : Plane => duhamel N (s, x)) 2 volume ≤
        C * ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-((q⁻¹).toReal - 1 / 2))) *
          eLpNorm (fun x : Plane => N (r, x)) q volume)
    {S' s : ℝ} {N : HPlane → ℂ} {M : ℝ≥0∞} (hM : M ≠ ⊤) (hN : ContinuousOn N (slab S'))
    (hs : s ∈ Ioc 0 S') (h : ∀ r ∈ Ioo 0 s, eLpNorm (fun x : Plane => N (r, x)) 1 volume ≤
      M * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) :
    eLpNorm (fun x : Plane => duhamel N (s, x)) 2 volume ≤ C * (M * 8) := by
  refine (hC 1 S' s N le_rfl one_le_two hN hs).trans (mul_le_mul_right ?_ _)
  have he : -(((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2) = -(1 / 2 : ℝ) := by norm_num
  have h1 : ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2))) *
        eLpNorm (fun x : Plane => N (r, x)) 1 volume ≤
      ∫⁻ r in Ioo 0 s, M * ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.2 hr.2.le) _), mul_left_comm]
    exact mul_le_mul_right (h r hr) _
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ hM]
  refine mul_le_mul_right ((lintegral_Ioo_beta_le hs.1 (by norm_num) le_rfl).trans ?_) _
  rw [sub_self, Real.rpow_zero, mul_one, ENNReal.ofReal_ofNat]

/-- The integral of the majorant of the source difference over `(0, s)`. -/
private theorem lintegral_majE_le {S s : ℝ} (hs : s ∈ Ioc 0 S) (hS1 : S ≤ 1) {A A' : HConn}
    {φ φ' : HPlane → ℂ} (hg : AEMeasurable (gq A A' φ φ') (volume.restrict (Ioo 0 S)))
    (hh : AEMeasurable (hq A A' φ φ') (volume.restrict (Ioo 0 S)))
    (hH : AEMeasurable (bigH A A' φ φ') (volume.restrict (Ioo 0 S))) (a : ℝ≥0∞) :
    ∫⁻ r in Ioo 0 s, majE A A' φ φ' a s r ≤
      scaleNorm (Ioo 0 S) 2 (gq A A' φ φ') *
          (1 + scaleNorm (Ioo 0 S) 2 (hq A A' φ φ') +
            scaleNorm (Ioo 0 S) 2 (bigH A A' φ φ')) + 2 * a := by
  have hs0 := hs.1
  have hsub : Ioo 0 s ⊆ Ioo 0 S := Ioo_subset_Ioo le_rfl hs.2
  have hg' := hg.mono_set hsub
  have hh' := hh.mono_set hsub
  set G := scaleNorm (Ioo 0 S) 2 (gq A A' φ φ') with hG
  set w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (√s)⁻¹ * ENNReal.ofReal (√r) with hw
  have hwm : AEMeasurable w (volume.restrict (Ioo 0 s)) := by
    rw [hw]
    fun_prop
  have hw1 : scaleNorm (Ioo 0 s) 2 w ≤ 1 := by
    refine (scaleNorm_const_mul_le (Real.toNNReal (√s)⁻¹) (by fun_prop)).trans ?_
    rw [scaleNorm_two_sqrt hs0.le]
    change ENNReal.ofReal (√s)⁻¹ * ENNReal.ofReal (√s) ≤ 1
    rw [← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (Real.sqrt_pos.2 hs0).ne', ENNReal.ofReal_one]
  have i1 : ∫⁻ r in Ioo 0 s, w r * gq A A' φ φ' r * ENNReal.ofReal r⁻¹ ≤ G := by
    refine (lintegral_mul_le_scaleNorm_two le_rfl hwm hg').trans ?_
    refine (mul_le_mul' hw1 (scaleNorm_mono_set hsub 2 _)).trans_eq (one_mul _)
  have i2 : ∫⁻ r in Ioo 0 s, gq A A' φ φ' r * hq A A' φ φ' r * ENNReal.ofReal r⁻¹ ≤
      G * scaleNorm (Ioo 0 S) 2 (hq A A' φ φ') := lintegral_mul_le_scaleNorm_two hs.2 hg hh
  have i4 : ∫⁻ r in Ioo 0 s, gq A A' φ φ' r * bigH A A' φ φ' r * ENNReal.ofReal r⁻¹ ≤
      G * scaleNorm (Ioo 0 S) 2 (bigH A A' φ φ') := lintegral_mul_le_scaleNorm_two hs.2 hg hH
  have i3 : ∫⁻ r in Ioo 0 s, ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * a ≤ 2 * a := by
    rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioo_rpow_neg hs0.le (by norm_num),
      ← ENNReal.ofReal_ofNat 2]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : s ^ (1 - 1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one hs0.le (hs.2.trans hS1) (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hinv : AEMeasurable (fun r : ℝ => ENNReal.ofReal r⁻¹) (volume.restrict (Ioo 0 s)) := by
    fun_prop
  have m1 : AEMeasurable (fun r => w r * gq A A' φ φ' r * ENNReal.ofReal r⁻¹)
      (volume.restrict (Ioo 0 s)) := (hwm.mul hg').mul hinv
  have m2 : AEMeasurable (fun r => gq A A' φ φ' r * hq A A' φ φ' r * ENNReal.ofReal r⁻¹)
      (volume.restrict (Ioo 0 s)) := (hg'.mul hh').mul hinv
  have m3 : AEMeasurable (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * a)
      (volume.restrict (Ioo 0 s)) := by fun_prop
  have m12 : AEMeasurable (fun r => w r * gq A A' φ φ' r * ENNReal.ofReal r⁻¹ +
      gq A A' φ φ' r * hq A A' φ φ' r * ENNReal.ofReal r⁻¹) (volume.restrict (Ioo 0 s)) :=
    m1.add m2
  have m123 : AEMeasurable (fun r => w r * gq A A' φ φ' r * ENNReal.ofReal r⁻¹ +
      gq A A' φ φ' r * hq A A' φ φ' r * ENNReal.ofReal r⁻¹ +
      ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * a) (volume.restrict (Ioo 0 s)) := m12.add m3
  unfold majE
  rw [lintegral_add_left' m123, lintegral_add_left' m12, lintegral_add_left' m1]
  refine (add_le_add (add_le_add (add_le_add i1 i2) i3) i4).trans_eq ?_
  ring

/-! ### The steps of the bound -/

/-- A solution on `(0, T) × ℝ²` whose covariant derivatives satisfy the bounds of
`slice_bounds` with the constant `B` for the heat-times in `(0, S₁]`, where `S₁ < T`. -/
private structure SrcData (T S1 : ℝ) (B : ℝ≥0∞) (A : HConn) (φ : HPlane → ℂ) : Prop where
  smooth_A : ContDiffOn ℝ ∞ A (slab T)
  smooth_φ : ContDiffOn ℝ ∞ φ (slab T)
  lt : S1 < T
  d1_two : ∀ r ∈ Ioc 0 S1, ∀ k, sn r 2 (d1 A φ k) ≤ B
  d1_four : ∀ r ∈ Ioc 0 S1, ∀ k, sn r 4 (d1 A φ k) ≤ ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B
  d2_two : ∀ r ∈ Ioc 0 S1, ∀ l k,
    sn r 2 (d2 A φ l k) ≤ ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * B
  d1_top : ∀ r ∈ Ioc 0 S1, ∀ k, sn r ⊤ (d1 A φ k) ≠ ⊤
  d2_top : ∀ r ∈ Ioc 0 S1, ∀ l k, sn r ⊤ (d2 A φ l k) ≠ ⊤

/-- The source `-2 ε_{jk} Im(conj(𝐃^ℓφ) 𝐃_ℓ𝐃^kφ)`, as a complex function. -/
private noncomputable def src (A : HConn) (φ : HPlane → ℂ) (j : Fin 2) : HPlane → ℂ :=
  fun w => (highSource A φ j w : ℂ)

/-- `‖δHOT(s)‖_{L²}`, summed over the components. -/
private noncomputable def duhDiff (A A' : HConn) (φ φ' : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∑ j, eLpNorm (fun x : Plane => duhamel (src A φ j) (s, x) - duhamel (src A' φ' j) (s, x))
    2 volume

namespace SrcData

variable {T S1 : ℝ} {B : ℝ≥0∞} {A A' : HConn} {φ φ' : HPlane → ℂ}

private theorem mem_time (d : SrcData T S1 B A φ) {r : ℝ} (hr : r ∈ Ioc 0 S1) : r ∈ Ioo 0 T :=
  ⟨hr.1, hr.2.trans_lt d.lt⟩

private theorem cont (d : SrcData T S1 B A φ) (j : Fin 2) : ContinuousOn (src A φ j) (slab S1) :=
  (continuousOn_source d.smooth_A d.smooth_φ j).mono
    (prod_mono (Ioo_subset_Ioo le_rfl d.lt.le) Subset.rfl)

private theorem l1 (d : SrcData T S1 B A φ) (hB : B ≠ ⊤) {r : ℝ} (hr : r ∈ Ioc 0 S1) :
    (∀ k, MemLp (fun x : Plane => srcP A φ k (r, x)) 1 volume) ∧
      ∀ j, eLpNorm (fun x : Plane => src A φ j (r, x)) 1 volume ≤
        16 * B ^ 2 * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) :=
  source_L1 d.smooth_A d.smooth_φ (d.mem_time hr) hB (d.d1_two r hr) (d.d2_two r hr)

private theorem integrable (d : SrcData T S1 B A φ) (hB : B ≠ ⊤) (hS1 : 0 ≤ S1) (j : Fin 2) :
    ∫⁻ r in Ioo 0 S1, eLpNorm (fun x : Plane => src A φ j (r, x)) 1 volume < ⊤ :=
  source_integrable hS1 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top hB))
    fun _ hr => (d.l1 hB ⟨hr.1, hr.2.le⟩).2 j

/-- The majorant `gq` of the difference of two solutions is finite. -/
private theorem gq_ne_top (d : SrcData T S1 B A φ) (d' : SrcData T S1 B A' φ') (hBt : B ≠ ⊤)
    {r : ℝ} (hr : r ∈ Ioc 0 S1) : gq A A' φ φ' r ≠ ⊤ := by
  have hfin : ∀ (ψ : HPlane → ℂ) (B₀ : HConn),
      (∀ k, sn r 2 (d1 B₀ ψ k) ≤ B) →
      (∀ l k, sn r 2 (d2 B₀ ψ l k) ≤ ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * B) →
      (∀ J : Fin 1 → Fin 2, eLpNorm (fun x : Plane =>
        iterCovD B₀ ex (List.ofFn J) ψ (r, x)) 2 volume ≠ ⊤) ∧
      (∀ J : Fin 2 → Fin 2, eLpNorm (fun x : Plane =>
        iterCovD B₀ ex (List.ofFn J) ψ (r, x)) 2 volume ≠ ⊤) := by
    intro ψ B₀ c1 c2
    refine ⟨fun J => ?_, fun J => ?_⟩
    · have hJ : J = ![J 0] := by
        funext i
        fin_cases i
        rfl
      rw [hJ, ← d1_eq]
      exact ne_top_of_le_ne_top hBt (c1 _)
    · have hJ : J = ![J 0, J 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hJ, ← d2_eq]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) (c2 _ _)
  obtain ⟨e1, e2⟩ := hfin φ A (d.d1_two r hr) (d.d2_two r hr)
  obtain ⟨e1', e2'⟩ := hfin φ' A' (d'.d1_two r hr) (d'.d2_two r hr)
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.2 fun J _ => ?_), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.2 fun J _ => ?_)⟩
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e1 J, e1' J⟩)
      (eLpNorm_sub_le one_le_two)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e2 J, e2' J⟩)
      (eLpNorm_sub_le one_le_two)

end SrcData

/-- Two `𝔈⁰`-caloric extensions have a common longer interval of heat-times with uniform bounds
on their covariant derivatives. -/
private theorem exists_srcData {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
      IsSmoothExt lam S X' A' φ' → ∃ S1 T, S < S1 ∧
        SrcData T S1 (C * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ))) A φ ∧
        SrcData T S1 (C * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ))) A' φ' := by
  obtain ⟨Csl, hsl⟩ := slice_bounds
  refine ⟨Csl, fun X X' A A' φ φ' h h' => ?_⟩
  set Dc : ℝ≥0∞ := ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hDc
  have hDct : Dc ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨-, -, -, hD, -⟩ := h.basic hlam
  obtain ⟨-, -, -, hD', -⟩ := h'.basic hlam
  obtain ⟨Sa, hSa, hha⟩ := h.exists_longer hlam
  obtain ⟨Sb, hSb, hhb⟩ := h'.exists_longer hlam
  set S1 := min Sa Sb with hS1def
  have hSS1 : S < S1 := lt_min hSa hSb
  have hS10 : 0 < S1 := hS.trans hSS1
  have hh := restrictExt hha hS10 (min_le_left _ _)
  have hh' := restrictExt hhb hS10 (min_le_right _ _)
  obtain ⟨T, hST, hf, hf'⟩ := hh.common_flow hh'
  have hA := hf.ym.smooth
  have hA' := hf'.ym.smooth
  have hφ := hf.smooth
  have hφ' := hf'.smooth
  have data : ∀ (Y : FEConfig) (B₀ : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S1 Y B₀ ψ →
      ContDiffOn ℝ ∞ B₀ (slab T) → ContDiffOn ℝ ∞ ψ (slab T) →
      ∑ j, eLpNorm (Y.Dφ j) 2 volume ≤ Dc → SrcData T S1 (Csl * Dc) B₀ ψ := by
    intro Y B₀ ψ hY hB₀ hψ hDY
    have hsb := fun r (hr : r ∈ Ioc 0 S1) => hsl lam S1 Y B₀ ψ r hlam hY hr Dc hDY hDct
    exact ⟨hB₀, hψ, hST, fun r hr => (hsb r hr).1, fun r hr => (hsb r hr).2.1,
      fun r hr => (hsb r hr).2.2.1, fun r hr => (hsb r hr).2.2.2.1,
      fun r hr => (hsb r hr).2.2.2.2⟩
  exact ⟨S1, T, hSS1, data X A φ hh hA hφ hD, data X' A' φ' hh' hA' hφ' hD'⟩

/-- The majorants in heat-time are measurable. -/
private theorem aemeasurable_majorants {T S : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (hST : S < T) :
    AEMeasurable (gq A A' φ φ') (volume.restrict (Ioo 0 S)) ∧
      AEMeasurable (hq A A' φ φ') (volume.restrict (Ioo 0 S)) ∧
      AEMeasurable (bigH A A' φ φ') (volume.restrict (Ioo 0 S)) := by
  have hsubS : Ioo 0 S ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hST.le
  have mA := hA.mono (prod_mono hsubS Subset.rfl)
  have mA' := hA'.mono (prod_mono hsubS Subset.rfl)
  have mφ := hφ.mono (prod_mono hsubS Subset.rfl)
  have mφ' := hφ'.mono (prod_mono hsubS Subset.rfl)
  have hg1 := aemeasurable_parNormDiff (S := S) mA mA' mφ mφ' 0 1 2
  have hg2 := aemeasurable_parNormDiff (S := S) mA mA' mφ mφ' 0 2 2
  have hgm : AEMeasurable (gq A A' φ φ') (volume.restrict (Ioo 0 S)) := hg1.add hg2
  have hhm : AEMeasurable (hq A A' φ φ') (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNorm (S := S) mA mφ _ 2 2).add (aemeasurable_parNorm (S := S) mA' mφ' _ 2 2)
  have hHm : AEMeasurable (bigH A A' φ φ') (volume.restrict (Ioo 0 S)) :=
    ((aemeasurable_parNorm (S := S) mA mφ 0 1 ⊤).add
      (aemeasurable_parNorm (S := S) mA mφ 0 2 ⊤)).add
    ((aemeasurable_parNorm (S := S) mA' mφ' 0 1 ⊤).add
      (aemeasurable_parNorm (S := S) mA' mφ' 0 2 ⊤))
  exact ⟨hgm, hhm, hHm⟩

/-- The bounds in `L²_{ds/s}` of the majorants in heat-time. -/
private theorem exists_majorant_bounds {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) :
    ∃ Ch CH : ℝ≥0∞, Ch ≠ ⊤ ∧ CH ≠ ⊤ ∧
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
      IsSmoothExt lam S X' A' φ' →
      scaleNorm (Ioo 0 S) 2 (gq A A' φ φ') ≤ 2 * distE0 N M S X X' A A' φ φ' ∧
        scaleNorm (Ioo 0 S) 2 (hq A A' φ φ') ≤ Ch ∧
        scaleNorm (Ioo 0 S) 2 (bigH A A' φ φ') ≤ CH := by
  obtain ⟨Cs, hCs⟩ := covD_smoothing 0
  obtain ⟨Ct, hCt⟩ := covD_strichartz (p := ⊤) (by simp)
  set Dc : ℝ≥0∞ := ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hDc
  refine ⟨Cs * Dc + Cs * Dc, Ct * Dc + Cs * Dc + (Ct * Dc + Cs * Dc), by rw [hDc]; finiteness,
    by rw [hDc]; finiteness, fun X X' A A' φ φ' h h' => ?_⟩
  have hGd : scaleNorm (Ioo 0 S) 2 (gq A A' φ φ') ≤ 2 * distE0 N M S X X' A A' φ φ' := by
    obtain ⟨-, -, -, h1, h2⟩ := le_distE0_parts N M S X X' A A' φ φ'
    rw [two_mul]
    exact (scaleNorm_add_le one_le_two _ _).trans (add_le_add h1 h2)
  have hsmooth : ∀ (Y : FEConfig) (B₀ : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Y B₀ ψ →
      scaleNorm (Ioo 0 S) 2 (parNorm B₀ (-(1 / 2)) 2 2 ψ) ≤ Cs * Dc ∧
      scaleNorm (Ioo 0 S) 2 (parNorm B₀ 0 1 ⊤ ψ) ≤ Ct * Dc ∧
      scaleNorm (Ioo 0 S) 2 (parNorm B₀ 0 2 ⊤ ψ) ≤ Cs * Dc := by
    intro Y B₀ ψ hY
    obtain ⟨-, -, hFY, hDY, -⟩ := hY.basic hlam
    have h2 := le_add_self.trans (hCs S Y B₀ ψ 2 hS hY.toFlow hFY le_rfl)
    have h3 := le_add_self.trans (hCs S Y B₀ ψ ⊤ hS hY.toFlow hFY le_top)
    have h4 := hCt S Y B₀ ψ hS hY.toFlow hFY
    rw [show -((2 : ℝ≥0∞)⁻¹).toReal = -(1 / 2 : ℝ) by norm_num] at h2
    rw [show -((⊤ : ℝ≥0∞)⁻¹).toReal = (0 : ℝ) by simp] at h3 h4
    exact ⟨h2.trans (mul_le_mul_right hDY _), h4.trans (mul_le_mul_right hDY _),
      h3.trans (mul_le_mul_right hDY _)⟩
  obtain ⟨s1, s2, s3⟩ := hsmooth X A φ h
  obtain ⟨s1', s2', s3'⟩ := hsmooth X' A' φ' h'
  refine ⟨hGd, (scaleNorm_add_le one_le_two _ _).trans (add_le_add s1 s1'), ?_⟩
  refine (scaleNorm_add_le one_le_two _ _).trans (add_le_add ?_ ?_)
  · exact (scaleNorm_add_le one_le_two _ _).trans (add_le_add s2 s3)
  · exact (scaleNorm_add_le one_le_two _ _).trans (add_le_add s2' s3')

/-- The Duhamel integral of a continuous source is measurable in `x`. -/
private theorem aestronglyMeasurable_duhamel_slice {S1 s : ℝ} {Q : HPlane → ℂ}
    (hQ : ContinuousOn Q (slab S1)) (hs : s ≤ S1) :
    AEStronglyMeasurable (fun x : Plane => duhamel Q (s, x)) volume := by
  classical
  have hQm : StronglyMeasurable ((slab S1).indicator Q) := by
    have h := hQ.measurable_piecewise (continuousOn_const (c := (0 : ℂ)))
      (measurableSet_slab S1)
    rw [show (fun _ : HPlane => (0 : ℂ)) = 0 from rfl, piecewise_eq_indicator] at h
    exact h.stronglyMeasurable
  have hk : Measurable fun p : (Plane × ℝ) × Plane =>
      heatKernel (s - p.1.2) (p.1.1 - p.2) :=
    Heat.measurable_heatKernel_uncurry.comp
      (f := fun p : (Plane × ℝ) × Plane => (s - p.1.2, p.1.1 - p.2)) (by fun_prop)
  have hW : StronglyMeasurable fun q : Plane × ℝ =>
      heat (s - q.2) (fun y => (slab S1).indicator Q (q.2, y)) q.1 :=
    StronglyMeasurable.integral_prod_right' (ν := volume)
      (hk.stronglyMeasurable.smul (hQm.comp_measurable
        (by fun_prop : Measurable fun p : (Plane × ℝ) × Plane => (p.1.2, p.2))))
  have h := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 s)) hW
  refine h.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have he : (fun y => (slab S1).indicator Q (r, y)) = fun y => Q (r, y) :=
    funext fun y => indicator_of_mem (show (r, y) ∈ slab S1 from
      mem_slab.2 ⟨hr.1, hr.2.trans_le hs⟩) _
  simp only [he]

/-- The difference of the two Duhamel integrals, each bounded separately by the `L¹` norms of the
sources. This is used for small heat-times. -/
private theorem duhDiff_le_small {Cq : ℝ≥0} (hCq : ∀ (q : ℝ≥0∞) (S s : ℝ) (N : HPlane → ℂ),
      1 ≤ q → q ≤ 2 → ContinuousOn N (slab S) → s ∈ Ioc 0 S →
      eLpNorm (fun x : Plane => duhamel N (s, x)) 2 volume ≤
        Cq * ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-((q⁻¹).toReal - 1 / 2))) *
          eLpNorm (fun x : Plane => N (r, x)) q volume)
    {T S1 s : ℝ} {B : ℝ≥0∞} {A A' : HConn} {φ φ' : HPlane → ℂ} (d : SrcData T S1 B A φ)
    (d' : SrcData T S1 B A' φ') (hBt : B ≠ ⊤) (hs : s ∈ Ioc 0 S1) :
    duhDiff A A' φ φ' s ≤ 2 * (Cq * (16 * B ^ 2 * 8) + Cq * (16 * B ^ 2 * 8)) := by
  have hsrcM : (16 * B ^ 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hr1 : ∀ r ∈ Ioo 0 s, r ∈ Ioc 0 S1 := fun r hr => ⟨hr.1, hr.2.le.trans hs.2⟩
  have hj : ∀ j, eLpNorm (fun x : Plane => duhamel (src A φ j) (s, x) -
      duhamel (src A' φ' j) (s, x)) 2 volume ≤
        Cq * (16 * B ^ 2 * 8) + Cq * (16 * B ^ 2 * 8) := by
    intro j
    have hm : ∀ {Q : HPlane → ℂ}, ContinuousOn Q (slab S1) →
        AEStronglyMeasurable (fun x : Plane => duhamel Q (s, x)) volume := fun hQ =>
      aestronglyMeasurable_duhamel_slice hQ hs.2
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · exact duhamel_one_bound hCq hsrcM (d.cont j) hs fun r hr => (d.l1 hBt (hr1 r hr)).2 j
    · exact duhamel_one_bound hCq hsrcM (d'.cont j) hs fun r hr => (d'.l1 hBt (hr1 r hr)).2 j
  rw [duhDiff, two_mul]
  simp only [Fin.sum_univ_two]
  exact add_le_add (hj 0) (hj 1)

/-- The difference of the two Duhamel integrals, from the decomposition of the difference of the
sources. This gives the bound by the distance. -/
private theorem exists_duhDiff_le : ∃ Cf Cn : ℝ≥0,
    ∀ (T S S1 s : ℝ) (B a : ℝ≥0∞) (A A' : HConn) (φ φ' : HPlane → ℂ),
      SrcData T S1 B A φ → SrcData T S1 B A' φ' → B ≠ ⊤ → a ≠ ⊤ → s ∈ Ioc 0 S → S < S1 →
      S ≤ 1 → (∀ r ∈ Ioc 0 S, ∀ l, snA r A A' l ≤ a) →
      duhDiff A A' φ φ' s ≤ 2 * (ENNReal.ofReal (√s)⁻¹ *
        ((64 * Cf * (B + 1 + B ^ 2) + 64 * Cn) *
          (scaleNorm (Ioo 0 S) 2 (gq A A' φ φ') *
            (1 + scaleNorm (Ioo 0 S) 2 (hq A A' φ φ') +
              scaleNorm (Ioo 0 S) 2 (bigH A A' φ φ')) + 2 * a))) := by
  obtain ⟨Cf, Cn, hsrc⟩ := source_diff_slice
  refine ⟨Cf, Cn, fun T S S1 s B a A A' φ φ' d d' hBt hat hs hSS1 hS1 hδa => ?_⟩
  set K : ℝ≥0∞ := 64 * Cf * (B + 1 + B ^ 2) + 64 * Cn with hK
  have hKt : K ≠ ⊤ := by
    rw [hK]
    finiteness
  have hsrcM : (16 * B ^ 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hsS1 : s ∈ Ioo 0 S1 := ⟨hs.1, hs.2.trans_lt hSS1⟩
  have hS10 : 0 < S1 := hsS1.1.trans hsS1.2
  obtain ⟨hgm, hhm, hHm⟩ := aemeasurable_majorants d.smooth_A d'.smooth_A d.smooth_φ d'.smooth_φ
    (hSS1.trans d.lt)
  set Y : ℝ≥0∞ := scaleNorm (Ioo 0 S) 2 (gq A A' φ φ') *
    (1 + scaleNorm (Ioo 0 S) 2 (hq A A' φ φ') +
      scaleNorm (Ioo 0 S) 2 (bigH A A' φ φ')) + 2 * a with hY
  have hj : ∀ j, eLpNorm (fun x : Plane => duhamel (src A φ j) (s, x) -
      duhamel (src A' φ' j) (s, x)) 2 volume ≤ ENNReal.ofReal (√s)⁻¹ * (K * Y) := by
    intro j
    have hsub : (fun x : Plane => duhamel (src A φ j) (s, x) - duhamel (src A' φ' j) (s, x)) =
        fun x => duhamel (fun w => src A φ j w - src A' φ' j w) (s, x) := by
      funext x
      exact (duhamel_sub_of_integrable (d.cont j) (d'.cont j) (d.integrable hBt hS10.le j)
        (d'.integrable hBt hS10.le j) (show (s, x) ∈ slab S1 from mem_slab.2 hsS1)).symm
    rw [hsub]
    refine (eLpNorm_duhamel_le_lintegral_heat (N := fun w => src A φ j w - src A' φ' j w) hsS1
      ((d.cont j).sub (d'.cont j))
      (fun r => ENNReal.ofReal (√s)⁻¹ * (K * majE A A' φ φ' a s r)) fun r hr => ?_).trans ?_
    · have hrS : r ∈ Ioc 0 S := ⟨hr.1, hr.2.le.trans hs.2⟩
      have hr1 : r ∈ Ioc 0 S1 := ⟨hr.1, hrS.2.trans hSS1.le⟩
      have hd2 : ∀ (B₀ : HConn) (ψ : HPlane → ℂ), SrcData T S1 B B₀ ψ →
          ∀ l k, sn r 2 (d2 B₀ ψ l k) ≠ ⊤ := fun B₀ ψ c l k =>
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) (c.d2_two r hr1 l k)
      exact hsrc T s r A A' φ φ' B a j d.smooth_A d'.smooth_A d.smooth_φ d'.smooth_φ
        (d.mem_time hr1) hr hBt hat (d.d1_two r hr1) (d'.d1_two r hr1) (d.d1_four r hr1)
        (d'.d1_four r hr1) (hd2 A φ d) (hd2 A' φ' d') (d'.d1_top r hr1) (d.d2_top r hr1)
        (hδa r hrS) (d.gq_ne_top d' hBt hr1) (d.l1 hBt hr1).1 (d'.l1 hBt hr1).1
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hKt]
      exact mul_le_mul_right (mul_le_mul_right (lintegral_majE_le hs hS1 hgm hhm hHm a) _) _
  rw [duhDiff, two_mul]
  simp only [Fin.sum_univ_two]
  exact add_le_add (hj 0) (hj 1)

/-- `log^{1/2}(S/s₀) ≥ 1` when `s₀ < S / 1000`. -/
private theorem one_le_sqrt_log {S s₀ : ℝ} (hS : 0 < S) (hs₀ : 0 < s₀) (hsS : s₀ < S / 1000) :
    1 ≤ ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow ?_ (by norm_num))
  have h1 : (1000 : ℝ) ≤ S / s₀ := by
    rw [le_div_iff₀ hs₀]
    linarith
  rw [Real.le_log_iff_exp_le (div_pos hS hs₀)]
  exact ((le_of_lt Real.exp_one_lt_d9).trans (by norm_num)).trans h1

/-- From `F ≤ M₁ d` everywhere and `F ≤ M₂ √s` for small heat-times to the bound in
`L^∞_s ∩ L²_{ds/s}`. -/
private theorem supNorm_add_scaleNorm_le {S s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀S : s₀ ≤ S)
    {F : ℝ → ℝ≥0∞} (hFm : AEMeasurable F (volume.restrict (Ioo 0 S))) {M1 M2 d L : ℝ≥0∞}
    (hM2t : M2 ≠ ⊤) (hL1 : 1 ≤ L) (hL : L = ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)))
    (hpt : ∀ s ∈ Ioc 0 S, F s ≤ M1 * d)
    (hsmall : ∀ s ∈ Ioo 0 s₀, F s ≤ ENNReal.ofReal (M2.toReal * √s)) :
    supNorm (Ioc 0 S) F + scaleNorm (Ioo 0 S) 2 F ≤
      (2 * M1 + M2) * (L * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + d)) := by
  set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  have hsup : supNorm (Ioc 0 S) F ≤ M1 * d := supNorm_le hpt
  have hsc := scaleNorm_two_le_split (s₀ := s₀) (S := S) (a := M2.toReal) hs₀ hs₀S
    ENNReal.toReal_nonneg hFm (B := M1 * d) hsmall
    fun s hs => hpt s ⟨hs₀.trans_le hs.1, hs.2.le⟩
  rw [ENNReal.ofReal_toReal hM2t, Real.sqrt_eq_rpow, ← hL] at hsc
  refine (add_le_add hsup hsc).trans ?_
  have e1 : M1 * d ≤ M1 * (L * (z + d)) :=
    mul_le_mul_right (le_add_self.trans (le_mul_of_one_le_left' hL1)) _
  have e2 : M2 * z ≤ M2 * (L * (z + d)) :=
    mul_le_mul_right (le_self_add.trans (le_mul_of_one_le_left' hL1)) _
  have e3 : M1 * d * L ≤ M1 * (L * (z + d)) := by
    rw [mul_assoc, mul_comm d]
    exact mul_le_mul_right (mul_le_mul_right le_add_self _) _
  calc M1 * d + (M2 * z + M1 * d * L)
      ≤ M1 * (L * (z + d)) + (M2 * (L * (z + d)) + M1 * (L * (z + d))) :=
        add_le_add e1 (add_le_add e2 e3)
    _ = (2 * M1 + M2) * (L * (z + d)) := by ring

/-! ### The bound -/

public section

/-- The difference of the higher order term `HOT` of the Ampère tension field:
`‖s^{1/2} δHOT‖_{(L^∞_s ∩ L²_{ds/s}) L²} ≲ log^{1/2}(S/s₀) (s₀^{1/2} + dist_{𝓔⁰})`. This is the
bound for `δHOT` in Section 6 of the paper. -/
theorem core_high_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (s₀ : ℝ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' → 0 < s₀ → s₀ < S / 1000 →
    supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (highSource A φ j w : ℂ)) (s, x) -
          duhamel (fun w => (highSource A' φ' j w : ℂ)) (s, x)) 2 volume) +
      scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (highSource A φ j w : ℂ)) (s, x) -
          duhamel (fun w => (highSource A' φ' j w : ℂ)) (s, x)) 2 volume) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨Csl, hdata⟩ := exists_srcData hlam hS
  obtain ⟨Cf, Cn, hlarge⟩ := exists_duhDiff_le
  obtain ⟨Ca, hCa⟩ := conn_diff_L4 (S := S) hlam N M
  obtain ⟨Cq, hCq⟩ := eLpNorm_duhamel_le
  obtain ⟨hN, HN, hhNt, hHNt, hmaj⟩ := exists_majorant_bounds hlam hS N M
  set B : ℝ≥0∞ := Csl * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  set K : ℝ≥0∞ := 64 * Cf * (B + 1 + B ^ 2) + 64 * Cn with hK
  -- the constant of the pointwise bound, and of the bound for small heat-times
  set M1 : ℝ≥0∞ := 2 * (K * (2 * (1 + hN + HN) + 2 * Ca)) with hM1
  have hM1t : M1 ≠ ⊤ := by
    rw [hM1, hK]
    finiteness
  set M2 : ℝ≥0∞ := 2 * (Cq * (16 * B ^ 2 * 8) + Cq * (16 * B ^ 2 * 8)) with hM2
  have hM2t : M2 ≠ ⊤ := by
    rw [hM2]
    finiteness
  set Ktot : ℝ≥0∞ := 2 * M1 + M2 with hKtot
  have hKtott : Ktot ≠ ⊤ := by
    rw [hKtot]
    finiteness
  refine ⟨max Ktot.toNNReal 1, fun X X' A A' φ φ' s₀ h h' hs₀ hsS => ?_⟩
  set d := distE0 N M S X X' A A' φ φ' with hd
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  have hs₀S : s₀ ≤ S := by linarith
  have hL1 : 1 ≤ L := one_le_sqrt_log hS hs₀ hsS
  have hCK : Ktot ≤ (max Ktot.toNNReal 1 : ℝ≥0) := by
    rw [ENNReal.coe_max, ENNReal.coe_toNNReal hKtott]
    exact le_max_left _ _
  by_cases hdt : d = ⊤
  · have h1 : ((max Ktot.toNNReal 1 : ℝ≥0) : ℝ≥0∞) * L ≠ 0 := by
      refine mul_ne_zero (ne_of_gt ?_) (zero_lt_one.trans_le hL1).ne'
      exact_mod_cast zero_lt_one.trans_le (le_max_right Ktot.toNNReal 1)
    rw [hdt, add_top, ENNReal.mul_top h1]
    exact le_top
  have hS1 : S ≤ 1 := (h.basic hlam).2.1.le
  obtain ⟨S1, T, hSS1, dat, dat'⟩ := hdata X X' A A' φ φ' h h'
  -- Step 1: the connection difference
  set a : ℝ≥0∞ := Ca * d with ha
  have hat : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hdt
  have hδa : ∀ r ∈ Ioc 0 S, ∀ l, snA r A A' l ≤ a := by
    intro r hr l
    refine le_trans ?_ (le_add_self.trans (hCa X X' A A' φ φ' h h'))
    refine le_trans ?_ (le_supNorm (I := Ioc 0 S) hr)
    exact Finset.single_le_sum (f := fun l => snA r A A' l) (fun _ _ => zero_le)
      (Finset.mem_univ l)
  set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * duhDiff A A' φ φ' s
    with hF_def
  change supNorm (Ioc 0 S) F + scaleNorm (Ioo 0 S) 2 F ≤ _
  -- Step 2: the pointwise bound in terms of the distance
  have hpt : ∀ s ∈ Ioc 0 S, F s ≤ M1 * d := by
    intro s hs
    obtain ⟨hGd, hhd, hHd⟩ := hmaj X X' A A' φ φ' h h'
    have h2 : duhDiff A A' φ φ' s ≤
        2 * (ENNReal.ofReal (√s)⁻¹ * (K * (d * (2 * (1 + hN + HN) + 2 * Ca)))) := by
      refine (hlarge T S S1 s B a A A' φ φ' dat dat' hBt hat hs hSS1 hS1 hδa).trans ?_
      refine mul_le_mul_right (mul_le_mul_right (mul_le_mul_right ?_ _) _) _
      refine (add_le_add (mul_le_mul' hGd (add_le_add (add_le_add le_rfl hhd) hHd))
        le_rfl).trans_eq ?_
      rw [ha]
      ring
    have h1 : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ENNReal.ofReal (√s)⁻¹ = 1 := by
      rw [← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        mul_inv_cancel₀ (Real.sqrt_pos.2 hs.1).ne', ENNReal.ofReal_one]
    refine (mul_le_mul_right h2 _).trans_eq ?_
    calc _ = (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ENNReal.ofReal (√s)⁻¹) *
          (2 * (K * (d * (2 * (1 + hN + HN) + 2 * Ca)))) := by ring
      _ = M1 * d := by rw [h1, hM1]; ring
  -- Step 3: small heat-times
  have hsmall : ∀ s ∈ Ioo 0 s₀, F s ≤ ENNReal.ofReal (M2.toReal * √s) := by
    intro s hs
    have h2 : duhDiff A A' φ φ' s ≤ M2 :=
      duhDiff_le_small hCq dat dat' hBt ⟨hs.1, (hs.2.le.trans hs₀S).trans hSS1.le⟩
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM2t, mul_comm M2]
    rw [hF_def]
    simp only [← Real.sqrt_eq_rpow]
    exact mul_le_mul_right h2 _
  have hFm : AEMeasurable F (volume.restrict (Ioo 0 S)) := by
    have hsub1 : Ioo 0 S ⊆ Ioo 0 S1 := Ioo_subset_Ioo le_rfl hSS1.le
    refine (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (1 / 2 : ℝ))).aemeasurable.mul
      (Finset.aemeasurable_fun_sum _ fun j _ => ?_)
    exact (aemeasurable_eLpNorm_duhamel_sub (dat.cont j) (dat'.cont j)).mono_set hsub1
  -- Step 4: conclusion
  refine (supNorm_add_scaleNorm_le hs₀ hs₀S hFm hM2t hL1 hL hpt hsmall).trans ?_
  rw [← hKtot, mul_assoc]
  exact mul_le_mul_left hCK _

end

end Magnetic
