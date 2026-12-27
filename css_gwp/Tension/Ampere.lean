module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Tension.Ampere.Basic
import css_gwp.Tension.HeatTools.Source
import css_gwp.Tension.HeatTools.Uniqueness
import css_gwp.Tension.HeatTools.DuhamelNorm
import css_gwp.Caloric.FrequencyEnvelope
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Tension.Main.Sources

/-!
# Section 6: the Ampère tension field at a fixed time

The representation `Amp = HOT + LOT` and the bound (6.4) by the frequency envelope.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

variable {lam S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}

/-- The Beta type bound `∫₀^s (s-r)^{-1/2} r^{-β} dr ≤ (2/(1-β) + 4) s^{1/2-β}`. -/
private lemma lintegral_beta_half_le {s β : ℝ} (hs : 0 < s) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (r ^ (-β)) ≤
      ENNReal.ofReal ((2 / (1 - β) + 4) * s ^ (1 / 2 - β)) := by
  set c₁ : ℝ := (s / 2) ^ (-(1 / 2) : ℝ) with hc₁
  set c₂ : ℝ := (s / 2) ^ (-β) with hc₂
  have h1 : ∀ r ∈ Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (r ^ (-β)) ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (r ^ (-β)) +
        ENNReal.ofReal c₂ * ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hsr : 0 < s - r := sub_pos.2 hr.2
    rcases le_total r (s / 2) with h | h
    · refine le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    · rw [mul_comm]
      refine le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
  have h3 : ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) =
      ∫⁻ r in Ioo 0 s, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
      s).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft s).measurableEmbedding
      (fun r => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) (Ioo 0 s)
    rwa [show (fun x : ℝ => s - x) ⁻¹' Ioo 0 s = Ioo 0 s by
      rw [preimage_const_sub_Ioo, sub_self, sub_zero]] at this
  refine (setLIntegral_mono' measurableSet_Ioo h1).trans ?_
  have hb1 : 0 < 1 - β := sub_pos.2 hβ
  have hc10 : 0 ≤ c₁ := by positivity
  have hc20 : 0 ≤ c₂ := by positivity
  have hA : 0 ≤ s ^ (1 - β) / (1 - β) := div_nonneg (by positivity) hb1.le
  have hB : 0 ≤ s ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2) := div_nonneg (by positivity) (by norm_num)
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), h3, lintegral_Ioo_rpow_neg hs.le hβ,
    lintegral_Ioo_rpow_neg hs.le (by norm_num), ← ENNReal.ofReal_mul hc10,
    ← ENNReal.ofReal_mul hc20, ← ENNReal.ofReal_add (mul_nonneg hc10 hA) (mul_nonneg hc20 hB)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htwo : ∀ b : ℝ, 0 ≤ b → (s / 2) ^ (-b) = 2 ^ b * s ^ (-b) := by
    intro b _
    rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have e1 : s ^ (-(1 / 2) : ℝ) * s ^ (1 - β) = s ^ (1 / 2 - β) := by
    rw [← Real.rpow_add hs]; ring_nf
  have e2 : s ^ (-β) * s ^ (1 - 1 / 2 : ℝ) = s ^ (1 / 2 - β) := by
    rw [← Real.rpow_add hs]; ring_nf
  have t1 : c₁ * (s ^ (1 - β) / (1 - β)) ≤ 2 / (1 - β) * s ^ (1 / 2 - β) := by
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two
        (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    have h4 : c₁ * (s ^ (1 - β) / (1 - β)) =
        2 ^ (1 / 2 : ℝ) / (1 - β) * s ^ (1 / 2 - β) := by
      rw [hc₁, htwo _ (by norm_num), ← e1]
      ring
    rw [h4]
    gcongr
  have t2 : c₂ * (s ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2)) ≤ 4 * s ^ (1 / 2 - β) := by
    have h2 : (2 : ℝ) ^ β ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two hβ.le
    have h4 : c₂ * (s ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2)) = 2 ^ β * 2 * s ^ (1 / 2 - β) := by
      rw [hc₂, htwo _ hβ0, ← e2]
      ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- If `r^a u ≤ M` with `r > 0` then `u ≤ r^{-a} M`. -/
private lemma le_rpow_neg_mul_of_le {r a : ℝ} (hr : 0 < r) {u M : ℝ≥0∞}
    (h : ENNReal.ofReal (r ^ a) * u ≤ M) : u ≤ ENNReal.ofReal (r ^ (-a)) * M := by
  have h1 : ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (r ^ a) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  calc u = ENNReal.ofReal (r ^ (-a)) * (ENNReal.ofReal (r ^ a) * u) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := mul_le_mul_right h _

/-- The bounds for the two sources at a heat-time `r ∈ (0, S)`. -/
private lemma source_bounds {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ), 0 < S → IsSmoothExt lam S X A φ → ∀ r ∈ Ioo 0 S, ∀ j,
    (∀ Y : ℝ≥0∞, ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * (∑ J : Fin 2 → Fin 2,
        eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) 2 volume) ≤ Y →
      eLpNorm (fun x : Plane => (highSource A φ j (r, x) : ℂ)) 1 volume ≤
        C * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
          ((∑ j, eLpNorm (X.Dφ j) 2 volume) * Y)) ∧
    eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume ≤
      C * ENNReal.ofReal (r ^ (-(1 / 6) : ℝ)) * (ENNReal.ofReal (S ^ (-(1 / 3) : ℝ)) *
        eLpNorm X.F 2 volume * ∑ j, eLpNorm (X.Dφ j) 2 volume) := by
  obtain ⟨CD, hCD⟩ := covD_slice_le 2 le_rfl
  obtain ⟨Cm, hCm⟩ := scalar_weighted_Linfty (lam := lam) (γ := 1 / 6) hlam (by norm_num)
  refine ⟨16 * CD + 16 * Cm * CD, fun S X A φ hS h r hr j => ?_⟩
  obtain ⟨-, -, hF, -, -⟩ := h.basic hlam
  have hf := h.toFlow
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDa : ∑ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 2 volume ≤
      2 * (CD * D) := by
    have h1 : ∀ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 2 volume ≤ CD * D := by
      intro l
      have h3 := hCD S X A φ hS hf hF r hr l
      rwa [show (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = 0 by simp, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul] at h3
    refine (Finset.sum_le_sum fun l _ => h1 l).trans_eq ?_
    simp
  refine ⟨fun Y hY => ?_, ?_⟩
  · have hH := le_rpow_neg_mul_of_le hr.1 hY
    refine (eLpNorm_highSource_le hf.ym.smooth hf.smooth hr j).trans ?_
    refine (mul_le_mul_right (mul_le_mul' hDa hH) _).trans ?_
    calc 8 * (2 * (CD * D) * (ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * Y))
        = (16 * CD : ℝ≥0) * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (D * Y) := by
          push_cast; ring
      _ ≤ _ := by
          gcongr
          exact le_self_add
  · have hm : eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume ≤
        ENNReal.ofReal (r ^ (-(1 / 6) : ℝ)) * (Cm * ENNReal.ofReal (S ^ (-(1 / 3) : ℝ))) := by
      refine le_rpow_neg_mul_of_le hr.1 ?_
      have h1 := hCm (1 / 2) S X A φ le_rfl hS h.mem hf
      rw [show (1 / 6 - 1 / 2 : ℝ) = -(1 / 3) by norm_num] at h1
      exact le_trans (le_supNorm (g := fun s => ENNReal.ofReal (s ^ (1 / 6 : ℝ)) *
        eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume) hr) h1
    have hFr := eLpNorm_magField_slice_le h hr
    refine (eLpNorm_lowSource_le hf.ym.smooth hf.smooth hr j).trans ?_
    refine (mul_le_mul_right (mul_le_mul' (mul_le_mul' hm hFr) hDa) _).trans ?_
    calc 8 * (ENNReal.ofReal (r ^ (-(1 / 6) : ℝ)) * (Cm * ENNReal.ofReal (S ^ (-(1 / 3) : ℝ))) *
          eLpNorm X.F 2 volume * (2 * (CD * D)))
        = (16 * Cm * CD : ℝ≥0) * ENNReal.ofReal (r ^ (-(1 / 6) : ℝ)) *
            (ENNReal.ofReal (S ^ (-(1 / 3) : ℝ)) * eLpNorm X.F 2 volume * D) := by
          push_cast; ring
      _ ≤ _ := by
          gcongr
          exact le_add_self

/-- `r^{-β}` is integrable on `(0, S)` for `β < 1`. -/
private lemma lintegral_rpow_neg_ne_top {S β : ℝ} (hS : 0 < S) (hβ : β < 1) :
    ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-β)) ≠ ⊤ := by
  rw [lintegral_Ioo_rpow_neg hS.le hβ]
  exact ENNReal.ofReal_ne_top

/-- The sources of the heat equation for `Amp_j` are integrable on `(0, S) × ℝ²`. -/
private lemma source_integrable (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ)
    (j : Fin 2) :
    ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => (highSource A φ j (r, x) : ℂ)) 1 volume < ⊤ ∧
      ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume < ⊤ :=
  h.source_lintegral_lt_top hlam j

/-- `r ↦ ‖N(r)‖_{L¹}` is measurable on `(0, S)` for a source continuous on the slab. -/
private lemma aemeasurable_eLpNorm_one_slice {N : HPlane → ℂ} (hN : ContinuousOn N (slab S)) :
    AEMeasurable (fun r => eLpNorm (fun x : Plane => N (r, x)) 1 volume)
      (volume.restrict (Ioo 0 S)) := by
  have h1 : (volume : Measure HPlane).restrict (slab S) =
      (volume.restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod, slab, ← Measure.prod_restrict, Measure.restrict_univ]
  have h2 := (hN.aestronglyMeasurable (μ := volume) (isOpen_slab S).measurableSet).eNorm
  rw [h1] at h2
  refine (h2.lintegral_prod_right').congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (eLpNorm_one_eq_lintegral_eNorm
    (continuous_slice_of_continuousOn_slab hN hr).aestronglyMeasurable).symm

/-- **`Amp = HOT + LOT`** (`eq:amp-heat-1`, `eq:amp-heat-2`) at a fixed time: the Ampère tension
field is the sum of the Duhamel integrals of the higher and the lower order sources. -/
theorem IsTensionSlice.amp_eq {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} {E : Fin 2 → HPlane → ℝ} {Ψ : HPlane → ℂ} (h : IsTensionSlice lam S X A φ E Ψ)
    (j : Fin 2) {z : HPlane} (hz : z ∈ slab S) :
    (ampField A φ E j z : ℂ) = duhamel (fun w => (highSource A φ j w : ℂ)) z +
      duhamel (fun w => (lowSource A φ j w : ℂ)) z := by
  have hf := h.ext.toFlow
  have hA := hf.ym.smooth
  have hφ := hf.smooth
  have hu : ContDiffOn ℝ ∞ (ampField A φ E j) (slab S) :=
    (h.smooth_E j).add (contDiffOn_ampRest hA hφ j)
  have hHc : ContDiffOn ℝ ∞ (fun w => (highSource A φ j w : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_highSource hA hφ j)
  have hLc : ContDiffOn ℝ ∞ (fun w => (lowSource A φ j w : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_lowSource hA hφ j)
  obtain ⟨hHi, hLi⟩ := source_integrable hlam h.ext j
  have hLi' : ∫⁻ r in Ioo 0 S,
      eLpNorm (fun x : Plane => -(lowSource A φ j (r, x) : ℂ)) 1 volume < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun r => ?_) hLi
    exact eLpNorm_neg (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume
  have hsum : ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane =>
      (highSource A φ j (r, x) : ℂ) - -(lowSource A φ j (r, x) : ℂ)) 1 volume < ⊤ := by
    have hb : ∀ r ∈ Ioo 0 S, eLpNorm (fun x : Plane =>
        (highSource A φ j (r, x) : ℂ) - -(lowSource A φ j (r, x) : ℂ)) 1 volume ≤
        eLpNorm (fun x : Plane => (highSource A φ j (r, x) : ℂ)) 1 volume +
          eLpNorm (fun x : Plane => -(lowSource A φ j (r, x) : ℂ)) 1 volume := by
      intro r _
      exact eLpNorm_sub_le (f := fun x : Plane => (highSource A φ j (r, x) : ℂ))
        (g := fun x : Plane => -(lowSource A φ j (r, x) : ℂ)) le_rfl
    refine (setLIntegral_mono' measurableSet_Ioo hb).trans_lt ?_
    rw [lintegral_add_left']
    · exact ENNReal.add_lt_top.2 ⟨hHi, hLi'⟩
    · exact aemeasurable_eLpNorm_one_slice (N := fun w => (highSource A φ j w : ℂ)) hHc.continuousOn
  -- the Ampère tension field is in `L¹_s L²_x`
  have hub : ∫⁻ s in Ioo 0 S,
      eLpNorm (fun x : Plane => (ampField A φ E j (s, x) : ℂ)) 2 volume < ⊤ := by
    obtain ⟨M, hM, hbE⟩ := h.bound_E
    obtain ⟨CR, hCR⟩ := eLpNorm_ampRest_le
    obtain ⟨Cm, hCm⟩ := scalar_weighted_Linfty (lam := lam) (γ := 1 / 6) hlam (by norm_num)
    set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
    set K : ℝ≥0∞ := Cm * ENNReal.ofReal (S ^ (1 / 6 - 1 / 2 : ℝ)) with hK
    have hb : ∀ s ∈ Ioo 0 S,
        eLpNorm (fun x : Plane => (ampField A φ E j (s, x) : ℂ)) 2 volume ≤
        ENNReal.ofReal (s ^ (-(1 / 6) : ℝ)) * (CR * (K * D)) +
          (M + CR * ENNReal.ofReal S⁻¹) := by
      intro s hs
      have hEs : AEStronglyMeasurable (fun x : Plane => E j (s, x)) volume :=
        (continuous_slice_of_continuousOn_slab (h.smooth_E j).continuousOn
          hs).aestronglyMeasurable
      have hRs : AEStronglyMeasurable (fun x : Plane => ampRest A φ j (s, x)) volume :=
        (continuous_slice_of_continuousOn_slab (contDiffOn_ampRest hA hφ j).continuousOn
          hs).aestronglyMeasurable
      have hm : eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≤
          ENNReal.ofReal (s ^ (-(1 / 6) : ℝ)) * K := by
        refine le_rpow_neg_mul_of_le hs.1 ?_
        exact le_trans (le_supNorm (g := fun s => ENNReal.ofReal (s ^ (1 / 6 : ℝ)) *
          eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume) hs)
          (hCm (1 / 2) S X A φ le_rfl hS h.ext.mem hf)
      have h1 : eLpNorm (fun x : Plane => (ampField A φ E j (s, x) : ℂ)) 2 volume =
          eLpNorm ((fun x : Plane => E j (s, x)) + fun x => ampRest A φ j (s, x)) 2 volume := by
        refine eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp
          (continuous_slice_of_continuousOn_slab hu.continuousOn hs)).aestronglyMeasurable
          (hEs.add hRs) (Eventually.of_forall fun x => ?_)
        exact Complex.norm_real _
      rw [h1]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine (add_le_add (hbE s hs j) (hCR lam S X A φ s hlam hS h.ext hs j)).trans ?_
      refine (add_le_add le_rfl (mul_le_mul_right (add_le_add (mul_le_mul_left hm _)
        le_rfl) _)).trans_eq ?_
      ring
    refine (setLIntegral_mono' measurableSet_Ioo hb).trans_lt ?_
    rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
      setLIntegral_const]
    have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
      (lintegral_rpow_neg_ne_top hS (by norm_num)).lt_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hKtop X.dNorm_ne_top)).lt_top,
      ENNReal.mul_lt_top (ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.ofReal_ne_top⟩).lt_top (by simp)⟩
  have htr : HasTrace 2 (fun w => (ampField A φ E j w : ℂ)) 0 := by
    intro K hK
    have h1 := h.trace_amp j K hK
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have hc : Continuous fun x : Plane => ampField A φ E j (s, x) :=
      continuous_slice_of_continuousOn_slab hu.continuousOn hs
    have e1 : (fun x : Plane => ampField A φ E j (s, x) - (0 : Plane → ℝ) x) =
        fun x => ampField A φ E j (s, x) := by simp
    have e2 : (fun x : Plane => (ampField A φ E j (s, x) : ℂ) - (0 : Plane → ℂ) x) =
        fun x => (ampField A φ E j (s, x) : ℂ) := by simp
    rw [e1, e2]
    exact eLpNorm_congr_norm_ae hc.aestronglyMeasurable
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      (Eventually.of_forall fun x => (Complex.norm_real _).symm)
  have hN : ContDiffOn ℝ ∞ (fun w => (highSource A φ j w : ℂ) - -(lowSource A φ j w : ℂ))
      (slab S) := hHc.sub hLc.neg
  have heq : ∀ w ∈ slab S, fderiv ℝ (fun w => (ampField A φ E j w : ℂ)) w es -
      lap ex (fun w => (ampField A φ E j w : ℂ)) w =
      (highSource A φ j w : ℂ) - -(lowSource A φ j w : ℂ) := by
    intro w hw
    rw [heatOp_ofReal hu hw, h.heat_amp j w hw]
    push_cast
    ring
  have h1 := eq_duhamel_of_solution (S := S)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hu) hN heq hub htr hsum hz
  have h2 := duhamel_sub_of_integrable (S := S) hHc.continuousOn hLc.continuousOn.neg hHi hLi' hz
  have h3 : duhamel (fun w => -(lowSource A φ j w : ℂ)) z =
      -duhamel (fun w => (lowSource A φ j w : ℂ)) z := by
    simp only [duhamel, heat, smul_neg, integral_neg]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at h1
  change duhamel (fun w => (highSource A φ j w : ℂ) - -(lowSource A φ j w : ℂ)) z = _ at h2
  have h4 : duhamel (-fun w => (lowSource A φ j w : ℂ)) z =
      -duhamel (fun w => (lowSource A φ j w : ℂ)) z := h3
  rw [h1, h2, h4, sub_neg_eq_add]

/-- **The bound (6.4)**: the Ampère tension field is controlled by the frequency envelope,
`‖Amp(s)‖₂ ≤ C ‖𝐃φ̄‖₂ c(s)`. -/
theorem core_amp_envelope {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ)
    (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < S → IsTensionSlice lam S X A φ E Ψ →
    IsFreqEnvelope K lam S X A φ c → s ∈ Ioo 0 S →
    ∑ j, eLpNorm (fun x : Plane => ampField A φ E j (s, x)) 2 volume ≤
      C * (∑ j, eLpNorm (X.Dφ j) 2 volume) * c s := by
  obtain ⟨C, hC⟩ := source_bounds hlam
  obtain ⟨CT, hCT⟩ := eLpNorm_duhamel_le
  set B1 : ℝ≥0 := (2 / (1 - 501 / 1000) + 4 : ℝ).toNNReal with hB1
  set B2 : ℝ≥0 := (2 / (1 - 1 / 6) + 4 : ℝ).toNNReal with hB2
  refine ⟨2 * (CT * C * (B1 + B2 * (2 * K))), fun S X A φ E Ψ c s hS h hc hs => ?_⟩
  have hf := h.ext.toFlow
  have hA := hf.ym.smooth
  have hφ := hf.smooth
  have hs0 := hs.1
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hSS : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  have hsS : s ∈ Ioc 0 S := ⟨hs0, hs.2.le⟩
  have key : ∀ j, eLpNorm (fun x : Plane => ampField A φ E j (s, x)) 2 volume ≤
      (CT * C * (B1 + B2 * (2 * K)) : ℝ≥0) * D * c s := by
    intro j
    have hHc : ContDiffOn ℝ ∞ (fun w => (highSource A φ j w : ℂ)) (slab S) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_highSource hA hφ j)
    have hLc : ContDiffOn ℝ ∞ (fun w => (lowSource A φ j w : ℂ)) (slab S) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_lowSource hA hφ j)
    obtain ⟨hHi, hLi⟩ := source_integrable hlam h.ext j
    have hmeas : ∀ {N : HPlane → ℂ}, ContinuousOn N (slab S) →
        ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => N (r, x)) 1 volume < ⊤ →
        AEStronglyMeasurable (fun x : Plane => duhamel N (s, x)) volume := fun hN hi =>
      (continuous_slice_of_continuousOn_slab
        (duhamel_of_integrable_source hN hi).2.2 hs).aestronglyMeasurable
    -- the higher order term
    have hHOT : eLpNorm (fun x : Plane => duhamel (fun w => (highSource A φ j w : ℂ)) (s, x)) 2
        volume ≤ (CT * C * B1 : ℝ≥0) * D * c s := by
      refine (hCT 1 S s _ le_rfl one_le_two hHc.continuousOn hsS).trans ?_
      have hb : ∀ r ∈ Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2))) *
          eLpNorm (fun x : Plane => (highSource A φ j (r, x) : ℂ)) 1 volume ≤
          (ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) *
              ENNReal.ofReal (r ^ (-(501 / 1000) : ℝ))) *
            (C * D * c s * ENNReal.ofReal (s ^ (1 / 1000 : ℝ))) := by
        intro r hr
        have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
        have hH : ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * (∑ J : Fin 2 → Fin 2,
            eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) 2 volume) ≤
            c r := by
          have h1 := (parNorm_two_le_rootProfile X A φ r).trans
            (hc.under r ⟨hr.1, hrS.2.le⟩)
          rwa [parNorm, show -(1 / 2) + ((2 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num] at h1
        have hcr := hc.toIsEnvelope.le_of_le hr.1 hr.2.le hs.2.le
        have h2 := (hC S X A φ hS h.ext r hrS j).1 _ hH
        have h3 : ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
            ENNReal.ofReal ((s / r) ^ (1 / 1000 : ℝ)) =
            ENNReal.ofReal (r ^ (-(501 / 1000) : ℝ)) * ENNReal.ofReal (s ^ (1 / 1000 : ℝ)) := by
          have h4 : r ^ (-(1 / 2) : ℝ) * (s / r) ^ (1 / 1000 : ℝ) =
              r ^ (-(501 / 1000) : ℝ) * s ^ (1 / 1000 : ℝ) := by
            rw [Real.div_rpow hs0.le hr.1.le,
              show (-(501 / 1000) : ℝ) = -(1 / 2) - 1 / 1000 by norm_num,
              Real.rpow_sub hr.1 (-(1 / 2))]
            ring
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), h4]
        rw [show -(((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2) = (-(1 / 2) : ℝ) by norm_num]
        refine (mul_le_mul_right (h2.trans (mul_le_mul_right (mul_le_mul_right hcr _) _))
          _).trans_eq ?_
        calc ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) *
              (C * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
                (D * (ENNReal.ofReal ((s / r) ^ (1 / 1000 : ℝ)) * c s)))
            = ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
                ENNReal.ofReal ((s / r) ^ (1 / 1000 : ℝ))) * (C * D * c s) := by ring
          _ = _ := by rw [h3]; ring
      refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hb) _).trans ?_
      rw [lintegral_mul_const _ (by fun_prop)]
      refine (mul_le_mul_right (mul_le_mul_left
        (lintegral_beta_half_le hs0 (by norm_num) (by norm_num)) _) _).trans_eq ?_
      have h4 : ENNReal.ofReal ((2 / (1 - 501 / 1000) + 4) * s ^ (1 / 2 - 501 / 1000 : ℝ)) *
          ENNReal.ofReal (s ^ (1 / 1000 : ℝ)) = B1 := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hs0.le _)),
          mul_assoc, ← Real.rpow_add hs0,
          show (1 / 2 - 501 / 1000 + 1 / 1000 : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]
        rfl
      calc (CT : ℝ≥0∞) * (ENNReal.ofReal ((2 / (1 - 501 / 1000) + 4) *
              s ^ (1 / 2 - 501 / 1000 : ℝ)) * (C * D * c s * ENNReal.ofReal (s ^ (1 / 1000 : ℝ))))
          = CT * C * (ENNReal.ofReal ((2 / (1 - 501 / 1000) + 4) *
              s ^ (1 / 2 - 501 / 1000 : ℝ)) * ENNReal.ofReal (s ^ (1 / 1000 : ℝ))) *
              D * c s := by ring
        _ = _ := by rw [h4]; push_cast; ring
    -- the lower order term
    have hFc : eLpNorm X.F 2 volume ≤ (2 * K : ℝ≥0) * c S := by
      have h1 : eLpNorm X.F 2 volume ≤ 2 * X.higgsEnergy lam ^ (1 / 2 : ℝ) := by
        have h2 : eLpNorm X.F 2 volume ^ 2 ≤ 2 * X.higgsEnergy lam := by
          rw [FEConfig.higgsEnergy, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
          exact le_add_self.trans le_self_add
        have h3 : eLpNorm X.F 2 volume ^ 2 ≤ (2 * X.higgsEnergy lam ^ (1 / 2 : ℝ)) ^ 2 := by
          have h4 : (X.higgsEnergy lam ^ (1 / 2 : ℝ)) ^ 2 = X.higgsEnergy lam := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
          rw [mul_pow, h4]
          exact h2.trans (mul_le_mul_left (by norm_num) _)
        exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h3
      refine h1.trans ((mul_le_mul_right hc.low_ge _).trans_eq ?_)
      push_cast
      ring
    have hcS : c S ≤ ENNReal.ofReal ((S / s) ^ (1 / 1000 : ℝ)) * c s := by
      have h1 := hc.slow S hSS s hsS
      have h2 : (s / S) ^ (1 / 1000 : ℝ) ≤ (S / s) ^ (1 / 1000 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg hs0.le hS.le)
          (((div_le_one hS).2 hs.2.le).trans ((one_le_div hs0).2 hs.2.le)) (by norm_num)
      rwa [max_eq_right h2] at h1
    have hLOT : eLpNorm (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x)) 2
        volume ≤ (CT * C * (B2 * (2 * K)) : ℝ≥0) * D * c s := by
      refine (hCT 1 S s _ le_rfl one_le_two hLc.continuousOn hsS).trans ?_
      set W := ENNReal.ofReal (S ^ (-(1 / 3) : ℝ)) * eLpNorm X.F 2 volume * D with hW
      have hb : ∀ r ∈ Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2))) *
          eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume ≤
          (ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) *
              ENNReal.ofReal (r ^ (-(1 / 6) : ℝ))) * (C * W) := by
        intro r hr
        have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
        rw [show -(((1 : ℝ≥0∞)⁻¹).toReal - 1 / 2) = (-(1 / 2) : ℝ) by norm_num]
        refine (mul_le_mul_right (hC S X A φ hS h.ext r hrS j).2 _).trans_eq ?_
        rw [hW]
        ring
      refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hb) _).trans ?_
      rw [lintegral_mul_const _ (by fun_prop)]
      refine (mul_le_mul_right (mul_le_mul_left
        (lintegral_beta_half_le hs0 (by norm_num) (by norm_num)) _) _).trans ?_
      have h4 : ENNReal.ofReal ((2 / (1 - 1 / 6) + 4) * s ^ (1 / 2 - 1 / 6 : ℝ)) *
          (ENNReal.ofReal (S ^ (-(1 / 3) : ℝ)) * ENNReal.ofReal ((S / s) ^ (1 / 1000 : ℝ))) ≤
          B2 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hS.le _), ← ENNReal.ofReal_mul
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hs0.le _))]
        refine ENNReal.ofReal_le_ofReal ?_
        set t := s / S with ht
        have ht0 : 0 < t := div_pos hs0 hS
        have ht1 : t ≤ 1 := (div_le_one hS).2 hs.2.le
        have e1 : s ^ (1 / 2 - 1 / 6 : ℝ) * (S ^ (-(1 / 3) : ℝ) * (S / s) ^ (1 / 1000 : ℝ)) =
            t ^ (1 / 3 - 1 / 1000 : ℝ) := by
          rw [show S / s = t⁻¹ by rw [ht, inv_div], show s = t * S by
            rw [ht, div_mul_cancel₀ _ hS.ne'], Real.mul_rpow ht0.le hS.le,
            Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le,
            show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num,
            show (1 / 3 - 1 / 1000 : ℝ) = 1 / 3 + -(1 / 1000) by norm_num, Real.rpow_add ht0,
            Real.rpow_neg hS.le]
          have : S ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
          field_simp
        rw [mul_assoc, e1]
        refine mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one ht0.le ht1 (by norm_num))
      calc (CT : ℝ≥0∞) * (ENNReal.ofReal ((2 / (1 - 1 / 6) + 4) * s ^ (1 / 2 - 1 / 6 : ℝ)) *
              (C * W))
          ≤ CT * (ENNReal.ofReal ((2 / (1 - 1 / 6) + 4) * s ^ (1 / 2 - 1 / 6 : ℝ)) *
              (C * (ENNReal.ofReal (S ^ (-(1 / 3) : ℝ)) * ((2 * K : ℝ≥0) *
                (ENNReal.ofReal ((S / s) ^ (1 / 1000 : ℝ)) * c s)) * D))) := by
            rw [hW]
            gcongr
            exact hFc.trans (mul_le_mul_right hcS _)
        _ = CT * C * (ENNReal.ofReal ((2 / (1 - 1 / 6) + 4) * s ^ (1 / 2 - 1 / 6 : ℝ)) *
              (ENNReal.ofReal (S ^ (-(1 / 3) : ℝ)) *
                ENNReal.ofReal ((S / s) ^ (1 / 1000 : ℝ)))) * (2 * K : ℝ≥0) * D * c s := by ring
        _ ≤ CT * C * B2 * (2 * K : ℝ≥0) * D * c s := by gcongr
        _ = _ := by push_cast; ring
    have e1 : eLpNorm (fun x : Plane => ampField A φ E j (s, x)) 2 volume =
        eLpNorm ((fun x : Plane => duhamel (fun w => (highSource A φ j w : ℂ)) (s, x)) +
          fun x => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x)) 2 volume := by
      refine eLpNorm_congr_norm_ae (continuous_slice_of_continuousOn_slab
        ((h.smooth_E j).add (contDiffOn_ampRest hA hφ j)).continuousOn hs).aestronglyMeasurable
        ((hmeas hHc.continuousOn hHi).add (hmeas hLc.continuousOn hLi))
        (Eventually.of_forall fun x => ?_)
      rw [Pi.add_apply, ← h.amp_eq hlam hS j (z := (s, x)) ⟨hs, mem_univ x⟩, Complex.norm_real]
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add hHOT hLOT).trans_eq ?_)
    push_cast
    ring
  refine (Finset.sum_le_sum fun j _ => key j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Magnetic
