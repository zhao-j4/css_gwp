module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Tension.Ampere
import css_gwp.Tension.Ampere.Basic
import css_gwp.Tension.Electric.Basic
import css_gwp.Tension.HeatTools.Uniqueness
import css_gwp.Caloric.FrequencyEnvelope
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify
import css_gwp.Magnetic.Heat.HeatOp
import css_gwp.Magnetic.HeatPropagator
import css_gwp.Magnetic.Covariant.IterD

/-!
# Section 6: the electric field at a fixed time

The bounds (6.3) and (6.5) for the electric field `E_j = F_{tj}`. Since `E_j` solves the linear heat
equation, `E(s) = e^{(s/2)Δ} E(s/2)`, and `E = Amp - ε (J + ∂F)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

variable {lam S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ} {E : Fin 2 → HPlane → ℝ}
  {Ψ : HPlane → ℂ}

/-- `E_j(s) = e^{(s/2)Δ} E_j(s/2)`. -/
private lemma elec_eq_heat (h : IsTensionSlice lam S X A φ E Ψ) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (j : Fin 2) :
    (fun x : Plane => (E j (s, x) : ℂ)) = heat (s / 2) (fun y => (E j (s / 2, y) : ℂ)) := by
  funext x
  obtain ⟨M, hM, hb⟩ := h.bound_E
  have hu : ContDiffOn ℝ ∞ (fun w => (E j w : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (h.smooth_E j)
  have heq : ∀ z ∈ slab S,
      fderiv ℝ (fun w => (E j w : ℂ)) z es = lap ex (fun w => (E j w : ℂ)) z := by
    intro z hz
    refine sub_eq_zero.1 ?_
    rw [heatOp_ofReal (h.smooth_E j) hz, h.heat_E j z hz, sub_self, Complex.ofReal_zero]
  have hb' : ∀ r ∈ Ioo 0 S, eLpNorm (fun x : Plane => (E j (r, x) : ℂ)) 2 volume ≤ M := by
    intro r hr
    have hc : Continuous fun x : Plane => E j (r, x) :=
      continuous_slice_of_continuousOn_slab (h.smooth_E j).continuousOn hr
    refine le_of_eq_of_le ?_ (hb r hr j)
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
  have h1 := heat_eq_of_solution (r := s / 2) (s := s) hu heq hM hb' (half_pos hs.1)
    (half_lt_self hs.1) hs.2 x
  rwa [show s - s / 2 = s / 2 by ring] at h1

/-- For `A = 0` the norms are those of the partial derivatives of the slice. -/
private lemma parNorm_zero_eq_gradNorm {U : HPlane → ℂ} (hU : ContDiffOn ℝ ∞ U (slab S)) {s : ℝ}
    (hs : s ∈ Ioo 0 S) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    parNorm 0 α n p U s =
      ENNReal.ofReal (s ^ (α + (n : ℝ) / 2)) * gradNorm n p (fun x : Plane => U (s, x)) := by
  unfold parNorm gradNorm
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  funext x
  rw [iterCovD_slice (A := 0) contDiffOn_const hU hs, sliceA_zero, iterCovD_zero]

/-- `‖E_j(s/2)‖₂ ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹)`. -/
private lemma eLpNorm_elec_half_le {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (s : ℝ),
    0 < S → IsTensionSlice lam S X A φ E Ψ → s ∈ Ioo 0 S → ∀ j,
    eLpNorm (fun x : Plane => (E j (s / 2, x) : ℂ)) 2 volume ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨K, hK⟩ := isFreqEnvelope_freqEnv
  obtain ⟨Ca, hCa⟩ := core_amp_envelope hlam K
  obtain ⟨CR, hCR⟩ := eLpNorm_ampRest_le
  obtain ⟨Cb, hCb⟩ := IsSmoothExt.eLpNorm_scalar_top_half_le
  refine ⟨Ca * (4 + K) + CR * (1 + 4 * Cb), fun S X A φ E Ψ s hS h hs j => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
  set W := ENNReal.ofReal S⁻¹ with hW
  set v := s / 2 with hv
  have hvS : v ∈ Ioo 0 S := ⟨half_pos hs.1, (half_lt_self hs.1).trans hs.2⟩
  set c := freqEnv lam S X A φ with hcdef
  have hc := hK lam S X A φ hlam h.ext
  have hD2 : D ^ 2 ≤ 4 * W := h.ext.dNorm_sq_le hlam
  have hc2 : c v ^ 2 ≤ K * W := by
    refine (hc.le_fullEnergy ⟨hvS.1, hvS.2.le⟩).trans ?_
    have h1 : X.fullEnergy lam ≤ ENNReal.ofReal ((1 / 2) / S) := by
      have h2 := h.ext.mem
      unfold MemE at h2
      refine le_trans ?_ h2.le
      rw [FEConfig.fullEnergy, add_assoc]
      exact le_add_self
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [show ((1 / 2 : ℝ) / S) = (1 / 2) * S⁻¹ by ring, ENNReal.ofReal_mul (by norm_num), ← hW,
      show (2 : ℝ≥0∞) * K * (ENNReal.ofReal (1 / 2) * W) =
        (2 * ENNReal.ofReal (1 / 2)) * (K * W) by ring]
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num, one_mul]
  have hDc : D * c v ≤ (4 + K) * W := by
    have h1 : D * c v ≤ D ^ 2 + c v ^ 2 := by
      rcases le_total D (c v) with hle | hle
      · rw [sq (c v)]
        exact (mul_le_mul_left hle _).trans le_add_self
      · rw [sq D]
        exact (mul_le_mul_right hle _).trans le_self_add
    refine h1.trans ((add_le_add hD2 hc2).trans_eq ?_)
    ring
  have hA := h.ext.toFlow.ym.smooth
  have hφ := h.ext.toFlow.smooth
  have hEc : Continuous fun x : Plane => E j (v, x) :=
    continuous_slice_of_continuousOn_slab (h.smooth_E j).continuousOn hvS
  have hRc : Continuous fun x : Plane => ampRest A φ j (v, x) :=
    continuous_slice_of_continuousOn_slab (contDiffOn_ampRest hA hφ j).continuousOn hvS
  have hAc : Continuous fun x : Plane => ampField A φ E j (v, x) := hEc.add hRc
  have hAmp : eLpNorm (fun x : Plane => ampField A φ E j (v, x)) 2 volume ≤
      Ca * ((4 + K) * W) := by
    refine le_trans (Finset.single_le_sum
      (f := fun j => eLpNorm (fun x : Plane => ampField A φ E j (v, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)) ?_
    refine (hCa S X A φ E Ψ c v hS h hc hvS).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right hDc _
  have hR : eLpNorm (fun x : Plane => ampRest A φ j (v, x)) 2 volume ≤
      CR * ((m * D + W) * (1 + 4 * Cb)) := by
    refine (hCR lam S X A φ v hlam hS h.ext hvS j).trans (mul_le_mul_right ?_ _)
    have h1 := hCb lam S X A φ s hlam h.ext ⟨hs.1, hs.2.le⟩
    calc _ ≤ (m + Cb * D) * D + W := add_le_add (mul_le_mul_left h1 _) le_rfl
      _ = m * D + Cb * D ^ 2 + W := by ring
      _ ≤ m * D + Cb * (4 * W) + W := by gcongr
      _ = m * D + (1 + 4 * Cb) * W := by ring
      _ ≤ m * D * (1 + 4 * Cb) + (1 + 4 * Cb) * W :=
          add_le_add (le_mul_of_one_le_right zero_le le_self_add) le_rfl
      _ = _ := by ring
  have e1 : eLpNorm (fun x : Plane => (E j (v, x) : ℂ)) 2 volume =
      eLpNorm ((fun x : Plane => ampField A φ E j (v, x)) -
        fun x => ampRest A φ j (v, x)) 2 volume := by
    refine eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hEc).aestronglyMeasurable
      (hAc.sub hRc).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Pi.sub_apply, ampField_eq_add_ampRest, add_sub_cancel_right]
  rw [e1]
  refine (eLpNorm_sub_le one_le_two).trans ((add_le_add hAmp hR).trans ?_)
  push_cast
  calc (Ca : ℝ≥0∞) * ((4 + K) * W) + CR * ((m * D + W) * (1 + 4 * Cb))
      = Ca * (4 + K) * W + CR * (1 + 4 * Cb) * (m * D + W) := by ring
    _ ≤ Ca * (4 + K) * (m * D + W) + CR * (1 + 4 * Cb) * (m * D + W) := by
        gcongr
        exact le_add_self
    _ = _ := by ring

/-- **The bound (6.3)** for the electric field: for `2 ≤ p ≤ ∞`,
`‖s^{1/2-1/p} (s^{1/2}∇)^{(n)} E(s)‖_p ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹)`. -/
theorem core_elec_Lp {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (s : ℝ) (p : ℝ≥0∞),
    0 < S → IsTensionSlice lam S X A φ E Ψ → s ∈ Ioo 0 S → 2 ≤ p →
    ∑ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (fun z => (E j z : ℂ)) s ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨Cn, hCn⟩ := heat_smoothing n
  obtain ⟨Ce, hCe⟩ := eLpNorm_elec_half_le hlam
  refine ⟨2 * (2 ^ (n + 1) * Cn * Ce), fun S X A φ E Ψ s p hS h hs hp => ?_⟩
  set R := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
    ENNReal.ofReal S⁻¹ with hR
  set v := s / 2 with hv
  have hv0 : 0 < v := half_pos hs.1
  have hvS : v ∈ Ioo 0 S := ⟨hv0, (half_lt_self hs.1).trans hs.2⟩
  have key : ∀ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (fun z => (E j z : ℂ)) s ≤
      (2 ^ (n + 1) * Cn * Ce : ℝ≥0) * R := by
    intro j
    have hu : ContDiffOn ℝ ∞ (fun w => (E j w : ℂ)) (slab S) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (h.smooth_E j)
    set g : Plane → ℂ := fun y => (E j (v, y) : ℂ) with hg
    have hgR : eLpNorm g 2 volume ≤ Ce * R := hCe S X A φ E Ψ s hS h hs j
    have hRtop : R ≠ ⊤ := ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (h.ext.eLpNorm_scalar_top_ne_top hlam ⟨hs.1, hs.2.le⟩) X.dNorm_ne_top,
        ENNReal.ofReal_ne_top⟩
    have hgm : MemLp g 2 volume :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        (hgR.trans_lt (ENNReal.mul_ne_top ENNReal.coe_ne_top hRtop).lt_top)
    set b : ℝ := 1 / 2 - (p⁻¹).toReal + (n : ℝ) / 2 with hb
    have hp0 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
    have hp2 : (p⁻¹).toReal ≤ 1 / 2 := by
      have h1 := ENNReal.toReal_mono (a := p⁻¹) (b := 2⁻¹) (by simp) (ENNReal.inv_le_inv.2 hp)
      simpa using h1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hb0 : 0 ≤ b := by rw [hb]; linarith
    have hbn : b ≤ ((n + 1 : ℕ) : ℝ) := by rw [hb]; push_cast; linarith
    have hsb : ENNReal.ofReal (s ^ b) ≤ 2 ^ (n + 1) * ENNReal.ofReal (v ^ b) := by
      have h1 : s ^ b = 2 ^ b * v ^ b := by
        rw [← Real.mul_rpow (by norm_num) hv0.le]
        congr 1
        rw [hv]
        ring
      have h2 : (2 : ℝ) ^ b ≤ 2 ^ (n + 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (n + 1)]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hbn
      have h3 : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [h1, h3, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hv0.le _))
    have h1 := hCn p 2 g v one_le_two hp hgm hv0
    have h2 : (((2 : ℝ≥0∞)⁻¹).toReal - (p⁻¹).toReal + (n : ℝ) / 2) = b := by
      rw [hb, show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp]
    rw [h2] at h1
    rw [parNorm_zero_eq_gradNorm hu hs, ← hb, elec_eq_heat h hs j]
    refine (mul_le_mul_left hsb _).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_right (h1.trans (mul_le_mul_right hgR _)) _).trans_eq ?_
    push_cast
    ring
  refine (Finset.sum_le_sum fun j _ => key j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The bound (6.5)** for the electric field in terms of the frequency envelope:
`‖(s^{1/2}∇)^{(n+1)} E(s)‖₂ ≤ C (1 + ‖φ(s)‖_∞ + ‖𝐃φ̄‖₂) c(s)`. -/
theorem core_elec_envelope {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ)
    (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < S → IsTensionSlice lam S X A φ E Ψ →
    IsFreqEnvelope K lam S X A φ c → s ∈ Ioo 0 S →
    ∑ j, parNorm 0 0 (n + 1) 2 (fun z => (E j z : ℂ)) s ≤
      C * (1 + eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume + ∑ j, eLpNorm (X.Dφ j) 2 volume) *
        c s := by
  obtain ⟨Cn, hCn⟩ := heat_smoothing n
  obtain ⟨Cm, hCm⟩ := heat_smoothing (n + 1)
  obtain ⟨Ca, hCa⟩ := core_amp_envelope hlam K
  obtain ⟨CR, hCR⟩ := eLpNorm_ampRest_le
  obtain ⟨CP, hCP⟩ := eLpNorm_fderiv_ampRest_le
  obtain ⟨Cb, hCb⟩ := IsSmoothExt.eLpNorm_scalar_top_half_le
  refine ⟨2 * (2 ^ (n + 1) * (Cm * Ca * 2 + 2 * Cn * CP * (1 + Cb) * 2)),
    fun S X A φ E Ψ c s hS h hc hs => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
  set T := 1 + m + D with hT
  set v := s / 2 with hv
  have hv0 : 0 < v := half_pos hs.1
  have hvS : v ∈ Ioo 0 S := ⟨hv0, (half_lt_self hs.1).trans hs.2⟩
  set mv := eLpNorm (fun x : Plane => φ (v, x)) ⊤ volume with hmv
  have hcv : c v ≤ 2 * c s :=
    hc.toIsEnvelope.le_two_mul hs.1 (by rw [hv]; linarith [hs.1]) (by rw [hv]; linarith [hs.1])
      hs.2.le
  have hTv : 1 + mv + D ≤ (1 + Cb) * T := by
    have h1 := hCb lam S X A φ s hlam h.ext ⟨hs.1, hs.2.le⟩
    calc 1 + mv + D ≤ 1 + (m + Cb * D) + D := by gcongr
      _ = T + Cb * D := by rw [hT]; ring
      _ ≤ T + Cb * T := add_le_add le_rfl (mul_le_mul_right le_add_self _)
      _ = _ := by ring
  have hDT : D ≤ T := le_add_self
  have hf := h.ext.toFlow
  have hA := hf.ym.smooth
  have hφ := hf.smooth
  have key : ∀ i, parNorm 0 0 (n + 1) 2 (fun z => (E i z : ℂ)) s ≤
      (2 ^ (n + 1) * (Cm * Ca * 2 + 2 * Cn * CP * (1 + Cb) * 2) : ℝ≥0) * T * c s := by
    intro i
    have hu : ContDiffOn ℝ ∞ (fun w => (E i w : ℂ)) (slab S) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (h.smooth_E i)
    set a : Plane → ℂ := fun x => (ampField A φ E i (v, x) : ℂ) with ha
    set r : Plane → ℂ := fun x => (ampRest A φ i (v, x) : ℂ) with hr
    have hEs : ContDiff ℝ ∞ fun x : Plane => E i (v, x) := contDiff_slice (h.smooth_E i) hvS
    have hRs : ContDiff ℝ ∞ fun x : Plane => ampRest A φ i (v, x) :=
      contDiff_slice (contDiffOn_ampRest hA hφ i) hvS
    have hrs : ContDiff ℝ ∞ r := Complex.ofRealCLM.contDiff.comp hRs
    have has : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp (hEs.add hRs)
    have hna : eLpNorm a 2 volume = eLpNorm (fun x : Plane => ampField A φ E i (v, x)) 2 volume :=
      eLpNorm_congr_norm_ae has.continuous.aestronglyMeasurable
        (hEs.add hRs).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => Complex.norm_real _)
    have haL : eLpNorm a 2 volume ≤ Ca * D * (2 * c s) := by
      rw [hna]
      refine le_trans (Finset.single_le_sum
        (f := fun j => eLpNorm (fun x : Plane => ampField A φ E j (v, x)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ i)) ?_
      exact (hCa S X A φ E Ψ c v hS h hc hvS).trans (mul_le_mul_right hcv _)
    have hcs : c s ≠ ⊤ := hc.finite s ⟨hs.1, hs.2.le⟩
    have hDtop : D ≠ ⊤ := X.dNorm_ne_top
    have ham : MemLp a 2 volume := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (haL.trans_lt (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hDtop)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hcs)).lt_top)
    have hmvtop : mv ≠ ⊤ := h.ext.eLpNorm_scalar_top_ne_top hlam ⟨hv0, hvS.2.le⟩
    have hrm : MemLp r 2 volume := by
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
      have h1 : eLpNorm r 2 volume = eLpNorm (fun x : Plane => ampRest A φ i (v, x)) 2 volume :=
        eLpNorm_congr_norm_ae hrs.continuous.aestronglyMeasurable
          hRs.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => Complex.norm_real _)
      rw [h1]
      exact (hCR lam S X A φ v hlam hS h.ext hvS i).trans_lt
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
          ⟨ENNReal.mul_ne_top hmvtop hDtop, ENNReal.ofReal_ne_top⟩)).lt_top
    -- the gradient of the remainder
    set dr : Fin 2 → Plane → ℂ := fun j x => fderiv ℝ r x (e j) with hdr
    have hdrc : ∀ j, Continuous (dr j) := fun j =>
      (hrs.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdrL : ∀ j, ENNReal.ofReal (v ^ (1 / 2 : ℝ)) * eLpNorm (dr j) 2 volume ≤
        CP * ((1 + Cb) * T) * (2 * c s) := by
      intro j
      have h1 : dr j = fun x =>
          ((fderiv ℝ (fun y : Plane => ampRest A φ i (v, y)) x (e j) : ℝ) : ℂ) := by
        funext x
        have h2 : HasFDerivAt r (Complex.ofRealCLM.comp
            (fderiv ℝ (fun y : Plane => ampRest A φ i (v, y)) x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x ((hRs.differentiable (by simp)) x).hasFDerivAt
        simp [hdr, h2.fderiv]
      have h3 : Continuous fun x : Plane =>
          fderiv ℝ (fun y : Plane => ampRest A φ i (v, y)) x (e j) :=
        (hRs.continuous_fderiv (by simp)).clm_apply continuous_const
      have h4 : eLpNorm (dr j) 2 volume = eLpNorm (fun x : Plane =>
          fderiv ℝ (fun y : Plane => ampRest A φ i (v, y)) x (e j)) 2 volume := by
        refine eLpNorm_congr_norm_ae (hdrc j).aestronglyMeasurable h3.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [h1]
        exact Complex.norm_real _
      rw [h4]
      exact (hCP lam S X A φ c v hlam hS h.ext hc.toIsEnvelope hvS i j).trans
        (mul_le_mul' (mul_le_mul_right hTv _) hcv)
    have hwtop : ENNReal.ofReal (v ^ (1 / 2 : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hv0 _)).ne'
    have hdrm : ∀ j, MemLp (dr j) 2 volume := by
      intro j
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun htop => ?_)
      have h1 := hdrL j
      rw [htop, ENNReal.mul_top hwtop, top_le_iff] at h1
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)
          (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
            h.ext.eLpNorm_scalar_top_ne_top hlam ⟨hs.1, hs.2.le⟩⟩, hDtop⟩)))
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hcs) h1
    -- the heat flow
    have hha := Heat.heatAdm_of_memLp one_le_two ham
    have hhr := Heat.heatAdm_of_memLp one_le_two hrm
    have hsplit : (fun x : Plane => (E i (s, x) : ℂ)) =
        fun x => heat v a x - heat v r x := by
      rw [elec_eq_heat h hs i]
      funext x
      have h1 : (fun y : Plane => (E i (v, y) : ℂ)) = a - r := by
        funext y
        simp only [ha, hr, Pi.sub_apply, ampField_eq_add_ampRest]
        push_cast
        ring
      change heat v (fun y : Plane => (E i (v, y) : ℂ)) x = _
      rw [h1, Heat.heat_sub hha hhr hv0]
    set b : ℝ := ((n + 1 : ℕ) : ℝ) / 2 with hb
    have hsb : ENNReal.ofReal (s ^ b) ≤ 2 ^ (n + 1) * ENNReal.ofReal (v ^ b) := by
      have h1 : s ^ b = 2 ^ b * v ^ b := by
        rw [← Real.mul_rpow (by norm_num) hv0.le]
        congr 1
        rw [hv]
        ring
      have h2 : (2 : ℝ) ^ b ≤ 2 ^ (n + 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (n + 1)]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [hb]
        linarith
      have h3 : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [h1, h3, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hv0.le _))
    have hgrad : gradNorm (n + 1) 2 (fun x : Plane => (E i (s, x) : ℂ)) ≤
        gradNorm (n + 1) 2 (heat v a) + ∑ j, gradNorm n 2 (heat v (dr j)) := by
      have h1 : ∀ J : Fin (n + 1) → Fin 2,
          eLpNorm (iterD e (List.ofFn J) (fun x : Plane => (E i (s, x) : ℂ))) 2 volume ≤
          eLpNorm (iterD e (List.ofFn J) (heat v a)) 2 volume +
            eLpNorm (iterD e (List.ofFn J) (heat v r)) 2 volume := by
        intro J
        rw [hsplit, iterD_fun_sub (Heat.contDiff_heat hha hv0) (Heat.contDiff_heat hhr hv0)]
        exact eLpNorm_sub_le one_le_two
      refine (Finset.sum_le_sum fun J _ => h1 J).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl (le_of_eq ?_)
      rw [sum_words_snoc n fun J => eLpNorm (iterD e J (heat v r)) 2 volume]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun L _ => ?_
      rw [iterD_append]
      congr 2
      funext x
      exact Heat.fderiv_heat_of_hasWeakPartial hhr (Heat.heatAdm_of_memLp one_le_two (hdrm j))
        (SobolevScalar.hasWeakPartial_of_contDiff hrs fun _ => rfl) hv0 x
    have hAmp : ENNReal.ofReal (v ^ b) * gradNorm (n + 1) 2 (heat v a) ≤
        Cm * (Ca * D * (2 * c s)) := by
      have h1 := hCm 2 2 a v one_le_two le_rfl ham hv0
      rw [sub_self, zero_add] at h1
      exact h1.trans (mul_le_mul_right haL _)
    have hRem : ∀ j, ENNReal.ofReal (v ^ b) * gradNorm n 2 (heat v (dr j)) ≤
        Cn * (CP * ((1 + Cb) * T) * (2 * c s)) := by
      intro j
      have h1 := hCn 2 2 (dr j) v one_le_two le_rfl (hdrm j) hv0
      rw [sub_self, zero_add] at h1
      have h2 : ENNReal.ofReal (v ^ b) =
          ENNReal.ofReal (v ^ (1 / 2 : ℝ)) * ENNReal.ofReal (v ^ ((n : ℝ) / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hv0.le _), ← Real.rpow_add hv0]
        congr 2
        rw [hb]
        push_cast
        ring
      rw [h2, mul_assoc]
      refine (mul_le_mul_right h1 _).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_right (hdrL j) _
    rw [parNorm_zero_eq_gradNorm hu hs, zero_add, ← hb]
    refine (mul_le_mul' hsb hgrad).trans ?_
    rw [mul_assoc, mul_add, Finset.mul_sum]
    refine (mul_le_mul_right (add_le_add hAmp (Finset.sum_le_sum fun j _ => hRem j)) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    calc 2 ^ (n + 1) * (Cm * (Ca * D * (2 * c s)) + 2 * (Cn * (CP * ((1 + Cb) * T) * (2 * c s))))
        ≤ 2 ^ (n + 1) * (Cm * (Ca * T * (2 * c s)) +
            2 * (Cn * (CP * ((1 + Cb) * T) * (2 * c s)))) := by gcongr
      _ = _ := by push_cast; ring
  refine (Finset.sum_le_sum fun i _ => key i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Magnetic
