module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.FrequencyEnvelope.Abstract
import css_gwp.Caloric.FrequencyEnvelope.Fields
import css_gwp.Caloric.FrequencyEnvelope.Phi
import css_gwp.Caloric.FrequencyEnvelope.Basic
import css_gwp.Caloric.FrequencyEnvelope.PhiDeriv
public import css_gwp.Caloric.FrequencyEnvelope.Stable
import Mathlib.Analysis.Complex.ExponentialBounds
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.TraceMap
import css_gwp.Caloric.GaussTension.Derivative
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Frequency envelopes of caloric extensions

The energy profile `𝚎¹` is bounded in `L^∞_s` and `L¹_{ds/s}`, the envelope of the paper is a
frequency envelope, envelopes are uniformly bounded, and the envelope depends stably on the data
(`prop:env-stable`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open FreqEnv

/-! ### The energy profile -/

/-- `sup 𝚎¹ + ∫ 𝚎¹ ds/s ≲ ‖∇Ḡ‖² + ‖𝐃φ̄‖²`. -/
theorem energyProfile_bounds : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ), 0 < lam → IsSmoothExt lam S X A φ →
    supNorm (Ioc 0 S) (energyProfile X A φ) +
        ∫⁻ s in Ioo 0 S, energyProfile X A φ s * ENNReal.ofReal s⁻¹ ≤
      C * (∑ j, eLpNorm (X.dG j) 2 volume ^ 2 + ∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2) := by
  obtain ⟨K1, h1⟩ := gU_bounds
  obtain ⟨K2, h2⟩ := phi_smoothing
  refine ⟨2 * (16 * K1 ^ 2 + 16 * K1 + 17 * K2 ^ 2), fun lam S X A φ hlam h => ?_⟩
  obtain ⟨hsup, hsc, _, _⟩ := h2 lam S X A φ hlam h
  set G := ∑ j, eLpNorm (X.dG j) 2 volume with hG
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set a : ℝ → ℝ≥0∞ := fun s => ∑ J : Fin 2 → Fin 2,
    eLpNorm (fun x : Plane => gU (gd X (J 1)) (J 0) (s, x)) 2 volume with ha
  have hgb : ∀ b, eLpNorm (gd X b) 2 volume ≤ G := fun b => by
    rw [eLpNorm_gd]
    exact Finset.single_le_sum (f := fun b => eLpNorm (X.dG b) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ b)
  have he : ∀ s, 0 < s → energyProfile X A φ s = a s ^ 2 + parNorm A (-(1 / 2)) 2 2 φ s ^ 2 := by
    intro s hs
    rw [energyProfile_eq X A φ hs, sum_eLpNorm_pU hs]
  have hsupb : supNorm (Ioc 0 S) (energyProfile X A φ) ≤
      (4 * (K1 * G)) ^ 2 + (K2 * (4 * D)) ^ 2 := by
    refine iSup₂_le fun s hs => ?_
    rw [he s hs.1]
    refine add_le_add (pow_le_pow_left' ?_ 2) (pow_le_pow_left' (hsup s hs) 2)
    refine (Finset.sum_le_sum fun J _ =>
      (((h1 _ (memLp_gd X (J 1)) (J 0) S).1 s hs.1).trans
        (mul_le_mul' le_rfl (hgb _)))).trans_eq ?_
    norm_num
  have ham : AEMeasurable a (volume.restrict (Ioo 0 S)) :=
    aemeasurable_sum_slice fun J => contDiffOn_gU (memLp_gd X _) S _
  have hwm : AEMeasurable (fun s : ℝ => ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) :=
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable
  have hgm : ∀ J : Fin 2 → Fin 2, AEMeasurable (fun s =>
      eLpNorm (fun x : Plane => gU (gd X (J 1)) (J 0) (s, x)) 2 volume ^ 2 *
        ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) := fun J =>
    ((aemeasurable_sliceNorm (contDiffOn_gU (memLp_gd X _) S _).continuousOn 2).pow_const 2).mul
      hwm
  have hIa : ∫⁻ s in Ioo 0 S, a s ^ 2 * ENNReal.ofReal s⁻¹ ≤ 16 * (K1 * G ^ 2) := by
    have hpt : ∀ s ∈ Ioo 0 S, a s ^ 2 * ENNReal.ofReal s⁻¹ ≤ 4 * ∑ J : Fin 2 → Fin 2,
        eLpNorm (fun x : Plane => gU (gd X (J 1)) (J 0) (s, x)) 2 volume ^ 2 *
          ENNReal.ofReal s⁻¹ := by
      intro s _
      rw [← Finset.sum_mul, ← mul_assoc]
      refine mul_le_mul' ((sq_sum_le _).trans_eq ?_) le_rfl
      norm_num
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum' _ fun J _ => hgm J]
    have hJ : ∀ J : Fin 2 → Fin 2, ∫⁻ s in Ioo 0 S,
        eLpNorm (fun x : Plane => gU (gd X (J 1)) (J 0) (s, x)) 2 volume ^ 2 *
          ENNReal.ofReal s⁻¹ ≤ K1 * G ^ 2 := by
      intro J
      refine le_trans (lintegral_mono fun s => mul_le_mul' le_self_add le_rfl)
        (((h1 _ (memLp_gd X (J 1)) (J 0) S).2).trans
          (mul_le_mul' le_rfl (pow_le_pow_left' (hgb _) 2)))
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun J _ => hJ J)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hbm : AEMeasurable (parNorm A (-(1 / 2)) 2 2 φ) (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNorm h.toFlow.ym.smooth h.toFlow.smooth _ _ _
  have hint : ∫⁻ s in Ioo 0 S, energyProfile X A φ s * ENNReal.ofReal s⁻¹ ≤
      16 * (K1 * G ^ 2) + (K2 * D) ^ 2 := by
    have hpt : ∀ s ∈ Ioo 0 S, energyProfile X A φ s * ENNReal.ofReal s⁻¹ =
        a s ^ 2 * ENNReal.ofReal s⁻¹ +
          parNorm A (-(1 / 2)) 2 2 φ s ^ 2 * ENNReal.ofReal s⁻¹ := by
      intro s hs
      rw [he s hs.1, add_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
      lintegral_add_left' (f := fun s => a s ^ 2 * ENNReal.ofReal s⁻¹)
        ((ham.pow_const 2).mul hwm)]
    exact add_le_add hIa (lintegral_sq_le_of_scaleNorm hbm hsc)
  have hG2 : G ^ 2 ≤ 2 * ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 := by
    refine (sq_sum_le _).trans_eq ?_
    norm_num
  have hD2 : D ^ 2 ≤ 2 * ∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2 := by
    refine (sq_sum_le _).trans_eq ?_
    norm_num
  refine (add_le_add hsupb hint).trans ?_
  set K : ℝ≥0∞ := 16 * (K1 : ℝ≥0∞) ^ 2 + 16 * K1 + 17 * (K2 : ℝ≥0∞) ^ 2 with hK
  have hstep : (4 * (K1 * G)) ^ 2 + (K2 * (4 * D)) ^ 2 + (16 * (K1 * G ^ 2) + (K2 * D) ^ 2) ≤
      K * (G ^ 2 + D ^ 2) := by
    have e1 : (4 * (K1 * G)) ^ 2 + (K2 * (4 * D)) ^ 2 + (16 * (K1 * G ^ 2) + (K2 * D) ^ 2) =
        (16 * (K1 : ℝ≥0∞) ^ 2 + 16 * K1) * G ^ 2 + 17 * (K2 : ℝ≥0∞) ^ 2 * D ^ 2 := by ring
    rw [e1, mul_add]
    exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
  refine hstep.trans ((mul_le_mul' le_rfl (add_le_add hG2 hD2)).trans (le_of_eq ?_))
  rw [hK]
  push_cast
  ring

/-! ### The envelope -/

private lemma one_le_max_rpow {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    1 ≤ max ((s' / s) ^ (1 / 1000 : ℝ)) ((s / s') ^ (1 / 1000 : ℝ)) := by
  rcases le_total s s' with h | h
  · exact le_max_of_le_left (Real.one_le_rpow ((one_le_div hs).2 h) (by norm_num))
  · exact le_max_of_le_right (Real.one_le_rpow ((one_le_div hs').2 h) (by norm_num))

private lemma slowlyVarying_const (S : ℝ) (M : ℝ≥0∞) : SlowlyVarying S fun _ => M := by
  intro s hs s' hs'
  refine le_mul_of_one_le_left' ?_
  exact ENNReal.one_le_ofReal.2 (one_le_max_rpow hs.1 hs'.1)

private lemma slowlyVarying_weight {S : ℝ} (hS : 0 < S) (M : ℝ≥0∞) :
    SlowlyVarying S fun s => ENNReal.ofReal ((s / S) ^ (1 / 1000 : ℝ)) * M := by
  intro s hs s' hs'
  have h0 : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ (x / y) ^ (1 / 1000 : ℝ) := fun x y hx hy =>
    Real.rpow_nonneg (div_pos hx hy).le _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (le_max_of_le_left (h0 _ _ hs'.1 hs.1))]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have he : (s / S) ^ (1 / 1000 : ℝ) =
      (s / s') ^ (1 / 1000 : ℝ) * (s' / S) ^ (1 / 1000 : ℝ) := by
    rw [← Real.mul_rpow (div_pos hs.1 hs'.1).le (div_pos hs'.1 hS).le,
      div_mul_div_cancel₀ hs'.1.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 _ _ hs'.1 hS)

private lemma higgsEnergy_ne_top (lam : ℝ) (X : FEConfig) : X.higgsEnergy lam ≠ ⊤ := by
  have hF : MemLp X.F 2 volume := (X.memLp_da 0 1).sub (X.memLp_da 1 0)
  refine ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩)
    two_ne_zero
  · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (X.memLp_Dφ j).eLpNorm_ne_top
  · exact ENNReal.pow_ne_top hF.eLpNorm_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top X.memLp_charge.eLpNorm_ne_top)

private lemma sum_Dφ_le_higgs (lam : ℝ) (X : FEConfig) :
    ∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2 ≤ 2 * X.higgsEnergy lam := by
  rw [FEConfig.higgsEnergy, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact le_self_add.trans le_self_add

/-- The construction of the paper gives a frequency envelope. -/
theorem isFreqEnvelope_freqEnv : ∃ K : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ), 0 < lam → IsSmoothExt lam S X A φ →
    IsFreqEnvelope K lam S X A φ (freqEnv lam S X A φ) := by
  obtain ⟨C0, h0⟩ := energyProfile_bounds
  obtain ⟨K1, h1⟩ := gU_bounds
  obtain ⟨K3, h3⟩ := lintegral_maxEnv_sqrtSum_le
  obtain ⟨K5, h5⟩ := lintegral_pU_le
  set M0 : ℝ≥0 := (2 * C0) ^ (1 / 2 : ℝ) with hM0
  refine ⟨1 + M0 + (32 * K3 * (4 * K1 + 4000 * K5 ^ 2) + 1000),
    fun lam S X A φ hlam h => ?_⟩
  obtain ⟨hS, _, _, _, _⟩ := h.basic hlam
  set K : ℝ≥0 := 1 + M0 + (32 * K3 * (4 * K1 + 4000 * K5 ^ 2) + 1000) with hK
  set E := X.higgsEnergy lam with hE
  set F := X.fullEnergy lam with hF
  have hEF : E ≤ F := le_self_add
  have hEfin : E ≠ ⊤ := higgsEnergy_ne_top lam X
  have hFfin : F ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hEfin, ENNReal.sum_ne_top.2 fun j _ =>
    ENNReal.pow_ne_top (X.memLp_dG j).eLpNorm_ne_top⟩
  have hG : ∀ b, eLpNorm (X.dG b) 2 volume ^ 2 ≤ F := fun b =>
    (Finset.single_le_sum (f := fun b => eLpNorm (X.dG b) 2 volume ^ 2) (fun _ _ => zero_le)
      (Finset.mem_univ b)).trans le_add_self
  have hGD : ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 + ∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2 ≤
      2 * F := by
    refine (add_le_add le_rfl (sum_Dφ_le_higgs lam X)).trans ?_
    rw [hF, FEConfig.fullEnergy, mul_add, add_comm, two_mul (∑ j, _)]
    exact add_le_add le_rfl le_self_add
  set M : ℝ≥0∞ := (M0 : ℝ≥0∞) * F ^ (1 / 2 : ℝ) with hM
  have hMfin : M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hFfin)
  have hroot : ∀ s ∈ Ioc 0 S, rootProfile X A φ s ≤ M := by
    intro s hs
    have he : energyProfile X A φ s ≤ ((2 * C0 : ℝ≥0) : ℝ≥0∞) * F := by
      refine (le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 S) => energyProfile X A φ r) s hs).trans
        (le_self_add.trans ((h0 lam S X A φ hlam h).trans ?_))
      refine (mul_le_mul' le_rfl hGD).trans_eq ?_
      push_cast
      ring
    refine (ENNReal.rpow_le_rpow he (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  have hconst : IsEnvelope S (fun _ => M) (rootProfile X A φ) :=
    ⟨fun _ _ => hMfin, slowlyVarying_const S M, hroot⟩
  obtain ⟨henv, hle⟩ := isEnvelope_maxEnv hconst
  set Er := E ^ (1 / 2 : ℝ) with hEr
  have hErfin : Er ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEfin
  have hcS : freqEnv lam S X A φ S = maxEnv S (rootProfile X A φ) S + Er := by
    rw [freqEnv, div_self hS.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]
  have hK1 : (1 : ℝ≥0∞) ≤ K := ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add)
  refine { finite := ?_, slow := ?_, under := ?_, low_ge := ?_, low_le := ?_, energy := ?_ }
  · intro s hs
    exact ENNReal.add_ne_top.2
      ⟨henv.finite s hs, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hErfin⟩
  · intro s hs s' hs'
    rw [freqEnv, freqEnv, mul_add]
    exact add_le_add (henv.slow s hs s' hs') (slowlyVarying_weight hS _ s hs s' hs')
  · intro s hs
    exact (henv.under s hs).trans le_self_add
  · rw [hcS]
    exact le_add_self.trans (le_mul_of_one_le_left' hK1)
  · rw [hcS]
    have hS' : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
    refine (add_le_add (hle S hS') (ENNReal.rpow_le_rpow hEF (by norm_num))).trans ?_
    have e1 : M + F ^ (1 / 2 : ℝ) = ((1 + M0 : ℝ≥0) : ℝ≥0∞) * F ^ (1 / 2 : ℝ) := by
      rw [hM, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul, add_comm]
    rw [e1]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl
  · obtain ⟨T, hT, hfl⟩ := h.flow
    set I := ∫⁻ s in Ioo 0 S,
      maxEnv S (vnorm (fam X A φ)) s ^ 2 * ENNReal.ofReal s⁻¹ with hI
    have hIle : I ≤ (K3 : ℝ≥0∞) * ((4 * K1 + 4000 * K5 ^ 2) * (4 * F)) := by
      refine (h3 S T hS hT (fam X A φ) (contDiffOn_fam hfl)).trans (mul_le_mul' le_rfl ?_)
      rw [Fintype.sum_sum_type]
      have hg : ∀ J : Fin 2 → Fin 2, ∫⁻ s in Ioo 0 S,
          (eLpNorm (fun x : Plane => fam X A φ (.inl J) (s, x)) 2 volume ^ 2 +
            eLpNorm (fun x : Plane => s • fderiv ℝ (fam X A φ (.inl J)) (s, x) es) 2 volume ^ 2) *
              ENNReal.ofReal s⁻¹ ≤ K1 * (4 * F) := by
        intro J
        refine ((h1 _ (memLp_gd X (J 1)) (J 0) S).2).trans (mul_le_mul' le_rfl ?_)
        rw [eLpNorm_gd]
        exact (hG _).trans (le_mul_of_one_le_left' (by norm_num))
      have hp : ∀ J : Fin 2 → Fin 2, ∫⁻ s in Ioo 0 S,
          (eLpNorm (fun x : Plane => fam X A φ (.inr J) (s, x)) 2 volume ^ 2 +
            eLpNorm (fun x : Plane => s • fderiv ℝ (fam X A φ (.inr J)) (s, x) es) 2 volume ^ 2) *
              ENNReal.ofReal s⁻¹ ≤ 1000 * K5 ^ 2 * (4 * F) := by
        intro J
        refine (h5 lam S X A φ hlam h J).trans (mul_le_mul' le_rfl ?_)
        refine (sq_sum_le _).trans ?_
        rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc]
        exact mul_le_mul' le_rfl ((sum_Dφ_le_higgs lam X).trans (mul_le_mul' le_rfl hEF))
      refine (add_le_add (Finset.sum_le_sum fun J _ => hg J)
        (Finset.sum_le_sum fun J _ => hp J)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have hwm : AEMeasurable (fun s : ℝ => ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) :=
      (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable
    have hpt : ∀ s ∈ Ioo 0 S, freqEnv lam S X A φ s ^ 2 * ENNReal.ofReal s⁻¹ ≤
        8 * (maxEnv S (vnorm (fam X A φ)) s ^ 2 * ENNReal.ofReal s⁻¹) +
          2 * E * (ENNReal.ofReal ((s / S) ^ (1 / 500 : ℝ)) * ENNReal.ofReal s⁻¹) := by
      intro s hs
      have hm : maxEnv S (rootProfile X A φ) s ≤ 2 * maxEnv S (vnorm (fam X A φ)) s := by
        have := maxEnv_le_mul_add (S := S) (s := s) (f := rootProfile X A φ) (g := 0)
          (h := vnorm (fam X A φ)) (c := 2) fun r hr => by
            rw [Pi.zero_apply, zero_add]
            exact rootProfile_le X A φ hr.1
        have h00 : maxEnv S (0 : ℝ → ℝ≥0∞) s = 0 := by simp [maxEnv]
        rwa [h00, zero_add] at this
      have ht : (ENNReal.ofReal ((s / S) ^ (1 / 1000 : ℝ)) * Er) ^ 2 =
          ENNReal.ofReal ((s / S) ^ (1 / 500 : ℝ)) * E := by
        have hx : 0 ≤ s / S := (div_pos hs.1 hS).le
        rw [mul_pow, hEr, rpow_half_sq, ← ENNReal.ofReal_pow (Real.rpow_nonneg hx _),
          ← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      have hsq : freqEnv lam S X A φ s ^ 2 ≤
          8 * maxEnv S (vnorm (fam X A φ)) s ^ 2 +
            2 * E * ENNReal.ofReal ((s / S) ^ (1 / 500 : ℝ)) := by
        refine (sq_add_le _ _).trans ?_
        rw [mul_add, ht]
        refine add_le_add ?_ (le_of_eq (by ring))
        refine (mul_le_mul' le_rfl (pow_le_pow_left' hm 2)).trans_eq ?_
        ring
      refine (mul_le_mul' hsq le_rfl).trans_eq ?_
      ring
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
    rw [lintegral_add_left' (f := fun s => 8 * (maxEnv S (vnorm (fam X A φ)) s ^ 2 *
        ENNReal.ofReal s⁻¹))
        ((((aemeasurable_maxEnv S _).pow_const 2).mul hwm).const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEfin),
      lintegral_weight hS (by norm_num), ← hI]
    have h500 : ENNReal.ofReal (1 / 500 : ℝ)⁻¹ = 500 := by norm_num
    rw [h500]
    refine (add_le_add (mul_le_mul' le_rfl hIle) (mul_le_mul' (mul_le_mul' le_rfl hEF)
      le_rfl)).trans ?_
    have e1 : 8 * ((K3 : ℝ≥0∞) * ((4 * K1 + 4000 * K5 ^ 2) * (4 * F))) + 2 * F * 500 =
        ((32 * K3 * (4 * K1 + 4000 * K5 ^ 2) + 1000 : ℝ≥0) : ℝ≥0∞) * F := by
      push_cast
      ring
    rw [e1]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl

/-- Frequency envelopes are uniformly bounded. -/
theorem IsFreqEnvelope.le_fullEnergy {K : ℝ≥0} {lam S : ℝ} {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} {c : ℝ → ℝ≥0∞} (hc : IsFreqEnvelope K lam S X A φ c) {s : ℝ}
    (hs : s ∈ Ioc 0 S) : c s ^ 2 ≤ 2 * K * X.fullEnergy lam := by
  have hs0 : 0 < s := hs.1
  set q : ℝ := (2 : ℝ) ^ (1 / 1000 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hpt : ∀ r ∈ Ioo (s / 2) s,
      c s ^ 2 * ENNReal.ofReal r⁻¹ ≤
        ENNReal.ofReal q ^ 2 * (c r ^ 2 * ENNReal.ofReal r⁻¹) := by
    intro r hr
    have hr0 : 0 < r := (half_pos hs0).trans hr.1
    have hrS : r ∈ Ioc 0 S := ⟨hr0, hr.2.le.trans hs.2⟩
    have hmax : max ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ)) ≤ q := by
      have h1 : r / s ≤ 2 := (div_le_iff₀ hs0).2 (by linarith only [hr.2, hs0])
      have h2 : s / r ≤ 2 := (div_le_iff₀ hr0).2 (by linarith only [hr.1])
      exact max_le (Real.rpow_le_rpow (div_pos hr0 hs0).le h1 (by norm_num))
        (Real.rpow_le_rpow (div_pos hs0 hr0).le h2 (by norm_num))
    have h := (hc.slow s hs r hrS).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hmax) le_rfl)
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' h 2) le_rfl
  have hlog : ∫⁻ r in Ioo (s / 2) s, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log 2) := by
    have h2 : s / 2 ≤ s := (half_le_self hs0.le)
    have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo (s / 2) s) := by
      refine IntegrableOn.mono_set ?_ (Ioo_subset_Icc_self)
      refine ContinuousOn.integrableOn_Icc (continuousOn_id.inv₀ fun r hr => ?_)
      exact ((half_pos hs0).trans_le hr.1).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
        inv_nonneg.2 ((half_pos hs0).trans hr.1).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2,
      integral_inv_of_pos (half_pos hs0) hs0]
    congr 2
    field_simp
  have hsub : Ioo (s / 2) s ⊆ Ioo 0 S := Ioo_subset_Ioo (half_pos hs0).le hs.2
  have h1 : c s ^ 2 * ENNReal.ofReal (Real.log 2) ≤
      ENNReal.ofReal q ^ 2 * (K * X.fullEnergy lam) := by
    rw [← hlog, ← lintegral_const_mul _ (by fun_prop)]
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans hc.energy)
  have h2 : ENNReal.ofReal q ^ 2 ≤ 2 * ENNReal.ofReal (Real.log 2) := by
    have hq2 : q ^ 2 ≤ 2 * Real.log 2 := by
      have h3 : q ^ 2 = (2 : ℝ) ^ (1 / 500 : ℝ) := by
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        norm_num
      have h4 : (2 : ℝ) ^ (1 / 500 : ℝ) ≤ 1 + 1 / 500 * 1 := by
        have h := rpow_one_add_le_one_add_mul_self (s := 1) (p := 1 / 500) (by norm_num)
          (by norm_num) (by norm_num)
        rwa [one_add_one_eq_two] at h
      have h5 := Real.log_two_gt_d9
      rw [h3]
      linarith only [h4, h5]
    rw [← ENNReal.ofReal_pow hq0.le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul two_pos.le]
    exact ENNReal.ofReal_le_ofReal hq2
  have hlog0 : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
  refine (ENNReal.mul_le_mul_iff_left hlog0 ENNReal.ofReal_ne_top).1 ?_
  refine h1.trans ((mul_le_mul' h2 le_rfl).trans_eq ?_)
  ring

end Magnetic
