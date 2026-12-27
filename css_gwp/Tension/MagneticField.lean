module

public import css_gwp.Tension.MagneticField.Basic
public import css_gwp.Magnetic.LinearDefs
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.GaussTension
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Caloric.Slices
import css_gwp.Caloric.DyadicSmoothing.Envelope
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# Section 6: the electromagnetic field at a fixed time

The bounds (6.1) and (6.2) for the magnetic field of an `𝔈`-caloric extension, up to the endpoint
`s = S`. Since `F₁₂` solves the linear heat equation, `∇^{(n)}∇F₁₂(s) = ∇^{(n)} e^{(s/2)Δ}
∇F₁₂(s/2)`, and `∇F₁₂ = -Re(φ̄ 𝐃φ) - ∇G` is bounded in `L²` at the time `s/2`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

variable {T : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

private lemma contDiff_magFieldC_slice (h : IsCaloricFlow T X A φ) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    ContDiff ℝ ∞ fun x : Plane => (magField A (r, x) : ℂ) :=
  contDiff_slice (f := fun z => (magField A z : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_magField (isOpen_slab T) h.ym.smooth)) hr

/-- `∂_j F₁₂ = -Re(φ̄ 𝐃_j φ) - ∂_j G`. -/
private lemma fderiv_magFieldC_slice (h : IsCaloricFlow T X A φ) {r : ℝ} (hr : r ∈ Ioo 0 T)
    (j : Fin 2) (x : Plane) :
    fderiv ℝ (fun y : Plane => (magField A (r, y) : ℂ)) x (e j) =
      -((conj (φ (r, x)) * covD A (ex j) φ (r, x)).re : ℂ) -
        fderiv ℝ (fun z => (gaussField A φ z : ℂ)) (r, x) (ex j) := by
  set G : HPlane → ℂ := fun z => (gaussField A φ z : ℂ) with hG
  have hGs : ContDiffOn ℝ ∞ G (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_gaussField h)
  have hφ : ContDiff ℝ ∞ fun y : Plane => φ (r, y) := contDiff_slice h.smooth hr
  have hGr : ContDiff ℝ ∞ fun y : Plane => G (r, y) := contDiff_slice hGs hr
  have e1 : (fun y : Plane => (magField A (r, y) : ℂ)) = fun y =>
      Complex.ofRealCLM ((1 - ‖φ (r, y)‖ ^ 2) * (1 / 2)) - G (r, y) := by
    funext y
    simp only [hG, gaussField, gaussTension, Complex.ofRealCLM_apply]
    push_cast
    ring
  have h1 : HasFDerivAt (fun y : Plane => φ (r, y)) (fderiv ℝ (fun y => φ (r, y)) x) x :=
    ((hφ.differentiable (by simp)) x).hasFDerivAt
  have h8 := (h1.norm_sq.const_sub 1).mul_const (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun y : Plane => Complex.ofRealCLM ((1 - ‖φ (r, y)‖ ^ 2) * (1 / 2)))
      (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • -(2 • (innerSL ℝ (φ (r, x))).comp
        (fderiv ℝ (fun y => φ (r, y)) x)))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h8
  have h3 : HasFDerivAt (fun y : Plane => G (r, y)) (fderiv ℝ (fun y => G (r, y)) x) x :=
    ((hGr.differentiable (by simp)) x).hasFDerivAt
  have h4 : fderiv ℝ (fun y : Plane => (magField A (r, y) : ℂ)) x =
      Complex.ofRealCLM.comp ((1 / 2 : ℝ) • -(2 • (innerSL ℝ (φ (r, x))).comp
        (fderiv ℝ (fun y => φ (r, y)) x))) - fderiv ℝ (fun y => G (r, y)) x := by
    rw [e1]
    exact (h2.sub h3).fderiv
  rw [h4]
  have h5 : fderiv ℝ (fun y => G (r, y)) x (e j) = fderiv ℝ G (r, x) (ex j) := by
    rw [fderiv_slice ((hGs.contDiffAt ((isOpen_slab T).mem_nhds
      ⟨hr, mem_univ x⟩)).differentiableAt (by simp))]
    rfl
  have h6 : fderiv ℝ (fun y => φ (r, y)) x (e j) = fderiv ℝ φ (r, x) (ex j) := by
    rw [fderiv_slice ((h.smooth.contDiffAt ((isOpen_slab T).mem_nhds
      ⟨hr, mem_univ x⟩)).differentiableAt (by simp))]
    rfl
  have h7 : (conj (φ (r, x)) * covD A (ex j) φ (r, x)).re =
      (fderiv ℝ φ (r, x) (ex j) * conj (φ (r, x))).re := by
    simp only [covD, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
    innerSL_apply_apply, Complex.inner, h5, h6, h7, Complex.ofRealCLM_apply]
  congr 1
  push_cast [smul_eq_mul, nsmul_eq_mul]
  ring

/-- The magnetic field at the time `s` is obtained from the one at the time `s/2` by the heat
flow, and a derivative can be put on the latter. -/
private lemma iterD_magFieldC_slice (h : IsCaloricFlow T X A φ) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (j : Fin 2) (L : List (Fin 2))
    (hg : MemLp (fun x => fderiv ℝ (fun y : Plane => (magField A (s / 2, y) : ℂ)) x (e j)) 2
      volume) :
    iterD e (L ++ [j]) (fun x : Plane => (magField A (s, x) : ℂ)) =
      iterD e L (heat (s / 2)
        (fun x => fderiv ℝ (fun y : Plane => (magField A (s / 2, y) : ℂ)) x (e j))) := by
  have ht : 0 < s / 2 := half_pos hs.1
  have htT : s / 2 ∈ Ioo 0 T := ⟨ht, (half_lt_self hs.1).trans hs.2⟩
  set F : Plane → ℂ := fun y => (X.F y : ℂ) with hF
  have hF2 : MemLp F 2 volume := X.memLp_F.ofReal
  have hheat : ∀ r ∈ Ioo 0 T, (fun x : Plane => (magField A (r, x) : ℂ)) = heat r F := by
    intro r hr
    funext x
    rw [magField_eq_heat h.ym h.mag X.memLp_F hr x]
    simp only [heat, hF]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  set u : Plane → ℂ := fun x => (magField A (s / 2, x) : ℂ) with hu
  have hu2 : MemLp u 2 volume := by
    rw [hu, hheat _ htT]
    exact Heat.memLp_heat ht one_le_two le_rfl hF2
  have hus : ContDiff ℝ ∞ u := contDiff_magFieldC_slice h htT
  have hsemi : (fun x : Plane => (magField A (s, x) : ℂ)) = heat (s / 2) u := by
    rw [hheat s hs, hu, hheat _ htT,
      Heat.heat_heat (Heat.heatAdm_of_memLp one_le_two hF2) ht ht, add_halves]
  rw [iterD_append, hsemi]
  congr 1
  funext x
  exact Heat.fderiv_heat_of_hasWeakPartial (Heat.heatAdm_of_memLp one_le_two hu2)
    (Heat.heatAdm_of_memLp one_le_two hg)
    (SobolevScalar.hasWeakPartial_of_contDiff hus fun _ => rfl) ht x

/-- `‖∇F₁₂(s/2)‖₂ ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹)` for `s ∈ (0, S]`. -/
private lemma eLpNorm_fderiv_magField_half : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ) (s T : ℝ), 0 < lam → IsSmoothExt lam S X A φ → S < T →
    IsSmoothExt lam T X A φ → s ∈ Ioc 0 S →
    ∑ j, eLpNorm (fun x => fderiv ℝ (fun y : Plane => (magField A (s / 2, y) : ℂ)) x (e j)) 2
        volume ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨CD, hCD⟩ := covD_slice_le 2 le_rfl
  obtain ⟨Cg, hCg⟩ := gauss_smoothing 0
  obtain ⟨Cb, hCb⟩ := IsSmoothExt.eLpNorm_scalar_top_half_le
  refine ⟨2 * CD + 8 * Cb * CD + 10 * Cg, fun lam S X A φ s T hlam h hST h' hs => ?_⟩
  obtain ⟨hS, hS1, -, hD, hE⟩ := h.basic hlam
  obtain ⟨hT, -, hF, -, -⟩ := h'.basic hlam
  have hf := h'.toFlow
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hDdef
  set E := ∑ j, eLpNorm (X.dG j) 2 volume with hEdef
  set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
  set W := ENNReal.ofReal S⁻¹ with hW
  set t := s / 2 with htdef
  have ht : 0 < t := half_pos hs.1
  have htT : t ∈ Ioo 0 T := ⟨ht, (half_lt_self hs.1).trans (hs.2.trans_lt hST)⟩
  set mt := eLpNorm (fun x : Plane => φ (t, x)) ⊤ volume with hmt
  have hmtle : mt ≤ m + Cb * D := hCb lam S X A φ s hlam h hs
  set G : HPlane → ℂ := fun z => (gaussField A φ z : ℂ) with hG
  have hGs : ContDiffOn ℝ ∞ G (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_gaussField hf)
  -- the `∇G` term
  have hGsum : ∑ j : Fin 2, eLpNorm (fun x : Plane => fderiv ℝ G (t, x) (ex j)) 2 volume ≤
      Cg * (E + D ^ 2) := by
    have h1 : parNorm 0 (-((2 : ℝ≥0∞)⁻¹).toReal) (0 + 1) 2 G t ≤ Cg * (E + D ^ 2) := by
      refine le_trans ?_ (le_self_add.trans (hCg T X A φ 2 hT hf hF le_rfl))
      exact le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 T) =>
        parNorm 0 (-((2 : ℝ≥0∞)⁻¹).toReal) (0 + 1) 2 G r) t htT
    refine le_of_eq_of_le ?_ h1
    rw [parNorm, show (-((2 : ℝ≥0∞)⁻¹).toReal + ((0 + 1 : ℕ) : ℝ) / 2) = 0 by simp,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      sum_words_snoc 0 fun J => eLpNorm (fun x : Plane => iterCovD 0 ex J G (t, x)) 2 volume]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [iterCovD, covD]
  have hφc : Continuous fun x : Plane => φ (t, x) :=
    (contDiff_slice hf.smooth htT).continuous
  have hterm : ∀ j : Fin 2,
      eLpNorm (fun x => fderiv ℝ (fun y : Plane => (magField A (t, y) : ℂ)) x (e j)) 2 volume ≤
        mt * (CD * D) + eLpNorm (fun x : Plane => fderiv ℝ G (t, x) (ex j)) 2 volume := by
    intro j
    have hDc : Continuous fun x : Plane => covD A (ex j) φ (t, x) :=
      continuous_slice_of_continuousOn_slab
        (contDiffOn_covD (isOpen_slab T) hf.ym.smooth hf.smooth (ex j)).continuousOn htT
    have hGc : Continuous fun x : Plane => fderiv ℝ G (t, x) (ex j) :=
      continuous_slice_of_continuousOn_slab
        ((hGs.continuousOn_fderiv_of_isOpen (isOpen_slab T) (by simp)).clm_apply
          continuousOn_const) htT
    set c : Plane → ℂ := fun x => ((conj (φ (t, x)) * covD A (ex j) φ (t, x)).re : ℂ) with hc
    have hcc : Continuous c := Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp hφc).mul hDc))
    have e1 : (fun x => fderiv ℝ (fun y : Plane => (magField A (t, y) : ℂ)) x (e j)) =
        (-c) - fun x : Plane => fderiv ℝ G (t, x) (ex j) := by
      funext x
      exact fderiv_magFieldC_slice hf htT j x
    have hcle : eLpNorm c 2 volume ≤ mt * (CD * D) := by
      have hφinf : ∀ᵐ x : Plane, ‖φ (t, x)‖ₑ ≤ mt := by
        rw [hmt, eLpNorm_exponent_top hφc.aestronglyMeasurable]
        exact eNorm_ae_le_eLpNormEssSup _ _
      have h2 : eLpNorm c 2 volume ≤
          mt * eLpNorm (fun x : Plane => covD A (ex j) φ (t, x)) 2 volume := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hcc.aestronglyMeasurable ?_
        filter_upwards [hφinf] with x hx
        have h3 : ‖c x‖ₑ ≤ ‖φ (t, x)‖ₑ * ‖covD A (ex j) φ (t, x)‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hc]
          simp only [Complex.norm_real, Real.norm_eq_abs]
          exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
        exact h3.trans (mul_le_mul_left hx _)
      refine h2.trans (mul_le_mul_right ?_ _)
      have h4 := hCD T X A φ hT hf hF t htT j
      rwa [show (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = 0 by simp, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul] at h4
    rw [e1]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [eLpNorm_neg]
    exact add_le_add hcle le_rfl
  have hD2 : D ^ 2 ≤ 4 * W := h.dNorm_sq_le hlam
  have hEW : E ≤ 2 * W := by
    refine hE.trans ?_
    rw [hW, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hS hS1.le (by norm_num)
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  calc 2 * (mt * (CD * D)) + ∑ j : Fin 2, eLpNorm (fun x : Plane => fderiv ℝ G (t, x) (ex j)) 2
          volume
      ≤ 2 * ((m + Cb * D) * (CD * D)) + Cg * (2 * W + 4 * W) := by
        gcongr
        exact hGsum.trans (by gcongr)
    _ = 2 * CD * (m * D) + 2 * Cb * CD * D ^ 2 + 6 * Cg * W := by ring
    _ ≤ 2 * CD * (m * D) + 2 * Cb * CD * (4 * W) + 6 * Cg * W := by gcongr
    _ = 2 * CD * (m * D) + (8 * Cb * CD + 6 * Cg) * W := by ring
    _ ≤ (2 * CD + 8 * Cb * CD + 10 * Cg : ℝ≥0) * (m * D) +
          (2 * CD + 8 * Cb * CD + 10 * Cg : ℝ≥0) * W := by
        push_cast
        gcongr ?_ * _ + ?_ * _
        · exact le_add_right (le_add_right le_rfl)
        · rw [add_assoc]
          exact le_add_left (add_le_add le_rfl (mul_le_mul_left (by norm_num) _))
    _ = _ := by rw [mul_add]

/-- **The bound (6.2)** for the derivatives of the magnetic field: for `2 ≤ p ≤ ∞` and every
`s ∈ (0, S]`,
`‖s^{-1/p} (s^{1/2}∇)^{(n+1)} F₁₂(s)‖_p ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹)`. -/
theorem core_magField_Lp (n : ℕ) : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (s : ℝ) (p : ℝ≥0∞), 0 < lam → 0 < S → IsSmoothExt lam S X A φ →
    s ∈ Ioc 0 S → 2 ≤ p →
    parNorm 0 (-(p⁻¹).toReal) (n + 1) p (fun z => (magField A z : ℂ)) s ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨Cn, hCn⟩ := heat_smoothing n
  obtain ⟨Ch, hCh⟩ := eLpNorm_fderiv_magField_half
  refine ⟨2 ^ (n + 1) * Cn * Ch, fun lam S X A φ s p hlam _ h hs hp => ?_⟩
  obtain ⟨T, hST, h'⟩ := h.exists_longer hlam
  have hf := h'.toFlow
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hST⟩
  set R := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
    ENNReal.ofReal S⁻¹ with hR
  set g : Fin 2 → Plane → ℂ := fun j x =>
    fderiv ℝ (fun y : Plane => (magField A (s / 2, y) : ℂ)) x (e j) with hg
  have hsum : ∑ j, eLpNorm (g j) 2 volume ≤ Ch * R := hCh lam S X A φ s T hlam h hST h' hs
  have hfin : Ch * R ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (h.eLpNorm_scalar_top_ne_top hlam hs) X.dNorm_ne_top,
        ENNReal.ofReal_ne_top⟩)
  have hgm : ∀ j, MemLp (g j) 2 volume := fun j => by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 ?_)
    exact ne_top_of_le_ne_top hfin
      ((Finset.single_le_sum (f := fun j => eLpNorm (g j) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans hsum)
  set b : ℝ := -(p⁻¹).toReal + ((n + 1 : ℕ) : ℝ) / 2 with hb
  have hp0 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  have hp2 : (p⁻¹).toReal ≤ 1 / 2 := by
    have h1 := ENNReal.toReal_mono (a := p⁻¹) (b := 2⁻¹) (by simp) (ENNReal.inv_le_inv.2 hp)
    simpa using h1
  have hbeq : b = ((2 : ℝ≥0∞)⁻¹).toReal - (p⁻¹).toReal + (n : ℝ) / 2 := by
    rw [hb, show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp]
    push_cast
    ring
  have hb0 : 0 ≤ b := by
    rw [hb]
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hbn : b ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hb]
    linarith
  have hsb : ENNReal.ofReal (s ^ b) ≤ 2 ^ (n + 1) * ENNReal.ofReal ((s / 2) ^ b) := by
    have h1 : s ^ b = 2 ^ b * (s / 2) ^ b := by
      rw [← Real.mul_rpow (by norm_num) (by linarith [hs.1])]
      congr 1
      ring
    have h2 : (2 : ℝ) ^ b ≤ 2 ^ (n + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n + 1)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hbn
    have h3 : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h1, h3, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith [hs.1]) _))
  have hkey : ∀ j : Fin 2, ENNReal.ofReal ((s / 2) ^ b) *
      ∑ L : Fin n → Fin 2, eLpNorm (iterD e (List.ofFn L ++ [j])
        (fun x : Plane => (magField A (s, x) : ℂ))) p volume ≤ Cn * eLpNorm (g j) 2 volume := by
    intro j
    have h1 := hCn p 2 (g j) (s / 2) one_le_two hp (hgm j) (half_pos hs.1)
    rw [← hbeq] at h1
    refine le_of_eq_of_le ?_ h1
    unfold gradNorm
    congr 1
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [iterD_magFieldC_slice hf hsT j (List.ofFn L) (hgm j)]
  rw [parNorm_magField_eq_sum hf.ym.smooth hsT, ← hb,
    sum_words_snoc n fun J => eLpNorm (iterD e J (fun x : Plane => (magField A (s, x) : ℂ))) p
      volume]
  calc _ ≤ (2 ^ (n + 1) * ENNReal.ofReal ((s / 2) ^ b)) * ∑ j : Fin 2,
          ∑ L : Fin n → Fin 2, eLpNorm (iterD e (List.ofFn L ++ [j])
            (fun x : Plane => (magField A (s, x) : ℂ))) p volume := mul_le_mul_left hsb _
    _ = 2 ^ (n + 1) * ∑ j : Fin 2, ENNReal.ofReal ((s / 2) ^ b) *
          ∑ L : Fin n → Fin 2, eLpNorm (iterD e (List.ofFn L ++ [j])
            (fun x : Plane => (magField A (s, x) : ℂ))) p volume := by
        rw [mul_assoc, Finset.mul_sum (s := Finset.univ (α := Fin 2))]
    _ ≤ 2 ^ (n + 1) * ∑ j : Fin 2, Cn * eLpNorm (g j) 2 volume := by
        exact mul_le_mul_right (Finset.sum_le_sum fun j _ => hkey j) _
    _ ≤ 2 ^ (n + 1) * (Cn * (Ch * R)) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = _ := by push_cast; ring

/-- **The bound (6.1)** for the magnetic field: for every `s ∈ (0, S]`,
`‖(s^{1/2}∇)^{(n)} F₁₂(s)‖_∞ ≤ C (‖φ(s)‖²_∞ + min(‖G(s)‖_∞, ‖Ḡ‖_∞) + S⁻¹)`. -/
theorem core_magField_uniform (n : ℕ) : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (s : ℝ), 0 < lam → 0 < S → IsSmoothExt lam S X A φ → s ∈ Ioc 0 S →
    parNorm 0 0 n ⊤ (fun z => (magField A z : ℂ)) s ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ^ 2 +
        min (eLpNorm (fun x : Plane => gaussField A φ (s, x)) ⊤ volume) (eLpNorm X.G ⊤ volume) +
        ENNReal.ofReal S⁻¹) := by
  cases n with
  | zero =>
    obtain ⟨Cg, hCg⟩ := IsSmoothExt.eLpNorm_gauss_top_le
    refine ⟨1 + 4 * Cg, fun lam S X A φ s hlam _ h hs => ?_⟩
    obtain ⟨hS, hS1, -⟩ := h.basic hlam
    obtain ⟨T, hST, h'⟩ := h.exists_longer hlam
    have hf := h'.toFlow
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hST⟩
    set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
    set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
    set gs := eLpNorm (fun x : Plane => gaussField A φ (s, x)) ⊤ volume with hgs
    set g0 := eLpNorm X.G ⊤ volume with hg0
    set W := ENNReal.ofReal S⁻¹ with hW
    have hgsle : gs ≤ g0 + Cg * D ^ 2 := hCg lam S X A φ s hlam h hs
    have hD2 : D ^ 2 ≤ 4 * W := h.dNorm_sq_le hlam
    have hW1 : 1 ≤ W := by
      rw [hW, ENNReal.one_le_ofReal]
      exact (one_le_inv₀ hS).2 hS1.le
    have hφ : ContDiff ℝ ∞ fun x : Plane => φ (s, x) := contDiff_slice hf.smooth hsT
    have hGc : Continuous fun x : Plane => gaussField A φ (s, x) :=
      continuous_slice_of_continuousOn_slab (contDiffOn_gaussField hf).continuousOn hsT
    have hFc := (contDiff_magFieldC_slice hf hsT).continuous
    have hF : parNorm 0 0 0 ⊤ (fun z => (magField A z : ℂ)) s =
        eLpNorm (fun x : Plane => (magField A (s, x) : ℂ)) ⊤ volume := by
      simp [parNorm]
    have hmae : ∀ᵐ x : Plane, ‖φ (s, x)‖ₑ ≤ m := by
      rw [hm, eLpNorm_exponent_top hφ.continuous.aestronglyMeasurable]
      exact eNorm_ae_le_eLpNormEssSup _ _
    have hgae : ∀ᵐ x : Plane, ‖gaussField A φ (s, x)‖ₑ ≤ gs := by
      rw [hgs, eLpNorm_exponent_top hGc.aestronglyMeasurable]
      exact eNorm_ae_le_eLpNormEssSup _ _
    have h1 : eLpNorm (fun x : Plane => (magField A (s, x) : ℂ)) ⊤ volume ≤ 1 + m ^ 2 + gs := by
      rw [eLpNorm_exponent_top hFc.aestronglyMeasurable]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hmae, hgae] with x hx hg
      have e1 : (magField A (s, x) : ℂ) =
          (((1 - ‖φ (s, x)‖ ^ 2) / 2 : ℝ) : ℂ) - (gaussField A φ (s, x) : ℂ) := by
        rw [← Complex.ofReal_sub]
        congr 1
        simp only [gaussField, gaussTension]
        ring
      have e2 : ‖(((1 - ‖φ (s, x)‖ ^ 2) / 2 : ℝ) : ℂ)‖ₑ ≤ 1 + ‖φ (s, x)‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ofReal_norm (φ (s, x)), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
          Complex.norm_real, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [sq_nonneg ‖φ (s, x)‖]
      have e3 : ‖(gaussField A φ (s, x) : ℂ)‖ₑ = ‖gaussField A φ (s, x)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      rw [e1]
      refine eNorm_sub_le.trans (add_le_add (e2.trans ?_) (e3.trans_le hg))
      gcongr
    have h2 : gs ≤ min gs g0 + Cg * D ^ 2 := by
      rw [← min_add_add_right]
      exact le_min le_self_add hgsle
    rw [hF]
    calc _ ≤ 1 + m ^ 2 + (min gs g0 + Cg * (4 * W)) :=
          h1.trans (add_le_add le_rfl (h2.trans (by gcongr)))
      _ ≤ W + m ^ 2 + (min gs g0 + Cg * (4 * W)) := by gcongr
      _ = m ^ 2 + min gs g0 + (1 + 4 * Cg) * W := by ring
      _ ≤ (1 + 4 * Cg : ℝ≥0) * (m ^ 2 + min gs g0) + (1 + 4 * Cg : ℝ≥0) * W := by
          push_cast
          gcongr
          exact le_mul_of_one_le_left zero_le le_self_add
      _ = _ := by rw [← mul_add]
  | succ n =>
    obtain ⟨C, hC⟩ := core_magField_Lp n
    refine ⟨5 * C, fun lam S X A φ s hlam hS h hs => ?_⟩
    have h1 := hC lam S X A φ s ⊤ hlam hS h hs le_top
    rw [ENNReal.inv_top, ENNReal.toReal_zero, neg_zero] at h1
    set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
    set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
    set W := ENNReal.ofReal S⁻¹ with hW
    set μ := min (eLpNorm (fun x : Plane => gaussField A φ (s, x)) ⊤ volume)
      (eLpNorm X.G ⊤ volume) with hμ
    have hD2 : D ^ 2 ≤ 4 * W := h.dNorm_sq_le hlam
    have h2 : m * D ≤ m ^ 2 + D ^ 2 := by
      rcases le_total m D with hle | hle
      · rw [sq D]
        exact (mul_le_mul_left hle _).trans le_add_self
      · rw [sq m]
        exact (mul_le_mul_right hle _).trans le_self_add
    have h3 : m * D + W ≤ 5 * (m ^ 2 + μ + W) :=
      calc m * D + W ≤ m ^ 2 + 4 * W + W := add_le_add (h2.trans (by gcongr)) le_rfl
        _ = m ^ 2 + 5 * W := by ring
        _ ≤ 5 * m ^ 2 + 5 * μ + 5 * W := by
            gcongr
            exact (le_mul_of_one_le_left zero_le (by norm_num)).trans le_self_add
        _ = _ := by ring
    refine h1.trans ((mul_le_mul_right h3 _).trans_eq ?_)
    push_cast
    ring

end Magnetic
