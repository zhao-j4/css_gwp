module

public import css_gwp.Conservation.WeakVorticity
public import css_gwp.Magnetic.BiotSavart

/-!
# The modified Biot–Savart law (Appendix A, (A.7))

For a configuration of `𝔈` the divergence free part of `A + J`, where `J = Im(φ̄ 𝐃φ)`, is
`∇^{-1} ω = (-∂₂ Δ⁻¹ ω, ∂₁ Δ⁻¹ ω)`, with `ω` the vorticity.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Sums of `L^p` functions -/

/-- `f` is a.e. the sum of a function in `L¹` and a function in `L^M`. -/
private def SumLp (M : ℝ≥0∞) (f : Plane → ℝ) : Prop :=
  ∃ g h : Plane → ℝ, MemLp g 1 volume ∧ MemLp h M volume ∧ f =ᵐ[volume] fun x => g x + h x

private lemma SumLp.add {M : ℝ≥0∞} {f f' : Plane → ℝ} (hf : SumLp M f) (hf' : SumLp M f') :
    SumLp M fun x => f x + f' x := by
  obtain ⟨g, h, hg, hh, e⟩ := hf
  obtain ⟨g', h', hg', hh', e'⟩ := hf'
  refine ⟨fun x => g x + g' x, fun x => h x + h' x, hg.add hg', hh.add hh', ?_⟩
  filter_upwards [e, e'] with x hx hx'
  rw [hx, hx']
  ring

private lemma SumLp.neg {M : ℝ≥0∞} {f : Plane → ℝ} (hf : SumLp M f) :
    SumLp M fun x => -f x := by
  obtain ⟨g, h, hg, hh, e⟩ := hf
  refine ⟨fun x => -g x, fun x => -h x, hg.neg, hh.neg, ?_⟩
  filter_upwards [e] with x hx
  rw [hx]
  ring

/-- A function in `L^p`, `1 ≤ p ≤ M < ∞`, splits into its large values, in `L¹`, and its small
values, in `L^M`. -/
private lemma sumLp_of_memLp {p M : ℝ≥0∞} (hp : 1 ≤ p) (hpM : p ≤ M) (hM : M ≠ ⊤)
    {f : Plane → ℝ} (hf : MemLp f p volume) : SumLp M f := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top hM hpM
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le (hp.trans hpM)).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hpMr : p.toReal ≤ M.toReal := ENNReal.toReal_mono hM hpM
  set c : ℝ → ℝ := {t : ℝ | 1 < ‖t‖}.indicator id with hc
  have hcm : Measurable c :=
    measurable_id.indicator (isOpen_lt continuous_const continuous_norm).measurableSet
  have hgm : AEStronglyMeasurable (fun x => c (f x)) volume :=
    (hcm.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hhm : AEStronglyMeasurable (fun x => f x - c (f x)) volume :=
    hf.aestronglyMeasurable.sub hgm
  have hint := hf.integrable_norm_rpow hp0 hpt
  refine ⟨fun x => c (f x), fun x => f x - c (f x), ?_, ?_,
    Eventually.of_forall fun x => by ring⟩
  · rw [memLp_one_iff_integrable]
    refine hint.mono' hgm (Eventually.of_forall fun x => ?_)
    by_cases h : 1 < ‖f x‖
    · rw [hc, indicator_of_mem (s := {t : ℝ | 1 < ‖t‖}) h]
      exact Real.self_le_rpow_of_one_le h.le hp1
    · rw [hc, indicator_of_notMem (s := {t : ℝ | 1 < ‖t‖}) h, norm_zero]
      positivity
  · rw [← integrable_norm_rpow_iff hhm hM0 hM]
    refine hint.mono' ((hhm.norm.aemeasurable.pow_const _).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases h : 1 < ‖f x‖
    · rw [hc, indicator_of_mem (s := {t : ℝ | 1 < ‖t‖}) h, id, sub_self, norm_zero,
        Real.zero_rpow (zero_lt_one.trans_le (hp1.trans hpMr)).ne']
      positivity
    · rw [hc, indicator_of_notMem (s := {t : ℝ | 1 < ‖t‖}) h, sub_zero]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (not_lt.1 h)
        (zero_le_one.trans hp1) hpMr

/-! ### (A.7) -/

/-- (A.7). `Bⱼ = (ℙ^df A)_j`, `P₁ + P₂ = ℙ^df J`, for the charge current `J = J₁ + J₂` in
`L² + L^{4/3}`, and `∇^{-1} ω = (-∂₂ Δ⁻¹ ω, ∂₁ Δ⁻¹ ω)`. -/
theorem modified_biot_savart (X : FEConfig) {B C J₁ J₂ P₁ P₂ Q₁ Q₂ : Fin 2 → Plane → ℝ}
    (hA : IsHelmholtz 4 X.a B C) (hJ : ∀ k, X.current k =ᵐ[volume] fun x => J₁ k x + J₂ k x)
    (h₁ : IsHelmholtz 2 J₁ P₁ Q₁) (h₂ : IsHelmholtz (4 / 3) J₂ P₂ Q₂) :
    B 0 =ᵐ[volume] (fun x => -gradInvLap 1 X.vort x - (P₁ 0 x + P₂ 0 x)) ∧
      B 1 =ᵐ[volume] fun x => gradInvLap 0 X.vort x - (P₁ 1 x + P₂ 1 x) := by
  obtain ⟨hvi, hcurl⟩ := vorticity_identity X
  have hv : MemLp X.vort 1 volume := memLp_one_iff_integrable.2 hvi
  have h43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h43' : (4 / 3 : ℝ≥0∞) ≤ 4 := by
    refine ENNReal.div_le_of_le_mul ?_
    norm_num
  set W : Fin 2 → Plane → ℝ := fun k x => B k x + P₁ k x + P₂ k x with hW
  set K : Fin 2 → Plane → ℝ :=
    ![fun x => -gradInvLap 1 X.vort x, gradInvLap 0 X.vort] with hK
  set D : Fin 2 → Plane → ℝ := fun k x => W k x - K k x with hD
  have lB : ∀ k, LocallyIntegrable (B k) volume := fun k =>
    (hA.memLp_df k).locallyIntegrable (by norm_num)
  have lC : ∀ k, LocallyIntegrable (C k) volume := fun k =>
    (hA.memLp_cf k).locallyIntegrable (by norm_num)
  have lP₁ : ∀ k, LocallyIntegrable (P₁ k) volume := fun k =>
    (h₁.memLp_df k).locallyIntegrable (by norm_num)
  have lQ₁ : ∀ k, LocallyIntegrable (Q₁ k) volume := fun k =>
    (h₁.memLp_cf k).locallyIntegrable (by norm_num)
  have lP₂ : ∀ k, LocallyIntegrable (P₂ k) volume := fun k =>
    (h₂.memLp_df k).locallyIntegrable h43
  have lQ₂ : ∀ k, LocallyIntegrable (Q₂ k) volume := fun k =>
    (h₂.memLp_cf k).locallyIntegrable h43
  have lW : ∀ k, LocallyIntegrable (W k) volume := fun k => ((lB k).add (lP₁ k)).add (lP₂ k)
  have lG : ∀ k, LocallyIntegrable (gradInvLap k X.vort) volume := fun k =>
    locallyIntegrable_gradInvLap le_rfl (by norm_num) hv k
  have lK : ∀ k, LocallyIntegrable (K k) volume :=
    Fin.forall_fin_two.2 ⟨(lG 1).neg, lG 0⟩
  have lD : ∀ k, LocallyIntegrable (D k) volume := fun k => (lW k).sub (lK k)
  -- `D` is divergence free and curl free
  have key : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * D 0 x + fderiv ℝ η x (e 1) * D 1 x) = 0 ∧
      ∫ x, (fderiv ℝ η x (e 0) * D 1 x - fderiv ℝ η x (e 1) * D 0 x) = 0 := by
    intro η hη hc
    have i : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (Z k) volume) →
        Integrable (fun x => fderiv ℝ η x (e 0) * Z 0 x + fderiv ℝ η x (e 1) * Z 1 x) :=
      fun Z hZ => (integrable_dirD_mul hη hc (hZ 0) _).add (integrable_dirD_mul hη hc (hZ 1) _)
    have j : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (Z k) volume) →
        Integrable (fun x => fderiv ℝ η x (e 0) * Z 1 x - fderiv ℝ η x (e 1) * Z 0 x) :=
      fun Z hZ => (integrable_dirD_mul hη hc (hZ 1) _).sub (integrable_dirD_mul hη hc (hZ 0) _)
    -- divergence
    have divW : ∫ x, (fderiv ℝ η x (e 0) * W 0 x + fderiv ℝ η x (e 1) * W 1 x) = 0 := by
      have e1 : (fun x => fderiv ℝ η x (e 0) * W 0 x + fderiv ℝ η x (e 1) * W 1 x) = fun x =>
          (fderiv ℝ η x (e 0) * B 0 x + fderiv ℝ η x (e 1) * B 1 x) +
          (fderiv ℝ η x (e 0) * P₁ 0 x + fderiv ℝ η x (e 1) * P₁ 1 x) +
          (fderiv ℝ η x (e 0) * P₂ 0 x + fderiv ℝ η x (e 1) * P₂ 1 x) := by
        funext x; simp only [hW]; ring
      have s : Integrable fun x => (fderiv ℝ η x (e 0) * B 0 x + fderiv ℝ η x (e 1) * B 1 x) +
          (fderiv ℝ η x (e 0) * P₁ 0 x + fderiv ℝ η x (e 1) * P₁ 1 x) := (i B lB).add (i P₁ lP₁)
      rw [e1, integral_add s (i P₂ lP₂), integral_add (i B lB) (i P₁ lP₁), hA.div_free η hη hc,
        h₁.div_free η hη hc, h₂.div_free η hη hc, add_zero, add_zero]
    have divK : ∫ x, (fderiv ℝ η x (e 0) * K 0 x + fderiv ℝ η x (e 1) * K 1 x) = 0 := by
      have e1 : (fun x => fderiv ℝ η x (e 0) * K 0 x + fderiv ℝ η x (e 1) * K 1 x) = fun x =>
          -(fderiv ℝ η x (e 0) * gradInvLap 1 X.vort x
            - fderiv ℝ η x (e 1) * gradInvLap 0 X.vort x) := by
        funext x
        simp only [hK, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1, integral_neg, integral_fderiv_mul_gradInvLap_curl le_rfl (by norm_num) hv hη hc,
        neg_zero]
    -- curl
    have curlK : ∫ x, (fderiv ℝ η x (e 0) * K 1 x - fderiv ℝ η x (e 1) * K 0 x) =
        -∫ x, η x * X.vort x := by
      have e1 : (fun x => fderiv ℝ η x (e 0) * K 1 x - fderiv ℝ η x (e 1) * K 0 x) = fun x =>
          fderiv ℝ η x (e 0) * gradInvLap 0 X.vort x
            + fderiv ℝ η x (e 1) * gradInvLap 1 X.vort x := by
        funext x
        simp only [hK, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1, integral_fderiv_mul_gradInvLap le_rfl (by norm_num) hv hη hc]
    have curlW : ∫ x, (fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x) =
        -∫ x, η x * X.vort x := by
      rw [← hcurl.2 η hη hc]
      have hae : ∀ k, (fun x => X.a k x + X.current k x) =ᵐ[volume] fun x =>
          W k x + (C k x + Q₁ k x + Q₂ k x) := by
        intro k
        filter_upwards [hA.add k, hJ k, h₁.add k, h₂.add k] with x e1 e2 e3 e4
        simp only [hW, e1, e2, e3, e4]
        ring
      have e2 : (fun x => fderiv ℝ η x (e 0) * (X.a 1 x + X.current 1 x)
            - fderiv ℝ η x (e 1) * (X.a 0 x + X.current 0 x)) =ᵐ[volume] fun x =>
          (fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x) +
          (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) +
          (fderiv ℝ η x (e 0) * Q₁ 1 x - fderiv ℝ η x (e 1) * Q₁ 0 x) +
          (fderiv ℝ η x (e 0) * Q₂ 1 x - fderiv ℝ η x (e 1) * Q₂ 0 x) := by
        filter_upwards [hae 0, hae 1] with x e0 e1
        rw [e0, e1]
        ring
      have s1 : Integrable fun x => (fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x) +
          (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) := (j W lW).add (j C lC)
      have s2 : Integrable fun x => (fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x) +
          (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) +
          (fderiv ℝ η x (e 0) * Q₁ 1 x - fderiv ℝ η x (e 1) * Q₁ 0 x) := s1.add (j Q₁ lQ₁)
      rw [integral_congr_ae e2, integral_add s2 (j Q₂ lQ₂), integral_add s1 (j Q₁ lQ₁),
        integral_add (j W lW) (j C lC), hA.curl_free η hη hc, h₁.curl_free η hη hc,
        h₂.curl_free η hη hc, add_zero, add_zero, add_zero]
    constructor
    · have e1 : (fun x => fderiv ℝ η x (e 0) * D 0 x + fderiv ℝ η x (e 1) * D 1 x) = fun x =>
          (fderiv ℝ η x (e 0) * W 0 x + fderiv ℝ η x (e 1) * W 1 x)
            - (fderiv ℝ η x (e 0) * K 0 x + fderiv ℝ η x (e 1) * K 1 x) := by
        funext x; simp only [hD]; ring
      rw [e1, integral_sub (i W lW) (i K lK), divW, divK, sub_self]
    · have e1 : (fun x => fderiv ℝ η x (e 0) * D 1 x - fderiv ℝ η x (e 1) * D 0 x) = fun x =>
          (fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x)
            - (fderiv ℝ η x (e 0) * K 1 x - fderiv ℝ η x (e 1) * K 0 x) := by
        funext x; simp only [hD]; ring
      rw [e1, integral_sub (j W lW) (j K lK), curlW, curlK, sub_self]
  -- `D` is weakly harmonic and a sum of functions in Lebesgue spaces
  have hD0 : ∀ j, D j =ᵐ[volume] 0 := by
    intro j
    obtain ⟨_, G₁, G₂, m, hm1, hmt, hG1, hG2, hG⟩ :=
      exists_gradInvLap_decomp le_rfl (by norm_num) hv (1 - j)
    set M : ℝ≥0∞ := max 4 m with hM
    have hMt : M ≠ ⊤ := max_lt (by norm_num) hmt.lt_top |>.ne
    have h4M : (4 : ℝ≥0∞) ≤ M := le_max_left _ _
    have hsW : SumLp M (W j) := by
      refine ((sumLp_of_memLp (by norm_num) h4M hMt (hA.memLp_df j)).add
        (sumLp_of_memLp (by norm_num) ?_ hMt (h₁.memLp_df j))).add
        (sumLp_of_memLp h43 (h43'.trans h4M) hMt (h₂.memLp_df j))
      exact le_trans (by norm_num) h4M
    have hsG : SumLp M (gradInvLap (1 - j) X.vort) := by
      obtain ⟨g, h, hg, hh, he⟩ := (sumLp_of_memLp le_rfl (le_trans (by norm_num) h4M) hMt
        hG1).add (sumLp_of_memLp hm1 (le_max_right 4 m) hMt hG2)
      exact ⟨g, h, hg, hh, hG.trans he⟩
    have hsD : SumLp M (D j) := by
      fin_cases j
      · have e1 : D 0 = fun x => W 0 x + gradInvLap 1 X.vort x := by
          funext x; simp only [hD, hK, Matrix.cons_val_zero, sub_neg_eq_add]
        simp only [Fin.zero_eta, e1]
        exact hsW.add hsG
      · have e1 : D 1 = fun x => W 1 x + -gradInvLap 0 X.vort x := by
          funext x
          simp only [hD, hK, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_eq_add_neg]
        simp only [Fin.mk_one, e1]
        exact hsW.add hsG.neg
    obtain ⟨g, h, hg, hh, he⟩ := hsD
    refine ae_eq_zero_of_weakly_harmonic_add (p₁ := 1) (p₂ := M) (p₃ := 1) le_rfl
      ENNReal.one_ne_top (le_trans (by norm_num) h4M) hMt le_rfl ENNReal.one_ne_top hg hh
      (MemLp.zero (p := 1)) (by simpa using he) (fun ψ hψ hψc => ?_)
    exact integral_mul_lap_eq_zero_of_div_curl_free lD (fun η hη hc => (key η hη hc).1)
      (fun η hη hc => (key η hη hc).2) j hψ hψc
  constructor
  · filter_upwards [hD0 0] with x hx
    simp only [hD, hW, hK, Matrix.cons_val_zero, Pi.zero_apply] at hx
    linarith
  · filter_upwards [hD0 1] with x hx
    simp only [hD, hW, hK, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hx
    linarith

end Magnetic
