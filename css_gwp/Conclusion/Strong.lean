module

public import css_gwp.Conclusion.Weak
public import css_gwp.Conclusion.Envelopes
import css_gwp.Conclusion.Basic
import css_gwp.Conclusion.Strong.Basic
import css_gwp.Caloric.MagneticPotential
import css_gwp.Caloric.MetricEquivalence
import css_gwp.Tension.Main.Slices
import css_gwp.Energy.Global
import css_gwp.Energy.Envelope

/-!
# Strong convergence in Section 11

For smooth solutions in caloric-temporal gauge whose data converge, the covariant Hessians are
Cauchy in `C_t L²_{ds/s} L²_x`, and the solutions are Cauchy in `C_t([0, T] → 𝔈)` (the display
`(11.3)` of the paper).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- (11.3), the covariant Hessians are Cauchy in `C_t([0, T]; L²_{ds/s}(0, S) L²_x)`. -/
theorem ct_high_cauchy {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S) (N : ℕ)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) :
    Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T, ∑ m ∈ Finset.range (N + 1),
      scaleNorm (Ioo 0 S) 2 (pathNormDiff ((A p.1).slice t) ((A p.2).slice t) (-(1 / 2)) (m + 2) 2
        (dslice (φ p.1) t) (dslice (φ p.2) t))) atTop (𝓝 0) := by
  obtain ⟨K, c, henv, -, htail⟩ := ct_envelopes hlam hT hS h
  obtain ⟨C₀, _C, hglob⟩ := global_covariant_bounds hlam K hS
  obtain ⟨κ, hκ, hb⟩ := hglob Γ
  have hweak := ct_weak_cauchy hlam hT hS (N := N + 2) (M := 1) le_rfl (by omega) (by omega) h
  set B : ℝ≥0∞ := C₀ N * ENNReal.ofReal (Real.exp (κ * T)) with hBdef
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hcm : ∀ n, AEMeasurable (c n) (volume.restrict (Ioo 0 S)) := fun n =>
    (((henv n).toIsEnvelope.strong_continuousOn).mono Ioo_subset_Ioc_self).aemeasurable
      measurableSet_Ioo
  -- the bound of one solution for low heat-times
  have hlow : ∀ n, ∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 S, ∀ m ∈ Finset.range (N + 1),
      pathNorm ((A n).slice t) (-(1 / 2)) (m + 2) 2 (dslice (φ n) t) s ≤ B * c n s := by
    intro n t ht s hs m hm
    have h1 := (hb T (A n) (φ n) (X n) (c n) hT (h.sol n).dp (h.gauss n) (henv n)).2.1 N t ht
      s hs
    refine (Finset.single_le_sum (f := fun m => pathNorm ((A n).slice t) (-(1 / 2)) (m + 2) 2
      (dslice (φ n) t) s) (fun _ _ => zero_le) hm).trans (h1.trans ?_)
    rw [hBdef, mul_right_comm]
    refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
      le_rfl
    exact mul_le_mul_of_nonneg_left ht.2 hκ.le
  refine strong_tendsto_zero fun ε hε hεt => ?_
  -- the choice of the splitting heat-time
  set D : ℝ≥0∞ := (N + 1 : ℕ) * (B + B) with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨hB, hB⟩)
  set η : ℝ≥0∞ := ε / (D + 1) with hη
  have hD1 : D + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hDt, ENNReal.one_ne_top⟩
  have hη0 : 0 < η := ENNReal.div_pos hε.ne' hD1
  obtain ⟨r, hr, htl⟩ := htail (η ^ (2 : ℝ)) (ENNReal.rpow_pos hη0
    (ENNReal.div_ne_top hεt (by simp)))
  have htl' : ∀ n, (∫⁻ s in Ioo 0 r, c n s ^ 2 * ENNReal.ofReal s⁻¹) ^ (1 / 2 : ℝ) ≤ η := by
    intro n
    refine (ENNReal.rpow_le_rpow (htl n) (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  set Kr : ℝ≥0∞ := ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) with hKr
  set W : ℕ × ℕ → ℝ≥0∞ := fun p => ⨆ t ∈ Icc 0 T, distPathE0 (N + 2) 1 S (X p.1 t 0) (X p.2 t 0)
    ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t) (dslice (φ p.2) t) with hW
  refine ⟨fun p => (N + 1 : ℕ) * (Kr * W p), ?_, fun p => iSup₂_le fun t ht => ?_⟩
  · have h1 := ENNReal.Tendsto.const_mul (a := ((N + 1 : ℕ) : ℝ≥0∞))
      (ENNReal.Tendsto.const_mul (a := Kr) hweak (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr (ENNReal.natCast_ne_top _))
    simpa only [mul_zero] using h1
  have key : ∀ m ∈ Finset.range (N + 1),
      scaleNorm (Ioo 0 S) 2 (pathNormDiff ((A p.1).slice t) ((A p.2).slice t) (-(1 / 2)) (m + 2) 2
        (dslice (φ p.1) t) (dslice (φ p.2) t)) ≤ (B + B) * η + Kr * W p := by
    intro m hm
    have hlowm := (h.sol p.1).dp.strong_aemeasurable_diff (h.sol p.2).dp hT hS ht 0 (m + 2)
    refine (strong_split hr hB (K := Kr) ENNReal.ofReal_ne_top
      ((h.sol p.1).dp.strong_aemeasurable_diff (h.sol p.2).dp hT hS ht _ _) (hcm p.1) (hcm p.2)
      hlowm (fun s hs => ?_) (fun s hs => ?_)).trans ?_
    · have hs' : s ∈ Ioc 0 S := ⟨hs.1, (hs.2.trans hr.2).le⟩
      exact (strong_pathNormDiff_le _ _ _ _ _ _ _).trans
        (add_le_add (hlow p.1 t ht s hs' m hm) (hlow p.2 t ht s hs' m hm))
    · exact strong_pathNormDiff_high_le _ _ _ _ _ hr.1 hs.1
    rw [add_mul]
    refine add_le_add (add_le_add (mul_le_mul' le_rfl (htl' _)) (mul_le_mul' le_rfl (htl' _)))
      (mul_le_mul' le_rfl ?_)
    refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => distPathE0 (N + 2) 1 S
      (X p.1 t 0) (X p.2 t 0) ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t)
      (dslice (φ p.2) t)) t ht)
    have hm' : m + 1 ∈ Finset.range (N + 2 + 2) := by
      rw [Finset.mem_range] at hm ⊢
      omega
    refine le_trans (Finset.single_le_sum (f := fun m => scaleNorm (Ioo 0 S) 2
      (pathNormDiff ((A p.1).slice t) ((A p.2).slice t) 0 (m + 1) 2 (dslice (φ p.1) t)
        (dslice (φ p.2) t))) (fun _ _ => zero_le) hm') ?_
    unfold distPathE0
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, ← mul_assoc]
  refine add_le_add ?_ le_rfl
  rw [← hD, hη]
  calc D * (ε / (D + 1)) ≤ (D + 1) * (ε / (D + 1)) := mul_le_mul' le_self_add le_rfl
    _ ≤ ε := ENNReal.mul_div_le

/-- `log(S/s)^{1/2} s^{1/2}` is small for small `s`. -/
private lemma strong_log_small {S : ℝ} (hS : 0 < S) (C : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < S / 1000 ∧
      C * (ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ))) ≤ ε := by
  set g : ℝ → ℝ≥0∞ := fun s => C * ENNReal.ofReal ((2 * (S * s) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ))
    with hg
  have hgc : Tendsto g (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => (2 * (S * s) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      (continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
        fun _ => Or.inr (by norm_num))).rpow_const fun _ => Or.inr (by norm_num)
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (ENNReal.tendsto_ofReal (h1.tendsto 0))
      (Or.inr ENNReal.coe_ne_top)
    have h0 : (2 * (S * 0) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = 0 := by
      rw [mul_zero, Real.zero_rpow (by norm_num), mul_zero, Real.zero_rpow (by norm_num)]
    rw [h0, ENNReal.ofReal_zero, mul_zero] at h2
    exact h2
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ≤ ε ∧ s < S / 1000 ∧ 0 < s := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ self_mem_nhdsWithin)
    · exact nhdsWithin_le_nhds (hgc.eventually_le_const hε)
    · exact nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  obtain ⟨s, h1, h2, h4⟩ := h3.exists
  refine ⟨s, h4, h2, le_trans (mul_le_mul' le_rfl ?_) h1⟩
  have hq : 1 ≤ S / s := by
    rw [one_le_div h4]
    linarith only [h2, hS]
  have hl : 0 ≤ Real.log (S / s) := Real.log_nonneg hq
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hl _), ← Real.mul_rpow hl h4.le]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg hl h4.le) ?_ (by norm_num))
  have hlog := Real.log_le_rpow_div (zero_le_one.trans hq) (show (0 : ℝ) < 1 / 2 by norm_num)
  have h5 : (S / s) ^ (1 / 2 : ℝ) * s = (S * s) ^ (1 / 2 : ℝ) := by
    have h6 : s = (s ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast_mul h4.le]
      norm_num
    nth_rewrite 2 [h6]
    rw [← Real.mul_rpow (div_nonneg hS.le h4.le) (sq_nonneg s)]
    congr 1
    field_simp
  calc Real.log (S / s) * s ≤ (S / s) ^ (1 / 2 : ℝ) / (1 / 2) * s :=
        mul_le_mul_of_nonneg_right hlog h4.le
    _ = 2 * (S * s) ^ (1 / 2 : ℝ) := by
        rw [← h5]
        ring

/-- A weak derivative is determined by the function almost everywhere. -/
private lemma strong_weakDeriv_ae_eq {v : Plane} {f f' g g' : Plane → ℝ}
    (h : HasWeakDeriv univ v f g) (h' : HasWeakDeriv univ v f' g') (hf : f =ᵐ[volume] f') :
    g =ᵐ[volume] g' := by
  have h1 := HasWeakDeriv.congr_ae h (g' := g) (by simpa using hf) (by rfl)
  simpa using HasWeakDeriv.ae_unique isOpen_univ h1 h'

/-- `distG` only depends on the Gauss tension fields almost everywhere. -/
private lemma strong_distG_congr {X X' Y Y' : FEConfig} (h : X.G =ᵐ[volume] Y.G)
    (h' : X'.G =ᵐ[volume] Y'.G) : distG X X' = distG Y Y' := by
  unfold distG
  refine congrArg₂ (· + ·) (eLpNorm_congr_ae (h.sub h')) (Finset.sum_congr rfl fun j _ => ?_)
  exact eLpNorm_congr_ae ((strong_weakDeriv_ae_eq (X.weak_dG j) (Y.weak_dG j) h).sub
    (strong_weakDeriv_ae_eq (X'.weak_dG j) (Y'.weak_dG j) h'))

/-- (11.3): the solutions are Cauchy in `C_t([0, T] → 𝔈)`. -/
theorem ct_energy_cauchy {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) :
    Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T, distE (X p.1 t 0) (X p.2 t 0)) atTop (𝓝 0) := by
  have hweak := ct_weak_cauchy hlam hT hS (N := 2) (M := 1) le_rfl one_le_two le_rfl h
  have hhigh := ct_high_cauchy hlam hT hS 2 h
  obtain ⟨C₁, h1⟩ := distE_le_distE1 (S := S) hlam (N := 2) le_rfl 1
  obtain ⟨C₂, h2⟩ := distA_le_distE0 (S := S) hlam 2 1
  set W : ℕ × ℕ → ℝ≥0∞ := fun p => ⨆ t ∈ Icc 0 T, distPathE0 2 1 S (X p.1 t 0) (X p.2 t 0)
    ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t) (dslice (φ p.2) t) with hW
  set H : ℕ × ℕ → ℝ≥0∞ := fun p => ⨆ t ∈ Icc 0 T, ∑ m ∈ Finset.range (2 + 1),
    scaleNorm (Ioo 0 S) 2 (pathNormDiff ((A p.1).slice t) ((A p.2).slice t) (-(1 / 2)) (m + 2) 2
      (dslice (φ p.1) t) (dslice (φ p.2) t)) with hH
  set g : ℕ → ℝ≥0∞ := fun n => distE (X n 0 0) X₀ with hg
  have hg0 : Tendsto (fun p : ℕ × ℕ => g p.1 + g p.2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun p : ℕ × ℕ => g p.1) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      exact h.conv.comp tendsto_fst
    have h4 : Tendsto (fun p : ℕ × ℕ => g p.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      exact h.conv.comp tendsto_snd
    simpa only [add_zero] using h3.add h4
  refine strong_tendsto_zero fun ε hε _ => ?_
  obtain ⟨s₀, hs₀, hsS, hsmall⟩ := strong_log_small hS (C₁ * C₂) hε
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  refine ⟨fun p => C₁ * (H p + (g p.1 + g p.2) + W p + C₂ * L * W p + W p), ?_,
    fun p => iSup₂_le fun t ht => ?_⟩
  · have h3 := ENNReal.Tendsto.const_mul (a := (C₂ : ℝ≥0∞) * L) hweak
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    have h4 := ENNReal.Tendsto.const_mul (a := (C₁ : ℝ≥0∞))
      ((((hhigh.add hg0).add hweak).add h3).add hweak) (Or.inr ENNReal.coe_ne_top)
    simpa only [mul_zero, add_zero] using h4
  obtain ⟨B, ψ, hext, -, heq⟩ := (h.sol p.1).dp.exists_sliceGauge hlam hT hS ht
  obtain ⟨B', ψ', hext', -, heq'⟩ := (h.sol p.2).dp.exists_sliceGauge hlam hT hS ht
  have he := heq (h.sol p.1).gauge.caloric
  have he' := heq' (h.sol p.2).gauge.caloric
  set Y := X p.1 t 0 with hY
  set Y' := X p.2 t 0 with hY'
  set w := distPathE0 2 1 S Y Y' ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t)
    (dslice (φ p.2) t) with hw
  have hwW : w ≤ W p := le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => distPathE0 2 1 S
    (X p.1 t 0) (X p.2 t 0) ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t)
    (dslice (φ p.2) t)) t ht
  have h0 : distE0 2 1 S Y Y' B B' ψ ψ' = w := he.distE0_eq he' hS 2 1 Y Y'
  -- the covariant Hessians
  have hhi : ∑ m ∈ Finset.range (2 + 1),
      scaleNorm (Ioo 0 S) 2 (parNormDiff B B' (-(1 / 2)) (m + 2) 2 ψ ψ') ≤ H p := by
    refine le_trans (Finset.sum_le_sum fun m _ => (eLpNorm_congr_ae ?_).le)
      (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => ∑ m ∈ Finset.range (2 + 1),
        scaleNorm (Ioo 0 S) 2 (pathNormDiff ((A p.1).slice t) ((A p.2).slice t) (-(1 / 2))
          (m + 2) 2 (dslice (φ p.1) t) (dslice (φ p.2) t))) t ht)
    have hae : ∀ᵐ s ∂heatMeasure (Ioo 0 S), s ∈ Ioo 0 S :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae] with s hs
    exact he.parNormDiff_eq he' (Ioo_subset_Ioc_self hs) _ _ _
  -- the Gauss tension field is transported
  have hG : distG Y Y' ≤ g p.1 + g p.2 := by
    rw [strong_distG_congr ((h.sol p.1).dp.G_ae_eq hT hS ht) ((h.sol p.2).dp.G_ae_eq hT hS ht)]
    have h3 : distG (X p.1 0 0) (X p.2 0 0) ≤ distE (X p.1 0 0) (X p.2 0 0) :=
      le_trans (le_trans le_add_self le_self_add) le_self_add
    refine h3.trans ((distE_triangle _ X₀ _).trans (add_le_add le_rfl ?_))
    rw [distE_symm]
  -- the values at `s = S`
  have hjet : ∑ m ∈ Finset.range (1 + 1), jetDiff B B' (m + 1) 2 ψ ψ' S ≤ W p := by
    refine le_trans ?_ (h0.le.trans hwW)
    unfold distE0
    exact le_trans (le_trans le_add_self le_self_add) le_self_add
  have hsup : eLpNorm (fun x : Plane => ψ (S, x) - ψ' (S, x)) ⊤ volume ≤ W p :=
    le_trans le_add_self (h0.le.trans hwW)
  have hA : distA Y Y' ≤ C₂ * L * z + C₂ * L * W p := by
    refine (h2 Y Y' B B' ψ ψ' s₀ hext hext' hs₀ hsS).trans ?_
    rw [← mul_add, h0]
    exact mul_le_mul' le_rfl (add_le_add le_rfl hwW)
  have h5 : distE1 2 1 S Y Y' B B' ψ ψ' ≤
      H p + (g p.1 + g p.2) + W p + (C₂ * L * z + C₂ * L * W p) + W p :=
    add_le_add (add_le_add (add_le_add (add_le_add hhi hG) hjet) hA) hsup
  refine (h1 Y Y' B B' ψ ψ' hext hext').trans ((mul_le_mul' le_rfl h5).trans ?_)
  have h6 : H p + (g p.1 + g p.2) + W p + (C₂ * L * z + C₂ * L * W p) + W p =
      C₂ * L * z + (H p + (g p.1 + g p.2) + W p + C₂ * L * W p + W p) := by ring
  rw [h6, mul_add]
  refine add_le_add (le_trans (le_of_eq ?_) hsmall) le_rfl
  rw [ENNReal.coe_mul]
  ring

end Magnetic
