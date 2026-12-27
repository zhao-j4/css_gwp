module

public import css_gwp.Magnetic.Defs
public import css_gwp.Caloric.Defs
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.HigherEnergy.Basic
import css_gwp.Magnetic.ParabolicEnergy
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Parabolic.Commuted
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Parabolic.Translate
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.YangMillsHeatFlow
import css_gwp.Magnetic.Covariant.IterD

/-!
# Fixed-time bounds for the higher-order energy estimates

The weight `w(s) = S^{-1/2} s^{-1/2}`, the low-order bounds for `F₁₂` and `𝐃φ`, the
Gagliardo–Nirenberg inequalities on a heat-time slice, and the bound
`‖∂_a F₁₂ 𝐃_b φ‖₂ ≤ C w (‖𝐃^{(n+1)}φ‖₂ + ‖f‖₂)`, `|a| + |b| = n + 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HigherEnergyAux

/-! ### Small facts -/

/-- A term for a word of length `m` is bounded by the sum over all words of length `m`. -/
theorem le_sum_word {m : ℕ} (g : List (Fin 2) → ℝ≥0∞) {L : List (Fin 2)}
    (hL : L.length = m) : g L ≤ ∑ J : Fin m → Fin 2, g (List.ofFn J) := by
  subst hL
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun J : Fin L.length → Fin 2 => g (List.ofFn J)) (fun _ _ => zero_le)
    (Finset.mem_univ L.get))
  simp

private theorem sum_word_snoc_le (m : ℕ) (j : Fin 2) (g : List (Fin 2) → ℝ≥0∞) :
    ∑ J : Fin m → Fin 2, g (List.ofFn J ++ [j]) ≤ ∑ K : Fin (m + 1) → Fin 2, g (List.ofFn K) := by
  have h : ∀ J : Fin m → Fin 2,
      g (List.ofFn J ++ [j]) = g (List.ofFn (Fin.snoc J j : Fin (m + 1) → Fin 2)) := by
    intro J
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]
  simp only [h]
  rw [← Finset.sum_image (f := fun K : Fin (m + 1) → Fin 2 => g (List.ofFn K)) (s := Finset.univ)
    (g := fun J : Fin m → Fin 2 => (Fin.snoc J j : Fin (m + 1) → Fin 2))]
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro J _ J' _ hJ
    have := congrArg Fin.init hJ
    simpa using this

/-- Hölder's inequality for a product of two continuous functions. -/
theorem holder_mul {f g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g)
    (p q : ℝ≥0∞) [ENNReal.HolderTriple p q 2] :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 2) (μ := (volume : Measure Plane))
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  exact h

/-- The Gagliardo–Nirenberg exponents `2n/k`, `2n/l`, `k + l = n`, are Hölder dual to `2`. -/
theorem holderTriple_gn {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l = n) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 * n / k)) (ENNReal.ofReal (2 * n / l)) 2 := by
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_inv_of_pos two_pos]
  congr 1
  have hc : (k : ℝ) + l = n := by exact_mod_cast hkl
  rw [inv_div, inv_div, ← add_div, hc]
  field_simp

private theorem rpow_mul_rpow_le_add (a b : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    a ^ (1 - t) * b ^ t ≤ a + b := by
  refine le_trans ?_ (max_le (le_self_add (a := a) (b := b)) le_add_self)
  have ht' : 0 ≤ 1 - t := by linarith
  calc a ^ (1 - t) * b ^ t ≤ max a b ^ (1 - t) * max a b ^ t := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max a b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ ht' ht, sub_add_cancel, ENNReal.rpow_one]

/-- The product of two Gagliardo–Nirenberg bounds. -/
private theorem gn_product (c u v : ℝ≥0∞) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (h : t + t' = 1)
    (w E f : ℝ≥0∞) :
    c * w ^ (1 - t) * f ^ t * (c * w ^ (1 - t') * E ^ t') * (u * v) =
      c * c * (u * v) * (w * (E ^ (1 - t) * f ^ t)) := by
  have h1 : 1 - t = t' := by linarith
  have h2 : 1 - t' = t := by linarith
  have hw : w ^ t' * w ^ t = w := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ ht' ht, add_comm, h, ENNReal.rpow_one]
  rw [h1, h2]
  calc c * w ^ t' * f ^ t * (c * w ^ t * E ^ t') * (u * v)
      = c * c * (u * v) * ((w ^ t' * w ^ t) * (E ^ t' * f ^ t)) := by ring
    _ = _ := by rw [hw]

/-! ### The weight `w(s) = S^{-1/2} s^{-1/2}` -/

/-- The weight `w(s) = S^{-1/2} s^{-1/2}`. -/
@[expose] noncomputable def wt (S s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (S ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ))

/-- The weight is measurable. -/
theorem measurable_wt (S : ℝ) : Measurable (wt S) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-(1 / 2) : ℝ)))

private theorem le_wt {S s : ℝ} (hs : 0 < s) {X C M : ℝ≥0∞}
    (h : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * X ≤ C * M)
    (hM : M ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (hS : 0 < S) : X ≤ C * wt S s := by
  have h1 : ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs]
    norm_num
  calc X = ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * X) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * (C * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :=
        mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl hM))
    _ = C * wt S s := by
        rw [wt, ENNReal.ofReal_mul (by positivity)]
        ring

/-- `∫₀^T w(r) dr ≤ 2` for `T ≤ S`. -/
theorem lintegral_wt_le {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hTS : T ≤ S) :
    ∫⁻ r in Ioo 0 T, wt S r ≤ 2 := by
  have hint : IntegrableOn (fun r : ℝ => S ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) (Ioo 0 T) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).2 (by norm_num)).const_mul _
  have he : ∫⁻ r in Ioo 0 T, wt S r =
      ENNReal.ofReal (∫ r in Ioo 0 T, S ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by
        have h1 : (0 : ℝ) < r := hr.1
        exact mul_nonneg (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg h1.le _))).symm
  rw [he]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl (by norm_num))]
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num)]
  have h1 : T ^ (1 / 2 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hT.le hTS (by norm_num)
  have h2 : S ^ (-(1 / 2) : ℝ) * S ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hS]
    norm_num
  have h3 : S ^ (-(1 / 2) : ℝ) * T ^ (1 / 2 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hS.le _)).trans_eq h2
  have h4 : S ^ (-(1 / 2) : ℝ) * (T ^ (1 / 2 : ℝ) / (1 / 2)) ≤ 2 := by
    rw [show S ^ (-(1 / 2) : ℝ) * (T ^ (1 / 2 : ℝ) / (1 / 2)) =
      2 * (S ^ (-(1 / 2) : ℝ) * T ^ (1 / 2 : ℝ)) by ring]
    linarith only [h3]
  rw [sub_zero]
  exact (ENNReal.ofReal_le_ofReal h4).trans_eq (ENNReal.ofReal_ofNat 2)

/-! ### `L²` bounds on the slab -/

/-- A continuous function with bounded `L²_x` norms is in `L²` of the slab. -/
theorem memLp_two_slab {S : ℝ} {U : HPlane → ℂ} (hU : ContinuousOn U (slab S))
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ s ∈ Ioo 0 S, eLpNorm (fun x => U (s, x)) 2 volume ≤ M) :
    MemLp U 2 (volume.restrict (slab S)) := by
  have hm := aestronglyMeasurable_of_continuousOn_slab hU
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  have h2 : eLpNorm U 2 (volume.restrict (slab S)) ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq hm, volume_restrict_slab, lintegral_prod _ (by
      rw [← volume_restrict_slab]; exact hm.eNorm.pow_const 2)]
    have h1 : ∫⁻ s in Ioo 0 S, ∫⁻ x, ‖U (s, x)‖ₑ ^ 2 ≤ ∫⁻ _ in Ioo 0 S, M ^ 2 := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
      rw [← eLpNorm_two_sq (continuous_slice_of_continuousOn_slab hU hs).aestronglyMeasurable]
      exact pow_le_pow_left' (h s hs) 2
    refine h1.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hM.lt_top) measure_Ioo_lt_top
  exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero

/-- The `L²` norm of a real function regarded as complex valued. -/
theorem eLpNorm_two_ofReal (g : Plane → ℝ) (μ : Measure Plane) :
    eLpNorm (fun x => (g x : ℂ)) 2 μ = eLpNorm g 2 μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hg) hg
      (Eventually.of_forall fun x => Complex.norm_real _)
  · have hg' : ¬ AEStronglyMeasurable (fun x => (g x : ℂ)) μ := fun h =>
      hg (by simpa using Complex.continuous_re.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hg']

/-! ### The zero connection and the derivatives of the magnetic field -/

/-- `‖∇^{(m)} F₁₂(s)‖_p` is `parNorm` for the zero connection. -/
private theorem eLpNorm_iterCovD_zero_magField {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) (hs : s ∈ Ioo 0 S) (J : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (fun x => iterCovD 0 ex J (fun z => (magField A z : ℂ)) (s, x)) p volume =
      eLpNorm (fun x => ((iterD ex J (magField A) (s, x) : ℝ) : ℂ)) p volume := by
  congr 1
  funext x
  rw [iterCovD_zero]
  exact iterD_ofReal (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) hA.smooth) ex J
    (mem_slab.2 hs : (s, x) ∈ slab S)

private theorem contDiffOn_magFieldC {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) : ContDiffOn ℝ ∞ (fun z => (magField A z : ℂ)) (slab S) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField (isOpen_slab S) hA.smooth)

/-- The energy estimate for `∂_J F₁₂`: it solves the heat equation. -/
private theorem magField_word_energy : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (J : List (Fin 2)) (f : Plane → ℝ), IsYMHeatFlow S A →
    HasTrace 2 (iterD ex J (magField A)) f →
    MemLp (iterD ex J (magField A)) 2 (volume.restrict (slab S)) →
    ∀ s ∈ Ioo 0 S, eLpNorm (fun x => ((iterD ex J (magField A) (s, x) : ℝ) : ℂ)) 2 volume ≤
      C * eLpNorm f 2 volume := by
  obtain ⟨C, hC⟩ := parabolic_energy
  refine ⟨C, fun S A J f hA htr hmem s hs => ?_⟩
  set Fc : HPlane → ℂ := fun z => (magField A z : ℂ) with hFc
  have hFs := contDiffOn_magFieldC hA
  set U : HPlane → ℂ := iterD ex J Fc with hU
  have hUeq : EqOn U (fun z => ((iterD ex J (magField A) z : ℝ) : ℂ)) (slab S) :=
    iterD_ofReal (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) hA.smooth) ex J
  have hUs : ContDiffOn ℝ ∞ U (slab S) := contDiffOn_iterD (isOpen_slab S) hFs ex J
  have h0 : ∀ z ∈ slab S, parOp 0 Fc z = (fun _ => (0 : ℂ)) z := by
    intro z hz
    rw [hFc, parOp_zero_ofReal (contDiffOn_magField (isOpen_slab S) hA.smooth) hz,
      magField_heat hA hz, Complex.ofReal_zero]
  have hN : ∀ z ∈ slab S, parOp 0 U z = (fun _ => (0 : ℂ)) z := by
    intro z hz
    rw [hU, parOp_zero_iterD hFs h0 J z hz, iterD_fun_zero]
  have hmemU : MemLp U 2 (volume.restrict (slab S)) :=
    hmem.ofReal.ae_eq (ae_restrict_of_forall_mem (measurableSet_slab S) fun z hz => (hUeq hz).symm)
  have htrU : HasTrace 2 U (fun x => (f x : ℂ)) := by
    intro K hK
    refine (htr K hK).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (hs.1.trans hs.2)] with r hr
    rw [← eLpNorm_two_ofReal]
    congr 1
    funext x
    rw [hUeq (mem_slab.2 hr : (r, x) ∈ slab S), Complex.ofReal_sub]
  have h := hC S 0 U (fun _ => 0) _ contDiffOn_const hUs hN hmemU htrU
  have h1 : scaleNorm (Ioo 0 S) 1 (parNorm 0 1 0 2 (fun _ => (0 : ℂ))) = 0 := by
    have : parNorm 0 1 0 2 (fun _ => (0 : ℂ)) = fun _ => 0 := by
      funext r
      simp [parNorm_order_zero]
    rw [this]
    simp [scaleNorm]
  rw [h1, add_zero] at h
  rw [eLpNorm_two_ofReal] at h
  refine le_trans ?_ (le_self_add.trans h)
  refine le_trans (le_of_eq ?_) (le_supNorm hs)
  rw [parNorm_order_zero]
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  congr 1
  funext x
  exact (hUeq (mem_slab.2 hs : (s, x) ∈ slab S)).symm

/-! ### Slice bounds -/

/-- `‖𝐃^{(m)} φ(s)‖₂`, the sum over all words of length `m`. -/
@[expose] noncomputable def wn (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (m : ℕ) (s : ℝ) :
    ℝ≥0∞ :=
  ∑ J : Fin m → Fin 2, eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (s, x)) 2 volume

/-- `‖𝐃_L φ(s)‖₂ ≤ wn` for `|L| = m`. -/
theorem le_wn {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ} {m : ℕ} {s : ℝ}
    {L : List (Fin 2)} (hL : L.length = m) :
    eLpNorm (fun x : Plane => iterCovD A ex L φ (s, x)) 2 volume ≤ wn A φ m s :=
  le_sum_word (fun L => eLpNorm (fun x : Plane => iterCovD A ex L φ (s, x)) 2 volume) hL

private theorem sum_Dφ_le {X : FEConfig} {M : ℝ≥0∞} (h : ∀ j, eLpNorm (X.Dφ j) 2 volume ≤ M) :
    ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ 2 * M := by
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (h 0) (h 1)

/-- The low-order bounds, with the weight `S^{-1/2} s^{-1/2}`. -/
private theorem slice_bounds : ∃ K : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    (∀ j, eLpNorm (X.Dφ j) 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) → ∀ s ∈ Ioo 0 S,
    eLpNorm (fun x => ((magField A (s, x) : ℝ) : ℂ)) ⊤ volume ≤ K * wt S s ∧
    (∑ J : Fin 1 → Fin 2, eLpNorm
      (fun x => iterCovD 0 ex (List.ofFn J) (fun z => (magField A z : ℂ)) (s, x)) 2 volume) ≤
        K * wt S s ∧
    (∀ j, eLpNorm (fun x => covD A (ex j) φ (s, x)) ⊤ volume ≤ K * wt S s) ∧
    wn A φ 2 s ≤ K * wt S s := by
  obtain ⟨C0, hC0⟩ := magField_smoothing 0
  obtain ⟨C1, hC1⟩ := magField_smoothing 1
  obtain ⟨D0, hD0⟩ := covD_smoothing 0
  obtain ⟨D1, hD1⟩ := covD_smoothing 1
  refine ⟨C0 + C1 + D0 * 2 + D1 * 2, fun S X A φ hS h hF hD s hs => ?_⟩
  have hs0 : 0 < s := hs.1
  have key : ∀ (c : ℝ≥0), c ≤ C0 + C1 + D0 * 2 + D1 * 2 → ∀ Y : ℝ≥0∞, Y ≤ c * wt S s →
      Y ≤ (C0 + C1 + D0 * 2 + D1 * 2 : ℝ≥0) * wt S s := fun c hc Y hY =>
    hY.trans (mul_le_mul' (ENNReal.coe_le_coe.2 hc) le_rfl)
  refine ⟨?_, ?_, fun j => ?_, ?_⟩
  · refine key C0 (le_self_add.trans (le_self_add.trans le_self_add)) _ (le_wt hs0 ?_ hF hS)
    have h' := (le_supNorm (g := parNorm 0 (1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal) 0 ⊤
      (fun z => (magField A z : ℂ))) hs).trans (hC0 ⊤ S A X.F le_top h.ym h.mag)
    simpa [parNorm_order_zero] using h'
  · refine key C1 (le_add_self.trans (le_self_add.trans le_self_add)) _ (le_wt hs0 ?_ hF hS)
    have h' := (le_supNorm (g := parNorm 0 (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal) 1 2
      (fun z => (magField A z : ℂ))) hs).trans (hC1 2 S A X.F le_rfl h.ym h.mag)
    have he : (1 / 2 : ℝ) - ((2 : ℝ≥0∞)⁻¹).toReal + ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by
      norm_num
    rw [parNorm, he] at h'
    exact h'
  · refine key (D0 * 2) (le_add_self.trans le_self_add) _ ?_
    refine le_wt hs0 ?_ (le_refl (ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)))) hS
    have h' := (le_supNorm (g := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) (0 + 1) ⊤ φ) hs).trans
      (le_self_add.trans (hD0 S X A φ ⊤ hS h hF le_top))
    have hw := eLpNorm_iterCovD_le_parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) ⊤ φ s [j]
    have he : -((⊤ : ℝ≥0∞)⁻¹).toReal + (([j] : List (Fin 2)).length : ℝ) / 2 = 1 / 2 := by
      simp
    rw [he] at hw
    refine (hw.trans h').trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (by simpa using sum_Dφ_le hD)
  · refine key (D1 * 2) le_add_self _ ?_
    refine le_wt hs0 ?_ (le_refl (ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)))) hS
    have h' := (le_supNorm (g := parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) (1 + 1) 2 φ) hs).trans
      (le_self_add.trans (hD1 S X A φ 2 hS h hF le_rfl))
    have he : -((2 : ℝ≥0∞)⁻¹).toReal + ((1 + 1 : ℕ) : ℝ) / 2 = 1 / 2 := by
      norm_num
    rw [parNorm, he] at h'
    refine h'.trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (by simpa using sum_Dφ_le hD)

/-- The covariant derivatives of `φ(s)` are square integrable. -/
theorem wn_lt_top {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}
    (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (m : ℕ) : wn A φ (m + 1) s < ⊤ := by
  obtain ⟨D, hD⟩ := covD_smoothing m
  have h' := (le_supNorm (g := parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) (m + 1) 2 φ) hs).trans
    (le_self_add.trans (hD S X A φ 2 hS h hF le_rfl))
  have hR : (D : ℝ≥0∞) * ∑ j, eLpNorm (X.Dφ j) 2 volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.sum_lt_top.2 fun j _ => (X.memLp_Dφ j).eLpNorm_lt_top)
  have h2 := h'.trans_lt hR
  rw [parNorm] at h2
  have hpos : ENNReal.ofReal (s ^ (-((2 : ℝ≥0∞)⁻¹).toReal + ((m + 1 : ℕ) : ℝ) / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs.1 _)).ne'
  exact lt_top_iff_ne_top.2 fun htop => h2.ne (by
    change ENNReal.ofReal _ * wn A φ (m + 1) s = ⊤
    rw [htop, ENNReal.mul_top hpos])

private theorem memLpLoc_of_continuous {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) : MemLpLoc f 2 := by
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_restrict_of_forall_mem hK.measurableSet hC)

/-- Gagliardo–Nirenberg for `𝐃φ(s)`. -/
theorem gn_covD {N l : ℕ} (hl : 1 ≤ l) (hlN : l ≤ N) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (s : ℝ) (j : Fin 2) (b : List (Fin 2)),
    ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ φ (slab S) → s ∈ Ioo 0 S →
    (∀ m, wn A φ (m + 1) s < ⊤) → b.length = l →
    eLpNorm (fun x => iterCovD A ex (b ++ [j]) φ (s, x)) (ENNReal.ofReal (2 * N / l)) volume ≤
      C * wn A φ 2 s ^ (1 - (l : ℝ) / N) * wn A φ (N + 1) s ^ ((l : ℝ) / N) := by
  obtain ⟨C, hC⟩ := magnetic_gagliardo_nirenberg hl hlN
  refine ⟨C, fun S A φ s j b hA hφ hs hfin hb => ?_⟩
  set V : HPlane → ℂ := covD A (ex j) φ with hV
  have hVs : ContDiffOn ℝ ∞ V (slab S) := contDiffOn_covD (isOpen_slab S) hA hφ (ex j)
  set U : List (Fin 2) → Plane → ℂ := fun J =>
    iterCovD (sliceA A s) e J (fun y => V (s, y)) with hU
  have hUeq : ∀ J, U J = fun x => iterCovD A ex (J ++ [j]) φ (s, x) := by
    intro J
    funext x
    rw [hU]
    dsimp only
    rw [← iterCovD_slice hA hVs hs J x, iterCovD_append]
    rfl
  have hjet : ∀ m, jetNorm U m 2 ≤ wn A φ (m + 1) s := by
    intro m
    unfold jetNorm wn
    simp only [hUeq]
    exact sum_word_snoc_le m j
      (fun L => eLpNorm (fun x : Plane => iterCovD A ex L φ (s, x)) 2 volume)
  have hAs := contDiff_sliceA hA hs
  have h := hC (sliceA A s) (fun y => V (s, y)) U (memLpLoc_of_continuous hAs.continuous)
    (isCovJet_of_contDiff hAs (contDiff_slice hVs hs) N)
    (fun m _ _ => (hjet m).trans_lt (hfin m))
  have h1 : eLpNorm (fun x => iterCovD A ex (b ++ [j]) φ (s, x))
      (ENNReal.ofReal (2 * N / l)) volume ≤ jetNorm U l (ENNReal.ofReal (2 * N / l)) := by
    rw [← hUeq]
    exact le_sum_word (fun L => eLpNorm (U L) (ENNReal.ofReal (2 * N / l)) volume) hb
  have ht : (l : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hlN) (Nat.cast_nonneg _)
  refine h1.trans (h.trans ?_)
  gcongr
  · exact hjet 1
  · exact hjet N

/-- Gagliardo–Nirenberg for `∇F₁₂(s)`. -/
private theorem gn_magField (n k : ℕ) : ∃ C : ℝ≥0, ∀ (_ : 1 ≤ k) (_ : k ≤ n) (S : ℝ)
    (A : HPlane → HPlane →L[ℝ] ℝ) (s : ℝ) (a : List (Fin 2)), IsYMHeatFlow S A → s ∈ Ioo 0 S →
    (∀ J : List (Fin 2), eLpNorm
      (fun x => iterCovD 0 ex J (fun z => (magField A z : ℂ)) (s, x)) 2 volume < ⊤) →
    a.length = k →
    eLpNorm (fun x => iterCovD 0 ex a (fun z => (magField A z : ℂ)) (s, x))
        (ENNReal.ofReal (2 * n / k)) volume ≤
      C * (∑ J : Fin 1 → Fin 2, eLpNorm
          (fun x => iterCovD 0 ex (List.ofFn J) (fun z => (magField A z : ℂ)) (s, x)) 2 volume) ^
            (1 - (k : ℝ) / n) *
        (∑ J : Fin n → Fin 2, eLpNorm
          (fun x => iterCovD 0 ex (List.ofFn J) (fun z => (magField A z : ℂ)) (s, x)) 2 volume) ^
            ((k : ℝ) / n) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  swap
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  obtain ⟨C, hC⟩ := magnetic_gagliardo_nirenberg hk.1 hk.2
  refine ⟨C, fun _ _ S A s a hA hs hfin ha => ?_⟩
  set Fc : HPlane → ℂ := fun z => (magField A z : ℂ) with hFc
  have hFs : ContDiffOn ℝ ∞ Fc (slab S) := contDiffOn_magFieldC hA
  set U : List (Fin 2) → Plane → ℂ := fun J => iterCovD 0 e J (fun y => Fc (s, y)) with hU
  have hUeq : ∀ J, U J = fun x => iterCovD 0 ex J Fc (s, x) := by
    intro J
    funext x
    have h0 : ContDiffOn ℝ ∞ (0 : HPlane → HPlane →L[ℝ] ℝ) (slab S) := contDiffOn_const
    rw [iterCovD_slice h0 hFs hs J x]
    change _ = iterCovD (sliceA (0 : HPlane → HPlane →L[ℝ] ℝ) s) e J (fun y => Fc (s, y)) x
    rw [sliceA_zero]
  have h := hC 0 (fun y => Fc (s, y)) U
    (memLpLoc_of_continuous (continuous_const (y := (0 : Plane →L[ℝ] ℝ))))
    (isCovJet_of_contDiff (contDiff_const (c := (0 : Plane →L[ℝ] ℝ))) (contDiff_slice hFs hs) n)
    (fun m _ _ => ENNReal.sum_lt_top.2 fun J _ => by rw [hUeq]; exact hfin _)
  have h1 : eLpNorm (fun x => iterCovD 0 ex a Fc (s, x)) (ENNReal.ofReal (2 * n / k)) volume ≤
      jetNorm U k (ENNReal.ofReal (2 * n / k)) := by
    rw [← hUeq]
    exact le_sum_word (fun L => eLpNorm (U L) (ENNReal.ofReal (2 * n / k)) volume) ha
  refine h1.trans (h.trans (le_of_eq ?_))
  simp only [jetNorm, hUeq]

/-! ### The commutator terms -/

/-- `‖∂_J F₁₂(s)‖₂ < ∞`. -/
private theorem magField_word_lt_top {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {F₀ : Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hF : HasMagneticData S A F₀) (hF₀ : eLpNorm F₀ 2 volume < ⊤)
    (hs : s ∈ Ioo 0 S) (J : List (Fin 2)) :
    eLpNorm (fun x => iterCovD 0 ex J (fun z => (magField A z : ℂ)) (s, x)) 2 volume < ⊤ := by
  obtain ⟨C, hC⟩ := magField_smoothing J.length
  have h := (le_supNorm (g := parNorm 0 (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal) J.length 2
    (fun z => (magField A z : ℂ))) hs).trans (hC 2 S A F₀ le_rfl hA hF)
  have h2 := ((eLpNorm_iterCovD_le_parNorm 0 _ 2 _ s J).trans h).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hF₀)
  have hpos : ENNReal.ofReal (s ^ (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal + (J.length : ℝ) / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs.1 _)).ne'
  exact lt_top_iff_ne_top.2 fun htop => h2.ne (by rw [htop, ENNReal.mul_top hpos])

/-- The bound for one commutator term `∂_a F₁₂ 𝐃_b φ`. -/
theorem term_bound {n : ℕ} (hn : 1 ≤ n) : ∃ K : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (f : List (Fin 2) → Plane → ℝ), 0 < S →
    IsCaloricFlow S X A φ → eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    (∀ j, eLpNorm (X.Dφ j) 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) →
    (∀ J, J.length = n → HasTrace 2 (iterD ex J (magField A)) (f J)) →
    (∀ J, J.length = n → MemLp (iterD ex J (magField A)) 2 (volume.restrict (slab S))) →
    ∀ s ∈ Ioo 0 S, ∀ a b : List (Fin 2), a.length + b.length = n + 1 → b ≠ [] →
    eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) * iterCovD A ex b φ (s, x))
        2 volume ≤
      K * wt S s * (wn A φ (n + 1) s + ∑ J : Fin n → Fin 2, eLpNorm (f (List.ofFn J)) 2 volume) := by
  obtain ⟨Kb, hKb⟩ := slice_bounds
  obtain ⟨Ce, hCe⟩ := magField_word_energy
  have hgnF := gn_magField n
  have hgnD : ∀ l, ∃ C : ℝ≥0, ∀ (hl : 1 ≤ l) (hln : l ≤ n), ∀ (S : ℝ)
      (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (s : ℝ) (j : Fin 2) (b : List (Fin 2)),
      ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ φ (slab S) → s ∈ Ioo 0 S →
      (∀ m, wn A φ (m + 1) s < ⊤) → b.length = l →
      eLpNorm (fun x => iterCovD A ex (b ++ [j]) φ (s, x)) (ENNReal.ofReal (2 * n / l)) volume ≤
        C * wn A φ 2 s ^ (1 - (l : ℝ) / n) * wn A φ (n + 1) s ^ ((l : ℝ) / n) := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ n
    · obtain ⟨C, hC⟩ := gn_covD hl.1 hl.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose CF hCF using hgnF
  choose CD hCD using hgnD
  set Cg : ℝ≥0 := ∑ k ∈ Finset.range (n + 1), (CF k + CD k) with hCg
  set M : ℝ≥0 := Kb + Ce + 1 with hM
  refine ⟨M + M * M + Cg * Cg * (M * M),
    fun S X A φ f hS h hF hD htr hmem s hs a b hab hb => ?_⟩
  set E := wn A φ (n + 1) s with hE
  set f0 := ∑ J : Fin n → Fin 2, eLpNorm (f (List.ofFn J)) 2 volume with hf0
  set w := wt S s with hw
  obtain ⟨hF0, hF1, hD0, hD2⟩ := hKb S X A φ hS h hF hD s hs
  have hKbM : (Kb : ℝ≥0∞) ≤ M := by
    exact_mod_cast (le_self_add.trans le_self_add : Kb ≤ M)
  have hCeM : (Ce : ℝ≥0∞) ≤ M := by
    exact_mod_cast (le_add_self.trans le_self_add : Ce ≤ M)
  have hM1 : (1 : ℝ≥0∞) ≤ M := by
    exact_mod_cast (le_add_self : 1 ≤ M)
  replace hF0 := hF0.trans (mul_le_mul' hKbM (le_refl w))
  replace hF1 := hF1.trans (mul_le_mul' hKbM (le_refl w))
  replace hD0 := fun j => (hD0 j).trans (mul_le_mul' hKbM (le_refl w))
  replace hD2 := hD2.trans (mul_le_mul' hKbM (le_refl w))
  have hfin : ∀ (K : ℝ≥0), K ≤ M + M * M + Cg * Cg * (M * M) → ∀ Y : ℝ≥0∞,
      Y ≤ K * w * (E + f0) → Y ≤ (M + M * M + Cg * Cg * (M * M) : ℝ≥0) * w * (E + f0) :=
    fun K hK Y hY => hY.trans (by gcongr)
  have hFc : ∀ c : List (Fin 2),
      Continuous fun x : Plane => ((iterD ex c (magField A) (s, x) : ℝ) : ℂ) := fun c =>
    Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) h.ym.smooth)
        ex c).continuousOn hs)
  have hVc : ∀ c : List (Fin 2), Continuous fun x : Plane => iterCovD A ex c φ (s, x) := fun c =>
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab S) h.ym.smooth h.smooth ex c).continuousOn hs
  have hFn : ∀ J : Fin n → Fin 2, eLpNorm
      (fun x => ((iterD ex (List.ofFn J) (magField A) (s, x) : ℝ) : ℂ)) 2 volume ≤
        M * eLpNorm (f (List.ofFn J)) 2 volume := fun J =>
    (hCe S A _ _ h.ym (htr _ List.length_ofFn) (hmem _ List.length_ofFn) s hs).trans
      (mul_le_mul' hCeM le_rfl)
  obtain ⟨b', j, rfl⟩ : ∃ b' j, b = b' ++ [j] :=
    ⟨b.dropLast, b.getLast hb, (List.dropLast_append_getLast hb).symm⟩
  have hkl : a.length + b'.length = n := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hab
    omega
  have hbE : eLpNorm (fun x => iterCovD A ex (b' ++ [j]) φ (s, x)) 2 volume ≤
      wn A φ (b'.length + 1) s := le_wn (by simp)
  by_cases hk : a.length = 0
  · obtain rfl := List.length_eq_zero_iff.1 hk
    have hl : b'.length = n := by simpa using hkl
    rw [hl] at hbE
    refine hfin M (le_self_add.trans le_self_add) _ ?_
    have h1 := holder_mul (hFc []) (hVc (b' ++ [j])) ⊤ 2
    refine h1.trans ?_
    exact mul_le_mul' hF0 (hbE.trans le_self_add)
  by_cases hl : b'.length = 0
  · obtain rfl := List.length_eq_zero_iff.1 hl
    have ha : a.length = n := by simpa using hkl
    refine hfin (M * M) (le_add_self.trans le_self_add) _ ?_
    have h1 := holder_mul (hFc a) (hVc ([] ++ [j])) 2 ⊤
    refine h1.trans ?_
    have h2 : eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) 2 volume ≤
        M * f0 := by
      refine le_trans (le_sum_word (fun L => eLpNorm
        (fun x => ((iterD ex L (magField A) (s, x) : ℝ) : ℂ)) 2 volume) ha) ?_
      rw [hf0, Finset.mul_sum]
      exact Finset.sum_le_sum fun J _ => hFn J
    refine (mul_le_mul' h2 (hD0 j)).trans ?_
    rw [ENNReal.coe_mul]
    calc M * f0 * (M * w) = M * M * w * f0 := by ring
      _ ≤ _ := mul_le_mul' le_rfl le_add_self
  have hk1 : 1 ≤ a.length := Nat.one_le_iff_ne_zero.2 hk
  have hl1 : 1 ≤ b'.length := Nat.one_le_iff_ne_zero.2 hl
  have hkn : a.length ≤ n := by omega
  have hln : b'.length ≤ n := by omega
  refine hfin (Cg * Cg * (M * M)) le_add_self _ ?_
  have := holderTriple_gn hk1 hl1 hkl
  refine (holder_mul (hFc a) (hVc (b' ++ [j])) (ENNReal.ofReal (2 * n / a.length))
    (ENNReal.ofReal (2 * n / b'.length))).trans ?_
  have hCFg : (CF a.length : ℝ≥0∞) ≤ Cg := by
    exact_mod_cast le_self_add.trans (Finset.single_le_sum (f := fun k => CF k + CD k)
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : a.length < n + 1)))
  have hCDg : (CD b'.length : ℝ≥0∞) ≤ Cg := by
    exact_mod_cast le_add_self.trans (Finset.single_le_sum (f := fun k => CF k + CD k)
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : b'.length < n + 1)))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ (a.length : ℝ) / n := by positivity
  have ht' : 0 ≤ (b'.length : ℝ) / n := by positivity
  have htt : (a.length : ℝ) / n + (b'.length : ℝ) / n = 1 := by
    rw [← add_div, div_eq_one_iff_eq hn0.ne']
    exact_mod_cast hkl
  have htl : 0 ≤ 1 - (a.length : ℝ) / n := by linarith only [htt, ht']
  have htl' : 0 ≤ 1 - (b'.length : ℝ) / n := by linarith only [htt, ht]
  have hFa : eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ))
      (ENNReal.ofReal (2 * n / a.length)) volume ≤
      Cg * (M * w) ^ (1 - (a.length : ℝ) / n) * (M * f0) ^ ((a.length : ℝ) / n) := by
    have hfinF := magField_word_lt_top h.ym h.mag (hF.trans_lt ENNReal.ofReal_lt_top) hs
    have h2 := hCF a.length hk1 hkn S A s a h.ym hs hfinF rfl
    simp only [eLpNorm_iterCovD_zero_magField h.ym hs] at h2 hF1
    refine h2.trans (mul_le_mul' (mul_le_mul' hCFg (ENNReal.rpow_le_rpow hF1 htl))
      (ENNReal.rpow_le_rpow ?_ ht))
    rw [hf0, Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => hFn J
  have hDb : eLpNorm (fun x => iterCovD A ex (b' ++ [j]) φ (s, x))
      (ENNReal.ofReal (2 * n / b'.length)) volume ≤
      Cg * (M * w) ^ (1 - (b'.length : ℝ) / n) * E ^ ((b'.length : ℝ) / n) := by
    refine (hCD b'.length hl1 hln S A φ s j b' h.ym.smooth h.smooth hs
      (fun m => wn_lt_top hS h hF hs m) rfl).trans ?_
    exact mul_le_mul' (mul_le_mul' hCDg (ENNReal.rpow_le_rpow hD2 htl')) le_rfl
  refine (mul_le_mul' hFa hDb).trans ?_
  have hprod := gn_product (Cg : ℝ≥0∞) 1 1 ht ht' htt ((M : ℝ≥0∞) * w) E ((M : ℝ≥0∞) * f0)
  simp only [mul_one] at hprod
  rw [hprod]
  have h3 : E ^ (1 - (a.length : ℝ) / n) * (M * f0) ^ ((a.length : ℝ) / n) ≤ M * (E + f0) := by
    refine (rpow_mul_rpow_le_add _ _ ht (by linarith only [htl])).trans ?_
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left' hM1) le_rfl
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h3)).trans_eq ?_
  push_cast
  ring

end Magnetic.HigherEnergyAux
