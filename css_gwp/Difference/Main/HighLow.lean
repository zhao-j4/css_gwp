module

public import css_gwp.Difference.Defs
import css_gwp.Difference.Equations
import css_gwp.Difference.Commutator
import css_gwp.Difference.Distance
import css_gwp.Difference.Source
import css_gwp.Energy.Fields
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 10: propagation of high and low frequency differences

* `high_diff`: Proposition 10.4, (10.6), integrated in time.
* `low_diff`: Proposition 10.4, (10.7), integrated in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S s t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}

/-! ### Elementary inequalities -/

private lemma main_mul_le (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := mul_le_mul' h le_rfl
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := mul_le_mul' le_rfl h
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

/-- `(σ^{1/2} + D) D ≤ 2 (1 + c) (σ + Q)` if `D² ≤ c Q`. -/
private lemma main_absorb {σ : ℝ} (hσ : 0 ≤ σ) {D Q : ℝ≥0∞} {c : ℝ≥0} (hD : D ^ 2 ≤ c * Q) :
    (ENNReal.ofReal (σ ^ (1 / 2 : ℝ)) + D) * D ≤
      2 * (1 + c) * (ENNReal.ofReal σ + Q) := by
  set h := ENNReal.ofReal (σ ^ (1 / 2 : ℝ)) with hh
  have h2 : h ^ 2 = ENNReal.ofReal σ := by
    rw [hh, ← ENNReal.ofReal_pow (Real.rpow_nonneg hσ _), ← Real.sqrt_eq_rpow, Real.sq_sqrt hσ]
  have h1 : ENNReal.ofReal σ + D ^ 2 ≤ (1 + c) * (ENNReal.ofReal σ + Q) := by
    rw [add_mul, one_mul]
    refine add_le_add le_self_add (hD.trans ?_)
    exact mul_le_mul' le_rfl le_add_self
  calc (h + D) * D = h * D + D ^ 2 := by ring
    _ ≤ (h ^ 2 + D ^ 2) + D ^ 2 := add_le_add (main_mul_le h D) le_rfl
    _ ≤ (ENNReal.ofReal σ + D ^ 2) + (ENNReal.ofReal σ + D ^ 2) := by
        rw [h2]; exact add_le_add le_rfl le_add_self
    _ = 2 * (ENNReal.ofReal σ + D ^ 2) := (two_mul _).symm
    _ ≤ 2 * ((1 + c) * (ENNReal.ofReal σ + Q)) := mul_le_mul' le_rfl h1
    _ = _ := (mul_assoc _ _ _).symm

/-- The bound for the product of the source and the difference. -/
private lemma main_product {σ : ℝ} (hσ : 0 ≤ σ) {D Q e₁ e₂ L B₁ B₂ : ℝ≥0∞} {c C₁ C₂ : ℝ≥0}
    (hD : D ^ 2 ≤ c * Q) (he : e₁ ≤ e₂)
    (h₁ : B₁ ≤ C₁ * e₁ * L * (ENNReal.ofReal (σ ^ (1 / 2 : ℝ)) + D))
    (h₂ : B₂ ≤ C₂ * e₂ * L * (ENNReal.ofReal (σ ^ (1 / 2 : ℝ)) + D)) :
    (B₁ + B₂) * D ≤ ((C₁ + C₂) * (2 * (1 + c)) : ℝ≥0) * (e₂ * L * (ENNReal.ofReal σ + Q)) := by
  set E := ENNReal.ofReal (σ ^ (1 / 2 : ℝ)) + D with hE
  have h3 : B₁ + B₂ ≤ (C₁ + C₂ : ℝ≥0∞) * (e₂ * L) * E := by
    refine (add_le_add h₁ h₂).trans ?_
    have : (C₁ : ℝ≥0∞) * e₁ * L * E ≤ C₁ * e₂ * L * E :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl he) le_rfl) le_rfl
    refine (add_le_add this le_rfl).trans_eq ?_
    ring
  calc (B₁ + B₂) * D ≤ (C₁ + C₂ : ℝ≥0∞) * (e₂ * L) * E * D := mul_le_mul' h3 le_rfl
    _ = (C₁ + C₂ : ℝ≥0∞) * (e₂ * L) * (E * D) := by ring
    _ ≤ (C₁ + C₂ : ℝ≥0∞) * (e₂ * L) * (2 * (1 + c) * (ENNReal.ofReal σ + Q)) :=
        mul_le_mul' le_rfl (main_absorb hσ hD)
    _ = _ := by push_cast; ring

/-! ### Continuity of the slices -/

private lemma main_continuousOn_paraOp {B : HConn} {u : HPlane → ℂ}
    (hB : ContDiffOn ℝ ∞ B (slab T)) (hu : ContDiffOn ℝ ∞ u (slab T)) :
    ContinuousOn (paraOp B u) (slab T) := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  exact ((continuousOn_const.mul (contDiffOn_covD hΩ hB hu es).continuousOn).add
    (contDiffOn_covLap hΩ hB hu ex).continuousOn)

private lemma main_aesm_slice {F : HPlane → ℂ} (hF : ContinuousOn F (slab T))
    (ht : t ∈ Ioo 0 T) : AEStronglyMeasurable (fun x : Plane => F (t, x)) volume :=
  (hF.comp_continuous (continuous_const.prodMk continuous_id)
    fun x => ⟨ht, mem_univ x⟩).aestronglyMeasurable

private lemma main_contDiffOn_covPath (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S)
    (J : List (Fin 2)) : ContDiffOn ℝ ∞ (covPath A φ s J) (slab T) := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hψ : ContDiffOn ℝ ∞ (fun w => φ (s, w)) (slab T) :=
    h.smooth_φ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨hs, Ioo_subset_Icc_self hy.1, mem_univ _⟩
  exact (contDiffOn_iterCovD hΩ (h.contDiffOn_atS hs) hψ ex _).congr (h.covPath_eqOn hs _)

/-- `‖P δ𝐃_J φ‖ ≤ ‖[δ, P] 𝐃'_J φ'‖ + ‖δ source‖` at a fixed time and heat-time. -/
private lemma main_paraOp_le (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (n : ℕ) (J : Fin (n + 1) → Fin 2)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    (heq : ∀ z ∈ slab T, paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J)) z =
        -(paraOp (A.atS s) (covPath A' φ' s (List.ofFn J)) z -
          paraOp (A'.atS s) (covPath A' φ' s (List.ofFn J)) z) +
        (wordSource lam n c d (List.ofFn J) A φ s z -
          wordSource lam n c d (List.ofFn J) A' φ' s z)) :
    eLpNorm (sl (paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J))) t) 2 volume ≤
      eLpNorm (fun x => paraOp (A.atS s) (covPath A' φ' s (List.ofFn J)) (t, x) -
          paraOp (A'.atS s) (covPath A' φ' s (List.ofFn J)) (t, x)) 2 volume +
        eLpNorm (fun x => wordSource lam n c d (List.ofFn J) A φ s (t, x) -
          wordSource lam n c d (List.ofFn J) A' φ' s (t, x)) 2 volume := by
  have hu := main_contDiffOn_covPath h' hs (List.ofFn J)
  have hδ : ContDiffOn ℝ ∞ (covDiff A A' φ φ' s (List.ofFn J)) (slab T) :=
    (main_contDiffOn_covPath h hs (List.ofFn J)).sub hu
  set f : Plane → ℂ := fun x => paraOp (A.atS s) (covPath A' φ' s (List.ofFn J)) (t, x) -
    paraOp (A'.atS s) (covPath A' φ' s (List.ofFn J)) (t, x) with hf
  set g : Plane → ℂ := fun x => wordSource lam n c d (List.ofFn J) A φ s (t, x) -
    wordSource lam n c d (List.ofFn J) A' φ' s (t, x) with hg
  have hfm : AEStronglyMeasurable f volume :=
    (main_aesm_slice (main_continuousOn_paraOp (h.contDiffOn_atS hs) hu) ht).sub
      (main_aesm_slice (main_continuousOn_paraOp (h'.contDiffOn_atS hs) hu) ht)
  have e1 : sl (paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J))) t = -f + g := by
    funext x
    exact heq (t, x) ⟨ht, mem_univ x⟩
  have hgm : AEStronglyMeasurable g volume := by
    have e2 : g = sl (paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J))) t + f := by
      rw [e1]; abel
    rw [e2]
    exact (main_aesm_slice (main_continuousOn_paraOp (h.contDiffOn_atS hs) hδ) ht).add hfm
  rw [e1]
  refine (eLpNorm_add_le one_le_two).trans_eq ?_
  rw [eLpNorm_neg]

/-! ### The pairing in `ds / s` -/

private lemma main_aesm_of_ne_top {μ : Measure ℝ} {c : ℝ → ℝ≥0∞} (hc : eLpNorm c 2 μ ≠ ⊤) :
    AEStronglyMeasurable c μ := by
  by_contra h
  exact hc (eLpNorm_of_not_aestronglyMeasurable h)

private lemma main_eLpNorm_two {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ s, f s ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat]
  simp only [eNorm_eq_self]

/-- Cauchy–Schwarz in `ds / s`, with the weight `s^{m+1}`. -/
private lemma main_pairing {S : ℝ} (m : ℕ) {P V c d : ℝ → ℝ≥0∞} {D B₁ B₂ : ℝ≥0∞}
    (hP : ∀ s ∈ Ioo 0 S, P s ≤ c s + d s)
    (hc : scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) * c s) ≤ B₁)
    (hd : scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) * d s) ≤ B₂)
    (hB₁ : B₁ ≠ ⊤) (hB₂ : B₂ ≠ ⊤) (hVm : AEMeasurable V (volume.restrict (Ioo 0 S)))
    (hV : scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) * V s) ≤ D) :
    (∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ ((m : ℝ) + 1)) * (P s * V s) * ENNReal.ofReal s⁻¹) ≤
      (B₁ + B₂) * D := by
  set w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) with hw
  set μ := heatMeasure (Ioo 0 S) with hμ
  change eLpNorm (fun s => w s * c s) 2 μ ≤ B₁ at hc
  change eLpNorm (fun s => w s * d s) 2 μ ≤ B₂ at hd
  change eLpNorm (fun s => w s * V s) 2 μ ≤ D at hV
  have hcm := main_aesm_of_ne_top (ne_top_of_le_ne_top hB₁ hc)
  have hdm := main_aesm_of_ne_top (ne_top_of_le_ne_top hB₂ hd)
  have hac : μ ≪ volume.restrict (Ioo 0 S) := withDensity_absolutelyContinuous _ _
  have hwm : Measurable w := by
    rw [hw]; fun_prop
  have hVm' : AEMeasurable (fun s => w s * V s) μ := hwm.aemeasurable.mul (hVm.mono_ac hac)
  have hcd : AEStronglyMeasurable ((fun s => w s * c s) + fun s => w s * d s) μ := hcm.add hdm
  have e1 : (∫⁻ s in Ioo 0 S,
        ENNReal.ofReal (s ^ ((m : ℝ) + 1)) * (P s * V s) * ENNReal.ofReal s⁻¹) =
      ∫⁻ s, (w s * P s) * (w s * V s) ∂μ := by
    rw [hμ, heatMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have e2 : ENNReal.ofReal (s ^ ((m : ℝ) + 1)) = w s * w s := by
      rw [hw]
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1, add_halves]
    simp only [Pi.mul_apply, e2]
    ring
  have e3 : (∫⁻ s, (w s * P s) * (w s * V s) ∂μ) ≤
      ∫⁻ s, (((fun s => w s * c s) + fun s => w s * d s) * fun s => w s * V s) s ∂μ := by
    refine lintegral_mono_ae ?_
    have : ∀ᵐ s ∂μ, s ∈ Ioo 0 S := hac.ae_le (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [this] with s hs
    simp only [Pi.mul_apply, Pi.add_apply, ← mul_add (w s) (c s)]
    exact mul_le_mul' (mul_le_mul' le_rfl (hP s hs)) le_rfl
  rw [e1]
  refine e3.trans ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hcd.aemeasurable hVm').trans ?_)
  rw [← main_eLpNorm_two hcd, ← main_eLpNorm_two hVm'.aestronglyMeasurable]
  exact mul_le_mul' ((eLpNorm_add_le one_le_two).trans (add_le_add hc hd)) hV

/-! ### Integration in time -/

/-- The energy inequality for one word, integrated in `ds / s`. -/
private lemma main_high_energy (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hT : 0 < T) (hS : 0 < S) (m : ℕ) {J : List (Fin 2)} (hJ : J ≠ []) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Icc 0 T) (h₂ : t₂ ∈ Icc 0 T) :
    (∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
        eLpNorm (sl (covDiff A A' φ φ' s J) t₂) 2 volume ^ 2 * ENNReal.ofReal s⁻¹) ≤
      (∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
        eLpNorm (sl (covDiff A A' φ φ' s J) t₁) 2 volume ^ 2 * ENNReal.ofReal s⁻¹) +
      2 * ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂), ∫⁻ s in Ioo 0 S,
        ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
          (eLpNorm (sl (paraOp (A.atS s) (covDiff A A' φ φ' s J)) t) 2 volume *
            eLpNorm (sl (covDiff A A' φ φ' s J) t) 2 volume) * ENNReal.ofReal s⁻¹ := by
  set I := Ioo (min t₁ t₂) (max t₁ t₂) with hI
  have hIT : I ⊆ Ioo 0 T := Ioo_subset_Ioo (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)
  set F : ℝ → ℝ → ℝ≥0∞ := fun t s => ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
    (eLpNorm (sl (paraOp (A.atS s) (covDiff A A' φ φ' s J)) t) 2 volume *
      eLpNorm (sl (covDiff A A' φ φ' s J) t) 2 volume) * ENNReal.ofReal s⁻¹ with hF
  obtain ⟨hm1, hm2⟩ := h.aemeasurable_covDiff h' hT hS hJ
  have hFm : AEMeasurable (Function.uncurry F)
      ((volume.restrict I).prod (volume.restrict (Ioo 0 S))) := by
    have hle : (volume.restrict I).prod (volume.restrict (Ioo 0 S)) ≤
        (volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 S)) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact Measure.restrict_mono (prod_mono hIT Subset.rfl) le_rfl
    have hw : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ ((m : ℝ) + 1)) := by fun_prop
    have hi : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.2⁻¹ := by fun_prop
    exact ((hw.aemeasurable.mul (hm2.mul hm1)).mul hi.aemeasurable).mono_measure hle
  have key : ∀ s ∈ Ioo 0 S, ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
        eLpNorm (sl (covDiff A A' φ φ' s J) t₂) 2 volume ^ 2 * ENNReal.ofReal s⁻¹ ≤
      ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
        eLpNorm (sl (covDiff A A' φ φ' s J) t₁) 2 volume ^ 2 * ENNReal.ofReal s⁻¹ +
      2 * ∫⁻ t in I, F t s := by
    intro s hs
    have he := h.covDiff_energy h' hT hS (Ioo_subset_Icc_self hs) hJ h₁ h₂
    refine (mul_le_mul' (mul_le_mul' le_rfl he) le_rfl).trans_eq ?_
    have e1 : (∫⁻ t in I, F t s) = ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
        (∫⁻ t in I, eLpNorm (sl (paraOp (A.atS s) (covDiff A A' φ φ' s J)) t) 2 volume *
          eLpNorm (sl (covDiff A A' φ φ' s J) t) 2 volume) * ENNReal.ofReal s⁻¹ := by
      simp only [hF]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [e1, ← hI]
    ring
  refine (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ key)).trans_eq ?_
  have hGm : AEMeasurable (fun s => ∫⁻ t in I, F t s) (volume.restrict (Ioo 0 S)) :=
    hFm.lintegral_prod_left'
  rw [lintegral_add_right' _ (hGm.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_lintegral_swap hFm]

/-- Integrate a bound which holds at every time. -/
private lemma main_time_le {I : Set ℝ} (hI : MeasurableSet I) {F H : ℝ → ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ t ∈ I, F t ≤ C * H t) : (∫⁻ t in I, F t) ≤ C * ∫⁻ t in I, H t := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact setLIntegral_mono_ae' hI (ae_of_all _ h)

/-! ### High frequencies -/

/-- The estimate for one word at a.e. time. -/
private lemma main_high_word {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (m : ℕ) (hm : m ≤ N + 1) (J : Fin (m + 1) → Fin 2) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (σ : ℝ → ℝ), 0 < T → IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    (∀ t ∈ Ioo 0 T, 0 < σ t ∧ σ t < S / 1000) → ∀ I ⊆ Ioo 0 T,
    (∫⁻ t in I, ∫⁻ s in Ioo 0 S,
        ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
          (eLpNorm (sl (paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J))) t) 2 volume *
            eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume) * ENNReal.ofReal s⁻¹) ≤
      C * ∫⁻ t in I,
        (eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t)) *
          ENNReal.ofReal (Real.log (S / σ t)) *
          (ENNReal.ofReal (σ t) + sqDistE0 N M S X X' A A' φ φ' t) := by
  obtain ⟨c, d, hcd⟩ := covDiff_schrodinger m J
  obtain ⟨C1, h1⟩ := commutator_diff hlam hS N hM m
  obtain ⟨C2, h2⟩ := wordSource_diff hlam hS M hm c d
  obtain ⟨Cd, h3⟩ := distPathE0_sq_le N M
  -- `K` is positive, so that an infinite right side gives no information to prove
  set K : ℝ≥0 := (C1 + C2) * (2 * (1 + Cd)) + 1 with hK
  refine ⟨K, fun T A A' φ φ' X X' σ hT h h' hA hA' hd0 hd0' hσ I hI => ?_⟩
  have hIm : ∀ᵐ t ∂volume.restrict I, t ∈ Ioo 0 T ∧ AEMeasurable
      (fun s => eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume)
      (volume.restrict (Ioo 0 S)) := by
    have hJ : List.ofFn J ≠ [] := by simp
    obtain ⟨G, hG, hGe⟩ := (h.aemeasurable_covDiff h' hT hS hJ).1
    have hm1 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), AEMeasurable
        (fun s => eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume)
        (volume.restrict (Ioo 0 S)) :=
      (Measure.ae_ae_of_ae_prod hGe).mono fun t ht =>
        ⟨fun s => G (t, s), hG.comp measurable_prodMk_left, ht⟩
    have hm2 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ Ioo 0 T ∧ AEMeasurable
        (fun s => eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume)
        (volume.restrict (Ioo 0 S)) := (ae_restrict_mem measurableSet_Ioo).and hm1
    exact ae_mono (Measure.restrict_mono hI le_rfl) hm2
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae (hIm.mono fun t ⟨ht, hVm⟩ => ?_)
  obtain ⟨hσ0, hσS⟩ := hσ t ht
  have htc := Ioo_subset_Icc_self ht
  set g := eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume with hg
  set L := ENNReal.ofReal (Real.log (S / σ t)) with hL
  set Q := sqDistE0 N M S X X' A A' φ φ' t with hQ
  have hlog : 0 < Real.log (S / σ t) :=
    Real.log_pos ((one_lt_div hσ0).2 (by linarith only [hσS, hS]))
  rcases eq_or_ne g ⊤ with hgt | hgt
  · have hL0 : L ≠ 0 := (ENNReal.ofReal_pos.2 hlog).ne'
    have hσQ : ENNReal.ofReal (σ t) + Q ≠ 0 := by
      simp [hσ0]
    have hK0 : (K : ℝ≥0∞) ≠ 0 := by
      rw [hK]; simp
    rw [hgt, top_add, ENNReal.top_mul hL0, ENNReal.top_mul hσQ, ENNReal.mul_top hK0]
    exact le_top
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  have hDQ : D ^ 2 ≤ Cd * Q := h3 lam T S A A' φ φ' X X' t hT hS h h' htc
  have hDtop : D ≠ ⊤ := by
    obtain ⟨CQ, hCQ⟩ := exists_sqDistE0_le hlam hT hS N M h h'
    have : D ^ 2 ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top
        (hCQ t htc))) hDQ
    simpa using this
  have hE : ENNReal.ofReal (σ t ^ (1 / 2 : ℝ)) + D ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hDtop⟩
  have hc := h1 T A A' φ φ' X X' t (σ t) J h h' hA hA' hd0 hd0' ht hσ0 hσS
  have hs := h2 T A A' φ φ' X X' t (σ t) J h h' hA hA' hd0 hd0' ht hσ0 hσS
  rw [← hD] at hc
  rw [← hD, ← hg] at hs
  have hV : scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) *
      eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume) ≤ D := by
    have hle : ∀ s, ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) *
          eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume ≤
        pathNormDiff (A.slice t) (A'.slice t) 0 (m + 1) 2 (dslice φ t) (dslice φ' t) s := by
      intro s
      have e1 : (0 : ℝ) + ((m + 1 : ℕ) : ℝ) / 2 = ((m : ℝ) + 1) / 2 := by push_cast; ring
      unfold pathNormDiff planeNormDiff
      rw [e1]
      refine mul_le_mul' le_rfl ?_
      exact Finset.single_le_sum (f := fun J : Fin (m + 1) → Fin 2 => eLpNorm (fun x =>
        iterCovD (A.slice t s) e (List.ofFn J) (dslice φ t s) x -
          iterCovD (A'.slice t s) e (List.ofFn J) (dslice φ' t s) x) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ J)
    have hVm' : AEStronglyMeasurable (fun s => ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) *
        eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume)
        (heatMeasure (Ioo 0 S)) := by
      have hw : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) := by fun_prop
      exact (hw.aemeasurable.mul
        (hVm.mono_ac (withDensity_absolutelyContinuous _ _))).aestronglyMeasurable
    refine (eLpNorm_mono_eNorm (g := pathNormDiff (A.slice t) (A'.slice t) 0 (m + 1) 2 (dslice φ t)
      (dslice φ' t)) hVm' fun s => ?_).trans ?_
    · simpa only [eNorm_eq_self] using hle s
    refine le_trans ?_ (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    exact Finset.single_le_sum (f := fun m => scaleNorm (Ioo 0 S) 2
      (pathNormDiff (A.slice t) (A'.slice t) 0 (m + 1) 2 (dslice φ t) (dslice φ' t)))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  have hpair := main_pairing (S := S) m
    (P := fun s => eLpNorm (sl (paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J))) t) 2 volume)
    (V := fun s => eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume)
    (D := D)
    (fun s hs' => main_paraOp_le h h' (Ioo_subset_Icc_self hs') ht m J c d
      (hcd lam T S s A A' φ φ' X X' h h' (Ioo_subset_Icc_self hs')))
    (le_self_add.trans hc) hs
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hE)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨hgt, ENNReal.ofReal_ne_top⟩)) ENNReal.ofReal_ne_top) hE)
    hVm hV
  refine hpair.trans ((main_product hσ0.le hDQ (le_add_self (a := ENNReal.ofReal (1 + t))
    (b := g)) le_rfl le_rfl).trans ?_)
  exact mul_le_mul' (ENNReal.coe_le_coe.2 (by rw [hK]; exact le_self_add)) le_rfl

/-- **Proposition 10.4, (10.6)** (`eq:high-diff`), propagation of high-frequency differences,
integrated in time. The cut-off `s_* = σ(t)` may depend on `t`. -/
theorem high_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (σ : ℝ → ℝ), 0 < T →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    (∀ t ∈ Ioo 0 T, 0 < σ t ∧ σ t < S / 1000) → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
    highDiff N S A A' φ φ' t₂ ≤ highDiff N S A A' φ φ' t₁ + C * ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂),

      (eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t)) *
        ENNReal.ofReal (Real.log (S / σ t)) *
        (ENNReal.ofReal (σ t) + sqDistE0 N M S X X' A A' φ φ' t) := by
  have key : ∀ m : Fin (N + 2), ∀ J : Fin (m.1 + 1) → Fin 2, _ := fun m J =>
    main_high_word hlam hS N hM m.1 (by omega) J
  choose C hC using key
  refine ⟨∑ m : Fin (N + 2), ∑ J, 2 * C m J,
    fun T A A' φ φ' X X' σ hT h h' hA hA' hd hd' hσ t₁ h₁ t₂ h₂ => ?_⟩
  set H : ℝ≥0∞ := ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂),
    (eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t)) *
      ENNReal.ofReal (Real.log (S / σ t)) *
      (ENNReal.ofReal (σ t) + sqDistE0 N M S X X' A A' φ φ' t) with hH
  unfold highDiff
  rw [← Fin.sum_univ_eq_sum_range (n := N + 2), ← Fin.sum_univ_eq_sum_range (n := N + 2),
    ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  have hJ : List.ofFn J ≠ [] := by simp
  refine (main_high_energy h h' hT hS m.1 hJ h₁ h₂).trans (add_le_add le_rfl ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul' le_rfl (hC m J T A A' φ φ' X X' σ hT h h' hA hA' hd hd' hσ _
    (Ioo_subset_Ioo (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)))

/-! ### Low frequencies -/

/-- The estimate for one word at `s = S`. -/
private lemma main_low_word {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N M : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (m : ℕ) (hm : m ≤ M) (J : Fin (m + 1) → Fin 2) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (σ : ℝ → ℝ), 0 < T → IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    (∀ t ∈ Ioo 0 T, 0 < σ t ∧ σ t < S / 1000) → ∀ I ⊆ Ioo 0 T, MeasurableSet I →
    (∫⁻ t in I,
        eLpNorm (sl (paraOp (A.atS S) (covDiff A A' φ φ' S (List.ofFn J))) t) 2 volume *
          eLpNorm (sl (covDiff A A' φ φ' S (List.ofFn J)) t) 2 volume) ≤
      C * ∫⁻ t in I,
        ENNReal.ofReal (1 + t) * ENNReal.ofReal (Real.log (S / σ t)) *
          (ENNReal.ofReal (σ t) + sqDistE0 N M S X X' A A' φ φ' t) := by
  obtain ⟨c, d, hcd⟩ := covDiff_schrodinger m J
  obtain ⟨C1, h1⟩ := commutator_diff hlam hS N hM m
  obtain ⟨C2, h2⟩ := wordSource_diff_end hlam hS hMN hm c d
  obtain ⟨Cd, h3⟩ := distPathE0_sq_le N M
  refine ⟨(C1 + C2) * (2 * (1 + Cd)),
    fun T A A' φ φ' X X' σ hT h h' hA hA' hd0 hd0' hσ I hI hIm => ?_⟩
  refine main_time_le hIm fun t ht' => ?_
  have ht := hI ht'
  obtain ⟨hσ0, hσS⟩ := hσ t ht
  have htc := Ioo_subset_Icc_self ht
  have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  have hDQ : D ^ 2 ≤ Cd * sqDistE0 N M S X X' A A' φ φ' t :=
    h3 lam T S A A' φ φ' X X' t hT hS h h' htc
  have hc := h1 T A A' φ φ' X X' t (σ t) J h h' hA hA' hd0 hd0' ht hσ0 hσS
  have hs := h2 T A A' φ φ' X X' t (σ t) J h h' hA hA' hd0 hd0' ht hσ0 hσS
  rw [← hD] at hc hs
  have hV : eLpNorm (sl (covDiff A A' φ φ' S (List.ofFn J)) t) 2 volume ≤ D := by
    have hle : eLpNorm (sl (covDiff A A' φ φ' S (List.ofFn J)) t) 2 volume ≤
        planeNormDiff (A.slice t S) (A'.slice t S) (m + 1) 2 (dslice φ t S) (dslice φ' t S) :=
      Finset.single_le_sum (f := fun J : Fin (m + 1) → Fin 2 => eLpNorm (fun x =>
        iterCovD (A.slice t S) e (List.ofFn J) (dslice φ t S) x -
          iterCovD (A'.slice t S) e (List.ofFn J) (dslice φ' t S) x) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ J)
    refine hle.trans ?_
    refine le_trans ?_ (le_add_self.trans (le_self_add.trans le_self_add))
    exact Finset.single_le_sum (f := fun m => planeNormDiff (A.slice t S) (A'.slice t S) (m + 1) 2
      (dslice φ t S) (dslice φ' t S)) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  have hP := (main_paraOp_le h h' hSI ht m J c d
    (hcd lam T S S A A' φ φ' X X' h h' hSI)).trans (add_le_add (le_add_self.trans hc) hs)
  exact (mul_le_mul' hP hV).trans (main_product hσ0.le hDQ le_rfl le_rfl le_rfl)

/-- **Proposition 10.4, (10.7)** (`eq:low-diff`), propagation of low-frequency differences,
integrated in time. -/
theorem low_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (σ : ℝ → ℝ), 0 < T →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    (∀ t ∈ Ioo 0 T, 0 < σ t ∧ σ t < S / 1000) → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
    lowDiff M S A A' φ φ' t₂ ≤ lowDiff M S A A' φ φ' t₁ + C * ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂),

      ENNReal.ofReal (1 + t) * ENNReal.ofReal (Real.log (S / σ t)) *
        (ENNReal.ofReal (σ t) + sqDistE0 N M S X X' A A' φ φ' t) := by
  have key : ∀ m : Fin (M + 1), ∀ J : Fin (m.1 + 1) → Fin 2, _ := fun m J =>
    main_low_word hlam hS hM hMN m.1 (by omega) J
  choose C hC using key
  refine ⟨∑ m : Fin (M + 1), ∑ J, 2 * C m J,
    fun T A A' φ φ' X X' σ hT h h' hA hA' hd hd' hσ t₁ h₁ t₂ h₂ => ?_⟩
  unfold lowDiff
  rw [← Fin.sum_univ_eq_sum_range (n := M + 1), ← Fin.sum_univ_eq_sum_range (n := M + 1),
    ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  have hJ : List.ofFn J ≠ [] := by simp
  refine (h.covDiff_energy h' hT hS ⟨hS.le, le_rfl⟩ hJ h₁ h₂).trans (add_le_add le_rfl ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul' le_rfl (hC m J T A A' φ φ' X X' σ hT h h' hA hA' hd hd' hσ _
    (Ioo_subset_Ioo (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)) measurableSet_Ioo)

end Magnetic
