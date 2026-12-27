module

public import css_gwp.Magnetic.Defs
public import css_gwp.Caloric.Defs
import css_gwp.Caloric.Energy
import css_gwp.Caloric.Equations
import css_gwp.Caloric.Gronwall
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.HigherEnergy.Basic
import css_gwp.Caloric.HigherEnergy.Slices
import css_gwp.Magnetic.ParabolicEnergy
import css_gwp.Magnetic.Parabolic.Commuted
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Parabolic.Translate
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Set.Finite.List

/-!
# Higher-order energy estimates

* `covD_higher_energy`: energy estimate for `𝐃_J φ`, `|J| = n + 1`.
* `gauss_higher_energy`: energy estimate for `∂_J G`, `|J| = n + 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open HigherEnergyAux

/-! ### Higher-order energy estimates -/

private theorem parNorm_shift (A : HPlane → HPlane →L[ℝ] ℝ) {s : ℝ} (hs : 0 < s) (α : ℝ) (n : ℕ)
    (p : ℝ≥0∞) (U : HPlane → ℂ) :
    parNorm A α n p U s = ENNReal.ofReal (s ^ α) * parNorm A 0 n p U s := by
  rw [parNorm, parNorm, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
    ← Real.rpow_add hs, zero_add]

private theorem parNorm_dissipation (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (m : ℕ)
    {s : ℝ} (hs : 0 < s) :
    parNorm A (-(m : ℝ) / 2) (m + 1) 2 φ s =
      ∑ J : Fin m → Fin 2, parNorm A 0 1 2 (iterCovD A ex (List.ofFn J) φ) s := by
  rw [parNorm_shift A hs, parNorm_succ_eq_sum_order_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [parNorm_shift A hs ((m : ℝ) / 2), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs, neg_div, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

private theorem slab_subset {S T : ℝ} (h : T ≤ S) : slab T ⊆ slab S :=
  prod_mono (Ioo_subset_Ioo_right h) subset_rfl

/-- The energy estimate on `(0, T)`, with the source integrated in `ds`. -/
private theorem energy_on : ∃ C : ℝ≥0, ∀ (T : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ)
    (U₀ : Plane → ℂ), ContDiffOn ℝ ∞ A (slab T) → ContDiffOn ℝ ∞ U (slab T) →
    MemLp U 2 (volume.restrict (slab T)) → HasTrace 2 U U₀ →
    supNorm (Ioo 0 T) (parNorm A 0 0 2 U) + scaleNorm (Ioo 0 T) 2 (parNorm A 0 1 2 U) ≤
      C * (eLpNorm U₀ 2 volume +
        ∫⁻ r in Ioo 0 T, eLpNorm (fun x => parOp A U (r, x)) 2 volume) := by
  obtain ⟨C, hC⟩ := parabolic_energy
  refine ⟨C, fun T A U U₀ hA hU hmem htr => ?_⟩
  have h := hC T A U (parOp A U) U₀ hA hU (fun _ _ => rfl) hmem htr
  have h1 : scaleNorm (Ioo 0 T) 1 (parNorm A 1 0 2 (parOp A U)) =
      ∫⁻ r in Ioo 0 T, eLpNorm (fun x => parOp A U (r, x)) 2 volume := by
    rw [scaleNorm_one_eq (aemeasurable_parNorm hA (contDiffOn_parOp (isOpen_slab T) hA hU) _ _ _)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr.1
    change parNorm A 1 0 2 (parOp A U) r * ENNReal.ofReal r⁻¹ =
      eLpNorm (fun x => parOp A U (r, x)) 2 volume
    rw [parNorm_order_zero, Real.rpow_one, mul_right_comm, ← ENNReal.ofReal_mul hr0.le,
      mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one, one_mul]
  rwa [h1] at h

/-- Higher-order covariant energy estimate. `V J` and `f J` are the data of `𝐃_J φ`, `|J| = n + 1`,
and `∂_J F₁₂`, `|J| = n`. -/
theorem covD_higher_energy {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ≥0, ∀ (ε lam S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (V : List (Fin 2) → Plane → ℂ)
    (f : List (Fin 2) → Plane → ℝ), ε ≤ 1 / 2 → 0 < lam → 0 < S → MemE ε lam S X →
    IsCaloricFlow S X A φ →
    (∀ J, J.length = n + 1 → HasTrace 2 (iterCovD A ex J φ) (V J)) →
    (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ J, J.length = n + 1 →
      eLpNorm (fun x : Plane => iterCovD A ex J φ (s, x)) 2 volume ≤ M) →
    (∀ J, J.length = n → HasTrace 2 (iterD ex J (magField A)) (f J)) →
    (∀ J, J.length = n → MemLp (iterD ex J (magField A)) 2 (volume.restrict (slab S))) →
    supNorm (Ioo 0 S) (parNorm A (-((n + 1 : ℕ) : ℝ) / 2) (n + 1) 2 φ) +
        scaleNorm (Ioo 0 S) 2 (parNorm A (-((n + 1 : ℕ) : ℝ) / 2) (n + 2) 2 φ) ≤
      C * (∑ J : Fin (n + 1) → Fin 2, eLpNorm (V (List.ofFn J)) 2 volume +
        ∑ J : Fin n → Fin 2, eLpNorm (f (List.ofFn J)) 2 volume) := by
  obtain ⟨K, hK⟩ := term_bound hn
  obtain ⟨C, hC⟩ := energy_on
  choose c hc hceq using fun J : Fin (n + 1) → Fin 2 => parOp_iterCovD (List.ofFn J)
  set T₀ : Finset (List (Fin 2) × List (Fin 2)) :=
    (List.finite_length_le (Fin 2) (n + 1)).toFinset ×ˢ
      (List.finite_length_le (Fin 2) (n + 1)).toFinset with hT₀
  set Kt : ℝ≥0 := ∑ J : Fin (n + 1) → Fin 2, ∑ ab ∈ T₀, ‖c J ab.1 ab.2‖₊ * K with hKt
  set G : ℝ≥0 := (2 * Real.exp (4 * ((C * Kt : ℝ≥0) : ℝ))).toNNReal with hG
  set Q : ℝ≥0 := C + 2 * (C * Kt) with hQ
  refine ⟨G * Q + (C + 2 * (C * Kt) * (G * Q + 1)),
    fun ε lam S X A φ V f hε hlam hS hmemE h htrV hbd htrf hmemf => ?_⟩
  obtain ⟨-, hF, hD, -, -⟩ := hmemE.bounds hε hlam hS
  obtain ⟨M, hM, hMb⟩ := hbd
  set E : ℝ → ℝ≥0∞ := wn A φ (n + 1) with hE
  set V0 := ∑ J : Fin (n + 1) → Fin 2, eLpNorm (V (List.ofFn J)) 2 volume with hV0
  set f0 := ∑ J : Fin n → Fin 2, eLpNorm (f (List.ofFn J)) 2 volume with hf0
  set U : (Fin (n + 1) → Fin 2) → HPlane → ℂ := fun J => iterCovD A ex (List.ofFn J) φ with hU
  have hUs : ∀ J, ContDiffOn ℝ ∞ (U J) (slab S) := fun J =>
    contDiffOn_iterCovD (isOpen_slab S) h.ym.smooth h.smooth ex _
  have hNs : ∀ J, ContDiffOn ℝ ∞ (parOp A (U J)) (slab S) := fun J =>
    contDiffOn_parOp (isOpen_slab S) h.ym.smooth (hUs J)
  set M' : ℝ≥0∞ := ∑ _J : Fin (n + 1) → Fin 2, M with hM'
  have hM't : M' ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => hM
  have hEM : ∀ s ∈ Ioo 0 S, E s ≤ M' := fun s hs =>
    Finset.sum_le_sum fun J _ => hMb s hs _ List.length_ofFn
  -- the source
  have hsrc : ∀ s ∈ Ioo 0 S,
      ∑ J, eLpNorm (fun x => parOp A (U J) (s, x)) 2 volume ≤ Kt * wt S s * (E s + f0) := by
    intro s hs
    have hFc : ∀ a : List (Fin 2),
        Continuous fun x : Plane => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) := fun a =>
      Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
        (contDiffOn_iterD (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) h.ym.smooth)
          ex a).continuousOn hs)
    have hVc : ∀ b : List (Fin 2), Continuous fun x : Plane => iterCovD A ex b φ (s, x) :=
      fun b => continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD (isOpen_slab S) h.ym.smooth h.smooth ex b).continuousOn hs
    rw [hKt, ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun J _ => ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
    set g : List (Fin 2) × List (Fin 2) → Plane → ℂ := fun ab x => c J ab.1 ab.2 *
      (((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) * iterCovD A ex ab.2 φ (s, x)) with hg
    have hsum : (fun x : Plane => parOp A (U J) (s, x)) = ∑ ab ∈ T₀, g ab := by
      funext x
      have h0 : ∀ z ∈ slab S, parOp A φ z = (fun _ => (0 : ℂ)) z := h.eq
      have hz0 : iterCovD A ex (List.ofFn J) (fun _ => (0 : ℂ)) (s, x) = 0 := by
        have : ∀ L : List (Fin 2), iterCovD A ex L (fun _ => (0 : ℂ)) = fun _ => 0 := by
          intro L
          induction L with
          | nil => rfl
          | cons j L ih =>
            funext z
            rw [iterCovD_cons, ih]
            simp [covD_apply]
        rw [this]
      rw [hU]
      dsimp only
      rw [hceq J S A φ _ h.ym h.smooth h0 (s, x) (mem_slab.2 hs), hz0, add_zero,
        Finset.sum_apply, finsum_eq_sum_of_support_subset]
      · exact Finset.sum_congr rfl fun ab _ => by rw [hg, mul_assoc]
      · intro ab hab
        have h1 := hc J ab.1 ab.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hab))
        rw [List.length_ofFn] at h1
        simp only [hT₀, Finset.coe_product, mem_prod, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
        omega
    rw [hsum]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun ab _ => ?_)
    have hgn : eLpNorm (g ab) 2 volume = ‖c J ab.1 ab.2‖ₑ *
        eLpNorm (fun x => ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) *
          iterCovD A ex ab.2 φ (s, x)) 2 volume :=
      eLpNorm_const_smul (c J ab.1 ab.2) (fun x : Plane =>
        ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) * iterCovD A ex ab.2 φ (s, x)) 2 volume
    rw [hgn]
    by_cases h0 : c J ab.1 ab.2 = 0
    · simp [h0]
    have h1 := hc J ab.1 ab.2 h0
    rw [List.length_ofFn] at h1
    have h2 := hK S X A φ f hS h hF hD htrf hmemf s hs ab.1 ab.2 h1.1 h1.2
    refine (mul_le_mul' le_rfl h2).trans_eq ?_
    rw [eNorm_eq_nnNorm, ENNReal.coe_mul]
    ring
  -- the energy estimate on `(0, T)`
  have henergy : ∀ J, ∀ T ≤ S,
      supNorm (Ioo 0 T) (parNorm A 0 0 2 (U J)) + scaleNorm (Ioo 0 T) 2 (parNorm A 0 1 2 (U J)) ≤
        C * (eLpNorm (V (List.ofFn J)) 2 volume +
          ∫⁻ r in Ioo 0 T, eLpNorm (fun x => parOp A (U J) (r, x)) 2 volume) := by
    intro J T hT
    refine hC T A (U J) _ (h.ym.smooth.mono (slab_subset hT)) ((hUs J).mono (slab_subset hT))
      (memLp_two_slab ((hUs J).continuousOn.mono (slab_subset hT)) hM fun s hs => ?_)
      (htrV _ List.length_ofFn)
    exact hMb s (Ioo_subset_Ioo_right hT hs) _ List.length_ofFn
  have hint : ∀ T ≤ S,
      ∑ J, ∫⁻ r in Ioo 0 T, eLpNorm (fun x => parOp A (U J) (r, x)) 2 volume ≤
        Kt * ∫⁻ r in Ioo 0 T, wt S r * (E r + f0) := by
    intro T hT
    rw [← lintegral_finsetSum' _ fun J _ =>
        aemeasurable_sliceNorm ((hNs J).continuousOn.mono (slab_subset hT)) 2,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
    rw [← mul_assoc]
    exact hsrc r (Ioo_subset_Ioo_right hT hr)
  have hw : Measurable (wt S) := measurable_wt S
  -- Grönwall
  have hstep : ∀ s ∈ Ioo 0 S, E s ≤ (C * V0 + 2 * (C * Kt) * f0) +
      ∫⁻ r in Ioo 0 s,
        ENNReal.ofReal (((C * Kt : ℝ≥0) : ℝ) * S ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) * E r := by
    intro s hs
    have hk : ∫⁻ r in Ioo 0 s,
        ENNReal.ofReal (((C * Kt : ℝ≥0) : ℝ) * S ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) * E r =
        (C * Kt : ℝ≥0) * ∫⁻ r in Ioo 0 s, wt S r * E r := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_congr fun r => ?_
      rw [mul_assoc (((C * Kt : ℝ≥0) : ℝ)), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal, mul_assoc, wt]
    rw [hk]
    set a := (C : ℝ≥0∞) * V0 + 2 * (C * Kt) * f0 with ha
    set I := ∫⁻ r in Ioo 0 s, wt S r * E r with hI
    have hT : ∀ T ∈ Ioo s S, E s ≤ a + (C * Kt : ℝ≥0) * (I + wt S s * M' * ENNReal.ofReal (T - s)) := by
      intro T hT
      have h1 : E s ≤ ∑ J, (C : ℝ≥0∞) * (eLpNorm (V (List.ofFn J)) 2 volume +
          ∫⁻ r in Ioo 0 T, eLpNorm (fun x => parOp A (U J) (r, x)) 2 volume) := by
        refine Finset.sum_le_sum fun J _ => le_trans ?_
          (le_self_add.trans (henergy J T hT.2.le))
        refine le_trans (le_of_eq ?_) (le_supNorm (show s ∈ Ioo 0 T from ⟨hs.1, hT.1⟩))
        rw [parNorm_order_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      have h2 : ∫⁻ r in Ioo 0 T, wt S r * E r ≤ I + wt S s * M' * ENNReal.ofReal (T - s) := by
        rw [← Ioo_union_Ico_eq_Ioo hs.1 hT.1.le, lintegral_union measurableSet_Ico
          (Set.disjoint_left.2 fun r (h1 : r ∈ Ioo 0 s) (h2 : r ∈ Ico s T) => (not_le.2 h1.2) h2.1)]
        refine add_le_add le_rfl ?_
        refine (setLIntegral_mono measurable_const (g := fun _ => wt S s * M')
          fun r hr => ?_).trans_eq ?_
        · refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hs.1 hr.1 (by norm_num)) (Real.rpow_nonneg hS.le _)))
            (hEM r ⟨hs.1.trans_le hr.1, hr.2.trans hT.2⟩)
        · rw [setLIntegral_const, Real.volume_Ico]
      have h3 : ∫⁻ r in Ioo 0 T, wt S r * (E r + f0) ≤
          (I + wt S s * M' * ENNReal.ofReal (T - s)) + 2 * f0 := by
        simp only [mul_add]
        rw [lintegral_add_right _ (hw.mul_const f0), lintegral_mul_const _ hw]
        exact add_le_add h2 (mul_le_mul' (lintegral_wt_le hS (hs.1.trans hT.1) hT.2.le) le_rfl)
      refine h1.trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hV0]
      refine (mul_le_mul' le_rfl (add_le_add le_rfl
        ((hint T hT.2.le).trans (mul_le_mul' le_rfl h3)))).trans_eq ?_
      rw [ha, ENNReal.coe_mul]
      ring
    have hlim : Tendsto (fun T : ℝ => a + (C * Kt : ℝ≥0) *
        (I + wt S s * M' * ENNReal.ofReal (T - s))) (𝓝[>] s)
        (𝓝 (a + (C * Kt : ℝ≥0) * (I + wt S s * M' * 0))) := by
      have h0 : Tendsto (fun T : ℝ => ENNReal.ofReal (T - s)) (𝓝[>] s) (𝓝 0) := by
        have : Tendsto (fun T : ℝ => ENNReal.ofReal (T - s)) (𝓝 s)
            (𝓝 (ENNReal.ofReal (s - s))) :=
          ENNReal.tendsto_ofReal (tendsto_id.sub_const s)
        rw [sub_self, ENNReal.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine Tendsto.const_add _ (ENNReal.Tendsto.const_mul (Tendsto.const_add _
        (ENNReal.Tendsto.const_mul h0 (Or.inr ?_))) (Or.inr ENNReal.coe_ne_top))
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM't
    rw [mul_zero, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs.2] with T hT' using hT T hT'
  have hsup : ∀ s ∈ Ioo 0 S, E s ≤ (G * Q : ℝ≥0) * (V0 + f0) := by
    intro s hs
    have h1 := gronwall_sqrt (S := S) (k := ((C * Kt : ℝ≥0) : ℝ) * S ^ (-(1 / 2) : ℝ))
      (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg hS.le _)) hM't hEM hstep s hs
    have h2 : 4 * (((C * Kt : ℝ≥0) : ℝ) * S ^ (-(1 / 2) : ℝ)) * S ^ (1 / 2 : ℝ) =
        4 * ((C * Kt : ℝ≥0) : ℝ) := by
      have : S ^ (-(1 / 2) : ℝ) * S ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hS]
        norm_num
      linear_combination (4 * ((C * Kt : ℝ≥0) : ℝ)) * this
    rw [h2] at h1
    change E s ≤ (G : ℝ≥0∞) * (C * V0 + 2 * (C * Kt) * f0) at h1
    refine h1.trans ?_
    rw [ENNReal.coe_mul G, mul_assoc (G : ℝ≥0∞)]
    refine mul_le_mul' le_rfl ?_
    rw [hQ, mul_add]
    push_cast
    exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
  -- conclusion
  have h1 : supNorm (Ioo 0 S) (parNorm A (-((n + 1 : ℕ) : ℝ) / 2) (n + 1) 2 φ) ≤
      (G * Q : ℝ≥0) * (V0 + f0) := by
    refine supNorm_le fun s hs => le_trans (le_of_eq ?_) (hsup s hs)
    rw [parNorm, neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rfl
  have h2 : scaleNorm (Ioo 0 S) 2 (parNorm A (-((n + 1 : ℕ) : ℝ) / 2) (n + 2) 2 φ) ≤
      (C + 2 * (C * Kt) * (G * Q + 1) : ℝ≥0) * (V0 + f0) := by
    have he : scaleNorm (Ioo 0 S) 2 (parNorm A (-((n + 1 : ℕ) : ℝ) / 2) (n + 2) 2 φ) =
        scaleNorm (Ioo 0 S) 2 (fun s => ∑ J, parNorm A 0 1 2 (U J) s) := by
      refine eLpNorm_congr_ae ((ae_heatMeasure_iff measurableSet_Ioo Ioo_subset_Ioi_self).2
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_))
      exact parNorm_dissipation A φ (n + 1) hs.1
    rw [he]
    refine (scaleNorm_sum_le one_le_two _ _).trans ?_
    have h3 : ∫⁻ r in Ioo 0 S, wt S r * (E r + f0) ≤ 2 * ((G * Q : ℝ≥0) * (V0 + f0) + f0) := by
      refine (lintegral_mono_ae (g := fun r => wt S r * ((G * Q : ℝ≥0) * (V0 + f0) + f0))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
          mul_le_mul' le_rfl (add_le_add (hsup r hr) le_rfl))).trans ?_
      rw [lintegral_mul_const _ hw]
      exact mul_le_mul' (lintegral_wt_le hS hS le_rfl) le_rfl
    refine (Finset.sum_le_sum fun J _ => le_add_self.trans (henergy J S le_rfl)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hV0]
    refine (mul_le_mul' le_rfl (add_le_add le_rfl
      ((hint S le_rfl).trans (mul_le_mul' le_rfl h3)))).trans ?_
    have hV : V0 ≤ V0 + f0 := le_self_add
    have hf : f0 ≤ V0 + f0 := le_add_self
    refine (mul_le_mul' le_rfl (add_le_add hV (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (add_le_add le_rfl hf))))).trans_eq ?_
    push_cast
    ring
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← add_mul, ← ENNReal.coe_add]

/-! ### The Gauss tension field -/

private theorem hasTrace_ofReal {T : ℝ} (hT : 0 < T) {u : HPlane → ℂ} {v : HPlane → ℝ}
    {g : Plane → ℝ} (huv : EqOn u (fun z => (v z : ℂ)) (slab T)) (h : HasTrace 2 v g) :
    HasTrace 2 u (fun x => (g x : ℂ)) := by
  intro K hK
  refine (h K hK).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with r hr
  rw [← eLpNorm_two_ofReal]
  congr 1
  funext x
  rw [huv (mem_slab.2 hr : (r, x) ∈ slab T), Complex.ofReal_sub]

/-- The bound for one term `conj (𝐃_a 𝐃_j φ) 𝐃_b 𝐃_j φ` of `∂_J |𝐃φ|²`, `|J| = n + 1`. -/
private theorem gauss_term_bound (n : ℕ) : ∃ K : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ s ∈ Ioo 0 S,
    ∀ (j : Fin 2) (a b : List (Fin 2)), a.length + b.length = n + 1 →
    eLpNorm (fun x => conj (iterCovD A ex a (covD A (ex j) φ) (s, x)) *
        iterCovD A ex b (covD A (ex j) φ) (s, x)) 2 volume ≤
      K * ((∑ i, eLpNorm (fun x => covD A (ex i) φ (s, x)) ⊤ volume) + wn A φ 2 s) *
        wn A φ (n + 2) s := by
  have hgnD : ∀ l, ∃ C : ℝ≥0, ∀ (hl : 1 ≤ l) (hln : l ≤ n + 1), ∀ (S : ℝ)
      (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (s : ℝ) (j : Fin 2) (b : List (Fin 2)),
      ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ φ (slab S) → s ∈ Ioo 0 S →
      (∀ m, wn A φ (m + 1) s < ⊤) → b.length = l →
      eLpNorm (fun x => iterCovD A ex (b ++ [j]) φ (s, x))
          (ENNReal.ofReal (2 * (n + 1 : ℕ) / l)) volume ≤
        C * wn A φ 2 s ^ (1 - (l : ℝ) / (n + 1 : ℕ)) *
          wn A φ (n + 1 + 1) s ^ ((l : ℝ) / (n + 1 : ℕ)) := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ n + 1
    · obtain ⟨C, hC⟩ := gn_covD hl.1 hl.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose CD hCD using hgnD
  set Cg : ℝ≥0 := ∑ k ∈ Finset.range (n + 2), CD k with hCg
  refine ⟨1 + Cg * Cg, fun S X A φ hS h hF s hs j a b hab => ?_⟩
  set α := ∑ i, eLpNorm (fun x => covD A (ex i) φ (s, x)) ⊤ volume with hα
  set γ := wn A φ 2 s with hγ
  set β := wn A φ (n + 2) s with hβ
  have hfin : ∀ (K : ℝ≥0), K ≤ 1 + Cg * Cg → ∀ Y : ℝ≥0∞, Y ≤ K * (α + γ) * β →
      Y ≤ (1 + Cg * Cg : ℝ≥0) * (α + γ) * β := fun K hK Y hY => hY.trans (by gcongr)
  have hVc : ∀ c : List (Fin 2),
      Continuous fun x : Plane => iterCovD A ex c (covD A (ex j) φ) (s, x) := fun c =>
    continuous_slice_of_continuousOn_slab (contDiffOn_iterCovD (isOpen_slab S) h.ym.smooth
      (contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)) ex c).continuousOn hs
  have heq : ∀ c : List (Fin 2), iterCovD A ex c (covD A (ex j) φ) =
      iterCovD A ex (c ++ [j]) φ := fun c => by
    rw [iterCovD_append]
    rfl
  have hmul : ∀ p q : ℝ≥0∞, ∀ [ENNReal.HolderTriple p q 2],
      eLpNorm (fun x => conj (iterCovD A ex a (covD A (ex j) φ) (s, x)) *
          iterCovD A ex b (covD A (ex j) φ) (s, x)) 2 volume ≤
        eLpNorm (fun x => iterCovD A ex (a ++ [j]) φ (s, x)) p volume *
          eLpNorm (fun x => iterCovD A ex (b ++ [j]) φ (s, x)) q volume := by
    intro p q _
    rw [← heq, ← heq]
    refine (holder_mul (Complex.continuous_conj.comp (hVc a)) (hVc b) p q).trans
      (mul_le_mul' (le_of_eq ?_) le_rfl)
    exact eLpNorm_congr_norm_ae
      (Complex.continuous_conj.comp (hVc a)).aestronglyMeasurable (hVc a).aestronglyMeasurable
      (Eventually.of_forall fun x => RCLike.norm_conj _)
  have hDinf : eLpNorm (fun x => iterCovD A ex ([] ++ [j]) φ (s, x)) ⊤ volume ≤ α :=
    Finset.single_le_sum (f := fun i => eLpNorm (fun x => covD A (ex i) φ (s, x)) ⊤ volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)
  have hDtop : ∀ c : List (Fin 2), c.length = n + 1 →
      eLpNorm (fun x => iterCovD A ex (c ++ [j]) φ (s, x)) 2 volume ≤ β :=
    fun c hc => le_wn (by simp [hc])
  by_cases ha : a.length = 0
  · obtain rfl := List.length_eq_zero_iff.1 ha
    refine hfin 1 le_self_add _ ?_
    rw [ENNReal.coe_one, one_mul]
    refine (hmul ⊤ 2).trans (mul_le_mul' (hDinf.trans le_self_add) (hDtop b (by simpa using hab)))
  by_cases hb : b.length = 0
  · obtain rfl := List.length_eq_zero_iff.1 hb
    refine hfin 1 le_self_add _ ?_
    rw [ENNReal.coe_one, one_mul, mul_comm (α + γ)]
    rw [mul_comm β]
    refine (hmul 2 ⊤).trans ?_
    rw [mul_comm (α + γ)]
    exact mul_le_mul' (hDtop a (by simpa using hab)) (hDinf.trans le_self_add)
  have ha1 : 1 ≤ a.length := Nat.one_le_iff_ne_zero.2 ha
  have hb1 : 1 ≤ b.length := Nat.one_le_iff_ne_zero.2 hb
  have han : a.length ≤ n + 1 := by omega
  have hbn : b.length ≤ n + 1 := by omega
  refine hfin (Cg * Cg) le_add_self _ ?_
  have := holderTriple_gn ha1 hb1 hab
  refine (hmul (ENNReal.ofReal (2 * (n + 1 : ℕ) / a.length))
    (ENNReal.ofReal (2 * (n + 1 : ℕ) / b.length))).trans ?_
  have hCa : (CD a.length : ℝ≥0∞) ≤ Cg := by
    exact_mod_cast Finset.single_le_sum (f := CD) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega : a.length < n + 2))
  have hCb : (CD b.length : ℝ≥0∞) ≤ Cg := by
    exact_mod_cast Finset.single_le_sum (f := CD) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega : b.length < n + 2))
  have hN0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have ht : 0 ≤ (a.length : ℝ) / (n + 1 : ℕ) := by positivity
  have ht' : 0 ≤ (b.length : ℝ) / (n + 1 : ℕ) := by positivity
  have htt : (a.length : ℝ) / (n + 1 : ℕ) + (b.length : ℝ) / (n + 1 : ℕ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hN0.ne']
    exact_mod_cast hab
  have hDa := (hCD a.length ha1 han S A φ s j a h.ym.smooth h.smooth hs
    (fun m => wn_lt_top hS h hF hs m) rfl).trans
      (mul_le_mul' (mul_le_mul' hCa le_rfl) le_rfl)
  have hDb := (hCD b.length hb1 hbn S A φ s j b h.ym.smooth h.smooth hs
    (fun m => wn_lt_top hS h hF hs m) rfl).trans
      (mul_le_mul' (mul_le_mul' hCb le_rfl) le_rfl)
  refine (mul_le_mul' hDa hDb).trans ?_
  change _ ≤ ((Cg * Cg : ℝ≥0) : ℝ≥0∞) * (α + γ) * β
  have h1 : 1 - (a.length : ℝ) / (n + 1 : ℕ) = (b.length : ℝ) / (n + 1 : ℕ) := by
    linarith only [htt]
  have h2 : 1 - (b.length : ℝ) / (n + 1 : ℕ) = (a.length : ℝ) / (n + 1 : ℕ) := by
    linarith only [htt]
  have hpow : ∀ y : ℝ≥0∞, y ^ ((b.length : ℝ) / (n + 1 : ℕ)) *
      y ^ ((a.length : ℝ) / (n + 1 : ℕ)) = y := fun y => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ ht' ht, add_comm, htt, ENNReal.rpow_one]
  rw [h1, h2, show n + 1 + 1 = n + 2 from rfl, ← hγ, ← hβ]
  calc _ = (Cg : ℝ≥0∞) * Cg * ((γ ^ ((b.length : ℝ) / (n + 1 : ℕ)) *
        γ ^ ((a.length : ℝ) / (n + 1 : ℕ))) * (β ^ ((b.length : ℝ) / (n + 1 : ℕ)) *
        β ^ ((a.length : ℝ) / (n + 1 : ℕ)))) := by ring
    _ = (Cg : ℝ≥0∞) * Cg * γ * β := by rw [hpow, hpow, ← mul_assoc]
    _ ≤ _ := by
      rw [ENNReal.coe_mul]
      gcongr
      exact le_add_self

/-- Higher-order energy estimate for `G`. `g J` is the data of `∂_J G`, `|J| = n + 1`. -/
theorem gauss_higher_energy {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ≥0, ∀ (ε lam S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (V : List (Fin 2) → Plane → ℂ)
    (f g : List (Fin 2) → Plane → ℝ), ε ≤ 1 / 2 → 0 < lam → 0 < S → MemE ε lam S X →
    IsCaloricFlow S X A φ →
    (∀ J, J.length = n + 1 → HasTrace 2 (iterCovD A ex J φ) (V J)) →
    (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ J, J.length = n + 1 →
      eLpNorm (fun x : Plane => iterCovD A ex J φ (s, x)) 2 volume ≤ M) →
    (∀ J, J.length = n → HasTrace 2 (iterD ex J (magField A)) (f J)) →
    (∀ J, J.length = n → MemLp (iterD ex J (magField A)) 2 (volume.restrict (slab S))) →
    (∀ J, J.length = n + 1 → HasTrace 2 (iterD ex J (gaussField A φ)) (g J)) →
    (∀ J, J.length = n + 1 →
      MemLp (iterD ex J (gaussField A φ)) 2 (volume.restrict (slab S))) →
    supNorm (Ioo 0 S) (parNorm 0 (-((n + 1 : ℕ) : ℝ) / 2) (n + 1) 2
        (fun z => (gaussField A φ z : ℂ))) ≤
      C * (∑ J : Fin (n + 1) → Fin 2, eLpNorm (g (List.ofFn J)) 2 volume +
        (∑ j, eLpNorm (X.Dφ j) 2 volume) *
          (∑ J : Fin (n + 1) → Fin 2, eLpNorm (V (List.ofFn J)) 2 volume +
            ∑ J : Fin n → Fin 2, eLpNorm (f (List.ofFn J)) 2 volume)) := by
  obtain ⟨C1, hC1⟩ := covD_higher_energy hn
  obtain ⟨Cs, hCs⟩ := covD_strichartz (p := ⊤) (by simp)
  obtain ⟨Cd, hCd⟩ := covD_smoothing 0
  obtain ⟨C, hC⟩ := energy_on
  obtain ⟨K, hK⟩ := gauss_term_bound n
  choose ι hι a b hab hleib using fun J : Fin (n + 1) → Fin 2 => iterD_sum_conj_mul (List.ofFn J)
  set Kt : ℝ≥0 := ∑ J : Fin (n + 1) → Fin 2,
    ∑ _j : Fin 2, ∑ _i : ι J, K with hKt
  refine ⟨C + C * Kt * (Cs + Cd) * C1,
    fun ε lam S X A φ V f g hε hlam hS hmemE h htrV hbd htrf hmemf htrg hmemg => ?_⟩
  obtain ⟨-, hF, -, -, -⟩ := hmemE.bounds hε hlam hS
  have hprev := hC1 ε lam S X A φ V f hε hlam hS hmemE h htrV hbd htrf hmemf
  set V0 := ∑ J : Fin (n + 1) → Fin 2, eLpNorm (V (List.ofFn J)) 2 volume with hV0
  set f0 := ∑ J : Fin n → Fin 2, eLpNorm (f (List.ofFn J)) 2 volume with hf0
  set g0 := ∑ J : Fin (n + 1) → Fin 2, eLpNorm (g (List.ofFn J)) 2 volume with hg0
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hDdef
  set Gc : HPlane → ℂ := fun z => (gaussField A φ z : ℂ) with hGc
  have hGr : ContDiffOn ℝ ∞ (gaussField A φ) (slab S) :=
    ((contDiffOn_const.sub (h.smooth.norm_sq ℝ)).div_const 2).sub
      (contDiffOn_magField (isOpen_slab S) h.ym.smooth)
  have hGs : ContDiffOn ℝ ∞ Gc (slab S) := Complex.ofRealCLM.contDiff.comp_contDiffOn hGr
  set U : (Fin (n + 1) → Fin 2) → HPlane → ℂ := fun J => iterD ex (List.ofFn J) Gc with hU
  have hUs : ∀ J, ContDiffOn ℝ ∞ (U J) (slab S) := fun J =>
    contDiffOn_iterD (isOpen_slab S) hGs ex _
  have hUeq : ∀ J, EqOn (U J)
      (fun z => ((iterD ex (List.ofFn J) (gaussField A φ) z : ℝ) : ℂ)) (slab S) := fun J =>
    iterD_ofReal (isOpen_slab S) hGr ex _
  set P1 := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ with hP1
  set P2 := parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) 2 2 φ with hP2
  set P3 := parNorm A (-((n + 1 : ℕ) : ℝ) / 2) (n + 2) 2 φ with hP3
  have hPm : ∀ (α : ℝ) (m : ℕ) (p : ℝ≥0∞),
      AEMeasurable (parNorm A α m p φ) (volume.restrict (Ioo 0 S)) := fun α m p =>
    aemeasurable_parNorm h.ym.smooth h.smooth α m p
  -- the source
  have hsrc : ∀ J, ∀ s ∈ Ioo 0 S, eLpNorm (fun x => parOp 0 (U J) (s, x)) 2 volume ≤
      (∑ _j : Fin 2, ∑ _i : ι J, K : ℝ≥0) * ((P1 s + P2 s) * P3 s * ENNReal.ofReal s⁻¹) := by
    intro J s hs
    have hs0 : (0 : ℝ) < s := hs.1
    have hΦ : ∀ k : Fin 2, ContDiffOn ℝ ∞ (covD A (ex k) φ) (slab S) := fun k =>
      contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex k)
    have h0 : ∀ z ∈ slab S, parOp 0 Gc z =
        ∑ k, conj (covD A (ex k) φ z) * covD A (ex k) φ z := by
      intro z hz
      rw [hGc, parOp_zero_ofReal hGr hz, heat_gaussField h.ym h.smooth h.eq hz,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have h1 : ∀ x : Plane, parOp 0 (U J) (s, x) =
        ∑ k, ∑ i, conj (iterCovD A ex (a J i) (covD A (ex k) φ) (s, x)) *
          iterCovD A ex (b J i) (covD A (ex k) φ) (s, x) := by
      intro x
      have hz : ((s, x) : HPlane) ∈ slab S := mem_slab.2 hs
      rw [hU]
      dsimp only
      rw [parOp_zero_iterD hGs (N := parOp 0 Gc) (fun _ _ => rfl) _ _ hz,
        iterD_congr (isOpen_slab S) (d := ex) (g := fun w => ∑ k, conj (covD A (ex k) φ w) *
          covD A (ex k) φ w) h0 _ hz]
      exact hleib J S A (fun k => covD A (ex k) φ) h.ym.smooth hΦ _ hz
    have hc : ∀ (k : Fin 2) (i : ι J), Continuous fun x : Plane =>
        conj (iterCovD A ex (a J i) (covD A (ex k) φ) (s, x)) *
          iterCovD A ex (b J i) (covD A (ex k) φ) (s, x) := fun k i =>
      (Complex.continuous_conj.comp (continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD (isOpen_slab S) h.ym.smooth (hΦ k) ex _).continuousOn hs)).mul
      (continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD (isOpen_slab S) h.ym.smooth (hΦ k) ex _).continuousOn hs)
    set α := ∑ i, eLpNorm (fun x => covD A (ex i) φ (s, x)) ⊤ volume with hα
    have hP : (α + wn A φ 2 s) * wn A φ (n + 2) s =
        (P1 s + P2 s) * P3 s * ENNReal.ofReal s⁻¹ := by
      have e1 : P1 s = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * α := by
        have he : -((⊤ : ℝ≥0∞)⁻¹).toReal + ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by simp
        rw [hP1, parNorm, he, hα]
        congr 1
      have e2 : P2 s = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * wn A φ 2 s := by
        have he : -((2 : ℝ≥0∞)⁻¹).toReal + ((2 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
        rw [hP2, parNorm, he]
        rfl
      have e3 : P3 s = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * wn A φ (n + 2) s := by
        have he : -((n + 1 : ℕ) : ℝ) / 2 + ((n + 2 : ℕ) : ℝ) / 2 = 1 / 2 := by
          push_cast
          ring
        rw [hP3, parNorm, he]
        rfl
      have e4 : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal s⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← Real.rpow_add hs0,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
        norm_num [hs0.ne']
      rw [e1, e2, e3]
      calc (α + wn A φ 2 s) * wn A φ (n + 2) s
          = (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal s⁻¹) * ((α + wn A φ 2 s) * wn A φ (n + 2) s) := by
            rw [e4, one_mul]
        _ = _ := by ring
    rw [← hP]
    have h2 : (fun x : Plane => parOp 0 (U J) (s, x)) =
        ∑ k, ∑ i, fun x : Plane => conj (iterCovD A ex (a J i) (covD A (ex k) φ) (s, x)) *
          iterCovD A ex (b J i) (covD A (ex k) φ) (s, x) := by
      funext x
      rw [h1 x]
      simp only [Finset.sum_apply]
    rw [h2]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => (eLpNorm_sum_le one_le_two).trans ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact hK S X A φ hS h hF s hs k _ _ (by rw [hab J i, List.length_ofFn])
  -- the integral of the source
  set Y : ℝ → ℝ≥0∞ := fun s => (P1 s + P2 s) * P3 s with hY
  have hYm : AEMeasurable Y (volume.restrict (Ioo 0 S)) :=
    ((hPm _ _ _).add (hPm _ _ _)).mul (hPm _ _ _)
  have hYint : ∫⁻ s in Ioo 0 S, Y s * ENNReal.ofReal s⁻¹ ≤
      (((Cs + Cd) * C1 : ℝ≥0) : ℝ≥0∞) * (D * (V0 + f0)) := by
    have h1 : scaleNorm (Ioo 0 S) 2 P1 ≤ Cs * D := hCs S X A φ hS h hF
    have h2 : scaleNorm (Ioo 0 S) 2 P2 ≤ Cd * D :=
      le_add_self.trans (hCd S X A φ 2 hS h hF le_rfl)
    have h3 : scaleNorm (Ioo 0 S) 2 P3 ≤ C1 * (V0 + f0) := le_add_self.trans hprev
    rw [← scaleNorm_one_eq hYm]
    refine (scaleNorm_one_mul_le (f := fun s => P1 s + P2 s) ((hPm _ _ _).add (hPm _ _ _))
      (hPm _ _ _)).trans ?_
    refine (mul_le_mul' ((scaleNorm_add_le one_le_two P1 P2).trans (add_le_add h1 h2)) h3).trans_eq
      ?_
    push_cast
    ring
  have hint : ∀ J, ∫⁻ s in Ioo 0 S, eLpNorm (fun x => parOp 0 (U J) (s, x)) 2 volume ≤
      (∑ _j : Fin 2, ∑ _i : ι J, K : ℝ≥0) *
        ((((Cs + Cd) * C1 : ℝ≥0) : ℝ≥0∞) * (D * (V0 + f0))) := by
    intro J
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo (hsrc J))).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact mul_le_mul' le_rfl hYint
  have henergy : ∀ J, supNorm (Ioo 0 S) (parNorm 0 0 0 2 (U J)) ≤
      C * (eLpNorm (g (List.ofFn J)) 2 volume +
        ∫⁻ s in Ioo 0 S, eLpNorm (fun x => parOp 0 (U J) (s, x)) 2 volume) := by
    intro J
    have hmemU : MemLp (U J) 2 (volume.restrict (slab S)) :=
      (hmemg _ List.length_ofFn).ofReal.ae_eq
        (ae_restrict_of_forall_mem (measurableSet_slab S) fun z hz => (hUeq J hz).symm)
    have h1 := hC S 0 (U J) _ contDiffOn_const (hUs J) hmemU
      (hasTrace_ofReal hS (hUeq J) (htrg _ List.length_ofFn))
    rw [eLpNorm_two_ofReal] at h1
    exact le_self_add.trans h1
  have hlhs : supNorm (Ioo 0 S) (parNorm 0 (-((n + 1 : ℕ) : ℝ) / 2) (n + 1) 2 Gc) ≤
      ∑ J, supNorm (Ioo 0 S) (parNorm 0 0 0 2 (U J)) := by
    refine supNorm_le fun s hs => ?_
    rw [parNorm, neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    refine Finset.sum_le_sum fun J _ => le_trans (le_of_eq ?_) (le_supNorm hs)
    rw [parNorm_order_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, iterCovD_zero]
  refine hlhs.trans ((Finset.sum_le_sum fun J _ =>
    (henergy J).trans (mul_le_mul' le_rfl (add_le_add le_rfl (hint J)))).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hg0, ← Finset.sum_mul,
    ← ENNReal.ofNNReal_finsetSum, ← hKt]
  have e : (C : ℝ≥0∞) * (g0 + Kt * ((((Cs + Cd) * C1 : ℝ≥0) : ℝ≥0∞) * (D * (V0 + f0)))) =
      (C : ℝ≥0∞) * g0 + ((C * Kt * (Cs + Cd) * C1 : ℝ≥0) : ℝ≥0∞) * (D * (V0 + f0)) := by
    push_cast
    ring
  have key : ∀ (c x : ℝ≥0) (u v : ℝ≥0∞),
      (c : ℝ≥0∞) * u + x * v ≤ ((c + x : ℝ≥0) : ℝ≥0∞) * (u + v) := fun c x u v => by
    rw [ENNReal.coe_add, mul_add]
    exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
  rw [e]
  exact key _ _ _ _

end Magnetic
