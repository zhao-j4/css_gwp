module

public import css_gwp.Magnetic.Defs
public import css_gwp.Magnetic.Parabolic.Commuted
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Parabolic.Translate
import css_gwp.Magnetic.ParabolicEnergy
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Heat.HeatBounds
import Mathlib.Data.Set.Finite.List
import css_gwp.Magnetic.Parabolic.DiffSource

/-!
# Smoothing estimates for the covariant heat equation

Along a solution of the abelian Yang–Mills heat flow with `‖F₀‖₂ ≤ S^{-1/2}`, the solution of
`(𝐃_s - 𝐃^ℓ 𝐃_ℓ) U = N` gains derivatives.

## Main statements

* `parabolic_smoothing`: the smoothing estimate.
* `parabolic_dyadic_smoothing`: the smoothing estimate on a dyadic interval of heat times.

The commuted equation `parOp_iterCovD` is in `css_gwp.Magnetic.Parabolic.Commuted`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The commutator terms -/

/-- The bound of one commutator term `∂_a F₁₂ 𝐃_b U`. -/
private lemma commutator_term_bound {S s γ : ℝ} (hs : s ∈ Ioo 0 S) {A : HPlane → HPlane →L[ℝ] ℝ}
    {U : HPlane → ℂ} (hA : IsYMHeatFlow S A) (hU : ContDiffOn ℝ ∞ U (slab S))
    {a b : List (Fin 2)} (hγ : γ + 1 = 1 / 2 + (1 / 2 + (a.length : ℝ) / 2) + (b.length : ℝ) / 2)
    {M : ℝ≥0∞}
    (hM : ENNReal.ofReal (s ^ (1 / 2 + (a.length : ℝ) / 2)) *
        eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume ≤ M) :
    ENNReal.ofReal (s ^ (γ + 1)) *
        eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) *
          iterCovD A ex b U (s, x)) 2 volume ≤
      M * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * parNorm A 0 b.length 2 U s) := by
  have hs0 : (0 : ℝ) < s := hs.1
  have hFc : Continuous fun x : Plane => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) hA.smooth)
        ex a).continuousOn hs)
  have hVc : Continuous fun x : Plane => iterCovD A ex b U (s, x) :=
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab S) hA.smooth hU ex b).continuousOn hs
  have hH : eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) *
        iterCovD A ex b U (s, x)) 2 volume ≤
      eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume *
        eLpNorm (fun x => iterCovD A ex b U (s, x)) 2 volume := by
    have h : eLpNorm ((fun x : Plane => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) •
          fun x : Plane => iterCovD A ex b U (s, x)) 2 volume ≤
        eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume *
          eLpNorm (fun x => iterCovD A ex b U (s, x)) 2 volume :=
      eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hFc.aestronglyMeasurable
    exact h
  have hb := eLpNorm_iterCovD_le_parNorm A 0 2 U s b
  rw [zero_add] at hb
  have hsplit : ENNReal.ofReal (s ^ (γ + 1)) = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
      ENNReal.ofReal (s ^ (1 / 2 + (a.length : ℝ) / 2)) *
        ENNReal.ofReal (s ^ ((b.length : ℝ) / 2)) := by
    rw [hγ, Real.rpow_add hs0, Real.rpow_add hs0,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl hH).trans ?_
  rw [hsplit]
  calc _ = (ENNReal.ofReal (s ^ (1 / 2 + (a.length : ℝ) / 2)) *
          eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume) *
        (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s ^ ((b.length : ℝ) / 2)) *
          eLpNorm (fun x => iterCovD A ex b U (s, x)) 2 volume)) := by ring
    _ ≤ _ := by gcongr

/-! ### The weight `s^{1/2}` -/

private lemma aemeasurable_sqrtWeight (S : ℝ) :
    AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ (1 / 2 : ℝ))) (volume.restrict (Ioo 0 S)) :=
  (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable

/-! ### The induction step -/

/-- The `L²` norm of the right side of the commuted equation. -/
private lemma source_bound {S s γ : ℝ} {n : ℕ} (hs : s ∈ Ioo 0 S) {A : HPlane → HPlane →L[ℝ] ℝ}
    {U N : HPlane → ℂ} (hA : IsYMHeatFlow S A) (hU : ContDiffOn ℝ ∞ U (slab S))
    (hN : ContDiffOn ℝ ∞ N (slab S)) (hγ : γ = (n : ℝ) / 2) (J : List (Fin 2))
    (hJ : J.length = n) (c : List (Fin 2) → List (Fin 2) → ℂ)
    (hc : ∀ a b, c a b ≠ 0 → a.length + b.length = J.length ∧ b ≠ [])
    (heq : ∀ x : Plane, parOp A (iterCovD A ex J U) (s, x) =
      (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
        ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) * iterCovD A ex ab.2 U (s, x)) +
          iterCovD A ex J N (s, x))
    (T : Finset (List (Fin 2) × List (Fin 2)))
    (hT : ∀ a b : List (Fin 2), a.length + b.length = n → (a, b) ∈ T)
    (K : List (Fin 2) × List (Fin 2) → ℝ≥0∞)
    (hK : ∀ ab : List (Fin 2) × List (Fin 2), ab.1.length + ab.2.length = n → ab.2 ≠ [] →
      ENNReal.ofReal (s ^ (1 / 2 + (ab.1.length : ℝ) / 2)) *
        eLpNorm (fun x => ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume ≤ K ab) :
    parNorm A (γ + 1) 0 2 (parOp A (iterCovD A ex J U)) s ≤
      (∑ ab ∈ T, if c ab.1 ab.2 = 0 then 0 else
        ‖c ab.1 ab.2‖ₑ * (K ab *
          (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * parNorm A 0 ab.2.length 2 U s))) +
        parNorm A 1 n 2 N s := by
  have hFc : ∀ a : List (Fin 2),
      Continuous fun x : Plane => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) := fun a =>
    Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) hA.smooth)
        ex a).continuousOn hs)
  have hVc : ∀ b : List (Fin 2), Continuous fun x : Plane => iterCovD A ex b U (s, x) :=
    fun b => continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab S) hA.smooth hU ex b).continuousOn hs
  have hNc : Continuous fun x : Plane => iterCovD A ex J N (s, x) :=
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab S) hA.smooth hN ex J).continuousOn hs
  set f : List (Fin 2) × List (Fin 2) → Plane → ℂ := fun ab x => c ab.1 ab.2 *
    (((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) * iterCovD A ex ab.2 U (s, x)) with hf
  have hfc : ∀ ab, Continuous (f ab) := fun ab =>
    continuous_const.mul ((hFc ab.1).mul (hVc ab.2))
  have hsum : (fun x : Plane => parOp A (iterCovD A ex J U) (s, x)) =
      (∑ ab ∈ T, f ab) + fun x => iterCovD A ex J N (s, x) := by
    funext x
    rw [heq x, Pi.add_apply, Finset.sum_apply]
    congr 1
    rw [finsum_eq_sum_of_support_subset]
    · exact Finset.sum_congr rfl fun ab _ => by rw [hf, mul_assoc]
    · intro ab hab
      have h := hc ab.1 ab.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hab))
      exact hT ab.1 ab.2 (h.1.trans hJ)
  have htri : eLpNorm (fun x => parOp A (iterCovD A ex J U) (s, x)) 2 volume ≤
      (∑ ab ∈ T, eLpNorm (f ab) 2 volume) +
        eLpNorm (fun x => iterCovD A ex J N (s, x)) 2 volume := by
    rw [hsum]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    exact eLpNorm_sum_le one_le_two
  rw [parNorm_order_zero]
  refine (mul_le_mul' le_rfl htri).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun ab _ => ?_) ?_
  · split_ifs with h0
    · have : f ab = 0 := by
        funext x
        simp [hf, h0]
      simp [this]
    · have h := hc ab.1 ab.2 h0
      have hlen : ab.1.length + ab.2.length = n := h.1.trans hJ
      have hfn : eLpNorm (f ab) 2 volume = ‖c ab.1 ab.2‖ₑ *
          eLpNorm (fun x => ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) *
            iterCovD A ex ab.2 U (s, x)) 2 volume :=
        eLpNorm_const_smul (c ab.1 ab.2) (fun x : Plane =>
          ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) * iterCovD A ex ab.2 U (s, x)) 2 volume
      rw [hfn, mul_left_comm]
      refine mul_le_mul' le_rfl (commutator_term_bound hs hA hU ?_ (hK ab hlen h.2))
      have hcast : (ab.1.length : ℝ) + ab.2.length = n := by exact_mod_cast hlen
      rw [hγ]
      linarith
  · have h := eLpNorm_iterCovD_le_parNorm A 1 2 N s J
    rw [hJ] at h
    rwa [hγ, add_comm ((n : ℝ) / 2) 1]

/-- The right side of the smoothing estimate at order `n`. -/
private noncomputable abbrev smoothingRHS (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (U₀ : Plane → ℂ)
    (N : HPlane → ℂ) (n : ℕ) : ℝ≥0∞ :=
  eLpNorm U₀ 2 volume +
    ∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 S) 1 (parNorm A 1 m 2 N)

private lemma smoothingRHS_mono (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (U₀ : Plane → ℂ)
    (N : HPlane → ℂ) {m n : ℕ} (h : m ≤ n) : smoothingRHS S A U₀ N m ≤ smoothingRHS S A U₀ N n :=
  add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))

/-- The smoothing estimate at all orders `m ≤ n`. -/
private lemma smoothing_upto (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ : Plane → ℝ) (U N : HPlane → ℂ) (U₀ : Plane → ℂ), 0 < S → IsYMHeatFlow S A →
    HasMagneticData S A F₀ → eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    ContDiffOn ℝ ∞ U (slab S) → (∀ z ∈ slab S, parOp A U z = N z) →
    MemLp U 2 (volume.restrict (slab S)) → HasTrace 2 U U₀ → ∀ m ≤ n,
    supNorm (Ioo 0 S) (parNorm A 0 m 2 U) + scaleNorm (Ioo 0 S) 2 (parNorm A 0 (m + 1) 2 U) ≤
      C * smoothingRHS S A U₀ N m := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := parabolic_energy
    refine ⟨C, fun S A F₀ U N U₀ _ hA _ _ hU hN hmem htr m hm => ?_⟩
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    have h := hC S A U N U₀ hA.smooth hU hN hmem htr
    simpa [smoothingRHS] using h
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨Cw, hCw⟩ := parabolic_weighted_energy
    choose Cm hCm using magField_word_bound
    set n := k + 1 with hn
    set γ : ℝ := (n : ℝ) / 2 with hγ
    have hγ0 : 0 < γ := by
      rw [hγ, hn]; positivity
    choose c hc hceq using fun J : Fin n → Fin 2 => parOp_iterCovD (List.ofFn J)
    set T : Finset (List (Fin 2) × List (Fin 2)) :=
      (List.finite_length_le (Fin 2) n).toFinset ×ˢ (List.finite_length_le (Fin 2) n).toFinset
      with hTdef
    have hT : ∀ a b : List (Fin 2), a.length + b.length = n → (a, b) ∈ T := by
      intro a b hab
      simp only [hTdef, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      omega
    set Kc : (Fin n → Fin 2) → ℝ≥0 := fun J =>
      ∑ ab ∈ T, ‖c J ab.1 ab.2‖₊ * (Cm ab.1.length * D) with hKc
    set γc : ℝ≥0 := (ENNReal.ofReal (γ ^ (1 / 2 : ℝ))).toNNReal with hγc
    set Cstep : ℝ≥0 := ∑ J : Fin n → Fin 2, Cw * (γc * D + (Kc J + 1)) with hCstep
    refine ⟨D + Cstep, fun S A F₀ U N U₀ hS hA hF hF₀ hU hN hmem htr m hm => ?_⟩
    rcases Nat.lt_or_ge m n with hmn | hmn
    · refine (hD S A F₀ U N U₀ hS hA hF hF₀ hU hN hmem htr m (by omega)).trans ?_
      gcongr
      exact le_self_add
    obtain rfl : m = n := le_antisymm hm hmn
    refine le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2 (le_add_self (a := Cstep) (b := D))) le_rfl)
    set R := smoothingRHS S A U₀ N n with hR
    have hNs : ContDiffOn ℝ ∞ N (slab S) :=
      (contDiffOn_parOp (isOpen_slab S) hA.smooth hU).congr fun z hz => (hN z hz).symm
    have hIH : ∀ l ≤ n, 1 ≤ l → scaleNorm (Ioo 0 S) 2 (parNorm A 0 l 2 U) ≤ D * R := by
      intro l hl hl1
      obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
      refine le_add_self.trans ((hD S A F₀ U N U₀ hS hA hF hF₀ hU hN hmem htr j
        (by omega)).trans ?_)
      exact mul_le_mul' le_rfl (smoothingRHS_mono S A U₀ N (by omega))
    have hV : ∀ J : Fin n → Fin 2,
        ContDiffOn ℝ ∞ (iterCovD A ex (List.ofFn J) U) (slab S) := fun J =>
      contDiffOn_iterCovD (isOpen_slab S) hA.smooth hU ex (List.ofFn J)
    have hW : ∀ J : Fin n → Fin 2,
        ContDiffOn ℝ ∞ (parOp A (iterCovD A ex (List.ofFn J) U)) (slab S) := fun J =>
      contDiffOn_parOp (isOpen_slab S) hA.smooth (hV J)
    have hm : ∀ (α : ℝ) (l : ℕ) (V : HPlane → ℂ), ContDiffOn ℝ ∞ V (slab S) →
        AEMeasurable (parNorm A α l 2 V) (volume.restrict (Ioo 0 S)) := fun α l V hV' =>
      aemeasurable_parNorm hA.smooth hV' α l 2
    have hF₀' : ∀ J : Fin n → Fin 2,
        scaleNorm (Ioo 0 S) 1 (parNorm A (γ + 1) 0 2 (parOp A (iterCovD A ex (List.ofFn J) U))) ≤
          (Kc J + 1 : ℝ≥0) * R := by
      intro J
      set g : List (Fin 2) × List (Fin 2) → ℝ → ℝ≥0∞ := fun ab s =>
        ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * parNorm A 0 ab.2.length 2 U s with hg
      have hgm : ∀ ab, AEMeasurable (g ab) (volume.restrict (Ioo 0 S)) := fun ab =>
        (aemeasurable_sqrtWeight S).mul (hm 0 ab.2.length U hU)
      set t : List (Fin 2) × List (Fin 2) → ℝ → ℝ≥0∞ := fun ab s =>
        if c J ab.1 ab.2 = 0 then 0 else
          (‖c J ab.1 ab.2‖₊ * Cm ab.1.length : ℝ≥0) * (eLpNorm F₀ 2 volume * g ab s) with ht
      have htm : ∀ ab, AEMeasurable (t ab) (volume.restrict (Ioo 0 S)) := by
        intro ab
        by_cases h0 : c J ab.1 ab.2 = 0
        · simp only [ht, ite_eq_left h0]
          exact aemeasurable_const
        · simp only [ht, ite_eq_right h0]
          exact ((hgm ab).const_mul _).const_mul _
      have hpt : ∀ s ∈ Ioo 0 S,
          parNorm A (γ + 1) 0 2 (parOp A (iterCovD A ex (List.ofFn J) U)) s ≤
            (∑ ab ∈ T, t ab s) + parNorm A 1 n 2 N s := by
        intro s hs
        refine (source_bound hs hA hU hNs hγ (List.ofFn J) List.length_ofFn (c J) (hc J)
          (fun x => hceq J S A U N hA hU hN (s, x) (mem_slab.2 hs)) T hT
          (fun ab => Cm ab.1.length * eLpNorm F₀ 2 volume)
          (fun ab _ _ => hCm _ S A F₀ hA hF ab.1 rfl s hs)).trans (le_of_eq ?_)
        congr 1
        refine Finset.sum_congr rfl fun ab _ => ?_
        simp only [ht, hg, eNorm_eq_nnNorm, ENNReal.coe_mul]
        split_ifs
        · rfl
        · ring
      have hsm : AEMeasurable (fun s => ∑ ab ∈ T, t ab s) (volume.restrict (Ioo 0 S)) :=
        Finset.aemeasurable_fun_sum _ fun ab _ => htm ab
      refine (scaleNorm_mono measurableSet_Ioo (hm _ _ _ (hW J)) hpt).trans ?_
      refine (scaleNorm_add_le le_rfl _ _).trans ?_
      rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
      refine add_le_add ?_ ?_
      · refine (scaleNorm_sum_le le_rfl T t).trans ?_
        rw [hKc]
        simp only [ENNReal.ofNNReal_finsetSum]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun ab _ => ?_
        by_cases h0 : c J ab.1 ab.2 = 0
        · have : t ab = 0 := by
            funext s
            simp [ht, h0]
          rw [this]
          simp [scaleNorm]
        · have h := hc J ab.1 ab.2 h0
          rw [List.length_ofFn] at h
          have hb1 : 1 ≤ ab.2.length := List.length_pos_iff.2 h.2
          have : t ab = fun s => ((‖c J ab.1 ab.2‖₊ * Cm ab.1.length : ℝ≥0) : ℝ≥0∞) *
              (eLpNorm F₀ 2 volume * g ab s) := by
            funext s
            simp only [ht, ite_eq_right h0]
          rw [this]
          have hFt : eLpNorm F₀ 2 volume ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF₀
          have h1 : scaleNorm (Ioo 0 S) 1 (fun s => eLpNorm F₀ 2 volume * g ab s) ≤
              eLpNorm F₀ 2 volume * scaleNorm (Ioo 0 S) 1 (g ab) := by
            have := scaleNorm_const_mul_le (I := Ioo 0 S) (q := 1)
              (eLpNorm F₀ 2 volume).toNNReal (hgm ab)
            rwa [ENNReal.coe_toNNReal hFt] at this
          refine (scaleNorm_const_mul_le _ ((hgm ab).const_mul _)).trans ?_
          rw [← mul_assoc (‖c J ab.1 ab.2‖₊), ENNReal.coe_mul _ D, mul_assoc]
          refine mul_le_mul' le_rfl (h1.trans ?_)
          exact (mul_scaleNorm_one_le_of_small hS hF₀ (hm 0 ab.2.length U hU)).trans
            (hIH ab.2.length (by omega) hb1)
      · exact le_add_self.trans' (Finset.single_le_sum
          (f := fun m => scaleNorm (Ioo 0 S) 1 (parNorm A 1 m 2 N)) (fun _ _ => zero_le)
          (Finset.self_mem_range_succ n))
    have hstep : ∀ J : Fin n → Fin 2,
        supNorm (Ioo 0 S) (parNorm A γ 0 2 (iterCovD A ex (List.ofFn J) U)) +
          scaleNorm (Ioo 0 S) 2 (parNorm A γ 1 2 (iterCovD A ex (List.ofFn J) U)) ≤
        (Cw * (γc * D + (Kc J + 1)) : ℝ≥0) * R := by
      intro J
      refine (hCw γ S A _ _ hγ0 hA.smooth (hV J) (fun _ _ => rfl)).trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [ENNReal.coe_add (γc * D), add_mul]
      refine add_le_add ?_ (hF₀' J)
      rw [ENNReal.coe_mul, mul_assoc, hγc, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl ?_
      refine le_trans (scaleNorm_mono measurableSet_Ioo (hm _ _ _ (hV J)) fun s _ => ?_)
        (hIH n le_rfl (by omega))
      rw [parNorm_eq_sum_order_zero A n 2 U s]
      exact Finset.single_le_sum
        (f := fun J : Fin n → Fin 2 => parNorm A γ 0 2 (iterCovD A ex (List.ofFn J) U) s)
        (fun _ _ => zero_le) (Finset.mem_univ J)
    have h1 : supNorm (Ioo 0 S) (parNorm A 0 n 2 U) ≤
        ∑ J : Fin n → Fin 2,
          supNorm (Ioo 0 S) (parNorm A γ 0 2 (iterCovD A ex (List.ofFn J) U)) := by
      refine supNorm_le fun s hs => ?_
      rw [parNorm_eq_sum_order_zero A n 2 U s]
      exact Finset.sum_le_sum fun J _ => le_supNorm hs
    have h2 : scaleNorm (Ioo 0 S) 2 (parNorm A 0 (n + 1) 2 U) ≤
        ∑ J : Fin n → Fin 2,
          scaleNorm (Ioo 0 S) 2 (parNorm A γ 1 2 (iterCovD A ex (List.ofFn J) U)) := by
      have he : parNorm A 0 (n + 1) 2 U = fun s =>
          ∑ J : Fin n → Fin 2, parNorm A γ 1 2 (iterCovD A ex (List.ofFn J) U) s :=
        funext fun s => parNorm_succ_eq_sum_order_one A n 2 U s
      rw [he]
      exact scaleNorm_sum_le one_le_two _ _
    refine (add_le_add h1 h2).trans ?_
    rw [← Finset.sum_add_distrib, hCstep, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    exact Finset.sum_le_sum fun J _ => hstep J

/-- **Smoothing estimate** (paper: `eq:abs-smooth`). -/
theorem parabolic_smoothing (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ : Plane → ℝ) (U N : HPlane → ℂ) (U₀ : Plane → ℂ), 0 < S → IsYMHeatFlow S A →
    HasMagneticData S A F₀ → eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    ContDiffOn ℝ ∞ U (slab S) → (∀ z ∈ slab S, parOp A U z = N z) →
    MemLp U 2 (volume.restrict (slab S)) → HasTrace 2 U U₀ →
    supNorm (Ioo 0 S) (parNorm A 0 n 2 U) + scaleNorm (Ioo 0 S) 2 (parNorm A 0 (n + 1) 2 U) ≤
      C * (eLpNorm U₀ 2 volume +
        ∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 S) 1 (parNorm A 1 m 2 N)) := by
  obtain ⟨C, hC⟩ := smoothing_upto n
  exact ⟨C, fun S A F₀ U N U₀ hS hA hF hF₀ hU hN hmem htr =>
    hC S A F₀ U N U₀ hS hA hF hF₀ hU hN hmem htr n le_rfl⟩

/-! ### Dyadic intervals -/

/-- The norm for the translated data. -/
private lemma parNorm_translate (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (m : ℕ) (V : HPlane → ℂ)
    (c σ : ℝ) :
    parNorm (fun z => A (z + (c, 0))) α m 2 (fun z => V (z + (c, 0))) σ =
      ENNReal.ofReal (σ ^ (α + (m : ℝ) / 2)) * ∑ J : Fin m → Fin 2,
        eLpNorm (fun x => iterCovD A ex (List.ofFn J) V (σ + c, x)) 2 volume := by
  rw [parNorm]
  simp only [iterCovD_comp_add_right, Prod.mk_add_mk, add_zero]

/-- **Dyadic smoothing estimate** (paper: `eq:dyadic-smooth`). -/
theorem parabolic_dyadic_smoothing (n : ℕ) (γ : ℝ) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (A : HPlane → HPlane →L[ℝ] ℝ) (F₀ : Plane → ℝ) (U N : HPlane → ℂ) (s' : ℝ), IsYMHeatFlow S A →
    HasMagneticData S A F₀ → eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    ContDiffOn ℝ ∞ U (slab S) → (∀ z ∈ slab S, parOp A U z = N z) → s' ∈ Ioo 0 S →
    MemLp U 2 (volume.restrict (Ioo (s' / 2) s' ×ˢ univ)) →
    parNorm A γ n 2 U s' ≤ C * (ENNReal.ofReal (s' ^ γ) * eLpNorm (fun x => U (s' / 2, x)) 2 volume +
        ∑ m ∈ Finset.range (n + 1), scaleNorm (Icc (s' / 2) s') 2 (parNorm A (1 + γ) m 2 N)) := by
  obtain ⟨Cs, hCs⟩ := parabolic_smoothing n
  refine ⟨(2 ^ ((n : ℝ) / 2) : ℝ).toNNReal * Cs * (2 ^ |γ| : ℝ).toNNReal,
    fun S A F₀ U N s' hA hF hF₀ hU hN hs' hmem => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, s' = c + c := ⟨s' / 2, by ring⟩
  have hc2 : (c + c) / 2 = c := by ring
  rw [hc2] at hmem ⊢
  have hc : 0 < c := by linarith [hs'.1]
  have hcS : c + c ≤ S := hs'.2.le
  have hcI : c ∈ Ioo 0 S := ⟨hc, by linarith [hs'.2]⟩
  have hS : 0 < S := hc.trans hcI.2
  have hNs : ContDiffOn ℝ ∞ N (slab S) :=
    (contDiffOn_parOp (isOpen_slab S) hA.smooth hU).congr fun z hz => (hN z hz).symm
  have hF₀m : MemLp F₀ 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hF₀.trans_lt ENNReal.ofReal_lt_top)
  set F₁ : Plane → ℝ := fun x => magField A (c, x) with hF₁
  have hF₁le : eLpNorm F₁ 2 volume ≤ ENNReal.ofReal (c ^ (-(1 / 2) : ℝ)) := by
    have he : F₁ = heat c F₀ := funext fun x => magField_eq_heat hA hF hF₀m hcI x
    rw [he]
    refine (Heat.eLpNorm_heat_le_self
      (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF₀))
      hc one_le_two).trans (hF₀.trans (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow_of_nonpos hc hcI.2.le (by norm_num)
  have hA' := hA.translate hc hcS
  have hsub : Ioo c (c + c) ×ˢ (univ : Set Plane) ⊆ slab S :=
    prod_mono (Ioo_subset_Ioo hc.le hcS) Subset.rfl
  have hF' : HasMagneticData c (fun z => A (z + (c, 0))) F₁ := by
    refine ⟨?_, ?_⟩
    · rw [magField_comp_add_right]
      exact memLp_slab_translate (hF.memLp.mono_measure (Measure.restrict_mono hsub le_rfl))
    · rw [magField_comp_add_right]
      exact hasTrace_translate hcI (contDiffOn_magField (isOpen_slab S) hA.smooth).continuousOn 2
  have hsm := hCs c (fun z => A (z + (c, 0))) F₁ (fun z => U (z + (c, 0)))
    (fun z => N (z + (c, 0))) (fun x => U (c, x)) hc hA' hF' hF₁le
    (contDiffOn_translate hc hcS hU)
    (fun z hz => by rw [parOp_comp_add_right]; exact hN _ (add_mem_slab hc hcS hz))
    (memLp_slab_translate hmem) (hasTrace_translate hcI hU.continuousOn 2)
  set B : ℝ≥0∞ := Cs * (eLpNorm (fun x => U (c, x)) 2 volume +
    ∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 c) 1
      (parNorm (fun z => A (z + (c, 0))) 1 m 2 (fun z => N (z + (c, 0))))) with hB
  -- the bound at the times `σ + c`, `σ → c`
  set σ : ℕ → ℝ := fun k => c - c / (k + 2) with hσ
  have hσI : ∀ k, σ k ∈ Ioo 0 c := by
    intro k
    have h1 : c / (k + 2) < c := by
      rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    have h2 : 0 < c / (k + 2) := by positivity
    exact ⟨by simp only [hσ]; linarith, by simp only [hσ]; linarith⟩
  have hσc : Tendsto σ atTop (𝓝 c) := by
    have h : Tendsto (fun k : ℕ => c / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h.const_sub c
  set g : ℝ → ℝ≥0∞ := fun t =>
    ∑ J : Fin n → Fin 2, eLpNorm (fun x => iterCovD A ex (List.ofFn J) U (t, x)) 2 volume with hg
  have hgk : ∀ k, g (σ k + c) ≤ B * ENNReal.ofReal (σ k ^ ((n : ℝ) / 2))⁻¹ := by
    intro k
    have h0 : 0 < σ k ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (hσI k).1 _
    have h := (le_supNorm (g := parNorm (fun z => A (z + (c, 0))) 0 n 2 (fun z => U (z + (c, 0))))
      (hσI k)).trans (le_self_add.trans hsm)
    rw [parNorm_translate, zero_add] at h
    rw [ENNReal.ofReal_inv_of_pos h0, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h0).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  have hgs : g (c + c) ≤ B * ENNReal.ofReal (c ^ ((n : ℝ) / 2))⁻¹ := by
    have h0 : 0 < c ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hc _
    have hlim : Tendsto (fun k => B * ENNReal.ofReal (σ k ^ ((n : ℝ) / 2))⁻¹) atTop
        (𝓝 (B * ENNReal.ofReal (c ^ ((n : ℝ) / 2))⁻¹)) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
        ((hσc.rpow_const (Or.inl hc.ne')).inv₀ h0.ne')) (Or.inl ?_)
      exact (ENNReal.ofReal_pos.2 (inv_pos.2 h0)).ne'
    refine le_trans ?_ (hlim.liminf_eq.le)
    refine le_trans ?_ (liminf_le_liminf (Eventually.of_forall hgk))
    exact sum_eLpNorm_le_liminf
      (fun J : Fin n → Fin 2 =>
        (contDiffOn_iterCovD (isOpen_slab S) hA.smooth hU ex (List.ofFn J)).continuousOn)
      hs' (fun k => ⟨by linarith [(hσI k).1], by linarith [(hσI k).2, hs'.2]⟩)
      (hσc.add_const c)
  have hsrc : ∀ m, ENNReal.ofReal ((c + c) ^ γ) * scaleNorm (Ioo 0 c) 1
        (parNorm (fun z => A (z + (c, 0))) 1 m 2 (fun z => N (z + (c, 0)))) ≤
      ENNReal.ofReal (2 ^ |γ|) * scaleNorm (Icc c (c + c)) 2 (parNorm A (1 + γ) m 2 N) := by
    intro m
    refine source_dyadic hc m
      (h := fun t => ∑ J : Fin m → Fin 2,
        eLpNorm (fun x => iterCovD A ex (List.ofFn J) N (t, x)) 2 volume)
      (fun t => rfl) ?_ (fun τ => parNorm_translate A 1 m N c τ) ?_
    · exact (aemeasurable_parNorm hA.smooth hNs (1 + γ) m 2).mono_set
        (Icc_subset_Ioo hc hs'.2)
    · exact aemeasurable_parNorm hA'.smooth (contDiffOn_translate hc hcS hNs) 1 m 2
  have hfin : parNorm A γ n 2 U (c + c) =
      ENNReal.ofReal ((c + c) ^ (γ + (n : ℝ) / 2)) * g (c + c) := rfl
  have hpow : (c + c) ^ (γ + (n : ℝ) / 2) * (c ^ ((n : ℝ) / 2))⁻¹ =
      2 ^ ((n : ℝ) / 2) * (c + c) ^ γ := by
    have h2 : (c + c) ^ ((n : ℝ) / 2) = 2 ^ ((n : ℝ) / 2) * c ^ ((n : ℝ) / 2) := by
      rw [← two_mul, Real.mul_rpow zero_le_two hc.le]
    have h0 : 0 < c ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hc _
    rw [Real.rpow_add (by linarith : 0 < c + c), h2]
    field_simp
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ |γ|) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow one_le_two (abs_nonneg γ))
  have hmain : ENNReal.ofReal ((c + c) ^ γ) * B ≤ Cs * (ENNReal.ofReal (2 ^ |γ|) *
      (ENNReal.ofReal ((c + c) ^ γ) * eLpNorm (fun x => U (c, x)) 2 volume +
        ∑ m ∈ Finset.range (n + 1), scaleNorm (Icc c (c + c)) 2 (parNorm A (1 + γ) m 2 N))) := by
    rw [hB, mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (le_mul_of_one_le_left' h1) (Finset.sum_le_sum fun m _ => hsrc m)
  rw [hfin]
  refine (mul_le_mul' le_rfl hgs).trans ?_
  have e : ENNReal.ofReal ((c + c) ^ (γ + (n : ℝ) / 2)) *
      (B * ENNReal.ofReal (c ^ ((n : ℝ) / 2))⁻¹) =
      ENNReal.ofReal (2 ^ ((n : ℝ) / 2)) * (ENNReal.ofReal ((c + c) ^ γ) * B) := by
    rw [mul_comm B, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hpow,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [e]
  refine (mul_le_mul' le_rfl hmain).trans (le_of_eq ?_)
  simp only [ENNReal.coe_mul, ENNReal.ofReal]
  ring

end Magnetic
