module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.Equations
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.HigherEnergy.Slices
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Parabolic.DiffTerms
import css_gwp.Magnetic.Parabolic.DiffSource
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import css_gwp.Magnetic.Covariant.IterD

/-!
# The difference of the sources `N_j = -2i F_{jl} 𝐃_l φ`

The source of the equation for `𝐃_j φ` is split as `δF · 𝐃φ + F' · δ𝐃φ`, and each factor is
estimated at a fixed heat-time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.ExtensionMapAux

variable {S : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ}

/-- `T_b(s) = ‖s^{-1/2} δ(s^{1/2}𝐃)^{(b+1)} φ(s)‖₂`, the norm of `δ(s^{1/2}𝐃)^{(b)} 𝐃φ`. -/
noncomputable abbrev Tn (A A' : HConn) (φ φ' : HPlane → ℂ) (b : ℕ) : ℝ → ℝ≥0∞ :=
  parNormDiff A A' (-(1 / 2)) (b + 1) 2 φ φ'

/-- `δ(s^{1/2}𝐃)^{(n+1)} U` in terms of `δ(s^{1/2}𝐃)^{(n)} 𝐃_j U`. -/
theorem parNormDiff_succ_eq_sum_covD (A A' : HConn) (α : ℝ) (n : ℕ) (p : ℝ≥0∞)
    (U U' : HPlane → ℂ) (s : ℝ) :
    parNormDiff A A' α (n + 1) p U U' s =
      ∑ j, parNormDiff A A' (α + 1 / 2) n p (covD A (ex j) U) (covD A' (ex j) U') s := by
  unfold parNormDiff
  rw [sum_words_snoc n (fun J => eLpNorm (fun x =>
    iterCovD A ex J U (s, x) - iterCovD A' ex J U' (s, x)) p volume), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · congr 2
    push_cast
    ring
  · refine Finset.sum_congr rfl fun K _ => ?_
    simp only [iterCovD_append]
    rfl

/-- `T_b` is the norm of `δ(s^{1/2}𝐃)^{(b)} 𝐃φ`, summed over the components of `𝐃φ`. -/
theorem Tn_eq (A A' : HConn) (φ φ' : HPlane → ℂ) (b : ℕ) (s : ℝ) :
    Tn A A' φ φ' b s =
      ∑ j, parNormDiff A A' 0 b 2 (covD A (ex j) φ) (covD A' (ex j) φ') s := by
  rw [Tn, parNormDiff_succ_eq_sum_covD, show (-(1 / 2) : ℝ) + 1 / 2 = 0 by norm_num]

private theorem list_le (g : List (Fin 2) × List (Fin 2) → Plane → ℂ) (B : ℝ≥0∞) :
    ∀ L : List (List (Fin 2) × List (Fin 2)), (∀ b ∈ L, Continuous (g b)) →
      (∀ b ∈ L, eLpNorm (g b) 2 volume ≤ B) →
      Continuous (fun x => (L.map fun b => g b x).sum) ∧
      eLpNorm (fun x => (L.map fun b => g b x).sum) 2 volume ≤ L.length * B
  | [], _, _ => by
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
      exact ⟨continuous_const, by simp⟩
  | b :: L, hc, hb => by
      have ih := list_le g B L (fun c hc' => hc c (List.mem_cons_of_mem _ hc'))
        (fun c hc' => hb c (List.mem_cons_of_mem _ hc'))
      have hcb := hc b (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨hcb.add ih.1, (eLpNorm_add_le one_le_two).trans ?_⟩
      rw [add_mul, one_mul, add_comm ((L.length : ℝ≥0∞) * B)]
      exact add_le_add (hb b (List.mem_cons_self ..)) ih.2

/-- Each component `F_{jl}` of the curvature is `0`, `F₁₂` or `-F₁₂`. -/
private theorem curv_cases (j l : Fin 2) :
    (∀ A : HConn, curv A (ex j) (ex l) = fun _ => 0) ∨
      (∀ A : HConn, curv A (ex j) (ex l) = magField A) ∨
      (∀ A : HConn, curv A (ex j) (ex l) = fun z => -magField A z) := by
  have hd : ∀ (A : HConn) (i : Fin 2), curv A (ex i) (ex i) = fun _ => 0 := fun A i => by
    funext z
    simp [curv_apply]
  fin_cases j <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact Or.inl fun A => hd A 0
  · exact Or.inr (Or.inl fun A => rfl)
  · exact Or.inr (Or.inr fun A => curv_antisymm A (ex 1) (ex 0))
  · exact Or.inl fun A => hd A 1

private theorem curv_norm_le (j l : Fin 2) (a : List (Fin 2)) (r : ℝ) (A A' : HConn) :
    eLpNorm (fun x : Plane => ((iterD ex a (curv A' (ex j) (ex l)) (r, x) : ℝ) : ℂ)) ⊤ volume ≤
        eLpNorm (fun x : Plane => ((iterD ex a (magField A') (r, x) : ℝ) : ℂ)) ⊤ volume ∧
      eLpNorm (fun x : Plane => ((iterD ex a (curv A (ex j) (ex l)) (r, x) -
          iterD ex a (curv A' (ex j) (ex l)) (r, x) : ℝ) : ℂ)) ⊤ volume ≤
        eLpNorm (fun x : Plane => ((iterD ex a (magField A) (r, x) -
          iterD ex a (magField A') (r, x) : ℝ) : ℂ)) ⊤ volume := by
  rcases curv_cases j l with h | h | h
  · simp [h, iterD_fun_zero]
  · rw [h, h]
    exact ⟨le_rfl, le_rfl⟩
  · rw [h, h, iterD_fun_neg, iterD_fun_neg]
    have e1 : (fun x : Plane => ((-iterD ex a (magField A') (r, x) : ℝ) : ℂ)) =
        -fun x : Plane => ((iterD ex a (magField A') (r, x) : ℝ) : ℂ) := by
      funext x
      simp
    have e2 : (fun x : Plane => ((-iterD ex a (magField A) (r, x) -
        -iterD ex a (magField A') (r, x) : ℝ) : ℂ)) =
        -fun x : Plane => ((iterD ex a (magField A) (r, x) -
          iterD ex a (magField A') (r, x) : ℝ) : ℂ) := by
      funext x
      simp only [Pi.neg_apply]
      push_cast
      ring
    simp only [e1, e2, eLpNorm_neg, le_rfl, and_self]

/-- The source term of the difference estimate. -/
theorem source_diff (m : ℕ) : ∃ Cs : ℝ≥0, ∀ (S : ℝ) (A A' : HConn)
    (F₀ F₀' : Plane → ℝ) (φ φ' : HPlane → ℂ), IsYMHeatFlow S A → IsYMHeatFlow S A' →
    HasMagneticData S A F₀ → HasMagneticData S A' F₀' → MemLp F₀ 2 volume → MemLp F₀' 2 volume →
    ContDiffOn ℝ ∞ φ (slab S) → ContDiffOn ℝ ∞ φ' (slab S) →
    (∀ z ∈ slab S, parOp A φ z = 0) → (∀ z ∈ slab S, parOp A' φ' z = 0) →
    ∀ r ∈ Ioo 0 S, ∀ (M δ G : ℝ≥0∞), eLpNorm F₀' 2 volume ≤ M →
    eLpNorm (fun x => F₀ x - F₀' x) 2 volume ≤ δ →
    (∀ b ≤ m, ∀ l, parNorm A 0 b 2 (covD A (ex l) φ) r ≤ G) → ∀ j : Fin 2,
    parNormDiff A A' 1 m 2 (parOp A (covD A (ex j) φ)) (parOp A' (covD A' (ex j) φ')) r ≤
      Cs * ENNReal.ofReal (√r) *
        ∑ b ∈ Finset.range (m + 1), (δ * G + M * Tn A A' φ φ' b r) := by
  choose Cf hCf using magField_word_bound
  choose Cd hCd using exists_magField_diff
  set Cm : ℝ≥0 := ∑ a ∈ Finset.range (m + 1), (Cf a + Cd a) with hCm
  set Λ : ℕ := ∑ J : Fin m → Fin 2, (wordSplits (List.ofFn J)).length with hΛ
  refine ⟨4 * Cm * Λ, fun S A A' F₀ F₀' φ φ' hA hA' hF hF' hF₀ hF₀' hφ hφ' heq heq' r hr M δ G
    hM hδ hG j => ?_⟩
  set H := ∑ b ∈ Finset.range (m + 1), (δ * G + M * Tn A A' φ φ' b r) with hH
  have hr0 : 0 < r := hr.1
  have hslab := isOpen_slab S
  have hz : ∀ x : Plane, ((r, x) : HPlane) ∈ slab S := fun x => mem_slab.2 hr
  have hU : ∀ l : Fin 2, ContDiffOn ℝ ∞ (covD A (ex l) φ) (slab S) := fun l =>
    contDiffOn_covD hslab hA.smooth hφ (ex l)
  have hU' : ∀ l : Fin 2, ContDiffOn ℝ ∞ (covD A' (ex l) φ') (slab S) := fun l =>
    contDiffOn_covD hslab hA'.smooth hφ' (ex l)
  set Q : ℝ≥0∞ := Cm * (ENNReal.ofReal (√r) * H) with hQ
  have key : ∀ J : Fin m → Fin 2, ENNReal.ofReal (r ^ (1 + (m : ℝ) / 2)) *
      eLpNorm (fun x => iterCovD A ex (List.ofFn J) (parOp A (covD A (ex j) φ)) (r, x) -
        iterCovD A' ex (List.ofFn J) (parOp A' (covD A' (ex j) φ')) (r, x)) 2 volume ≤
        4 * ((wordSplits (List.ofFn J)).length * Q) := by
    intro J
    set W := List.ofFn J with hW
    set c : ℝ≥0∞ := ENNReal.ofReal (r ^ (1 + (m : ℝ) / 2)) with hc
    have hcurv : ∀ l : Fin 2, ContDiffOn ℝ ∞ (curv A (ex j) (ex l)) (slab S) := fun l =>
      contDiffOn_curv hslab hA.smooth _ _
    have hcurv' : ∀ l : Fin 2, ContDiffOn ℝ ∞ (curv A' (ex j) (ex l)) (slab S) := fun l =>
      contDiffOn_curv hslab hA'.smooth _ _
    set f : Fin 2 → List (Fin 2) → Plane → ℝ := fun l a x =>
      iterD ex a (curv A (ex j) (ex l)) (r, x) with hf
    set f' : Fin 2 → List (Fin 2) → Plane → ℝ := fun l a x =>
      iterD ex a (curv A' (ex j) (ex l)) (r, x) with hf'
    set V : Fin 2 → List (Fin 2) → Plane → ℂ := fun l b x =>
      iterCovD A ex b (covD A (ex l) φ) (r, x) with hV
    set V' : Fin 2 → List (Fin 2) → Plane → ℂ := fun l b x =>
      iterCovD A' ex b (covD A' (ex l) φ') (r, x) with hV'
    set T : Fin 2 → List (Fin 2) × List (Fin 2) → Plane → ℂ := fun l ab x =>
      ((f l ab.1 x - f' l ab.1 x : ℝ) : ℂ) * V l ab.2 x +
        ((f' l ab.1 x : ℝ) : ℂ) * (V l ab.2 x - V' l ab.2 x) with hT
    have hfc : ∀ l a, Continuous (f l a) := fun l a =>
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterD hslab (hcurv l) ex a).continuousOn hr
    have hfc' : ∀ l a, Continuous (f' l a) := fun l a =>
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterD hslab (hcurv' l) ex a).continuousOn hr
    have hVc : ∀ l b, Continuous (V l b) := fun l b =>
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD hslab hA.smooth (hU l) ex b).continuousOn hr
    have hVc' : ∀ l b, Continuous (V' l b) := fun l b =>
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD hslab hA'.smooth (hU' l) ex b).continuousOn hr
    have hδc : ∀ l a, Continuous (fun x => ((f l a x - f' l a x : ℝ) : ℂ)) := fun l a =>
      Complex.continuous_ofReal.comp ((hfc l a).sub (hfc' l a))
    have hfC : ∀ l a, Continuous (fun x => ((f' l a x : ℝ) : ℂ)) := fun l a =>
      Complex.continuous_ofReal.comp (hfc' l a)
    have hTc : ∀ l ab, Continuous (T l ab) := fun l ab =>
      ((hδc l ab.1).mul (hVc l ab.2)).add ((hfC l ab.1).mul ((hVc l ab.2).sub (hVc' l ab.2)))
    -- the product rule
    have expand : ∀ (B : HConn) (ψ : HPlane → ℂ), IsYMHeatFlow S B → ContDiffOn ℝ ∞ ψ (slab S) →
        (∀ z ∈ slab S, parOp B ψ z = 0) → ∀ x : Plane,
        iterCovD B ex W (parOp B (covD B (ex j) ψ)) (r, x) =
          -2 * Complex.I * ∑ l, ((wordSplits W).map fun ab =>
            ((iterD ex ab.1 (curv B (ex j) (ex l)) (r, x) : ℝ) : ℂ) *
              iterCovD B ex ab.2 (covD B (ex l) ψ) (r, x)).sum := by
      intro B ψ hB hψ hq x
      have hUB : ∀ l : Fin 2, ContDiffOn ℝ ∞ (covD B (ex l) ψ) (slab S) := fun l =>
        contDiffOn_covD hslab hB.smooth hψ (ex l)
      have hcB : ∀ l : Fin 2, ContDiffOn ℝ ∞ (curv B (ex j) (ex l)) (slab S) := fun l =>
        contDiffOn_curv hslab hB.smooth _ _
      have h1 : EqOn (parOp B (covD B (ex j) ψ)) (fun z => -2 * Complex.I *
          ∑ l, (curv B (ex j) (ex l) z : ℂ) * covD B (ex l) ψ z) (slab S) := fun z hz =>
        parOp_covD hB hψ hq hz j
      have hg : ∀ l : Fin 2, ContDiffOn ℝ ∞
          (fun z => (curv B (ex j) (ex l) z : ℂ) * covD B (ex l) ψ z) (slab S) := fun l =>
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hcB l)).mul (hUB l)
      rw [iterCovD_congr hslab h1 W (hz x),
        iterCovD_const_mul_sum hslab hB.smooth _ hg W (hz x)]
      dsimp only
      congr 1
      exact Finset.sum_congr rfl fun l _ =>
        iterCovD_ofReal_mul hslab hB.smooth (hcB l) (hUB l) W (hz x)
    have heqW : (fun x => iterCovD A ex W (parOp A (covD A (ex j) φ)) (r, x) -
          iterCovD A' ex W (parOp A' (covD A' (ex j) φ')) (r, x)) =
        (-2 * Complex.I) • ∑ l, fun x => ((wordSplits W).map fun ab => T l ab x).sum := by
      funext x
      rw [expand A φ hA hφ heq x, expand A' φ' hA' hφ' heq' x, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsub : ∀ (L : List (List (Fin 2) × List (Fin 2)))
          (p q : List (Fin 2) × List (Fin 2) → ℂ),
          (L.map p).sum - (L.map q).sum = (L.map fun x => p x - q x).sum := by
        intro L p q
        induction L with
        | nil => simp
        | cons b L ih =>
          simp only [List.map_cons, List.sum_cons, ← ih]
          ring
      rw [hsub]
      congr 1
      refine List.map_congr_left fun ab _ => ?_
      simp only [hT, hf, hf', hV, hV', Complex.ofReal_sub]
      ring
    have hterm : ∀ l, ∀ ab ∈ wordSplits W, c * eLpNorm (T l ab) 2 volume ≤ Q := by
      intro l ab hab
      have hlen : ab.1.length + ab.2.length = m := by
        rw [length_of_mem_wordSplits W ab hab, hW, List.length_ofFn]
      set a := ab.1.length with ha
      set b := ab.2.length with hb
      have ham : a < m + 1 := by omega
      set wa : ℝ≥0∞ := ENNReal.ofReal (r ^ (1 / 2 + (a : ℝ) / 2)) with hwa
      set wb : ℝ≥0∞ := ENNReal.ofReal (r ^ (0 + (b : ℝ) / 2)) with hwb
      have hsplit : c = ENNReal.ofReal (√r) * wa * wb := by
        rw [hc, hwa, hwb, Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 2
        rw [← hlen]
        push_cast
        ring
      have h1 : wa * eLpNorm (fun x => ((f l ab.1 x - f' l ab.1 x : ℝ) : ℂ)) ⊤ volume ≤
          Cm * δ := by
        refine (mul_le_mul_right (curv_norm_le j l ab.1 r A A').2 _).trans ?_
        refine (hCd a S A A' F₀ F₀' hA hA' hF hF' hF₀ hF₀' ab.1 rfl r hr).trans ?_
        refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) hδ
        exact le_add_self.trans (Finset.single_le_sum (f := fun a => Cf a + Cd a)
          (fun _ _ => zero_le) (Finset.mem_range.2 ham))
      have h2 : wa * eLpNorm (fun x => ((f' l ab.1 x : ℝ) : ℂ)) ⊤ volume ≤ Cm * M := by
        refine (mul_le_mul_right (curv_norm_le j l ab.1 r A A').1 _).trans ?_
        refine (hCf a S A' F₀' hA' hF' ab.1 rfl r hr).trans ?_
        refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) hM
        exact le_self_add.trans (Finset.single_le_sum (f := fun a => Cf a + Cd a)
          (fun _ _ => zero_le) (Finset.mem_range.2 ham))
      have h3 : wb * eLpNorm (V l ab.2) 2 volume ≤ G :=
        (eLpNorm_iterCovD_le_parNorm A 0 2 (covD A (ex l) φ) r ab.2).trans (hG b (by omega) l)
      have h4 : wb * eLpNorm (fun x => V l ab.2 x - V' l ab.2 x) 2 volume ≤
          Tn A A' φ φ' b r := by
        rw [Tn_eq]
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => parNormDiff A A' 0 b 2
          (covD A (ex j) φ) (covD A' (ex j) φ') r) (fun _ _ => zero_le) (Finset.mem_univ l))
        unfold parNormDiff
        rw [hwb]
        refine mul_le_mul_right ?_ _
        obtain ⟨J', hJ'⟩ : ∃ J' : Fin b → Fin 2, List.ofFn J' = ab.2 := by
          rw [hb]
          exact ⟨ab.2.get, List.ofFn_get ab.2⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun J : Fin b → Fin 2 =>
          eLpNorm (fun x => iterCovD A ex (List.ofFn J) (covD A (ex l) φ) (r, x) -
            iterCovD A' ex (List.ofFn J) (covD A' (ex l) φ') (r, x)) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ J'))
        rw [hJ']
      have hH1 : δ * G + M * Tn A A' φ φ' b r ≤ H :=
        Finset.single_le_sum (f := fun b => δ * G + M * Tn A A' φ φ' b r) (fun _ _ => zero_le)
          (Finset.mem_range.2 (by omega))
      have hsum : eLpNorm (T l ab) 2 volume ≤
          eLpNorm (fun x => ((f l ab.1 x - f' l ab.1 x : ℝ) : ℂ)) ⊤ volume *
              eLpNorm (V l ab.2) 2 volume +
            eLpNorm (fun x => ((f' l ab.1 x : ℝ) : ℂ)) ⊤ volume *
              eLpNorm (fun x => V l ab.2 x - V' l ab.2 x) 2 volume := by
        refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
        · exact HigherEnergyAux.holder_mul (hδc l ab.1) (hVc l ab.2) ⊤ 2
        · exact HigherEnergyAux.holder_mul (hfC l ab.1) ((hVc l ab.2).sub (hVc' l ab.2)) ⊤ 2
      calc c * eLpNorm (T l ab) 2 volume
          ≤ c * (eLpNorm (fun x => ((f l ab.1 x - f' l ab.1 x : ℝ) : ℂ)) ⊤ volume *
              eLpNorm (V l ab.2) 2 volume +
            eLpNorm (fun x => ((f' l ab.1 x : ℝ) : ℂ)) ⊤ volume *
              eLpNorm (fun x => V l ab.2 x - V' l ab.2 x) 2 volume) := mul_le_mul_right hsum _
        _ = ENNReal.ofReal (√r) *
              ((wa * eLpNorm (fun x => ((f l ab.1 x - f' l ab.1 x : ℝ) : ℂ)) ⊤ volume) *
                (wb * eLpNorm (V l ab.2) 2 volume) +
              (wa * eLpNorm (fun x => ((f' l ab.1 x : ℝ) : ℂ)) ⊤ volume) *
                (wb * eLpNorm (fun x => V l ab.2 x - V' l ab.2 x) 2 volume)) := by
            rw [hsplit]
            ring
        _ ≤ ENNReal.ofReal (√r) *
              ((Cm * δ) * G + (Cm * M) * Tn A A' φ φ' b r) :=
            mul_le_mul_right (add_le_add (mul_le_mul' h1 h3) (mul_le_mul' h2 h4)) _
        _ = Cm * (ENNReal.ofReal (√r) * (δ * G + M * Tn A A' φ φ' b r)) := by ring
        _ ≤ Q := by
            rw [hQ]
            exact mul_le_mul_right (mul_le_mul_right hH1 _) _
    have hcne : c ≠ 0 := by
      rw [hc]
      exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr0 _)).ne'
    have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hl : ∀ l, eLpNorm (fun x => ((wordSplits W).map fun ab => T l ab x).sum) 2 volume ≤
          (wordSplits W).length * (Q / c) := fun l =>
      (list_le (T l) (Q / c) (wordSplits W) (fun ab _ => hTc l ab) fun ab hab => by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hcne) (Or.inl hct), mul_comm]
        exact hterm l ab hab).2
    have h2I : ‖(-2 * Complex.I : ℂ)‖ₑ = 2 := by
      rw [← ofReal_norm]
      simp
    have hsum : eLpNorm (∑ l, fun x => ((wordSplits W).map fun ab => T l ab x).sum) 2 volume ≤
        2 * ((wordSplits W).length * (Q / c)) := by
      refine (eLpNorm_sum_le one_le_two).trans ?_
      refine (Finset.sum_le_sum fun l _ => hl l).trans_eq ?_
      rw [Fin.sum_univ_two, two_mul]
    rw [heqW, eLpNorm_const_smul, h2I]
    calc c * (2 * eLpNorm (∑ l, fun x => ((wordSplits W).map fun ab => T l ab x).sum) 2 volume)
        ≤ c * (2 * (2 * ((wordSplits W).length * (Q / c)))) :=
          mul_le_mul_right (mul_le_mul_right hsum _) _
      _ = 4 * ((wordSplits W).length * (c * (Q / c))) := by ring
      _ = 4 * ((wordSplits W).length * Q) := by rw [ENNReal.mul_div_cancel hcne hct]
  unfold parNormDiff
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun J _ => key J).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, ← hΛ, hQ]
  push_cast
  ring

end Magnetic.ExtensionMapAux
