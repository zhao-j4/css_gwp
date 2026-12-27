module

public import css_gwp.Picard.Algebra
public import css_gwp.Picard.Fields.Calc

/-!
# Uniformly convergent sequences of smooth functions on the slab

Auxiliary file for Appendix C (`FiniteOrder`): the classes `UC` (bounded sequences of smooth
functions which are uniformly Cauchy on `(0, T) × ℝ²`) and `SC m` (all spatial derivatives of
order at most `m` are in `UC`), and their closure properties.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-- The spatial derivative `∂_j` of the terms of a sequence. -/
@[expose] noncomputable def Dx (j : Fin 2) (F : ℕ → HPlane → ℂ) : ℕ → HPlane → ℂ :=
  fun n z => fderiv ℝ (F n) z (ex j)

/-- The time derivative of the terms of a sequence. -/
@[expose] noncomputable def Dt (F : ℕ → HPlane → ℂ) : ℕ → HPlane → ℂ :=
  fun n z => fderiv ℝ (F n) z es

/-- A bounded sequence of smooth functions on the slab which is uniformly Cauchy. -/
structure UC (T : ℝ) (F : ℕ → HPlane → ℂ) : Prop where
  smooth : ∀ n, ContDiffOn ℝ ∞ (F n) (slab T)
  bdd : ∃ B : ℝ, ∀ n, ∀ z ∈ slab T, ‖F n z‖ ≤ B
  cauchy : UniformCauchySeqOn F atTop (slab T)

/-- All spatial derivatives of order at most `m` are in `UC`. -/
@[expose] def SC (T : ℝ) : ℕ → (ℕ → HPlane → ℂ) → Prop
  | 0, F => UC T F
  | m + 1, F => UC T F ∧ ∀ j, SC T m (Dx j F)

variable {T : ℝ} {F G : ℕ → HPlane → ℂ}

theorem SC.uc {m : ℕ} (h : SC T m F) : UC T F := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

theorem SC.dx {m : ℕ} (h : SC T (m + 1) F) (j : Fin 2) : SC T m (Dx j F) := h.2 j

theorem SC.mono {m : ℕ} (h : SC T (m + 1) F) : SC T m F := by
  induction m generalizing F with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, fun j => ih (h.2 j)⟩

/-- Derivatives of smooth functions on the slab are smooth. -/
theorem contDiffOn_dir {f : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab T)) (v : HPlane) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) (slab T) :=
  (hf.fderiv_of_isOpen (isOpen_slab_picard T) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem differentiableAt_slab {f : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab T)) {z : HPlane}
    (hz : z ∈ slab T) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((isOpen_slab_picard T).mem_nhds hz)).differentiableAt (by simp)

/-- Derivatives only depend on the values on the slab. -/
theorem fderiv_eqOn_slab {f g : HPlane → ℂ} (h : EqOn f g (slab T)) (v : HPlane) :
    EqOn (fun z => fderiv ℝ f z v) (fun z => fderiv ℝ g z v) (slab T) := fun z hz => by
  change fderiv ℝ f z v = fderiv ℝ g z v
  rw [(h.eventuallyEq_of_mem ((isOpen_slab_picard T).mem_nhds hz)).fderiv_eq]

theorem UC.congr (h : UC T F) (he : ∀ n, EqOn (F n) (G n) (slab T)) : UC T G := by
  refine ⟨fun n => (h.smooth n).congr (he n).symm, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := h.bdd
    exact ⟨B, fun n z hz => he n hz ▸ hB n z hz⟩
  · refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := Metric.uniformCauchySeqOn_iff.1 h.cauchy ε hε
    exact ⟨n₀, fun n hn p hp z hz => he n hz ▸ he p hz ▸ hn₀ n hn p hp z hz⟩

theorem SC.congr {m : ℕ} (h : SC T m F) (he : ∀ n, EqOn (F n) (G n) (slab T)) : SC T m G := by
  induction m generalizing F G with
  | zero => exact UC.congr h he
  | succ m ih =>
    exact ⟨UC.congr h.1 he, fun j => ih (h.2 j) fun n => fderiv_eqOn_slab (he n) (ex j)⟩

theorem UC.const (c : ℂ) : UC T fun _ _ => c :=
  ⟨fun _ => contDiffOn_const, ⟨‖c‖, fun _ _ _ => le_rfl⟩,
    Metric.uniformCauchySeqOn_iff.2 fun ε hε => ⟨0, fun _ _ _ _ _ _ => by simpa using hε⟩⟩

theorem SC.const (m : ℕ) (c : ℂ) : SC T m fun _ _ => c := by
  induction m generalizing c with
  | zero => exact UC.const c
  | succ m ih =>
    refine ⟨UC.const c, fun j => ?_⟩
    have h : Dx j (fun _ _ => c) = fun _ _ => (0 : ℂ) := by
      funext n z; simp [Dx]
    rw [h]
    exact ih 0

theorem UC.clm (h : UC T F) (L : ℂ →L[ℝ] ℂ) : UC T fun n z => L (F n z) := by
  refine ⟨fun n => L.contDiff.comp_contDiffOn (h.smooth n), ?_,
    L.uniformContinuous.comp_uniformCauchySeqOn h.cauchy⟩
  obtain ⟨B, hB⟩ := h.bdd
  exact ⟨‖L‖ * B, fun n z hz => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hB n z hz) (norm_nonneg _))⟩

theorem SC.clm {m : ℕ} (h : SC T m F) (L : ℂ →L[ℝ] ℂ) : SC T m fun n z => L (F n z) := by
  induction m generalizing F with
  | zero => exact UC.clm h L
  | succ m ih =>
    refine ⟨UC.clm h.1 L, fun j => (ih (h.2 j)).congr fun n z hz => ?_⟩
    have hd := differentiableAt_slab (h.1.smooth n) hz
    change L (fderiv ℝ (F n) z (ex j)) = fderiv ℝ (fun y => L (F n y)) z (ex j)
    rw [show (fun y => L (F n y)) = L ∘ F n from rfl, (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl

theorem UC.add (h : UC T F) (h' : UC T G) : UC T fun n z => F n z + G n z := by
  refine ⟨fun n => (h.smooth n).add (h'.smooth n), ?_, ?_⟩
  · obtain ⟨B, hB⟩ := h.bdd
    obtain ⟨B', hB'⟩ := h'.bdd
    exact ⟨B + B', fun n z hz => (norm_add_le _ _).trans (add_le_add (hB n z hz) (hB' n z hz))⟩
  · refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨n₁, h1⟩ := Metric.uniformCauchySeqOn_iff.1 h.cauchy (ε / 2) (half_pos hε)
    obtain ⟨n₂, h2⟩ := Metric.uniformCauchySeqOn_iff.1 h'.cauchy (ε / 2) (half_pos hε)
    refine ⟨max n₁ n₂, fun n hn p hp z hz => ?_⟩
    refine (dist_add_add_le _ _ _ _).trans_lt ?_
    rw [← add_halves ε]
    exact add_lt_add (h1 n (le_of_max_le_left hn) p (le_of_max_le_left hp) z hz)
      (h2 n (le_of_max_le_right hn) p (le_of_max_le_right hp) z hz)

theorem SC.add {m : ℕ} (h : SC T m F) (h' : SC T m G) : SC T m fun n z => F n z + G n z := by
  induction m generalizing F G with
  | zero => exact UC.add h h'
  | succ m ih =>
    refine ⟨UC.add h.1 h'.1, fun j => (ih (h.2 j) (h'.2 j)).congr fun n z hz => ?_⟩
    change fderiv ℝ (F n) z (ex j) + fderiv ℝ (G n) z (ex j) =
      fderiv ℝ (fun y => F n y + G n y) z (ex j)
    rw [fderiv_fun_add (differentiableAt_slab (h.1.smooth n) hz)
      (differentiableAt_slab (h'.1.smooth n) hz), add_apply]

theorem UC.mul (h : UC T F) (h' : UC T G) : UC T fun n z => F n z * G n z := by
  obtain ⟨B, hB⟩ := h.bdd
  obtain ⟨B', hB'⟩ := h'.bdd
  refine ⟨fun n => (h.smooth n).mul (h'.smooth n), ⟨max B 0 * max B' 0, fun n z hz => ?_⟩, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul ((hB n z hz).trans (le_max_left _ _))
      ((hB' n z hz).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
  set K : ℝ := max B 0 + max B' 0 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨n₁, h1⟩ := Metric.uniformCauchySeqOn_iff.1 h.cauchy (ε / K) (div_pos hε hK0)
  obtain ⟨n₂, h2⟩ := Metric.uniformCauchySeqOn_iff.1 h'.cauchy (ε / K) (div_pos hε hK0)
  refine ⟨max n₁ n₂, fun n hn p hp z hz => ?_⟩
  have a1 := h1 n (le_of_max_le_left hn) p (le_of_max_le_left hp) z hz
  have a2 := h2 n (le_of_max_le_right hn) p (le_of_max_le_right hp) z hz
  rw [dist_eq_norm] at a1 a2 ⊢
  have he : F n z * G n z - F p z * G p z =
      (F n z - F p z) * G n z + F p z * (G n z - G p z) := by ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul]
  have b1 : ‖F n z - F p z‖ * ‖G n z‖ ≤ ε / K * max B' 0 :=
    mul_le_mul a1.le ((hB' n z hz).trans (le_max_left _ _)) (norm_nonneg _)
      (div_pos hε hK0).le
  have b2 : ‖F p z‖ * ‖G n z - G p z‖ ≤ max B 0 * (ε / K) :=
    mul_le_mul ((hB p z hz).trans (le_max_left _ _)) a2.le (norm_nonneg _) (le_max_right _ _)
  refine (add_le_add b1 b2).trans_lt ?_
  have h3 : ε / K * max B' 0 + max B 0 * (ε / K) = ε / K * (max B 0 + max B' 0) := by ring
  rw [h3]
  calc ε / K * (max B 0 + max B' 0) < ε / K * K :=
        mul_lt_mul_of_pos_left (by rw [hK]; exact lt_add_one _) (div_pos hε hK0)
    _ = ε := div_mul_cancel₀ _ hK0.ne'

theorem SC.mul {m : ℕ} (h : SC T m F) (h' : SC T m G) : SC T m fun n z => F n z * G n z := by
  induction m generalizing F G with
  | zero => exact UC.mul h h'
  | succ m ih =>
    refine ⟨UC.mul h.1 h'.1, fun j =>
      ((ih (h.2 j) h'.mono).add (ih h.mono (h'.2 j))).congr fun n z hz => ?_⟩
    change fderiv ℝ (F n) z (ex j) * G n z + F n z * fderiv ℝ (G n) z (ex j) =
      fderiv ℝ (fun y => F n y * G n y) z (ex j)
    rw [fderiv_fun_mul (differentiableAt_slab (h.1.smooth n) hz)
      (differentiableAt_slab (h'.1.smooth n) hz), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

/-- `SC m` from the uniform convergence of all words of length at most `m`. -/
theorem SC.of_words {m : ℕ}
    (h : ∀ J : List (Fin 2), J.length ≤ m → UC T fun n => iterD ex J (F n)) : SC T m F := by
  induction m generalizing F with
  | zero => exact h [] le_rfl
  | succ m ih =>
    refine ⟨h [] (Nat.zero_le _), fun j => ih fun J hJ => ?_⟩
    have he : (fun n => iterD ex J (Dx j F n)) = fun n => iterD ex (J ++ [j]) (F n) := by
      funext n
      rw [iterD_append]; rfl
    rw [he]
    exact h _ (by simpa using hJ)

end Magnetic.FiniteOrder
