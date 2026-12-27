module

public import css_gwp.Picard.Algebra
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The commutator of `𝐃_J` with the magnetic Schrödinger operator (Lemmas C.4, C.5, C.7)

The commutator of one covariant derivative with `schrOp a V` is `schrComm a V k`. By induction on
the word `J`, the commutator of `𝐃_J` with `schrOp a V` is a combination, with coefficients which
depend only on `J`, of the admissible terms `∂_K f · 𝐃_L ψ`. This gives the equations for `𝐃_J ψ`
and for `𝐃_J (ψ - φ̊)`, where `ψ` is an iterate, and the transport equation for the charge density.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Smoothness of the fields of an iteration step -/

section Step

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {a adf acf : Pot}
  {φ ψ : HPlane → ℂ}

/-- The potential `Â` of an iteration step is smooth on the open slab. -/
theorem IterationStep.contDiffOn_hat (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (k : Fin 2) : ContDiffOn ℝ ∞ (hat adf acf k) (slab T) :=
  h.path_hat.contDiffOn_a h.back k

/-- The new scalar field of an iteration step is smooth on the open slab. -/
theorem IterationStep.contDiffOn_new (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    ContDiffOn ℝ ∞ ψ (slab T) :=
  h.path_hat.contDiffOn_φ h.back

/-- The previous scalar field of an iteration step is smooth on the open slab. -/
theorem IterationStep.contDiffOn_old (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    ContDiffOn ℝ ∞ φ (slab T) :=
  h.path.contDiffOn_φ h.back

/-- The potential `V = (lam/2)(1 - |φ|²)` of an iteration step is smooth on the open slab. -/
theorem IterationStep.contDiffOn_V (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    ContDiffOn ℝ ∞ (higgsV lam φ) (slab T) :=
  contDiffOn_higgsV lam h.contDiffOn_old

end Step

/-! ### Linearity of the Schrödinger operator -/

/-- `schrOp a V` commutes with differences of `C²` fields. -/
theorem schrOp_sub {a : Pot} {V : HPlane → ℝ} {f g : HPlane → ℂ} {z : HPlane}
    (ha : DifferentiableAt ℝ (spConn a) z) (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    schrOp a V (fun w => f w - g w) z = schrOp a V f z - schrOp a V g z := by
  unfold schrOp
  rw [covLap_sub ha hf hg, fderiv_fun_sub (hf.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num)), sub_apply]
  ring

/-- `𝐃_J 0 = 0`. -/
theorem iterCovD_fun_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (A : E → E →L[ℝ] ℝ) (d : ι → E) (J : List ι) :
    iterCovD A d J (fun _ => 0) = fun _ => 0 := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterCovD_cons, ih, covD_apply]
    simp

/-- `𝐃_J (-f) = -𝐃_J f` on open sets, for smooth data. -/
theorem iterCovD_fun_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {Ω : Set E} {A : E → E →L[ℝ] ℝ} {f : E → ℂ} (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (d : ι → E) (J : List ι) :
    EqOn (iterCovD A d J (fun y => -f y)) (fun y => -iterCovD A d J f y) Ω := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro x hx
    have h1 : DifferentiableAt ℝ (iterCovD A d J f) x :=
      ((contDiffOn_iterCovD hΩ hA hf d J).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have h2 := covD_const_mul (A := A) (-1) h1 (d j)
    simp only [neg_one_mul] at h2
    rw [iterCovD_cons, covD_congr hΩ ih (d j) hx, h2, iterCovD_cons]

/-! ### The commutator with one covariant derivative -/

/-- `schrOp a V (𝐃_k ψ) = 𝐃_k (schrOp a V ψ) + schrComm a V k ψ`. -/
theorem schrOp_covD {Ω : Set HPlane} {a : Pot} {V : HPlane → ℝ} {ψ : HPlane → ℂ} (hΩ : IsOpen Ω)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hV : ContDiffOn ℝ ∞ V Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    {z : HPlane} (hz : z ∈ Ω) (k : Fin 2) :
    schrOp a V (covD (spConn a) (ex k) ψ) z =
      covD (spConn a) (ex k) (schrOp a V ψ) z + schrComm a V k ψ z := by
  have hA : ContDiffOn ℝ ∞ (dtConn a) Ω := contDiffOn_dtConn hΩ ha (by simp)
  have hmem := hΩ.mem_nhds hz
  have hA2 : ContDiffAt ℝ 2 (dtConn a) z :=
    (hA.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have hA1 : DifferentiableAt ℝ (dtConn a) z := hA2.differentiableAt (by norm_num)
  have hψ3 : ContDiffAt ℝ 3 ψ z := (hψ.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have hV1 : DifferentiableAt ℝ V z := (hV.contDiffAt hmem).differentiableAt (by simp)
  have hψ1 : DifferentiableAt ℝ ψ z := hψ3.differentiableAt (by norm_num)
  have hs : schrOp a V ψ = fun y => Complex.I * covD (dtConn a) es ψ y +
      covLap (dtConn a) ex ψ y + (V y : ℂ) * ψ y := by
    funext y
    rw [schrOp_eq_dtConn, covLap_dtConn_ex]
  have d1 : DifferentiableAt ℝ (covD (dtConn a) es ψ) z :=
    differentiableAt_covD hA1 (hψ3.of_le (by norm_num)) es
  have d2 : DifferentiableAt ℝ (covLap (dtConn a) ex ψ) z :=
    ((contDiffOn_covLap hΩ hA hψ ex).contDiffAt hmem).differentiableAt (by simp)
  have d3 : DifferentiableAt ℝ (fun y => (V y : ℂ) * ψ y) z :=
    (differentiableAt_ofReal hV1).mul hψ1
  have h1 := covD_commutator hA1 (hψ3.of_le (by norm_num)) es (ex k)
  have h2 := covLap_commutator hA2 hψ3 ex (ex k)
  rw [hs, covD_add ((d1.const_mul _).fun_add d2) d3, covD_add (d1.const_mul _) d2,
    covD_const_mul _ d1, covD_ofReal_mul hV1 hψ1, schrOp_eq_dtConn, ← covLap_dtConn_ex,
    ← covD_dtConn_ex]
  simp only [curv_dtConn_ex, covD_dtConn_ex, covLap_dtConn_ex] at h1 h2 ⊢
  unfold schrComm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [mul_assoc (2 * Complex.I), ← Finset.mul_sum]
  push_cast at h2 ⊢
  linear_combination Complex.I * h1 - h2 -
    (curv (dtConn a) es (ex k) z : ℂ) * ψ z * Complex.I_mul_I

/-! ### Terms -/

/-- The two terms of `∂_j` of `∂_K f · 𝐃_L ψ`. -/
private noncomputable def termD (j : Fin 2) (τ : CTerm) : CTerm →₀ ℂ :=
  Finsupp.single ((τ.1.1, j :: τ.1.2), τ.2) 1 + Finsupp.single (τ.1, j :: τ.2) 1

/-- The number of the field `F_{tj}`. -/
private def ftIdx (j : Fin 2) : Fin 4 := if j = 0 then 1 else 2

/-- The terms of `schrComm a V j (𝐃_J ψ)`. -/
private noncomputable def commTerms (j : Fin 2) (J : List (Fin 2)) : CTerm →₀ ℂ :=
  Finsupp.single ((ftIdx j, []), J) 1 +
    (if j = 0 then Finsupp.single ((0, []), 1 :: J) (2 * Complex.I) +
        Finsupp.single ((0, [1]), J) Complex.I
      else Finsupp.single ((0, []), 0 :: J) (-(2 * Complex.I)) +
        Finsupp.single ((0, [0]), J) (-Complex.I)) +
    Finsupp.single ((3, [j]), J) (-1)

/-- The coefficients of the commutator of `𝐃_J` with the Schrödinger operator. -/
private noncomputable def commCoeff : List (Fin 2) → (CTerm →₀ ℂ)
  | [] => 0
  | j :: J => Finsupp.linearCombination ℂ (termD j) (commCoeff J) + commTerms j J

/-- The value of a formal combination of terms. -/
private noncomputable def termVal (a : Pot) (V : HPlane → ℝ) (ψ : HPlane → ℂ) (z : HPlane) :
    (CTerm →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun τ => τ.eval a V ψ z

private theorem termVal_single (a : Pot) (V : HPlane → ℝ) (ψ : HPlane → ℂ) (z : HPlane)
    (τ : CTerm) (w : ℂ) : termVal a V ψ z (Finsupp.single τ w) = w * τ.eval a V ψ z := by
  simp [termVal]

private theorem contDiffOn_commField {Ω : Set HPlane} {a : Pot} {V : HPlane → ℝ} (hΩ : IsOpen Ω)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hV : ContDiffOn ℝ ∞ V Ω) (i : Fin 4) :
    ContDiffOn ℝ ∞ (commField a V i) Ω := by
  have hA : ContDiffOn ℝ ∞ (dtConn a) Ω := contDiffOn_dtConn hΩ ha (by simp)
  fin_cases i
  · exact contDiffOn_magField hΩ (contDiffOn_spConn ha)
  · exact contDiffOn_curv hΩ hA es (ex 0)
  · exact contDiffOn_curv hΩ hA es (ex 1)
  · exact hV

section Terms

variable {Ω : Set HPlane} {a : Pot} {V : HPlane → ℝ} {ψ : HPlane → ℂ} {z : HPlane}

private theorem differentiableAt_termField (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) (hz : z ∈ Ω) (τ : CTerm) :
    DifferentiableAt ℝ (iterD ex τ.1.2 (commField a V τ.1.1)) z :=
  ((contDiffOn_iterD hΩ (contDiffOn_commField hΩ ha hV _) ex _).contDiffAt
    (hΩ.mem_nhds hz)).differentiableAt (by simp)

private theorem differentiableAt_termScalar (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hz : z ∈ Ω) (L : List (Fin 2)) :
    DifferentiableAt ℝ (iterCovD (spConn a) ex L ψ) z :=
  ((contDiffOn_iterCovD hΩ (contDiffOn_spConn ha) hψ ex L).contDiffAt
    (hΩ.mem_nhds hz)).differentiableAt (by simp)

private theorem differentiableAt_eval (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hz : z ∈ Ω) (τ : CTerm) :
    DifferentiableAt ℝ (τ.eval a V ψ) z :=
  (differentiableAt_ofReal (differentiableAt_termField hΩ ha hV hz τ)).mul
    (differentiableAt_termScalar hΩ ha hψ hz _)

private theorem covD_eval (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hz : z ∈ Ω) (j : Fin 2) (τ : CTerm) :
    covD (spConn a) (ex j) (τ.eval a V ψ) z = termVal a V ψ z (termD j τ) := by
  have h1 := differentiableAt_termField hΩ ha hV hz τ
  have h2 := covD_mul (A := spConn a) (differentiableAt_ofReal h1)
    (differentiableAt_termScalar hΩ ha hψ hz τ.2) (ex j)
  rw [fderiv_ofReal h1] at h2
  refine h2.trans ?_
  rw [termD, map_add, termVal_single, termVal_single, one_mul, one_mul]
  rfl

private theorem termVal_eq_sum (c : CTerm →₀ ℂ) :
    (fun y => termVal a V ψ y c) = fun y => ∑ τ ∈ c.support, c τ * τ.eval a V ψ y := by
  funext y
  rw [termVal, Finsupp.linearCombination_apply]
  rfl

private theorem differentiableAt_termVal (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hz : z ∈ Ω) (c : CTerm →₀ ℂ) :
    DifferentiableAt ℝ (fun y => termVal a V ψ y c) z := by
  rw [termVal_eq_sum]
  exact DifferentiableAt.fun_sum fun τ _ =>
    (differentiableAt_eval hΩ ha hV hψ hz τ).const_mul _

private theorem covD_termVal (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hz : z ∈ Ω) (j : Fin 2)
    (c : CTerm →₀ ℂ) :
    covD (spConn a) (ex j) (fun y => termVal a V ψ y c) z =
      termVal a V ψ z (Finsupp.linearCombination ℂ (termD j) c) := by
  have h2 : termVal a V ψ z (Finsupp.linearCombination ℂ (termD j) c)
      = ∑ τ ∈ c.support, c τ * termVal a V ψ z (termD j τ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [h2, termVal_eq_sum, covD_sum _ (fun τ _ =>
    (differentiableAt_eval hΩ ha hV hψ hz τ).const_mul _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [covD_const_mul _ (differentiableAt_eval hΩ ha hV hψ hz τ),
    covD_eval hΩ ha hV hψ hz]

private theorem schrComm_eq_termVal (j : Fin 2) (J : List (Fin 2)) :
    schrComm a V j (iterCovD (spConn a) ex J ψ) z = termVal a V ψ z (commTerms j J) := by
  have h10 : curv (spConn a) (ex 1) (ex 0) = fun y => -magField (spConn a) y :=
    curv_antisymm _ _ _
  have h01 : curv (spConn a) (ex 0) (ex 1) = magField (spConn a) := rfl
  fin_cases j <;>
  · simp [commTerms, ftIdx, schrComm, termVal_single, CTerm.eval, commField, Fin.sum_univ_two,
      h10, h01, iterD_cons, iterCovD_cons]
    ring

end Terms

private theorem commCoeff_admissible (J : List (Fin 2)) :
    ∀ τ ∈ (commCoeff J).support, τ.IsAdmissible J.length := by
  classical
  induction J with
  | nil => simp [commCoeff]
  | cons j J ih =>
    intro t ht
    rcases Finset.mem_union.1 (Finsupp.support_add ht) with h | h
    · rw [Finsupp.linearCombination_apply] at h
      obtain ⟨τ, hτ, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
      have hτ' := ih τ hτ
      have h' := Finsupp.support_smul h
      unfold CTerm.IsAdmissible at hτ' ⊢
      rcases Finset.mem_union.1 (Finsupp.support_add h') with h'' | h'' <;>
      · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h'')
        simp only [List.length_cons]
        split_ifs at hτ' ⊢ <;> first
          | omega
          | exact ⟨hτ'.1, by omega⟩
          | exact ⟨List.cons_ne_nil _ _, by omega⟩
    · have hsub : commTerms j J ∈
          Finsupp.supported ℂ ℂ {τ : CTerm | τ.IsAdmissible (j :: J).length} := by
        have hs : ∀ (τ : CTerm) (w : ℂ), τ.IsAdmissible (j :: J).length →
            Finsupp.single τ w ∈
              Finsupp.supported ℂ ℂ {τ : CTerm | τ.IsAdmissible (j :: J).length} :=
          fun τ w hτ => Finsupp.single_mem_supported ℂ w hτ
        unfold commTerms
        refine add_mem (add_mem (hs _ _ ?_) ?_) (hs _ _ ?_)
        · fin_cases j <;> simp [CTerm.IsAdmissible, ftIdx]
        · split_ifs <;> refine add_mem (hs _ _ ?_) (hs _ _ ?_) <;>
            simp [CTerm.IsAdmissible, Nat.add_comm]
        · simp [CTerm.IsAdmissible, Nat.add_comm]
      exact (Finsupp.mem_supported ℂ _).1 hsub h

private theorem schrOp_iterCovD_aux {Ω : Set HPlane} {a : Pot} {V : HPlane → ℝ} {ψ : HPlane → ℂ}
    (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (J : List (Fin 2)) :
    ∀ z ∈ Ω, schrOp a V (iterCovD (spConn a) ex J ψ) z =
      iterCovD (spConn a) ex J (schrOp a V ψ) z + termVal a V ψ z (commCoeff J) := by
  have hsch : ContDiffOn ℝ ∞ (schrOp a V ψ) Ω := by
    have hA : ContDiffOn ℝ ∞ (dtConn a) Ω := contDiffOn_dtConn hΩ ha (by simp)
    have h : schrOp a V ψ = fun y => Complex.I * covD (dtConn a) es ψ y +
        covLap (dtConn a) ex ψ y + (V y : ℂ) * ψ y := by
      funext y
      rw [schrOp_eq_dtConn, covLap_dtConn_ex]
    rw [h]
    exact ((contDiffOn_const.mul (contDiffOn_covD hΩ hA hψ es)).add
      (contDiffOn_covLap hΩ hA hψ ex)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hV).mul hψ)
  induction J with
  | nil => simp [commCoeff]
  | cons j J ih =>
    intro z hz
    have hU := contDiffOn_iterCovD hΩ (contDiffOn_spConn ha) hψ ex J
    have d1 : DifferentiableAt ℝ (iterCovD (spConn a) ex J (schrOp a V ψ)) z :=
      differentiableAt_termScalar hΩ ha hsch hz J
    have d2 := differentiableAt_termVal hΩ ha hV hψ hz (commCoeff J)
    have he : EqOn (schrOp a V (iterCovD (spConn a) ex J ψ))
        (fun y => iterCovD (spConn a) ex J (schrOp a V ψ) y + termVal a V ψ y (commCoeff J)) Ω :=
      ih
    rw [iterCovD_cons, schrOp_covD hΩ ha hV hU hz, covD_congr hΩ he (ex j) hz,
      covD_add d1 d2, covD_termVal hΩ ha hV hψ hz, schrComm_eq_termVal, iterCovD_cons, commCoeff,
      map_add, add_assoc]

/-- The commutator of `𝐃_J` with the magnetic Schrödinger operator. The coefficients depend only on
the word `J`. -/
theorem schrOp_iterCovD (J : List (Fin 2)) : ∃ c : CTerm →₀ ℂ,
    (∀ τ ∈ c.support, τ.IsAdmissible J.length) ∧
    ∀ (Ω : Set HPlane) (a : Pot) (V : HPlane → ℝ) (ψ : HPlane → ℂ), IsOpen Ω →
      (∀ k, ContDiffOn ℝ ∞ (a k) Ω) → ContDiffOn ℝ ∞ V Ω → ContDiffOn ℝ ∞ ψ Ω → ∀ z ∈ Ω,
      schrOp a V (iterCovD (spConn a) ex J ψ) z = iterCovD (spConn a) ex J (schrOp a V ψ) z +
        c.sum fun τ w => w * τ.eval a V ψ z := by
  refine ⟨commCoeff J, commCoeff_admissible J, fun Ω a V ψ hΩ ha hV hψ z hz => ?_⟩
  rw [schrOp_iterCovD_aux hΩ ha hV hψ J z hz, termVal, Finsupp.linearCombination_apply]
  rfl

/-! ### The equations for the iterates -/

/-- Lemma C.5, (C.13): the equation for `𝐃_J ψ`; the fields in the terms are given by `iterate_curv`
and `iterate_electric`. -/
theorem iterate_schrodinger (J : List (Fin 2)) : ∃ c : CTerm →₀ ℂ,
    (∀ τ ∈ c.support, τ.IsAdmissible J.length) ∧
    ∀ (lam T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
      (φ ψ : HPlane → ℂ), IterationStep lam T X₀ aI φI a φ adf acf ψ → ∀ z ∈ slab T,
      schrOp (hat adf acf) (higgsV lam φ) (iterCovD (spConn (hat adf acf)) ex J ψ) z =
        c.sum fun τ w => w * τ.eval (hat adf acf) (higgsV lam φ) ψ z := by
  obtain ⟨c, hc, h⟩ := schrOp_iterCovD J
  refine ⟨c, hc, fun lam T X₀ aI φI a adf acf φ ψ hs z hz => ?_⟩
  have h0 : EqOn (schrOp (hat adf acf) (higgsV lam φ) ψ) (fun _ => 0) (slab T) :=
    hs.iterate.schrodinger
  rw [h _ _ _ _ (isOpen_slab_picard T) hs.contDiffOn_hat hs.contDiffOn_V hs.contDiffOn_new z hz,
    iterCovD_congr (isOpen_slab_picard T) h0 J hz, iterCovD_fun_zero, zero_add]

/-- (C.13) for one derivative, with the explicit commutator. -/
theorem iterate_schrodinger_one {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (k : Fin 2) :
    ∀ z ∈ slab T, schrOp (hat adf acf) (higgsV lam φ) (covD (spConn (hat adf acf)) (ex k) ψ) z =
      schrComm (hat adf acf) (higgsV lam φ) k ψ z := by
  intro z hz
  have h0 : EqOn (schrOp (hat adf acf) (higgsV lam φ) ψ) (fun _ => 0) (slab T) :=
    h.iterate.schrodinger
  rw [schrOp_covD (isOpen_slab_picard T) h.contDiffOn_hat h.contDiffOn_V h.contDiffOn_new hz,
    covD_congr (isOpen_slab_picard T) h0 (ex k) hz]
  simp [covD_apply]

/-- A version of (A.2) with an arbitrary real potential `V`: if `(i∂_t + div a + 𝐃² + V) ψ = 0`
then `∂_t ½(1 - |ψ|²) = ∂^j Im(ψ̄ 𝐃_j ψ)`. -/
theorem transport_charge_schrOp {a : Pot} {V : HPlane → ℝ} {ψ : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {z : HPlane}
    (hz : z ∈ Ω) (h : schrOp a V ψ z = 0) :
    fderiv ℝ (chargeField ψ) z es =
      ∑ j, fderiv ℝ (current (spConn a) ψ (ex j)) z (ex j) := by
  have hA : ContDiffOn ℝ ∞ (dtConn a) Ω := contDiffOn_dtConn hΩ ha (by simp)
  have hA1 : DifferentiableAt ℝ (dtConn a) z :=
    (hA.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hψ2 : ContDiffAt ℝ 2 ψ z :=
    (hψ.contDiffAt (hΩ.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hcur : ∀ j, current (spConn a) ψ (ex j) = current (dtConn a) ψ (ex j) := by
    intro j
    funext y
    simp [current]
  rw [schrOp_eq_dtConn, ← covLap_dtConn_ex] at h
  have hD : covD (dtConn a) es ψ z = Complex.I * (covLap (dtConn a) ex ψ z + (V z : ℂ) * ψ z) := by
    linear_combination (-Complex.I) * h + (covD (dtConn a) es ψ z) * Complex.I_mul_I
  rw [show chargeField ψ = fun y => (1 - ‖ψ y‖ ^ 2) / 2 from rfl,
    fderiv_half_one_sub_normSq (dtConn a) (hψ2.differentiableAt (by norm_num)), hD]
  simp only [hcur, fderiv_current hA1 hψ2, covLap, Fin.sum_univ_two, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Lemma C.4, (C.11). -/
theorem iterate_charge_transport {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    ∀ z ∈ slab T, fderiv ℝ (chargeField ψ) z es =
      ∑ j, fderiv ℝ (current (spConn (hat adf acf)) ψ (ex j)) z (ex j) :=
  fun z hz => transport_charge_schrOp (isOpen_slab_picard T) h.contDiffOn_hat h.contDiffOn_new hz
    (h.iterate.schrodinger z hz)

/-! ### The equations for the perturbation `u = ψ - φ̊` -/

/-- Lemma C.7, (C.22): the equation for the perturbation `u = ψ - φ̊`. -/
theorem perturbation_eq {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    {a adf acf : Pot} {φ ψ : HPlane → ℂ} (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    ∀ z ∈ slab T, schrOp (hat adf acf) (higgsV lam φ) (fun w => ψ w - X₀.φ w.2) z =
      -(covLap (spConn (hat adf acf)) ex (fun w => X₀.φ w.2) z +
        ((sdiv (hat adf acf) z + higgsV lam φ z : ℝ) : ℂ) * X₀.φ z.2) := by
  intro z hz
  have hmem := (isOpen_slab_picard T).mem_nhds hz
  have hb : ContDiff ℝ ∞ fun w : HPlane => X₀.φ w.2 := h.back.smooth_φ.comp contDiff_snd
  have hb2 : ContDiffAt ℝ 2 (fun w : HPlane => X₀.φ w.2) z :=
    hb.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hA : DifferentiableAt ℝ (spConn (hat adf acf)) z :=
    ((contDiffOn_spConn h.contDiffOn_hat).contDiffAt hmem).differentiableAt (by simp)
  have hψ : ContDiffAt ℝ 2 ψ z :=
    (h.contDiffOn_new.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have ht : fderiv ℝ (fun w : HPlane => X₀.φ w.2) z es = 0 := by
    have h1 : HasFDerivAt (fun w : HPlane => X₀.φ w.2)
        ((fderiv ℝ X₀.φ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) z :=
      (h.back.smooth_φ.differentiable (by simp) z.2).hasFDerivAt.comp z
        (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt
    rw [h1.fderiv]
    simp [es]
  rw [schrOp_sub hA hψ hb2, h.iterate.schrodinger z hz, schrOp, ht]
  ring

/-- Lemma C.7, (C.23): the equation for `𝐃_J u`, with the coefficients of `schrOp_iterCovD`. -/
theorem perturbation_high (J : List (Fin 2)) : ∃ c : CTerm →₀ ℂ,
    (∀ τ ∈ c.support, τ.IsAdmissible J.length) ∧
    ∀ (lam T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
      (φ ψ : HPlane → ℂ), IterationStep lam T X₀ aI φI a φ adf acf ψ → ∀ z ∈ slab T,
      schrOp (hat adf acf) (higgsV lam φ)
          (iterCovD (spConn (hat adf acf)) ex J fun w => ψ w - X₀.φ w.2) z =
        (c.sum fun τ w => w * τ.eval (hat adf acf) (higgsV lam φ) (fun w => ψ w - X₀.φ w.2) z) -
          iterCovD (spConn (hat adf acf)) ex J (fun w =>
            covLap (spConn (hat adf acf)) ex (fun w => X₀.φ w.2) w +
              ((sdiv (hat adf acf) w + higgsV lam φ w : ℝ) : ℂ) * X₀.φ w.2) z := by
  obtain ⟨c, hc, h⟩ := schrOp_iterCovD J
  refine ⟨c, hc, fun lam T X₀ aI φI a adf acf φ ψ hs z hz => ?_⟩
  have hΩ := isOpen_slab_picard T
  have hb : ContDiffOn ℝ ∞ (fun w : HPlane => X₀.φ w.2) (slab T) :=
    (hs.back.smooth_φ.comp contDiff_snd).contDiffOn
  have hA := contDiffOn_spConn hs.contDiffOn_hat
  have hg : ContDiffOn ℝ ∞ (fun w =>
      covLap (spConn (hat adf acf)) ex (fun w => X₀.φ w.2) w +
        ((sdiv (hat adf acf) w + higgsV lam φ w : ℝ) : ℂ) * X₀.φ w.2) (slab T) :=
    (contDiffOn_covLap hΩ hA hb ex).add ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_sdiv hΩ hs.contDiffOn_hat (by simp)).add hs.contDiffOn_V)).mul hb)
  have h0 : EqOn (schrOp (hat adf acf) (higgsV lam φ) fun w => ψ w - X₀.φ w.2)
      (fun y => -(covLap (spConn (hat adf acf)) ex (fun w => X₀.φ w.2) y +
        ((sdiv (hat adf acf) y + higgsV lam φ y : ℝ) : ℂ) * X₀.φ y.2)) (slab T) :=
    perturbation_eq hs
  rw [h _ _ _ (fun w => ψ w - X₀.φ w.2) hΩ hs.contDiffOn_hat hs.contDiffOn_V
      (hs.contDiffOn_new.sub hb) z hz,
    iterCovD_congr hΩ h0 J hz, iterCovD_fun_neg hΩ hA hg ex J hz, neg_add_eq_sub]

end Magnetic
