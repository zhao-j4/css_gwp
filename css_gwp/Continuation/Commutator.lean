module

public import css_gwp.Conservation.Defs
public import Mathlib.Data.Finsupp.Basic
import css_gwp.Conservation.Transport
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The equation for `𝐃_J φ` (Lemma 4.6)

For a solution `(A, φ)` of (CSS) let `P = i𝐃_t + 𝐃^j 𝐃_j + (lam/2)(1 - |φ|²)`. By induction on the
word `J`, `P 𝐃_J φ` is a linear combination, with coefficients depending only on `lam` and `J`, of
terms `𝐃_K φ`, `conj(𝐃_K φ) 𝐃_L φ 𝐃_M φ` and `∂_K G 𝐃_L φ`. No gauge condition is used.
The step `J → kJ` is the commutator of `P` with `𝐃_k`, in which `F_{tk}` is given by the Ampère law
and `F₁₂ = ½(1 - |φ|²) - G`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Coefficients -/

/-- Words for a cubic term `conj(𝐃_K φ) 𝐃_L φ 𝐃_M φ`. -/
private abbrev Cub := List (Fin 2) × List (Fin 2) × List (Fin 2)

/-- Words for a term `∂_K G 𝐃_L φ`. -/
private abbrev Ten := List (Fin 2) × List (Fin 2)

/-- The coefficients of the linear, cubic and tension terms. -/
private abbrev Coeff := (List (Fin 2) →₀ ℂ) × (Cub →₀ ℂ) × (Ten →₀ ℂ)

/-- The action of `𝐃_k` on the coefficients, by the Leibniz rule. -/
private noncomputable def shiftC (k : Fin 2) (c : Coeff) : Coeff :=
  (c.1.mapDomain (List.cons k),
    c.2.1.mapDomain (fun τ => (k :: τ.1, τ.2.1, τ.2.2)) +
      c.2.1.mapDomain (fun τ => (τ.1, k :: τ.2.1, τ.2.2)) +
      c.2.1.mapDomain (fun τ => (τ.1, τ.2.1, k :: τ.2.2)),
    c.2.2.mapDomain (fun τ => (k :: τ.1, τ.2)) + c.2.2.mapDomain (fun τ => (τ.1, k :: τ.2)))

/-- The other spatial index. -/
private def oth (k : Fin 2) : Fin 2 := if k = 0 then 1 else 0

/-- The sign `ε_{k k'}`. -/
private def sgn (k : Fin 2) : ℂ := if k = 0 then 1 else -1

/-- The coefficients of the commutator of `P` with `𝐃_k`, applied to `𝐃_J φ`. -/
private noncomputable def commC (lam : ℝ) (k : Fin 2) (J : List (Fin 2)) : Coeff :=
  (Finsupp.single (oth k :: J) (Complex.I * sgn k),
    Finsupp.single ([], [], oth k :: J) (-(Complex.I * sgn k)) +
      Finsupp.single ([oth k], [], J) (-(Complex.I * sgn k)) +
      Finsupp.single ([], [k], J) ((1 + (lam : ℂ)) / 2) +
      Finsupp.single ([k], [], J) ((1 + (lam : ℂ)) / 2),
    Finsupp.single ([k], J) 1 + Finsupp.single ([oth k], J) (-(Complex.I * sgn k)) +
      Finsupp.single ([], oth k :: J) (-(2 * Complex.I * sgn k)))

/-- The coefficients in the equation for `𝐃_J φ`. -/
private noncomputable def coeffC (lam : ℝ) : List (Fin 2) → Coeff
  | [] => 0
  | k :: J => shiftC k (coeffC lam J) + commC lam k J

/-! ### Lengths of the words -/

private theorem mapDomain_mem {α β : Type*} {S : Set α} {T : Set β} {c : α →₀ ℂ}
    (hc : c ∈ Finsupp.supported ℂ ℂ S) {f : α → β} (hf : ∀ a ∈ S, f a ∈ T) :
    c.mapDomain f ∈ Finsupp.supported ℂ ℂ T := by
  classical
  rw [Finsupp.mem_supported] at hc ⊢
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hb))
  exact hf a (hc ha)

private theorem coeffC_length (lam : ℝ) (J : List (Fin 2)) :
    (coeffC lam J).1 ∈ Finsupp.supported ℂ ℂ {K | K.length = J.length} ∧
    (coeffC lam J).2.1 ∈ Finsupp.supported ℂ ℂ
      {τ : Cub | τ.1.length + τ.2.1.length + τ.2.2.length = J.length} ∧
    (coeffC lam J).2.2 ∈ Finsupp.supported ℂ ℂ {τ : Ten | τ.1.length + τ.2.length = J.length} := by
  induction J with
  | nil => exact ⟨zero_mem _, zero_mem _, zero_mem _⟩
  | cons k J ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨add_mem (mapDomain_mem h1 ?_) ?_,
      add_mem (add_mem (add_mem (mapDomain_mem h2 ?_) (mapDomain_mem h2 ?_))
        (mapDomain_mem h2 ?_)) ?_,
      add_mem (add_mem (mapDomain_mem h3 ?_) (mapDomain_mem h3 ?_)) ?_⟩
    · intro K hK
      simpa using hK
    · exact Finsupp.single_mem_supported ℂ _ (by simp)
    iterate 3
      intro τ hτ
      simp only [mem_ofPred_eq, List.length_cons] at hτ ⊢
      omega
    · refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
        refine Finsupp.single_mem_supported ℂ _ ?_ <;>
        simp only [mem_ofPred_eq, List.length_cons, List.length_nil] <;> omega
    iterate 2
      intro τ hτ
      simp only [mem_ofPred_eq, List.length_cons] at hτ ⊢
      omega
    · refine add_mem (add_mem ?_ ?_) ?_ <;>
        refine Finsupp.single_mem_supported ℂ _ ?_ <;>
        simp only [mem_ofPred_eq, List.length_cons, List.length_nil] <;> omega

/-! ### Values -/

/-- The value at `z` of the combination with coefficients `c`. -/
private noncomputable def valC (A : HConn) (φ : HPlane → ℂ) (c : Coeff) (z : HPlane) : ℂ :=
  Finsupp.linearCombination ℂ (fun K => iterCovD A ex K φ z) c.1 +
  Finsupp.linearCombination ℂ (fun τ : Cub => conj (iterCovD A ex τ.1 φ z) *
    iterCovD A ex τ.2.1 φ z * iterCovD A ex τ.2.2 φ z) c.2.1 +
  Finsupp.linearCombination ℂ (fun τ : Ten =>
    ((iterD ex τ.1 (gaussTension φ (magField A)) z : ℝ) : ℂ) * iterCovD A ex τ.2 φ z) c.2.2

private theorem valC_add (A : HConn) (φ : HPlane → ℂ) (c d : Coeff) (z : HPlane) :
    valC A φ (c + d) z = valC A φ c z + valC A φ d z := by
  simp only [valC, Prod.fst_add, Prod.snd_add, map_add]
  ring

section Field

variable {lam : ℝ} {Ω : Set HPlane} {A : HConn} {φ : HPlane → ℂ} {z : HPlane}

private theorem contDiffOn_tension (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) : ContDiffOn ℝ ∞ (gaussTension φ (magField A)) Ω :=
  ((contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2).sub (contDiffOn_magField hΩ hA)

private theorem differentiableAt_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : HPlane → F} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hz : z ∈ Ω) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)

private theorem differentiableAt_word (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hz : z ∈ Ω) (K : List (Fin 2)) :
    DifferentiableAt ℝ (iterCovD A ex K φ) z :=
  differentiableAt_on hΩ (contDiffOn_iterCovD hΩ hA hφ ex K) hz

private theorem differentiableAt_cub (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hz : z ∈ Ω) (τ : Cub) :
    DifferentiableAt ℝ (fun y => conj (iterCovD A ex τ.1 φ y) *
      iterCovD A ex τ.2.1 φ y * iterCovD A ex τ.2.2 φ y) z :=
  (differentiableAt_conj_mul (differentiableAt_word hΩ hA hφ hz _)
    (differentiableAt_word hΩ hA hφ hz _)).mul (differentiableAt_word hΩ hA hφ hz _)

private theorem differentiableAt_ten (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hz : z ∈ Ω) (τ : Ten) :
    DifferentiableAt ℝ (fun y =>
      ((iterD ex τ.1 (gaussTension φ (magField A)) y : ℝ) : ℂ) * iterCovD A ex τ.2 φ y) z :=
  (differentiableAt_ofReal (differentiableAt_on hΩ
    (contDiffOn_iterD hΩ (contDiffOn_tension hΩ hA hφ) ex _) hz)).mul
    (differentiableAt_word hΩ hA hφ hz _)

/-- Differentiability and covariant derivative of a linear combination of fields. -/
private theorem covD_lc {τ : Type*} (f : τ → HPlane → ℂ) (c : τ →₀ ℂ) (v : HPlane)
    (hf : ∀ t, DifferentiableAt ℝ (f t) z) :
    DifferentiableAt ℝ (fun y => Finsupp.linearCombination ℂ (fun t => f t y) c) z ∧
      covD A v (fun y => Finsupp.linearCombination ℂ (fun t => f t y) c) z =
        Finsupp.linearCombination ℂ (fun t => covD A v (f t) z) c := by
  have h : (fun y => Finsupp.linearCombination ℂ (fun t => f t y) c) =
      fun y => ∑ t ∈ c.support, c t * f t y := by
    funext y
    rw [Finsupp.linearCombination_apply]
    rfl
  have hd : ∀ t ∈ c.support, DifferentiableAt ℝ (fun y => c t * f t y) z :=
    fun t _ => (hf t).const_mul _
  rw [h]
  refine ⟨DifferentiableAt.fun_sum hd, ?_⟩
  rw [covD_sum _ hd, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun t _ => covD_const_mul _ (hf t) v

private theorem covD_cub (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hz : z ∈ Ω) (k : Fin 2) (τ : Cub) :
    covD A (ex k) (fun y => conj (iterCovD A ex τ.1 φ y) *
      iterCovD A ex τ.2.1 φ y * iterCovD A ex τ.2.2 φ y) z =
      conj (iterCovD A ex (k :: τ.1) φ z) * iterCovD A ex τ.2.1 φ z * iterCovD A ex τ.2.2 φ z +
      conj (iterCovD A ex τ.1 φ z) * iterCovD A ex (k :: τ.2.1) φ z * iterCovD A ex τ.2.2 φ z +
      conj (iterCovD A ex τ.1 φ z) * iterCovD A ex τ.2.1 φ z *
        iterCovD A ex (k :: τ.2.2) φ z := by
  have h1 := differentiableAt_word hΩ hA hφ hz τ.1
  have h2 := differentiableAt_word hΩ hA hφ hz τ.2.1
  rw [covD_mul (differentiableAt_conj_mul h1 h2) (differentiableAt_word hΩ hA hφ hz τ.2.2),
    covD_product_rule h1 h2]
  simp only [iterCovD_cons]
  ring

private theorem covD_ten (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hz : z ∈ Ω) (k : Fin 2) (τ : Ten) :
    covD A (ex k) (fun y =>
      ((iterD ex τ.1 (gaussTension φ (magField A)) y : ℝ) : ℂ) * iterCovD A ex τ.2 φ y) z =
      ((iterD ex (k :: τ.1) (gaussTension φ (magField A)) z : ℝ) : ℂ) * iterCovD A ex τ.2 φ z +
      ((iterD ex τ.1 (gaussTension φ (magField A)) z : ℝ) : ℂ) *
        iterCovD A ex (k :: τ.2) φ z := by
  rw [covD_ofReal_mul (differentiableAt_on hΩ
    (contDiffOn_iterD hΩ (contDiffOn_tension hΩ hA hφ) ex _) hz)
    (differentiableAt_word hΩ hA hφ hz τ.2)]
  rfl

/-- `𝐃_k` of the value of `c` is the value of `shiftC k c`. -/
private theorem covD_valC (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hz : z ∈ Ω) (k : Fin 2) (c : Coeff) :
    DifferentiableAt ℝ (valC A φ c) z ∧
      covD A (ex k) (valC A φ c) z = valC A φ (shiftC k c) z := by
  obtain ⟨d1, e1⟩ := covD_lc (A := A) (fun K => iterCovD A ex K φ) c.1 (ex k)
    (differentiableAt_word hΩ hA hφ hz)
  obtain ⟨d2, e2⟩ := covD_lc (A := A) _ c.2.1 (ex k) (differentiableAt_cub hΩ hA hφ hz)
  obtain ⟨d3, e3⟩ := covD_lc (A := A) _ c.2.2 (ex k) (differentiableAt_ten hΩ hA hφ hz)
  refine ⟨(d1.add d2).add d3, ?_⟩
  unfold valC
  rw [covD_add (d1.fun_add d2) d3, covD_add d1 d2, e1, e2, e3]
  simp only [shiftC, map_add, Finsupp.linearCombination_mapDomain]
  congr 1
  · congr 1
    simp only [covD_cub hΩ hA hφ hz, Finsupp.linearCombination_apply, Finsupp.sum,
      Function.comp_apply, smul_add, Finset.sum_add_distrib]
  · simp only [covD_ten hΩ hA hφ hz, Finsupp.linearCombination_apply, Finsupp.sum,
      Function.comp_apply, smul_add, Finset.sum_add_distrib]

/-! ### The commutator with one covariant derivative -/

/-- `P ψ = i𝐃_t ψ + 𝐃^j 𝐃_j ψ + (lam/2)(1 - |φ|²) ψ`. -/
private noncomputable def schrP (lam : ℝ) (A : HConn) (φ ψ : HPlane → ℂ) (z : HPlane) : ℂ :=
  Complex.I * covD A es ψ z + covLap A ex ψ z + ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * ψ z

/-- `P 𝐃_k ψ = 𝐃_k P ψ + F_{tk} ψ + 2i F_{kj} 𝐃^j ψ + i (∂^j F_{kj}) ψ - (∂_k V) ψ`. -/
private theorem schrP_covD {ψ : HPlane → ℂ} (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hz : z ∈ Ω) (k : Fin 2) :
    schrP lam A φ (covD A (ex k) ψ) z = covD A (ex k) (schrP lam A φ ψ) z +
      (curv A es (ex k) z : ℂ) * ψ z +
      2 * Complex.I * (∑ j, (curv A (ex k) (ex j) z : ℂ) * covD A (ex j) ψ z) +
      Complex.I * ((∑ j, fderiv ℝ (curv A (ex k) (ex j)) z (ex j) : ℝ) : ℂ) * ψ z +
      (lam : ℂ) * ((conj (φ z) * covD A (ex k) φ z).re : ℂ) * ψ z := by
  have hmem := hΩ.mem_nhds hz
  have hA2 : ContDiffAt ℝ 2 A z := (hA.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have hA1 : DifferentiableAt ℝ A z := hA2.differentiableAt (by norm_num)
  have hψ3 : ContDiffAt ℝ 3 ψ z := (hψ.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have hφ1 : DifferentiableAt ℝ φ z := differentiableAt_on hΩ hφ hz
  have hψ1 : DifferentiableAt ℝ ψ z := differentiableAt_on hΩ hψ hz
  have hVs : ContDiffOn ℝ ∞ (fun y => lam / 2 * (1 - ‖φ y‖ ^ 2)) Ω :=
    contDiffOn_const.mul (contDiffOn_const.sub (hφ.norm_sq ℝ))
  have hV1 := differentiableAt_on hΩ hVs hz
  have hdV : fderiv ℝ (fun y => lam / 2 * (1 - ‖φ y‖ ^ 2)) z (ex k) =
      -(lam * (conj (φ z) * covD A (ex k) φ z).re) := by
    have h : (fun y => lam / 2 * (1 - ‖φ y‖ ^ 2)) =
        fun y => lam * ((1 - ‖φ y‖ ^ 2) / 2) := by
      funext y
      ring
    rw [h, fderiv_const_mul (differentiableAt_half_one_sub_normSq hφ1), smul_apply,
      fderiv_half_one_sub_normSq A hφ1, smul_eq_mul, mul_neg]
  have d1 : DifferentiableAt ℝ (covD A es ψ) z :=
    differentiableAt_covD hA1 (hψ3.of_le (by norm_num)) es
  have d2 : DifferentiableAt ℝ (covLap A ex ψ) z :=
    differentiableAt_on hΩ (contDiffOn_covLap hΩ hA hψ ex) hz
  have d3 : DifferentiableAt ℝ (fun y => ((lam / 2 * (1 - ‖φ y‖ ^ 2) : ℝ) : ℂ) * ψ y) z :=
    (differentiableAt_ofReal hV1).mul hψ1
  have hs : covD A (ex k) (schrP lam A φ ψ) z =
      Complex.I * covD A (ex k) (covD A es ψ) z + covD A (ex k) (covLap A ex ψ) z +
      (((-(lam * (conj (φ z) * covD A (ex k) φ z).re) : ℝ) : ℂ) * ψ z +
        ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * covD A (ex k) ψ z) := by
    unfold schrP
    rw [covD_add ((d1.const_mul _).fun_add d2) d3, covD_add (d1.const_mul _) d2,
      covD_const_mul _ d1, covD_ofReal_mul hV1 hψ1, hdV]
  have h1 := covD_commutator hA1 (hψ3.of_le (by norm_num)) es (ex k)
  have h2 := covLap_commutator hA2 hψ3 ex (ex k)
  rw [hs, schrP]
  push_cast at h2 ⊢
  linear_combination Complex.I * h1 - h2 -
    (curv A es (ex k) z : ℂ) * ψ z * Complex.I_mul_I

/-- The commutator for a solution of (CSS), with `F_{tk}` and `F₁₂` eliminated. -/
private theorem schrP_covD_word (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hsol : SolvesCSS lam A φ z) (hz : z ∈ Ω) (k : Fin 2)
    (J : List (Fin 2)) :
    schrP lam A φ (iterCovD A ex (k :: J) φ) z =
      covD A (ex k) (schrP lam A φ (iterCovD A ex J φ)) z + valC A φ (commC lam k J) z := by
  rw [iterCovD_cons,
    schrP_covD hΩ hA hφ (contDiffOn_iterCovD hΩ hA hφ ex J) hz k]
  have hφ1 : DifferentiableAt ℝ φ z := differentiableAt_on hΩ hφ hz
  have hG := differentiableAt_on hΩ (contDiffOn_tension hΩ hA hφ) hz
  have hmag : magField A = fun y => (1 - ‖φ y‖ ^ 2) / 2 - gaussTension φ (magField A) y := by
    funext y
    simp [gaussTension]
  have hdF : ∀ j, fderiv ℝ (magField A) z (ex j) =
      -(conj (φ z) * covD A (ex j) φ z).re -
        fderiv ℝ (gaussTension φ (magField A)) z (ex j) := by
    intro j
    conv_lhs => rw [hmag]
    rw [fderiv_fun_sub (differentiableAt_half_one_sub_normSq hφ1) hG, sub_apply,
      fderiv_half_one_sub_normSq A hφ1]
  have hF : (magField A z : ℂ) = (1 - conj (φ z) * φ z) / 2 -
      (gaussTension φ (magField A) z : ℂ) := by
    rw [Complex.conj_mul']
    simp [gaussTension]
  have h01 : curv A (ex 0) (ex 1) = magField A := rfl
  have h10 : curv A (ex 1) (ex 0) = fun y => -magField A y := curv_antisymm A (ex 1) (ex 0)
  have hre : ∀ w : ℂ, ((w.re : ℝ) : ℂ) = (w + conj w) / 2 := Complex.re_eq_add_conj
  have him : ∀ w : ℂ, ((w.im : ℝ) : ℂ) = -Complex.I * (w - conj w) / 2 := by
    intro w
    rw [Complex.im_eq_sub_conj]
    field_simp
    rw [Complex.I_sq]
    ring
  rw [add_assoc, add_assoc, add_assoc, add_right_inj]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · unfold valC commC
    simp only [oth, sgn, reduceIte, map_add, Finsupp.linearCombination_single, smul_eq_mul,
      one_mul, mul_one, Fin.sum_univ_two, curv_self, h01, hsol.curv_es_zero, current,
      iterCovD_cons, iterCovD_nil, iterD_cons, iterD_nil, Pi.zero_apply, fderiv_zero, zero_apply,
      zero_add, zero_mul, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_sub, hdF]
    rw [hF, hre, hre, him]
    simp only [map_mul, Complex.conj_conj]
    ring_nf
  · unfold valC commC
    simp only [oth, sgn, Fin.reduceEq, reduceIte, map_add, Finsupp.linearCombination_single,
      smul_eq_mul, one_mul, Fin.sum_univ_two, curv_self, h10, hsol.curv_es_one, current,
      iterCovD_cons, iterCovD_nil, iterD_cons, iterD_nil, Pi.zero_apply, fderiv_zero,
      fderiv_fun_neg, neg_apply, zero_apply, add_zero, zero_mul, Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_sub, hdF]
    rw [hF, hre, hre, him]
    simp only [map_mul, Complex.conj_conj]
    ring_nf

/-- The equation for `𝐃_J φ` with the coefficients `coeffC`. -/
private theorem schrP_word (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hsol : ∀ z ∈ Ω, SolvesCSS lam A φ z) (J : List (Fin 2)) :
    ∀ z ∈ Ω, schrP lam A φ (iterCovD A ex J φ) z = valC A φ (coeffC lam J) z := by
  induction J with
  | nil =>
    intro z hz
    refine (hsol z hz).schrodinger.trans ?_
    simp [coeffC, valC]
  | cons k J ih =>
    intro z hz
    have he : EqOn (schrP lam A φ (iterCovD A ex J φ)) (valC A φ (coeffC lam J)) Ω := ih
    rw [schrP_covD_word hΩ hA hφ (hsol z hz) hz, covD_congr hΩ he (ex k) hz,
      (covD_valC hΩ hA hφ hz k _).2, coeffC, valC_add]

end Field

/-! ### Lemma 4.6 -/

/-- Lemma 4.6: the equation for `𝐃_J φ`, `|J| = n`. The right side is a finite linear combination, with
coefficients depending only on `lam` and `J`, of `𝐃_K φ` with `|K| = n`, of
`conj(𝐃_K φ) 𝐃_L φ 𝐃_M φ` with `|K| + |L| + |M| = n`, and of `∂_K G 𝐃_L φ` with `|K| + |L| = n`. -/
theorem higher_schrodinger (lam : ℝ) (J : List (Fin 2)) :
    ∃ (c₁ : List (Fin 2) →₀ ℂ) (c₂ : (List (Fin 2) × List (Fin 2) × List (Fin 2)) →₀ ℂ)
      (c₃ : (List (Fin 2) × List (Fin 2)) →₀ ℂ),
      (∀ K ∈ c₁.support, K.length = J.length) ∧
      (∀ τ ∈ c₂.support, τ.1.length + τ.2.1.length + τ.2.2.length = J.length) ∧
      (∀ τ ∈ c₃.support, τ.1.length + τ.2.length = J.length) ∧
      ∀ (Ω : Set HPlane) (A : HConn) (φ : HPlane → ℂ), IsOpen Ω → ContDiffOn ℝ ∞ A Ω →
        ContDiffOn ℝ ∞ φ Ω → (∀ z ∈ Ω, SolvesCSS lam A φ z) → ∀ z ∈ Ω,
        Complex.I * covD A es (iterCovD A ex J φ) z + covLap A ex (iterCovD A ex J φ) z +
            ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * iterCovD A ex J φ z =
          (c₁.sum fun K w => w * iterCovD A ex K φ z) +
          (c₂.sum fun τ w => w * (conj (iterCovD A ex τ.1 φ z) * iterCovD A ex τ.2.1 φ z *
            iterCovD A ex τ.2.2 φ z)) +
          c₃.sum fun τ w => w * ((iterD ex τ.1 (gaussTension φ (magField A)) z : ℝ) : ℂ) *
            iterCovD A ex τ.2 φ z := by
  obtain ⟨h1, h2, h3⟩ := coeffC_length lam J
  refine ⟨(coeffC lam J).1, (coeffC lam J).2.1, (coeffC lam J).2.2,
    fun K hK => (Finsupp.mem_supported ℂ _).1 h1 hK,
    fun τ hτ => (Finsupp.mem_supported ℂ _).1 h2 hτ,
    fun τ hτ => (Finsupp.mem_supported ℂ _).1 h3 hτ, fun Ω A φ hΩ hA hφ hsol z hz => ?_⟩
  refine (schrP_word hΩ hA hφ hsol J z hz).trans ?_
  simp only [valC, Finsupp.linearCombination_apply, smul_eq_mul, mul_assoc]

end Magnetic
