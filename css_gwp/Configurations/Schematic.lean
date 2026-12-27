module

public import css_gwp.Configurations.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The schematic formula for `𝐃_A^{(n)} - 𝐃_B^{(n)}`

Lemma B.7 of the paper: for smooth connections `A, B` and a smooth scalar field `Φ`,
`𝐃_{A,J}Φ - 𝐃_{B,J}Φ` is a combination, with coefficients depending only on the word `J`, of the
terms `∂_{K₁}δ_{l₁} ⋯ ∂_{K_m}δ_{l_m} · 𝐃_{B,L}Φ`, where `δ = A - B`, `m ≥ 1` and
`m + |K₁| + ⋯ + |K_m| + |L| = |J|`.

The proof is an induction on `J`: `𝐃_{A,j} = 𝐃_{B,j} - i δ_j`, and `𝐃_{B,j}` of a term is
computed by the Leibniz rule.
-/

open scoped ContDiff

namespace Magnetic

namespace Schematic

/-- The terms of `∂_j` of the product of the factors in `l`: the derivative falls on one of them. -/
def ders (j : Fin 2) : List (List (Fin 2) × Fin 2) → List (List (List (Fin 2) × Fin 2))
  | [] => []
  | q :: l => ((j :: q.1, q.2) :: l) :: (ders j l).map (q :: ·)

/-- The terms of `𝐃_{B,j}` of the term `τ`. -/
def dterm (j : Fin 2) (τ : STerm) : List STerm :=
  (ders j τ.1).map (fun m => (m, τ.2)) ++ [(τ.1, j :: τ.2)]

/-- The terms of `𝐃_{A,j} = 𝐃_{B,j} - i δ_j` applied to the term `τ`. -/
noncomputable def step (j : Fin 2) (τ : STerm) : STerm →₀ ℂ :=
  ((dterm j τ).map fun t => Finsupp.single t 1).sum -
    Complex.I • Finsupp.single (([], j) :: τ.1, τ.2) 1

lemma ders_spec (j : Fin 2) (l : List (List (Fin 2) × Fin 2)) :
    ∀ m ∈ ders j l, m.length = l.length ∧
      (m.map fun q => q.1.length).sum = (l.map fun q => q.1.length).sum + 1 := by
  induction l with
  | nil => simp [ders]
  | cons q l ih =>
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · simp only [List.length_cons, List.map_cons, List.sum_cons, true_and]
      omega
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
      obtain ⟨h1, h2⟩ := ih m' hm'
      simp only [List.length_cons, List.map_cons, List.sum_cons, h1, h2, true_and]
      omega

lemma mem_support_list_sum {l : List STerm} {t : STerm}
    (ht : t ∈ ((l.map fun s => Finsupp.single s (1 : ℂ)).sum).support) : t ∈ l := by
  classical
  induction l with
  | nil => simp at ht
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons] at ht
    rcases Finset.mem_union.1 (Finsupp.support_add ht) with h | h
    · exact List.mem_cons.2 (Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h)))
    · exact List.mem_cons_of_mem _ (ih h)

lemma support_step (j : Fin 2) (τ t : STerm) (ht : t ∈ (step j τ).support) :
    τ.1.length ≤ t.1.length ∧ t.1.length + t.derivs = τ.1.length + τ.derivs + 1 := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_sub ht) with h | h
  · rcases List.mem_append.1 (mem_support_list_sum h) with h | h
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := ders_spec j τ.1 m hm
      simp only [STerm.derivs, h1, h2]
      omega
    · rw [List.mem_singleton] at h
      subst h
      simp only [STerm.derivs, List.length_cons]
      omega
  · have h' := Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.support_smul h))
    subst h'
    simp only [STerm.derivs, List.length_cons, List.map_cons, List.sum_cons, List.length_nil]
    omega

section Eval

variable {V : Fin 2 → List (Fin 2) → Plane → ℝ} {U : List (Fin 2) → Plane → ℂ}

/-- The product of the factors of a term. -/
def pr (V : Fin 2 → List (Fin 2) → Plane → ℝ) (l : List (List (Fin 2) × Fin 2)) (x : Plane) : ℂ :=
  (l.map fun q => ((V q.2 q.1 x : ℝ) : ℂ)).prod

lemma eval_eq (τ : STerm) (x : Plane) : τ.eval V U x = pr V τ.1 x * U τ.2 x := rfl

lemma pr_cons (q : List (Fin 2) × Fin 2) (l : List (List (Fin 2) × Fin 2)) (x : Plane) :
    pr V (q :: l) x = (V q.2 q.1 x : ℂ) * pr V l x := by
  simp [pr]

lemma contDiff_factor (hV : ∀ k K, ContDiff ℝ ∞ (V k K)) (k : Fin 2) (K : List (Fin 2)) :
    ContDiff ℝ ∞ fun x => (V k K x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (hV k K)

lemma contDiff_pr (hV : ∀ k K, ContDiff ℝ ∞ (V k K)) (l : List (List (Fin 2) × Fin 2)) :
    ContDiff ℝ ∞ (pr V l) := by
  induction l with
  | nil => exact contDiff_const (c := (1 : ℂ))
  | cons q l ih =>
    rw [funext (pr_cons (V := V) q l)]
    exact (contDiff_factor hV q.2 q.1).mul ih

lemma fderiv_factor (hV : ∀ k K, ContDiff ℝ ∞ (V k K))
    (hd : ∀ k j K x, fderiv ℝ (V k K) x (e j) = V k (j :: K) x) (k j : Fin 2) (K : List (Fin 2))
    (x : Plane) : fderiv ℝ (fun y => (V k K y : ℂ)) x (e j) = (V k (j :: K) x : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hV k K).differentiable (by simp) x).hasFDerivAt
  have h' : HasFDerivAt (fun y => (V k K y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ (V k K) x) x := h
  rw [h'.fderiv]
  simp [hd]

lemma fderiv_pr (hV : ∀ k K, ContDiff ℝ ∞ (V k K))
    (hd : ∀ k j K x, fderiv ℝ (V k K) x (e j) = V k (j :: K) x) (j : Fin 2)
    (l : List (List (Fin 2) × Fin 2)) (x : Plane) :
    fderiv ℝ (pr V l) x (e j) = ((ders j l).map fun m => pr V m x).sum := by
  induction l with
  | nil =>
    have : pr V [] = fun _ => (1 : ℂ) := rfl
    simp [this, ders]
  | cons q l ih =>
    have h1 := (contDiff_factor hV q.2 q.1).differentiable (by simp) x
    have h2 := (contDiff_pr hV l).differentiable (by simp) x
    rw [funext (pr_cons (V := V) q l), fderiv_fun_mul h1 h2]
    simp only [add_apply, smul_apply, smul_eq_mul, ih, fderiv_factor hV hd, ders,
      List.map_cons, List.sum_cons, List.map_map]
    have : ((ders j l).map ((fun m => pr V m x) ∘ fun m => q :: m)).sum
        = (V q.2 q.1 x : ℂ) * ((ders j l).map fun m => pr V m x).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun m _ => pr_cons q m x)
    rw [this, pr_cons]
    ring

variable {B : Plane → Plane →L[ℝ] ℝ}

lemma covD_eval (hV : ∀ k K, ContDiff ℝ ∞ (V k K))
    (hd : ∀ k j K x, fderiv ℝ (V k K) x (e j) = V k (j :: K) x)
    (hU : ∀ L, ContDiff ℝ ∞ (U L)) (hc : ∀ j L, covD B (e j) (U L) = U (j :: L))
    (j : Fin 2) (τ : STerm) (x : Plane) :
    covD B (e j) (fun y => τ.eval V U y) x = ((dterm j τ).map fun t => t.eval V U x).sum := by
  have h1 := (contDiff_pr hV τ.1).differentiable (by simp) x
  have h2 := (hU τ.2).differentiable (by simp) x
  have : (fun y => τ.eval V U y) = fun y => pr V τ.1 y * U τ.2 y := rfl
  rw [this, covD_mul h1 h2, fderiv_pr hV hd, hc]
  simp only [dterm, List.map_append, List.map_map, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero, eval_eq]
  rw [← List.sum_map_mul_right]
  rfl

/-- Evaluation of a formal combination of terms. -/
noncomputable def ev (V : Fin 2 → List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ)
    (x : Plane) : (STerm →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun τ => τ.eval V U x

lemma ev_apply (c : STerm →₀ ℂ) (x : Plane) :
    ev V U x c = c.sum fun τ z => z * τ.eval V U x := by
  simp [ev, Finsupp.linearCombination_apply, smul_eq_mul]

lemma ev_single (τ : STerm) (x : Plane) : ev V U x (Finsupp.single τ 1) = τ.eval V U x := by
  simp [ev]

lemma ev_step (j : Fin 2) (τ : STerm) (x : Plane) :
    ev V U x (step j τ) = ((dterm j τ).map fun t => t.eval V U x).sum -
      Complex.I * ((V j [] x : ℂ) * τ.eval V U x) := by
  have h : ev V U x (((dterm j τ).map fun t => Finsupp.single t 1).sum)
      = ((dterm j τ).map fun t => t.eval V U x).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ => ev_single t x)
  rw [step, map_sub, map_smul, h, ev_single, smul_eq_mul, eval_eq, eval_eq, pr_cons, mul_assoc]

lemma covD_ev (hV : ∀ k K, ContDiff ℝ ∞ (V k K))
    (hd : ∀ k j K x, fderiv ℝ (V k K) x (e j) = V k (j :: K) x)
    (hU : ∀ L, ContDiff ℝ ∞ (U L)) (hc : ∀ j L, covD B (e j) (U L) = U (j :: L))
    (j : Fin 2) (c : STerm →₀ ℂ) (x : Plane) :
    covD B (e j) (fun y => ev V U y c) x - Complex.I * (V j [] x : ℂ) * ev V U x c =
      ev V U x (Finsupp.linearCombination ℂ (step j) c) := by
  have hτ : ∀ τ : STerm, ContDiff ℝ ∞ fun y => τ.eval V U y := fun τ =>
    (contDiff_pr hV τ.1).mul (hU τ.2)
  have h1 : (fun y => ev V U y c) = fun y => ∑ τ ∈ c.support, c τ * τ.eval V U y := by
    funext y
    rw [ev_apply, Finsupp.sum]
  have h2 : ev V U x (Finsupp.linearCombination ℂ (step j) c)
      = ∑ τ ∈ c.support, c τ * ev V U x (step j τ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [h2, h1, covD_sum _ (fun τ _ => (contDiff_const.mul (hτ τ)).differentiable (by simp) x),
    congrFun h1 x, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [covD_const_mul _ ((hτ τ).differentiable (by simp) x), covD_eval hV hd hU hc, ev_step]
  ring

end Eval

lemma conn_apply_e (a : Fin 2 → Plane → ℝ) (j : Fin 2) (x : Plane) : conn a x (e j) = a j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

lemma contDiff_conn' {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k)) :
    ContDiff ℝ ∞ (conn a) := by
  unfold conn
  exact ContDiff.sum fun k _ => (ha k).smul contDiff_const

end Schematic

public section

open Schematic in
/-- **Lemma B.7.** The coefficients `c` depend only on the word `J`; every term has at least one
factor `∂_K (A - B)`, and the number of factors plus the number of derivatives is `|J|`. -/
theorem schematic_identity (J : List (Fin 2)) : ∃ c : STerm →₀ ℂ,
    (∀ τ ∈ c.support, 1 ≤ τ.1.length ∧ τ.1.length + τ.derivs = J.length) ∧
    ∀ (a b : Fin 2 → Plane → ℝ) (Φ : Plane → ℂ), (∀ k, ContDiff ℝ ∞ (a k)) →
      (∀ k, ContDiff ℝ ∞ (b k)) → ContDiff ℝ ∞ Φ → ∀ x,
      iterCovD (conn a) e J Φ x = iterCovD (conn b) e J Φ x +
        c.sum fun τ z => z * τ.eval (fun k K => iterD e K fun y => a k y - b k y)
          (fun L => iterCovD (conn b) e L Φ) x := by
  classical
  induction J with
  | nil => exact ⟨0, by simp, fun a b Φ _ _ _ x => by simp⟩
  | cons j J ih =>
    obtain ⟨c, hsupp, hc⟩ := ih
    refine ⟨Finsupp.linearCombination ℂ (step j) c -
      Complex.I • Finsupp.single ([([], j)], J) 1, fun t ht => ?_, fun a b Φ ha hb hΦ x => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_sub ht) with h | h
      · rw [Finsupp.linearCombination_apply] at h
        obtain ⟨τ, hτ, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
        obtain ⟨h1, h2⟩ := support_step j τ t (Finsupp.support_smul h)
        obtain ⟨h3, h4⟩ := hsupp τ hτ
        rw [List.length_cons]
        omega
      · have h' := Finset.mem_singleton.1
          (Finsupp.support_single_subset (Finsupp.support_smul h))
        subst h'
        simp only [STerm.derivs, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        omega
    · set V : Fin 2 → List (Fin 2) → Plane → ℝ :=
        fun k K => iterD e K fun y => a k y - b k y with hVdef
      set U : List (Fin 2) → Plane → ℂ := fun L => iterCovD (conn b) e L Φ with hUdef
      have hV : ∀ k K, ContDiff ℝ ∞ (V k K) := fun k K =>
        contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ
          (contDiffOn_univ.2 ((ha k).sub (hb k))) e K)
      have hd : ∀ k j K x, fderiv ℝ (V k K) x (e j) = V k (j :: K) x := fun _ _ _ _ => rfl
      have hU : ∀ L, ContDiff ℝ ∞ (U L) := fun L =>
        contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ
          (contDiffOn_univ.2 (contDiff_conn' hb)) (contDiffOn_univ.2 hΦ) e L)
      have hcU : ∀ j L, covD (conn b) (e j) (U L) = U (j :: L) := fun _ _ => rfl
      have hIH : iterCovD (conn a) e J Φ = fun y => U J y + ev V U y c := by
        funext y
        rw [hc a b Φ ha hb hΦ y, ev_apply]
      have hevd : DifferentiableAt ℝ (fun y => ev V U y c) x := by
        have : (fun y => ev V U y c) = fun y => ∑ τ ∈ c.support, c τ * τ.eval V U y := by
          funext y
          rw [ev_apply, Finsupp.sum]
        rw [this]
        exact DifferentiableAt.fun_sum fun τ _ =>
          (((contDiff_pr hV τ.1).mul (hU τ.2)).differentiable (by simp) x).const_mul _
      have hab : ∀ Ψ : Plane → ℂ, covD (conn a) (e j) Ψ x
          = covD (conn b) (e j) Ψ x - Complex.I * (V j [] x : ℂ) * Ψ x := by
        intro Ψ
        have : V j [] x = a j x - b j x := rfl
        rw [covD_apply, covD_apply, conn_apply_e, conn_apply_e, this]
        push_cast
        ring
      change covD (conn a) (e j) (iterCovD (conn a) e J Φ) x = U (j :: J) x + _
      rw [← ev_apply, hIH, hab,
        covD_add ((hU J).differentiable (by simp) x) hevd, hcU, map_sub, map_smul, ev_single,
        ← covD_ev hV hd hU hcU, smul_eq_mul]
      have h1 : STerm.eval V U ([([], j)], J) x = (V j [] x : ℂ) * U J x := by
        simp [eval_eq, pr]
      rw [h1]
      ring

end

end Magnetic
