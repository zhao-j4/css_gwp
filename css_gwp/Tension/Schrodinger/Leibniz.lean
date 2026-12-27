module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.GradientSmoothing.Tools
public import css_gwp.Caloric.GaussTension.Source

/-!
# Section 6: the Leibniz rule for the source of the Schrödinger tension field

For every word `J` the derivative `𝐃_J` of `schrSource` is a finite sum, with coefficients that do
not depend on `(A, φ, E)`, of products of the basic factors `∇_a E_l`, `∇_a ∇_l F_{lj}`,
`𝐃_b φ` and `conj (𝐃_c φ)`.

* `iterCovD_mul`: Leibniz rule with a complex factor.
* `tripleSplits`, `iterCovD_conj_mul_mul`: Leibniz rule for `conj U · V · W`.
* `iterCovD_schrSource`: the expansion of `𝐃_J (schrSource)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

/-! ### Counting the splittings of a word -/

/-- A word of length `n` has `2 ^ n` splittings. -/
theorem length_wordSplits_eq {ι : Type*} (J : List ι) : (wordSplits J).length = 2 ^ J.length := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    have : ∀ L : List (List ι × List ι),
        (L.flatMap fun ab => [(j :: ab.1, ab.2), (ab.1, j :: ab.2)]).length = 2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
          List.length_nil]; omega
    rw [wordSplits, this, ih, List.length_cons, pow_succ, mul_comm]

/-- All ways of distributing the letters of a word between three factors: first between the
product of the first two and the third, then between the first two. -/
@[expose] def tripleSplits {ι : Type*} (J : List ι) : List (List ι × List ι × List ι) :=
  (wordSplits J).flatMap fun ac => (wordSplits ac.1).map fun a => (a.1, a.2, ac.2)

/-- The lengths of the three parts add up to the length of the word. -/
theorem length_of_mem_tripleSplits {ι : Type*} (J : List ι) :
    ∀ t ∈ tripleSplits J, t.1.length + t.2.1.length + t.2.2.length = J.length := by
  intro t ht
  simp only [tripleSplits, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨ac, hac, a, ha, rfl⟩ := ht
  rw [length_of_mem_wordSplits _ a ha]
  exact length_of_mem_wordSplits _ ac hac

/-- A word of length `n` has at most `4 ^ n` splittings in three parts. -/
theorem length_tripleSplits_le {ι : Type*} (J : List ι) :
    (tripleSplits J).length ≤ 4 ^ J.length := by
  have h : ∀ L : List (List ι × List ι), (∀ ac ∈ L, ac.1.length ≤ J.length) →
      (L.flatMap fun ac => (wordSplits ac.1).map fun a => (a.1, a.2, ac.2)).length ≤
        L.length * 2 ^ J.length := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro hb
      rw [List.flatMap_cons, List.length_append, List.length_map, length_wordSplits_eq,
        List.length_cons, add_mul, one_mul, add_comm (L.length * _)]
      exact Nat.add_le_add (Nat.pow_le_pow_right two_pos (hb b List.mem_cons_self))
        (ih fun c hc => hb c (List.mem_cons_of_mem _ hc))
  refine (h _ fun ac hac => ?_).trans_eq ?_
  · have := length_of_mem_wordSplits J ac hac
    omega
  · rw [length_wordSplits_eq, ← mul_pow]
    norm_num

/-! ### Leibniz rules -/

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
  {A : E → E →L[ℝ] ℝ} {ι : Type*} {d : ι → E}

/-- **Leibniz rule** `𝐃_J (c U) = Σ ∂_a c 𝐃_b U` for a complex factor `c`. -/
theorem iterCovD_mul (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {c U : E → ℂ}
    (hc : ContDiffOn ℝ ∞ c Ω) (hU : ContDiffOn ℝ ∞ U Ω) (J : List ι) :
    EqOn (iterCovD A d J (fun z => c z * U z))
      (fun z => ((wordSplits J).map fun ab =>
        iterD d ab.1 c z * iterCovD A d ab.2 U z).sum) Ω := by
  induction J with
  | nil => intro x _; simp [wordSplits, iterCovD]
  | cons j J ih =>
    intro x hx
    have hxn := hΩ.mem_nhds hx
    have hda : ∀ a : List ι, DifferentiableAt ℝ (iterD d a c) x := fun a =>
      ((contDiffOn_iterD hΩ hc d a).contDiffAt hxn).differentiableAt (by simp)
    have hdb : ∀ b : List ι, DifferentiableAt ℝ (iterCovD A d b U) x := fun b =>
      ((contDiffOn_iterCovD hΩ hA hU d b).contDiffAt hxn).differentiableAt (by simp)
    change covD A (d j) (iterCovD A d J fun z => c z * U z) x = _
    rw [covD_congr_of_eventuallyEq (ih.eventuallyEq_of_mem hxn),
      (covD_list_map_sum (fun (ab : List ι × List ι) z => iterD d ab.1 c z * iterCovD A d ab.2 U z)
        (d j) (wordSplits J) fun ab _ => (hda ab.1).mul (hdb ab.2)).2]
    dsimp only
    rw [sum_map_wordSplits_cons_eq]
    congr 1
    refine List.map_congr_left fun ab _ => ?_
    rw [covD_mul (hda ab.1) (hdb ab.2)]
    rfl

/-- `𝐃_J (U + V) = 𝐃_J U + 𝐃_J V`. -/
theorem iterCovD_add_of_contDiffOn (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {U V : E → ℂ}
    (hU : ContDiffOn ℝ ∞ U Ω) (hV : ContDiffOn ℝ ∞ V Ω) (J : List ι) :
    EqOn (iterCovD A d J (fun z => U z + V z))
      (fun z => iterCovD A d J U z + iterCovD A d J V z) Ω := by
  induction J with
  | nil => intro x _; rfl
  | cons j J ih =>
    intro x hx
    have hxn := hΩ.mem_nhds hx
    change covD A (d j) (iterCovD A d J fun z => U z + V z) x = _
    rw [covD_congr_of_eventuallyEq (ih.eventuallyEq_of_mem hxn), covD_add
      (((contDiffOn_iterCovD hΩ hA hU d J).contDiffAt hxn).differentiableAt (by simp))
      (((contDiffOn_iterCovD hΩ hA hV d J).contDiffAt hxn).differentiableAt (by simp))]
    rfl

end Open

section Slab

variable {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}

/-- **Leibniz rule** for `conj U · V · W`: `𝐃_J (conj U V W) = Σ conj (𝐃_a U) 𝐃_b V 𝐃_c W`. -/
theorem iterCovD_conj_mul_mul (hA : ContDiffOn ℝ ∞ A (slab S)) {U V W : HPlane → ℂ}
    (hU : ContDiffOn ℝ ∞ U (slab S)) (hV : ContDiffOn ℝ ∞ V (slab S))
    (hW : ContDiffOn ℝ ∞ W (slab S)) (J : List (Fin 2)) :
    EqOn (iterCovD A ex J (fun z => conj (U z) * V z * W z))
      (fun z => ((tripleSplits J).map fun t =>
        conj (iterCovD A ex t.1 U z) * iterCovD A ex t.2.1 V z * iterCovD A ex t.2.2 W z).sum)
      (slab S) := by
  intro x hx
  have hc : ContDiffOn ℝ ∞ (fun z => conj (U z) * V z) (slab S) :=
    (Complex.conjCLE.contDiff.comp_contDiffOn hU :
      ContDiffOn ℝ ∞ (fun z => conj (U z)) (slab S)).mul hV
  rw [iterCovD_mul (isOpen_slab S) hA hc hW J hx]
  dsimp only
  have h : ∀ L : List (List (Fin 2) × List (Fin 2)),
      (L.map fun ac => iterD ex ac.1 (fun z => conj (U z) * V z) x * iterCovD A ex ac.2 W x).sum =
      ((L.flatMap fun ac => (wordSplits ac.1).map fun a => (a.1, a.2, ac.2)).map fun t =>
        conj (iterCovD A ex t.1 U x) * iterCovD A ex t.2.1 V x * iterCovD A ex t.2.2 W x).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons b L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append,
        iterD_conj_mul hA hU hV b.1 hx]
      dsimp only
      rw [← List.sum_map_mul_right, List.map_map]
      rfl
  exact h (wordSplits J)

/-- **Leibniz rule for the source of the equation for the Schrödinger tension field**:
`𝐃_J (schrSource)` as a sum of products of `∇_a E_l`, `∇_a ∇_l F_{lj}`, `𝐃_b φ` and
`conj (𝐃_c φ)`. -/
theorem iterCovD_schrSource (lam : ℝ) (hA : ContDiffOn ℝ ∞ A (slab S)) {φ : HPlane → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) {E : Fin 2 → HPlane → ℝ}
    (hE : ∀ j, ContDiffOn ℝ ∞ (E j) (slab S)) (J : List (Fin 2)) :
    EqOn (iterCovD A ex J (schrSource lam A φ E))
      (fun z =>
        2 * ∑ l, ((wordSplits J).map fun ab =>
            iterD ex ab.1 (fun w => (E l w : ℂ)) z * iterCovD A ex (ab.2 ++ [l]) φ z).sum +
        (-(2 * Complex.I)) * ∑ p : Fin 2 × Fin 2, ((wordSplits J).map fun ab =>
            iterD ex (ab.1 ++ [p.2]) (fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) z *
              iterCovD A ex (ab.2 ++ [p.1]) φ z).sum +
        (lam : ℂ) * ∑ l, (2 * ((tripleSplits J).map fun t =>
              conj (iterCovD A ex (t.1 ++ [l]) φ z) * iterCovD A ex t.2.1 φ z *
                iterCovD A ex (t.2.2 ++ [l]) φ z).sum +
            ((tripleSplits J).map fun t =>
              conj (iterCovD A ex t.1 φ z) * iterCovD A ex (t.2.1 ++ [l]) φ z *
                iterCovD A ex (t.2.2 ++ [l]) φ z).sum))
      (slab S) := by
  have hΩ := isOpen_slab S
  have hD : ∀ l, ContDiffOn ℝ ∞ (covD A (ex l) φ) (slab S) := fun l =>
    contDiffOn_covD hΩ hA hφ (ex l)
  have hEc : ∀ l, ContDiffOn ℝ ∞ (fun w => (E l w : ℂ)) (slab S) := fun l =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hE l)
  have hFc : ∀ a b, ContDiffOn ℝ ∞ (fun w => (curv A (ex a) (ex b) w : ℂ)) (slab S) := fun a b =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_curv hΩ hA (ex a) (ex b))
  have hdF : ∀ a b, ContDiffOn ℝ ∞ (iterD ex [a] (fun w => (curv A (ex a) (ex b) w : ℂ)))
      (slab S) := fun a b => contDiffOn_iterD hΩ (hFc a b) ex [a]
  set g1 : Fin 2 → HPlane → ℂ := fun l z => (E l z : ℂ) * covD A (ex l) φ z with hg1
  set g2 : Fin 2 × Fin 2 → HPlane → ℂ := fun p z =>
    iterD ex [p.2] (fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) z * covD A (ex p.1) φ z with hg2
  set g3 : Fin 2 → HPlane → ℂ := fun l z =>
    2 * (conj (covD A (ex l) φ z) * φ z * covD A (ex l) φ z) +
      conj (φ z) * covD A (ex l) φ z * covD A (ex l) φ z with hg3
  have hg1s : ∀ l, ContDiffOn ℝ ∞ (g1 l) (slab S) := fun l => (hEc l).mul (hD l)
  have hg2s : ∀ p, ContDiffOn ℝ ∞ (g2 p) (slab S) := fun p => (hdF p.2 p.1).mul (hD p.1)
  have hconj : ∀ U : HPlane → ℂ, ContDiffOn ℝ ∞ U (slab S) →
      ContDiffOn ℝ ∞ (fun z => conj (U z)) (slab S) := fun U hU =>
    Complex.conjCLE.contDiff.comp_contDiffOn hU
  have hT1 : ∀ l, ContDiffOn ℝ ∞
      (fun z => conj (covD A (ex l) φ z) * φ z * covD A (ex l) φ z) (slab S) := fun l =>
    ((hconj _ (hD l)).mul hφ).mul (hD l)
  have hT2 : ∀ l, ContDiffOn ℝ ∞
      (fun z => conj (φ z) * covD A (ex l) φ z * covD A (ex l) φ z) (slab S) := fun l =>
    ((hconj _ hφ).mul (hD l)).mul (hD l)
  have hg3s : ∀ l, ContDiffOn ℝ ∞ (g3 l) (slab S) := fun l =>
    (contDiffOn_const.mul (hT1 l)).add (hT2 l)
  have h1s : ContDiffOn ℝ ∞ (fun z => 2 * ∑ l, g1 l z) (slab S) :=
    contDiffOn_const.mul (ContDiffOn.sum fun l _ => hg1s l)
  have h2s : ContDiffOn ℝ ∞ (fun z => (-(2 * Complex.I)) * ∑ p, g2 p z) (slab S) :=
    contDiffOn_const.mul (ContDiffOn.sum fun p _ => hg2s p)
  have h3s : ContDiffOn ℝ ∞ (fun z => (lam : ℂ) * ∑ l, g3 l z) (slab S) :=
    contDiffOn_const.mul (ContDiffOn.sum fun l _ => hg3s l)
  have h12s : ContDiffOn ℝ ∞
      (fun z => 2 * ∑ l, g1 l z + (-(2 * Complex.I)) * ∑ p, g2 p z) (slab S) := h1s.add h2s
  have hsrc : EqOn (schrSource lam A φ E)
      (fun z => 2 * ∑ l, g1 l z + (-(2 * Complex.I)) * ∑ p, g2 p z + (lam : ℂ) * ∑ l, g3 l z)
      (slab S) := by
    intro z hz
    have hd : ∀ a b : Fin 2, (fderiv ℝ (curv A (ex a) (ex b)) z (ex a) : ℂ) =
        iterD ex [a] (fun w => (curv A (ex a) (ex b) w : ℂ)) z := by
      intro a b
      have hda : DifferentiableAt ℝ (curv A (ex a) (ex b)) z :=
        ((contDiffOn_curv hΩ hA _ _).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      change _ = fderiv ℝ (fun w => (curv A (ex a) (ex b) w : ℂ)) z (ex a)
      exact (fderiv_ofReal hda _).symm
    simp only [schrSource, hg1, hg2, hg3, hd, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.ofReal_add, Complex.ofReal_pow, ← Complex.conj_mul',
      Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
    ring
  intro x hx
  have e1 : ∀ l, iterCovD A ex J (g1 l) x = ((wordSplits J).map fun ab =>
      iterD ex ab.1 (fun w => (E l w : ℂ)) x * iterCovD A ex (ab.2 ++ [l]) φ x).sum := by
    intro l
    rw [iterCovD_mul hΩ hA (hEc l) (hD l) J hx]
    refine congrArg List.sum (List.map_congr_left fun ab _ => ?_)
    rw [iterCovD_append]
    rfl
  have e2 : ∀ p : Fin 2 × Fin 2, iterCovD A ex J (g2 p) x = ((wordSplits J).map fun ab =>
      iterD ex (ab.1 ++ [p.2]) (fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) x *
        iterCovD A ex (ab.2 ++ [p.1]) φ x).sum := by
    intro p
    rw [iterCovD_mul hΩ hA (hdF p.2 p.1) (hD p.1) J hx]
    refine congrArg List.sum (List.map_congr_left fun ab _ => ?_)
    rw [iterCovD_append, iterD_append]
    rfl
  have e3 : ∀ l, iterCovD A ex J (g3 l) x = 2 * ((tripleSplits J).map fun t =>
          conj (iterCovD A ex (t.1 ++ [l]) φ x) * iterCovD A ex t.2.1 φ x *
            iterCovD A ex (t.2.2 ++ [l]) φ x).sum +
        ((tripleSplits J).map fun t =>
          conj (iterCovD A ex t.1 φ x) * iterCovD A ex (t.2.1 ++ [l]) φ x *
            iterCovD A ex (t.2.2 ++ [l]) φ x).sum := by
    intro l
    have h2T : ContDiffOn ℝ ∞
        (fun z => 2 * (conj (covD A (ex l) φ z) * φ z * covD A (ex l) φ z)) (slab S) :=
      contDiffOn_const.mul (hT1 l)
    have hc := iterCovD_const_mul_sum (κ := Unit) (d := ex) hΩ hA 2
      (g := fun _ z => conj (covD A (ex l) φ z) * φ z * covD A (ex l) φ z) (fun _ => hT1 l) J hx
    simp only [Finset.univ_unique, Finset.sum_singleton] at hc
    rw [show g3 l = fun z => 2 * (conj (covD A (ex l) φ z) * φ z * covD A (ex l) φ z) +
      conj (φ z) * covD A (ex l) φ z * covD A (ex l) φ z from rfl,
      iterCovD_add_of_contDiffOn hΩ hA h2T (hT2 l) J hx]
    dsimp only
    rw [hc, iterCovD_conj_mul_mul hA (hD l) hφ (hD l) J hx,
      iterCovD_conj_mul_mul hA hφ (hD l) (hD l) J hx]
    dsimp only
    congr 1
    · refine congrArg (fun y => 2 * List.sum y) (List.map_congr_left fun t _ => ?_)
      rw [iterCovD_append, iterCovD_append]
      rfl
    · refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      rw [iterCovD_append, iterCovD_append]
      rfl
  rw [iterCovD_congr hΩ hsrc J hx, iterCovD_add_of_contDiffOn hΩ hA h12s h3s J hx]
  dsimp only
  rw [iterCovD_add_of_contDiffOn hΩ hA h1s h2s J hx]
  dsimp only
  rw [iterCovD_const_mul_sum hΩ hA 2 hg1s J hx,
    iterCovD_const_mul_sum hΩ hA _ hg2s J hx, iterCovD_const_mul_sum hΩ hA _ hg3s J hx]
  simp only [e1, e2, e3]

end Slab

end Magnetic
