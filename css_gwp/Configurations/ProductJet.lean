module

public import css_gwp.Configurations.Defs
public import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Products of weak jets (Appendix B)

The Leibniz jet `leibJet V U` of the product `δ Φ` of a real function `δ` with weak jet `V` and a
scalar field `Φ` with covariant jet `U`: `𝐃_J (δ Φ) = ∑ ∂_{J'} δ · 𝐃_{J''} Φ`, the sum over all
splittings of the word `J` into two subwords. Also the calculus of covariant jets used with it:
shift (`IsCovJet.shift`), gluing (`IsCovJet.glue`), linear combinations (`IsCovJet.add_const_mul`)
and the corresponding identities for the norms `wordNorm`, `sobNorm`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Splittings of words -/

/-- All splittings of a word into two complementary subwords. -/
@[expose] def jetSplits : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | j :: J => (jetSplits J).flatMap fun p => [(j :: p.1, p.2), (p.1, j :: p.2)]

/-- The two parts of a splitting of `J` have total length `|J|`. -/
theorem length_of_mem_jetSplits {J : List (Fin 2)} :
    ∀ p ∈ jetSplits J, p.1.length + p.2.length = J.length := by
  induction J with
  | nil => simp [jetSplits]
  | cons j J ih =>
    intro p hp
    simp only [jetSplits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨q, hq, rfl | rfl⟩ := hp
    · have := ih q hq
      simp only [List.length_cons]
      omega
    · have := ih q hq
      simp only [List.length_cons]
      omega

/-- A word of length `n` has `2^n` splittings. -/
theorem length_jetSplits (J : List (Fin 2)) : (jetSplits J).length = 2 ^ J.length := by
  induction J with
  | nil => simp [jetSplits]
  | cons j J ih =>
    simp only [jetSplits, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, ih, pow_succ]

/-- The Leibniz jet of the product `δ Φ`, for jets `V J = ∂_J δ` and `U J = 𝐃_J Φ`. -/
@[expose] def leibJet (V : List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ)
    (J : List (Fin 2)) (x : Plane) : ℂ :=
  ((jetSplits J).map fun p => (V p.1 x : ℂ) * U p.2 x).sum

/-- The Leibniz jet at the empty word is the product. -/
theorem leibJet_nil (V : List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ) (x : Plane) :
    leibJet V U [] x = (V [] x : ℂ) * U [] x := by
  simp [leibJet, jetSplits]

/-- The recursion of the Leibniz jet. -/
theorem leibJet_cons (V : List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ) (j : Fin 2)
    (J : List (Fin 2)) (x : Plane) :
    leibJet V U (j :: J) x = ((jetSplits J).map fun p =>
      (V (j :: p.1) x : ℂ) * U p.2 x + (V p.1 x : ℂ) * U (j :: p.2) x).sum := by
  simp only [leibJet, jetSplits]
  induction jetSplits J with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, ih, add_zero]

/-! ### Linear operations on covariant derivatives -/

section Linear

variable {A : Plane → Plane →L[ℝ] ℝ} {v : Plane} {Φ Ψ Φ' Ψ' : Plane → ℂ}

/-- Sum rule for weak covariant derivatives. -/
theorem HasWeakCovD.add_fun (h : HasWeakCovD univ A v Φ Ψ) (h' : HasWeakCovD univ A v Φ' Ψ') :
    HasWeakCovD univ A v (fun x => Φ x + Φ' x) (fun x => Ψ x + Ψ' x) := by
  refine ⟨?_, ?_⟩
  · refine (h.1.add h'.1).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  · refine (h.2.add h'.2).congr_right MeasurableSet.univ fun x _ => ?_
    ring

/-- Weak covariant derivatives commute with complex constants. -/
theorem HasWeakCovD.const_mul_fun (c : ℂ) (h : HasWeakCovD univ A v Φ Ψ) :
    HasWeakCovD univ A v (fun x => c * Φ x) (fun x => c * Ψ x) := by
  refine ⟨?_, ?_⟩
  · refine (h.1.smul c).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · refine (h.2.const_smul c).congr_right MeasurableSet.univ fun x _ => ?_
    simp only [smul_eq_mul]
    ring

/-- The weak covariant derivative of zero. -/
theorem hasWeakCovD_zero : HasWeakCovD univ A v (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · simp only [mul_zero]
    exact locallyIntegrableOn_zero
  · simp only [mul_zero, add_zero]
    exact HasWeakDeriv.zero

/-- Sum rule for weak covariant derivatives, for a list of terms. -/
theorem hasWeakCovD_list_sum {ι : Type*} (l : List ι) {f g : ι → Plane → ℂ}
    (h : ∀ i ∈ l, HasWeakCovD univ A v (f i) (g i)) :
    HasWeakCovD univ A v (fun x => (l.map fun i => f i x).sum)
      (fun x => (l.map fun i => g i x).sum) := by
  induction l with
  | nil => simpa using hasWeakCovD_zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add_fun (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

end Linear

/-! ### Calculus of jets -/

section Jets

variable {A : Plane → Plane →L[ℝ] ℝ} {N M : ℕ} {Φ Φ' : Plane → ℂ}
  {U U' : List (Fin 2) → Plane → ℂ}

/-- A covariant jet of order `N` is one of every smaller order. -/
theorem IsCovJet.mono_order (h : IsCovJet A N Φ U) (hM : M ≤ N) : IsCovJet A M Φ U :=
  ⟨h.nil, fun j J hJ => h.cons j J (hJ.trans_le hM)⟩

/-- A weak jet of order `N` is one of every smaller order. -/
theorem IsWeakJet.mono_order {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
    {V : List (Fin 2) → Plane → F} (h : IsWeakJet N f V) (hM : M ≤ N) : IsWeakJet M f V :=
  ⟨h.nil, fun j J hJ => h.cons j J (hJ.trans_le hM)⟩

/-- Shift: `J ↦ U (J ++ [j])` is a covariant jet of `𝐃_j Φ = U [j]`, of order `N - 1`. -/
theorem IsCovJet.shift (h : IsCovJet A N Φ U) (j : Fin 2) :
    IsCovJet A (N - 1) (U [j]) (fun J => U (J ++ [j])) := by
  refine ⟨rfl, fun l J hJ => h.cons l (J ++ [j]) ?_⟩
  simp only [List.length_append, List.length_singleton]
  omega

/-- Linear combinations of covariant jets. -/
theorem IsCovJet.add_const_mul (h : IsCovJet A N Φ U) (h' : IsCovJet A N Φ' U') (c : ℂ) :
    IsCovJet A N (fun x => Φ x + c * Φ' x) (fun J x => U J x + c * U' J x) := by
  refine ⟨?_, fun j J hJ => (h.cons j J hJ).add_fun ((h'.cons j J hJ).const_mul_fun c)⟩
  simp only [h.nil, h'.nil]

/-- The jet of order `N + 1` of `Φ` obtained from jets `Z j` of its first derivatives. -/
@[expose] def glueJet (Φ : Plane → ℂ) (Z : Fin 2 → List (Fin 2) → Plane → ℂ) (J : List (Fin 2)) :
    Plane → ℂ :=
  match J.reverse with
  | [] => Φ
  | j :: r => Z j r.reverse

/-- `glueJet` at the empty word. -/
theorem glueJet_nil (Φ : Plane → ℂ) (Z : Fin 2 → List (Fin 2) → Plane → ℂ) :
    glueJet Φ Z [] = Φ := rfl

/-- `glueJet` at a word with last letter `j`. -/
theorem glueJet_concat (Φ : Plane → ℂ) (Z : Fin 2 → List (Fin 2) → Plane → ℂ) (J : List (Fin 2))
    (j : Fin 2) : glueJet Φ Z (J ++ [j]) = Z j J := by
  simp [glueJet]

/-- Gluing: if `Ψ j = 𝐃_j Φ` and `Z j` is a jet of `Ψ j` of order `N`, then `glueJet Φ Z` is a jet
of `Φ` of order `N + 1`. -/
theorem IsCovJet.glue {Ψ : Fin 2 → Plane → ℂ} {Z : Fin 2 → List (Fin 2) → Plane → ℂ}
    (h : ∀ j, HasWeakCovD univ A (e j) Φ (Ψ j)) (hZ : ∀ j, IsCovJet A N (Ψ j) (Z j)) :
    IsCovJet A (N + 1) Φ (glueJet Φ Z) := by
  refine ⟨rfl, fun j J hJ => ?_⟩
  rcases J.eq_nil_or_concat with rfl | ⟨J', k, rfl⟩
  · have e1 : glueJet Φ Z [j] = Z j [] := glueJet_concat Φ Z [] j
    rw [glueJet_nil, e1, (hZ j).nil]
    exact h j
  · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hJ ⊢
    rw [← List.cons_append, glueJet_concat, glueJet_concat]
    exact (hZ k).cons j J' (by omega)

end Jets

/-! ### Norms of jets -/

section Norms

variable {F : Type*} [NormedAddCommGroup F] (V : List (Fin 2) → Plane → F)

/-- One word is controlled by `wordNorm`. -/
theorem eLpNorm_le_wordNorm (L : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (V L) p volume ≤ wordNorm V L.length p := by
  have h := Finset.single_le_sum (f := fun J : Fin L.length → Fin 2 =>
    eLpNorm (V (List.ofFn J)) p volume) (fun _ _ => zero_le) (Finset.mem_univ L.get)
  unfold wordNorm
  simpa only [List.ofFn_get] using h

/-- One word is controlled by `sobNorm`. -/
theorem eLpNorm_le_sobNorm {L : List (Fin 2)} {N : ℕ} (hL : L.length ≤ N) :
    eLpNorm (V L) 2 volume ≤ sobNorm V N :=
  (eLpNorm_le_wordNorm V L 2).trans (Finset.single_le_sum (f := fun n => wordNorm V n 2)
    (fun _ _ => zero_le) (Finset.mem_range.2 (by omega)))

/-- `sobNorm` is monotone in the order. -/
theorem sobNorm_mono_order {M N : ℕ} (h : M ≤ N) : sobNorm V M ≤ sobNorm V N :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- `wordNorm` of length zero. -/
theorem wordNorm_zero (p : ℝ≥0∞) : wordNorm V 0 p = eLpNorm (V []) p volume := by
  simp [wordNorm]

/-- Words of length `n + 1`, sorted by their last letter. -/
theorem wordNorm_succ (n : ℕ) (p : ℝ≥0∞) :
    wordNorm V (n + 1) p = ∑ j, wordNorm (fun J => V (J ++ [j])) n p := by
  unfold wordNorm
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun J _ => ?_
  have : List.ofFn (Fin.snoc J j : Fin (n + 1) → Fin 2) = List.ofFn J ++ [j] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp
  exact congrArg (fun L => eLpNorm (V L) p volume) this

/-- `‖f‖_{H^{N+1}} = ‖f‖₂ + ∑_j ‖∂_j f‖_{H^N}`, with the words sorted by their last letter. -/
theorem sobNorm_succ (N : ℕ) :
    sobNorm V (N + 1) = eLpNorm (V []) 2 volume + ∑ j, sobNorm (fun J => V (J ++ [j])) N := by
  unfold sobNorm
  rw [Finset.sum_range_succ', wordNorm_zero, add_comm]
  simp only [wordNorm_succ]
  rw [Finset.sum_comm]

/-- The norm of a shifted jet. -/
theorem sobNorm_shift_le (N : ℕ) (j : Fin 2) :
    sobNorm (fun J => V (J ++ [j])) N ≤ sobNorm V (N + 1) := by
  rw [sobNorm_succ]
  exact (Finset.single_le_sum (f := fun j => sobNorm (fun J => V (J ++ [j])) N)
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self

/-- A bound for every word bounds `sobNorm`. -/
theorem sobNorm_le_of_forall {N : ℕ} {B : ℝ≥0∞}
    (h : ∀ L : List (Fin 2), L.length ≤ N → eLpNorm (V L) 2 volume ≤ B) :
    sobNorm V N ≤ (∑ n ∈ Finset.range (N + 1), 2 ^ n : ℕ) * B := by
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  refine (Finset.sum_le_card_nsmul Finset.univ _ B fun J _ => h _ ?_).trans_eq ?_
  · rw [List.length_ofFn]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  · simp [nsmul_eq_mul]

end Norms

/-! ### The Leibniz jet -/

/-- A list of `L^p` terms: the norm of the sum is at most the sum of the norms. -/
theorem eLpNorm_list_sum_le {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (l : List ι)
    (f : ι → Plane → ℂ) :
    eLpNorm (fun x => (l.map fun i => f i x).sum) p volume ≤
      (l.map fun i => eLpNorm (f i) p volume).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)

/-- The `L^p` norm of one component of the Leibniz jet, when every product `∂_{J'}δ · 𝐃_{J''}Φ` is
bounded by `B`. -/
theorem eLpNorm_leibJet_le {p : ℝ≥0∞} (hp : 1 ≤ p) (V : List (Fin 2) → Plane → ℝ)
    (U : List (Fin 2) → Plane → ℂ) (J : List (Fin 2)) (B : ℝ≥0∞)
    (hB : ∀ q ∈ jetSplits J, eLpNorm (fun x => (V q.1 x : ℂ) * U q.2 x) p volume ≤ B) :
    eLpNorm (leibJet V U J) p volume ≤ 2 ^ J.length * B := by
  refine (eLpNorm_list_sum_le hp (jetSplits J) (fun q x => (V q.1 x : ℂ) * U q.2 x)).trans ?_
  refine (List.sum_le_length_nsmul _ B ?_).trans_eq ?_
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact hB q hq
  · rw [List.length_map, length_jetSplits, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Leibniz rule for jets**: `leibJet V U` is a covariant jet of `δ Φ` of order `N`, if the
products `∂_{J'}δ · 𝐃_{J''}Φ`, `|J'| + |J''| ≤ N`, and `A · ∂_{J'}δ · 𝐃_{J''}Φ`,
`|J'| + |J''| < N`, are locally integrable. -/
theorem IsCovJet.leibniz {A : Plane → Plane →L[ℝ] ℝ} {N : ℕ} {δ : Plane → ℝ} {Φ : Plane → ℂ}
    {V : List (Fin 2) → Plane → ℝ} {U : List (Fin 2) → Plane → ℂ}
    (hV : IsWeakJet N δ V) (hU : IsCovJet A N Φ U)
    (h0 : ∀ p q : List (Fin 2), p.length + q.length ≤ N →
      LocallyIntegrable (fun x => ‖V p x‖ * ‖U q x‖))
    (h1 : ∀ (j : Fin 2) (p q : List (Fin 2)), p.length + q.length < N →
      LocallyIntegrable (fun x => ‖A x (e j)‖ * (‖V p x‖ * ‖U q x‖))) :
    IsCovJet A N (fun x => (δ x : ℂ) * Φ x) (leibJet V U) := by
  refine ⟨funext fun x => by rw [leibJet_nil, hV.nil, hU.nil], fun j J hJ => ?_⟩
  have key : ∀ q ∈ jetSplits J, HasWeakCovD univ A (e j)
      (fun x => (V q.1 x : ℂ) * U q.2 x)
      (fun x => (V (j :: q.1) x : ℂ) * U q.2 x + (V q.1 x : ℂ) * U (j :: q.2) x) := by
    intro q hq
    have hlen := length_of_mem_jetSplits q hq
    have hf := hV.cons j q.1 (by omega)
    have hg := hU.cons j q.2 (by omega)
    have hVm : AEStronglyMeasurable (V q.1) volume := by
      simpa only [Measure.restrict_univ] using hf.1.aestronglyMeasurable
    have hAU : LocallyIntegrable (fun x => (A x (e j) : ℂ) * U q.2 x) :=
      locallyIntegrableOn_univ.1 hg.1
    have hDU : LocallyIntegrable
        (fun x => U (j :: q.2) x + Complex.I * (A x (e j) : ℂ) * U q.2 x) :=
      locallyIntegrableOn_univ.1 hg.2.2.1
    have hA := h1 j q.1 q.2 (by omega)
    have hAm : AEStronglyMeasurable (fun x => (A x (e j) : ℂ) * ((V q.1 x : ℂ) * U q.2 x))
        volume := by
      refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable hVm).mul
        hAU.aestronglyMeasurable).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      ring
    refine ⟨?_, ?_⟩
    · refine locallyIntegrableOn_univ.2 (hA.mono hAm (Eventually.of_forall fun x => ?_))
      simp only [norm_mul, Complex.norm_real, norm_norm]
      exact le_rfl
    have h2 : LocallyIntegrable (fun x => ‖V q.1 x‖ *
        ‖U (j :: q.2) x + Complex.I * (A x (e j) : ℂ) * U q.2 x‖) := by
      refine ((h0 q.1 (j :: q.2) (by simp only [List.length_cons]; omega)).add hA).mono
        (hVm.norm.mul hDU.aestronglyMeasurable.norm) (Eventually.of_forall fun x => ?_)
      have e0 : 0 ≤ ‖V q.1 x‖ * ‖U (j :: q.2) x + Complex.I * (A x (e j) : ℂ) * U q.2 x‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have e1 : 0 ≤ ‖V q.1 x‖ * ‖U (j :: q.2) x‖ + ‖A x (e j)‖ * (‖V q.1 x‖ * ‖U q.2 x‖) := by
        positivity
      rw [Real.norm_of_nonneg e0]
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg e1]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      ring
    have h := HasWeakDeriv.bilin (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
      isOpen_univ hf hg.2
      (locallyIntegrableOn_univ.2 (h0 q.1 q.2 (by omega)))
      (locallyIntegrableOn_univ.2 (h0 (j :: q.1) q.2 (by simp only [List.length_cons]; omega)))
      (locallyIntegrableOn_univ.2 h2)
    simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul] at h
    refine h.congr_right MeasurableSet.univ fun x _ => ?_
    ring
  have h := hasWeakCovD_list_sum (jetSplits J) key
  have e1 : leibJet V U (j :: J) = _ := funext fun x => leibJet_cons V U j J x
  rw [e1]
  exact h

end Magnetic
