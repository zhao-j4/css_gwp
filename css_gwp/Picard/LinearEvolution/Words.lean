module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.Covariant.Iterated
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import css_gwp.Magnetic.Covariant.IterD

/-!
# Spatial estimates for linear evolution equations (auxiliary file for `LinearEvolution`)

Functions in `H^∞(ℝ²; ℂ)` are measured by `nrm f = ‖f‖_{L²}` and by the sum `wsum n f` of the norms
of all derivatives of order at most `n`. We prove the product and commutator bounds for smooth
bounded coefficients, and the energy estimate for `L v = κ Δ v + 2 b · ∇ v + c v`, `Re κ ≥ 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LinEvo

/-! ### Derivatives -/

/-- `∂_j f`. -/
@[expose] noncomputable def pd (j : Fin 2) (f : Plane → ℂ) : Plane → ℂ :=
  fun x => fderiv ℝ f x (e j)

/-- Derivatives of smooth functions are smooth. -/
lemma contDiff_iterD {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterD e J f) :=
  contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e J)

/-- `∂_j f` is smooth. -/
lemma contDiff_pd {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin 2) :
    ContDiff ℝ ∞ (pd j f) :=
  contDiff_iterD hf [j]

/-- `∂_{Jj} = ∂_J ∂_j`. -/
lemma iterD_snoc (J : List (Fin 2)) (j : Fin 2) (f : Plane → ℂ) :
    iterD e (J ++ [j]) f = iterD e J (pd j f) := by
  rw [iterD_append]; rfl

/-- Smooth functions are differentiable. -/
lemma differentiable_of_smooth {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

/-- `∂_j` of a difference. -/
lemma pd_sub {f g : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 2) :
    pd j (fun x => f x - g x) = fun x => pd j f x - pd j g x := by
  funext x
  simp only [pd]
  rw [fderiv_fun_sub (differentiable_of_smooth hf x) (differentiable_of_smooth hg x)]
  rfl

/-- `∂_j` of a multiple. -/
lemma pd_const_mul {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (a : ℂ) (j : Fin 2) :
    pd j (fun x => a * f x) = fun x => a * pd j f x := by
  funext x
  simp only [pd]
  rw [fderiv_const_mul (differentiable_of_smooth hf x)]
  rfl

/-- The product rule. -/
lemma pd_mul {f g : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 2) :
    pd j (fun x => f x * g x) = fun x => pd j f x * g x + f x * pd j g x := by
  funext x
  simp only [pd]
  rw [fderiv_fun_mul (differentiable_of_smooth hf x) (differentiable_of_smooth hg x)]
  simp [add_comm, mul_comm]

/-- Second derivatives of a smooth function commute. -/
lemma pd_comm {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) :
    pd i (pd j f) = pd j (pd i f) := by
  funext x
  have hs : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
  have key : ∀ a b : Plane, fderiv ℝ (fun y => fderiv ℝ f y a) x b
      = fderiv ℝ (fderiv ℝ f) x b a := by
    intro a b
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  change fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i)
    = fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e j)
  rw [key, key]
  exact hs _ _

/-- A derivative `∂_j` can be moved through `∂_J`. -/
lemma iterD_pd {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (J : List (Fin 2)) (j : Fin 2) :
    iterD e J (pd j f) = pd j (iterD e J f) := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    change pd i (iterD e J (pd j f)) = pd j (pd i (iterD e J f))
    rw [ih, pd_comm (contDiff_iterD hf J)]

/-! ### `H^∞` and its norms -/

/-- `‖f‖_{L²}` as a real number. -/
@[expose] noncomputable def nrm (f : Plane → ℂ) : ℝ := (eLpNorm f 2 volume).toReal

/-- `nrm` is nonnegative. -/
lemma nrm_nonneg (f : Plane → ℂ) : 0 ≤ nrm f := ENNReal.toReal_nonneg

/-- `H^∞ ⊂ L²`. -/
lemma hinf_memLp {f : Plane → ℂ} (hf : Hinf f) : MemLp f 2 volume := hf.2 []

/-- `H^∞` is stable under `∂_J`. -/
lemma hinf_iterD {f : Plane → ℂ} (hf : Hinf f) (J : List (Fin 2)) : Hinf (iterD e J f) :=
  ⟨contDiff_iterD hf.1 J, fun I => by rw [← iterD_append]; exact hf.2 _⟩

/-- `H^∞` is stable under `∂_j`. -/
lemma hinf_pd {f : Plane → ℂ} (hf : Hinf f) (j : Fin 2) : Hinf (pd j f) := hinf_iterD hf [j]

/-- `H^∞` is stable under sums. -/
lemma hinf_add {f g : Plane → ℂ} (hf : Hinf f) (hg : Hinf g) : Hinf (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun J => by rw [iterD_fun_add hf.1 hg.1]; exact (hf.2 J).add (hg.2 J)⟩

/-- `H^∞` is stable under differences. -/
lemma hinf_sub {f g : Plane → ℂ} (hf : Hinf f) (hg : Hinf g) : Hinf (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, fun J => by rw [iterD_fun_sub hf.1 hg.1]; exact (hf.2 J).sub (hg.2 J)⟩

/-- `H^∞` is stable under multiples. -/
lemma hinf_const_mul {f : Plane → ℂ} (hf : Hinf f) (a : ℂ) : Hinf (fun x => a * f x) :=
  ⟨contDiff_const.mul hf.1, fun J => by rw [iterD_fun_const_mul]; exact (hf.2 J).const_mul a⟩

/-- Triangle inequality. -/
lemma nrm_add_le {f g : Plane → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    nrm (fun x => f x + g x) ≤ nrm f + nrm g := by
  rw [nrm, nrm, nrm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

/-- Homogeneity of `nrm`. -/
lemma nrm_const_mul (a : ℂ) (f : Plane → ℂ) : nrm (fun x => a * f x) = ‖a‖ * nrm f := by
  have h := eLpNorm_const_smul (μ := volume) a f 2
  rw [nrm, nrm, show (fun x => a * f x) = a • f from rfl, h, ENNReal.toReal_mul]
  simp

/-- `‖a f‖₂ ≤ sup|a| ‖f‖₂`. -/
lemma nrm_mul_le {a f : Plane → ℂ} {M : ℝ} (ha : Continuous a) (hM : ∀ x, ‖a x‖ ≤ M)
    (hf : MemLp f 2 volume) :
    MemLp (fun x => a x * f x) 2 volume ∧ nrm (fun x => a x * f x) ≤ M * nrm f := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hm : AEStronglyMeasurable (fun x => a x * f x) volume :=
    ha.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb : ∀ᵐ x ∂(volume : Measure Plane), ‖a x * f x‖ ≤ M * ‖f x‖ :=
    Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  refine ⟨hf.of_le_mul hm hb, ?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hb 2
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at h'

/-- The words of length at most `n`. -/
@[expose] def words (n : ℕ) : Finset (List (Fin 2)) :=
  (Finset.range (n + 1)).biUnion fun m => Finset.univ.image fun J : Fin m → Fin 2 => List.ofFn J

/-- Membership in `words n`. -/
lemma mem_words {n : ℕ} {J : List (Fin 2)} : J ∈ words n ↔ J.length ≤ n := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨m, hm, K, rfl⟩
    simp; omega
  · intro h
    exact ⟨J.length, by omega, J.get, List.ofFn_get J⟩

/-- `words` is monotone. -/
lemma words_mono {m n : ℕ} (h : m ≤ n) : words m ⊆ words n := fun _ hJ =>
  mem_words.2 ((mem_words.1 hJ).trans h)

/-- The sum of the `L²` norms of the derivatives of order at most `n`. -/
@[expose] noncomputable def wsum (n : ℕ) (f : Plane → ℂ) : ℝ := ∑ J ∈ words n, nrm (iterD e J f)

/-- `wsum` is nonnegative. -/
lemma wsum_nonneg (n : ℕ) (f : Plane → ℂ) : 0 ≤ wsum n f :=
  Finset.sum_nonneg fun _ _ => nrm_nonneg _

/-- One derivative is bounded by the sum. -/
lemma nrm_iterD_le_wsum {n : ℕ} {J : List (Fin 2)} (h : J.length ≤ n) (f : Plane → ℂ) :
    nrm (iterD e J f) ≤ wsum n f :=
  Finset.single_le_sum (f := fun J => nrm (iterD e J f)) (fun _ _ => nrm_nonneg _)
    (mem_words.2 h)

/-- `‖f‖₂ ≤ ‖f‖_{H^n}`. -/
lemma nrm_le_wsum (n : ℕ) (f : Plane → ℂ) : nrm f ≤ wsum n f :=
  nrm_iterD_le_wsum (J := []) (Nat.zero_le n) f

/-- `wsum` is monotone in the order. -/
lemma wsum_mono {m n : ℕ} (h : m ≤ n) (f : Plane → ℂ) : wsum m f ≤ wsum n f :=
  Finset.sum_le_sum_of_subset_of_nonneg (words_mono h) fun _ _ _ => nrm_nonneg _

/-- `‖∂_I f‖_{H^m} ≤ ‖f‖_{H^{m+|I|}}`. -/
lemma wsum_iterD_le (m : ℕ) (I : List (Fin 2)) (f : Plane → ℂ) :
    wsum m (iterD e I f) ≤ wsum (m + I.length) f := by
  unfold wsum
  have hinj : Set.InjOn (fun J : List (Fin 2) => J ++ I) (words m) := fun a _ b _ h =>
    List.append_cancel_right h
  calc ∑ J ∈ words m, nrm (iterD e J (iterD e I f))
      = ∑ K ∈ (words m).image (fun J => J ++ I), nrm (iterD e K f) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun J _ => by rw [iterD_append]
    _ ≤ ∑ K ∈ words (m + I.length), nrm (iterD e K f) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => nrm_nonneg _
        intro K hK
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hK
        rw [mem_words] at hJ ⊢
        simpa using hJ

/-- `‖∂_j f‖_{H^m} ≤ ‖f‖_{H^{m+1}}`. -/
lemma wsum_pd_le (m : ℕ) (j : Fin 2) (f : Plane → ℂ) : wsum m (pd j f) ≤ wsum (m + 1) f :=
  wsum_iterD_le m [j] f

/-! ### Products with bounded coefficients -/

/-- `a` is smooth and its derivatives of order at most `n` are bounded by `M`. -/
structure CoefBound (n : ℕ) (M : ℝ) (a : Plane → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  bound : ∀ J : List (Fin 2), J.length ≤ n → ∀ x, ‖iterD e J a x‖ ≤ M

/-- The bound is nonnegative. -/
lemma CoefBound.nonneg {n : ℕ} {M : ℝ} {a : Plane → ℂ} (h : CoefBound n M a) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound [] (Nat.zero_le _) 0)

/-- Monotonicity in the order of the derivatives. -/
lemma CoefBound.mono {n m : ℕ} {M : ℝ} {a : Plane → ℂ} (h : CoefBound n M a) (hm : m ≤ n) :
    CoefBound m M a :=
  ⟨h.smooth, fun J hJ => h.bound J (hJ.trans hm)⟩

/-- Bounds for `∂_j a`. -/
lemma CoefBound.pd {n : ℕ} {M : ℝ} {a : Plane → ℂ} (h : CoefBound (n + 1) M a) (j : Fin 2) :
    CoefBound n M (pd j a) :=
  ⟨contDiff_pd h.smooth j, fun J hJ x => by
    rw [← iterD_snoc]; exact h.bound _ (by simpa using hJ) x⟩

/-- Leibniz bound `‖∂_J (a w)‖ ≤ 2^{|J|} M ∑_{|K| ≤ |J|} ‖∂_K w‖`. -/
lemma nrm_iterD_mul_le (J : List (Fin 2)) {M : ℝ} {a w : Plane → ℂ}
    (ha : CoefBound J.length M a) (hw : Hinf w) :
    MemLp (iterD e J fun x => a x * w x) 2 volume ∧
      nrm (iterD e J fun x => a x * w x) ≤ 2 ^ J.length * M * wsum J.length w := by
  induction J using List.reverseRecOn generalizing a w with
  | nil =>
    obtain ⟨h1, h2⟩ := nrm_mul_le (M := M) ha.smooth.continuous (ha.bound [] le_rfl) (hinf_memLp hw)
    refine ⟨h1, ?_⟩
    simp only [List.length_nil, pow_zero, one_mul]
    exact h2.trans (mul_le_mul_of_nonneg_left (nrm_le_wsum 0 w) ha.nonneg)
  | append_singleton J j ih =>
    have hlen : (J ++ [j]).length = J.length + 1 := by simp
    rw [hlen] at ha ⊢
    have h1 := ih (ha.pd j) hw
    have h2 := ih (ha.mono (Nat.le_succ _)) (hinf_pd hw j)
    have hs1 : ContDiff ℝ ∞ fun x => LinEvo.pd j a x * w x := (contDiff_pd ha.smooth j).mul hw.1
    have hs2 : ContDiff ℝ ∞ fun x => a x * LinEvo.pd j w x := ha.smooth.mul (contDiff_pd hw.1 j)
    have heq : iterD e (J ++ [j]) (fun x => a x * w x) = fun x =>
        iterD e J (fun x => LinEvo.pd j a x * w x) x +
          iterD e J (fun x => a x * LinEvo.pd j w x) x := by
      rw [iterD_snoc, pd_mul ha.smooth hw.1, iterD_fun_add hs1 hs2]
    rw [heq]
    refine ⟨h1.1.add h2.1, (nrm_add_le h1.1 h2.1).trans ?_⟩
    have hM := ha.nonneg
    have e1 : wsum J.length w ≤ wsum (J.length + 1) w := wsum_mono (Nat.le_succ _) w
    have e2 : wsum J.length (LinEvo.pd j w) ≤ wsum (J.length + 1) w := wsum_pd_le _ _ _
    calc _ ≤ 2 ^ J.length * M * wsum J.length w
          + 2 ^ J.length * M * wsum J.length (LinEvo.pd j w) := add_le_add h1.2 h2.2
      _ ≤ 2 ^ J.length * M * wsum (J.length + 1) w
          + 2 ^ J.length * M * wsum (J.length + 1) w := by gcongr
      _ = 2 ^ (J.length + 1) * M * wsum (J.length + 1) w := by ring

/-- `H^∞` is stable under multiplication by `C_b^∞` coefficients. -/
lemma hinf_coef_mul {a w : Plane → ℂ} (ha : ∀ n, ∃ M, CoefBound n M a) (hw : Hinf w) :
    Hinf fun x => a x * w x := by
  obtain ⟨_, h0⟩ := ha 0
  refine ⟨h0.smooth.mul hw.1, fun J => ?_⟩
  obtain ⟨M, hM⟩ := ha J.length
  exact (nrm_iterD_mul_le J hM hw).1

/-- Commutator bound: `‖∂_J (a w) - a ∂_J w‖` involves only derivatives of `w` of order `< |J|`. -/
lemma nrm_commutator_le (J : List (Fin 2)) {m : ℕ} (hm : J.length ≤ m + 1) {M : ℝ}
    {a w : Plane → ℂ} (ha : CoefBound (m + 1) M a) (hw : Hinf w) :
    nrm (fun x => iterD e J (fun x => a x * w x) x - a x * iterD e J w x)
      ≤ 2 ^ J.length * M * wsum m w := by
  have hM := ha.nonneg
  induction J using List.reverseRecOn generalizing m a w with
  | nil =>
    have h0 : (fun x => iterD e [] (fun x => a x * w x) x - a x * iterD e [] w x) = 0 := by
      funext x; simp [iterD]
    rw [h0]
    simp only [nrm, eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hM) (wsum_nonneg _ _)
  | append_singleton J j ih =>
    have hlen : (J ++ [j]).length = J.length + 1 := by simp
    rw [hlen] at hm ⊢
    have hJm : J.length ≤ m := by omega
    have h1 := nrm_iterD_mul_le J ((ha.pd j).mono hJm) hw
    -- the commutator of the lower order word with `∂_j w`
    have h3 : MemLp (fun x => iterD e J (fun x => a x * LinEvo.pd j w x) x
          - a x * iterD e J (LinEvo.pd j w) x) 2 volume ∧
        nrm (fun x => iterD e J (fun x => a x * LinEvo.pd j w x) x
          - a x * iterD e J (LinEvo.pd j w) x) ≤ 2 ^ J.length * M * wsum m w := by
      have hmem := (nrm_iterD_mul_le J (ha.mono (by omega : J.length ≤ m + 1))
        (hinf_pd hw j)).1
      have hmem' := (nrm_mul_le (M := M) ha.smooth.continuous (ha.bound [] (Nat.zero_le _))
        (hinf_memLp (hinf_iterD (hinf_pd hw j) J))).1
      refine ⟨hmem.sub hmem', ?_⟩
      cases m with
      | zero =>
        have hJ : J = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hJm)
        subst hJ
        have h0 : (fun x => iterD e [] (fun x => a x * LinEvo.pd j w x) x
            - a x * iterD e [] (LinEvo.pd j w) x) = 0 := by
          funext x; simp [iterD]
        rw [h0]
        simp only [nrm, eLpNorm_zero, ENNReal.toReal_zero]
        exact mul_nonneg (mul_nonneg (by positivity) hM) (wsum_nonneg _ _)
      | succ k =>
        have h5 := ih (m := k) (by omega) (ha.mono (Nat.le_succ _)) (hinf_pd hw j)
        exact h5.trans (mul_le_mul_of_nonneg_left (wsum_pd_le _ _ _)
          (mul_nonneg (by positivity) hM))
    have hs1 : ContDiff ℝ ∞ fun x => LinEvo.pd j a x * w x := (contDiff_pd ha.smooth j).mul hw.1
    have hs2 : ContDiff ℝ ∞ fun x => a x * LinEvo.pd j w x := ha.smooth.mul (contDiff_pd hw.1 j)
    have heq : (fun x => iterD e (J ++ [j]) (fun x => a x * w x) x
          - a x * iterD e (J ++ [j]) w x) = fun x =>
        iterD e J (fun x => LinEvo.pd j a x * w x) x +
          (iterD e J (fun x => a x * LinEvo.pd j w x) x - a x * iterD e J (LinEvo.pd j w) x) := by
      rw [iterD_snoc, iterD_snoc, pd_mul ha.smooth hw.1, iterD_fun_add hs1 hs2]
      funext x; ring
    rw [heq]
    refine (nrm_add_le h1.1 h3.1).trans ?_
    have e1 : wsum J.length w ≤ wsum m w := wsum_mono hJm w
    calc _ ≤ 2 ^ J.length * M * wsum J.length w + 2 ^ J.length * M * wsum m w :=
          add_le_add h1.2 h3.2
      _ ≤ 2 ^ J.length * M * wsum m w + 2 ^ J.length * M * wsum m w := by gcongr
      _ = 2 ^ (J.length + 1) * M * wsum m w := by ring

end Magnetic.LinEvo
