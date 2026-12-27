module

public import css_gwp.Picard.PathHelmholtz
public import css_gwp.Picard.Background
public import css_gwp.Configurations.ProductJet
public import css_gwp.Configurations.SmoothRep
import Mathlib.Analysis.Complex.OperatorNorm
import css_gwp.Magnetic.Covariant.IterD

/-!
# Cauchy sequences in `L²`, in `L^∞` and in `H^m` on the plane

Auxiliary file for Appendix C: the classes `L2C`, `SupC` and `HC m` of sequences of functions on
`ℝ²`, their closure under sums, products and derivatives, and the Sobolev embedding
`HC (m + 2) ⊂ SupC`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-- A Cauchy sequence in `L²(ℝ²)`. -/
structure L2C (F : ℕ → Plane → ℂ) : Prop where
  memLp : ∀ n, MemLp (F n) 2 volume
  cauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ p ≥ n₀,
    eLpNorm (fun x => F n x - F p x) 2 volume ≤ ε

/-- A bounded sequence of continuous functions which is Cauchy in the sup norm. -/
structure SupC (F : ℕ → Plane → ℂ) : Prop where
  cont : ∀ n, Continuous (F n)
  bdd : ∃ B : ℝ≥0, ∀ n x, ‖F n x‖ₑ ≤ B
  cauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ p ≥ n₀, ∀ x, ‖F n x - F p x‖ₑ ≤ ε

/-- A constant sequence of a bounded continuous function is in `SupC`. -/
theorem SupC.const {f : Plane → ℂ} (hf : Continuous f) {B : ℝ≥0} (hB : ∀ x, ‖f x‖ₑ ≤ B) :
    SupC fun _ => f :=
  ⟨fun _ => hf, ⟨B, fun _ => hB⟩, fun ε _ => ⟨0, fun n _ p _ x => by simp⟩⟩

/-- A constant sequence in `L²` is in `L2C`. -/
theorem L2C.const {f : Plane → ℂ} (hf : MemLp f 2 volume) : L2C fun _ => f :=
  ⟨fun _ => hf, fun ε _ => ⟨0, fun n _ p _ => by simp⟩⟩

/-- A Cauchy sequence in `L²` is bounded. -/
theorem L2C.bdd {F : ℕ → Plane → ℂ} (h : L2C F) : ∃ B : ℝ≥0, ∀ n, eLpNorm (F n) 2 volume ≤ B := by
  obtain ⟨n₀, hn₀⟩ := h.cauchy 1 one_pos
  set S : ℝ≥0∞ := ∑ n ∈ Finset.range (n₀ + 1), eLpNorm (F n) 2 volume with hS
  have hSfin : S ≠ ⊤ := ENNReal.sum_ne_top.2 fun n _ => (h.memLp n).eLpNorm_ne_top
  refine ⟨(S + 1).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal (by simp [hSfin])]
  have hle : ∀ k ≤ n₀, eLpNorm (F k) 2 volume ≤ S := fun k hk =>
    Finset.single_le_sum (f := fun n => eLpNorm (F n) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega))
  rcases le_or_gt n n₀ with hn | hn
  · exact (hle n hn).trans le_self_add
  · have h1 : F n = (fun x => F n x - F n₀ x) + F n₀ := by funext x; simp
    rw [h1]
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [add_comm S]
    exact add_le_add (by simpa using hn₀ n hn.le n₀ le_rfl) (hle n₀ le_rfl)

/-- Splitting `ε` against a constant. -/
theorem exists_pos_mul_le (B : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ B * δ ≤ ε := by
  refine ⟨ε / (B + 1), div_pos hε (by positivity), ?_⟩
  rw [mul_div_assoc']
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  rw [mul_comm ε]
  exact mul_le_mul_left le_self_add ε

/-- A criterion for `L2C`: the differences are bounded by combinations of two quantities which
are eventually small. -/
theorem L2C.of_bound {H : ℕ → Plane → ℂ} {P Q : ℕ → ℕ → ℝ≥0 → Prop} {B B' : ℝ≥0}
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hP : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ p ≥ n₀, P n p ε)
    (hQ : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ p ≥ n₀, Q n p ε)
    (hb : ∀ n p (δ δ' : ℝ≥0), P n p δ → Q n p δ' →
      eLpNorm (fun x => H n x - H p x) 2 volume ≤ (B * δ : ℝ≥0) + (B' * δ' : ℝ≥0)) : L2C H := by
  refine ⟨hH, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := exists_pos_mul_le B (half_pos hε)
  obtain ⟨δ', hδ', h2⟩ := exists_pos_mul_le B' (half_pos hε)
  obtain ⟨n₁, hn₁⟩ := hP δ hδ
  obtain ⟨n₂, hn₂⟩ := hQ δ' hδ'
  refine ⟨max n₁ n₂, fun n hn p hp => (hb n p δ δ'
    (hn₁ n (le_of_max_le_left hn) p (le_of_max_le_left hp))
    (hn₂ n (le_of_max_le_right hn) p (le_of_max_le_right hp))).trans ?_⟩
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_halves ε]
  exact add_le_add h1 h2

/-- Sums of Cauchy sequences. -/
theorem L2C.add {F G : ℕ → Plane → ℂ} (hF : L2C F) (hG : L2C G) :
    L2C fun n x => F n x + G n x := by
  refine L2C.of_bound (B := 1) (B' := 1) (fun n => (hF.memLp n).add (hG.memLp n)) hF.cauchy
    hG.cauchy fun n p δ δ' h1 h2 => ?_
  have h : (fun x => F n x + G n x - (F p x + G p x)) =
      (fun x => F n x - F p x) + fun x => G n x - G p x := by
    funext x; simp only [Pi.add_apply]; ring
  rw [h, one_mul, one_mul]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add h1 h2)

/-- Images of Cauchy sequences under a continuous linear map. -/
theorem L2C.clm {F : ℕ → Plane → ℂ} (hF : L2C F) (L : ℂ →L[ℝ] ℂ) : L2C fun n x => L (F n x) := by
  refine L2C.of_bound (B := ‖L‖₊) (B' := 0) (fun n => L.comp_memLp' (hF.memLp n)) hF.cauchy
    hF.cauchy fun n p δ _ h1 _ => ?_
  have h : (fun x => L (F n x) - L (F p x)) = fun x => L (F n x - F p x) := by
    funext x; rw [map_sub]
  rw [h, zero_mul, ENNReal.coe_zero, add_zero, ENNReal.coe_mul]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
    (L.continuous.comp_aestronglyMeasurable
      ((hF.memLp n).aestronglyMeasurable.sub (hF.memLp p).aestronglyMeasurable))
    (Eventually.of_forall fun x => ?_) 2 |>.trans (mul_le_mul_right h1 _)
  exact L.le_opENorm _

/-- `‖f g‖₂ ≤ B ‖g‖₂` if `|f| ≤ B`. -/
theorem eLpNorm_mul_le_of_bound {f g : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {B : ℝ≥0} (hB : ∀ x, ‖f x‖ₑ ≤ B) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ B * eLpNorm g 2 volume := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (hf.mul hg) (Eventually.of_forall fun x => ?_) 2
  change ‖f x * g x‖ₑ ≤ _
  rw [eNorm_mul]
  exact mul_le_mul_left (hB x) _

/-- The product of a sequence in `SupC` and a sequence in `L2C` is in `L2C`. -/
theorem SupC.mul_l2c {F G : ℕ → Plane → ℂ} (hF : SupC F) (hG : L2C G) :
    L2C fun n x => F n x * G n x := by
  obtain ⟨BF, hBF⟩ := hF.bdd
  obtain ⟨BG, hBG⟩ := hG.bdd
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n => (hF.cont n).aestronglyMeasurable
  have hmem : ∀ n, MemLp (fun x => F n x * G n x) 2 volume := fun n => by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    exact (eLpNorm_mul_le_of_bound (hFm n) (hG.memLp n).aestronglyMeasurable (hBF n)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (hG.memLp n).eLpNorm_lt_top)
  refine L2C.of_bound (B := BG) (B' := BF) hmem hF.cauchy hG.cauchy fun n p δ δ' h1 h2 => ?_
  have h : (fun x => F n x * G n x - F p x * G p x) =
      (fun x => (F n x - F p x) * G n x) + fun x => F p x * (G n x - G p x) := by
    funext x; simp only [Pi.add_apply]; ring
  rw [h, ENNReal.coe_mul, ENNReal.coe_mul]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · rw [mul_comm (BG : ℝ≥0∞)]
    exact (eLpNorm_mul_le_of_bound ((hFm n).sub (hFm p)) (hG.memLp n).aestronglyMeasurable h1).trans
      (mul_le_mul_right (hBG n) _)
  · exact (eLpNorm_mul_le_of_bound (hFm p)
      ((hG.memLp n).aestronglyMeasurable.sub (hG.memLp p).aestronglyMeasurable) (hBF p)).trans
      (mul_le_mul_right h2 _)

/-! ### `H^m` -/

/-- A sequence of smooth functions which is Cauchy in `H^m(ℝ²)`. -/
structure HC (m : ℕ) (f : ℕ → Plane → ℂ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (f n)
  l2c : ∀ J : List (Fin 2), J.length ≤ m → L2C fun n => iterD e J (f n)

theorem HC.mono {m m' : ℕ} {f : ℕ → Plane → ℂ} (h : HC m f) (hm : m' ≤ m) : HC m' f :=
  ⟨h.smooth, fun J hJ => h.l2c J (hJ.trans hm)⟩

/-- Sums. -/
theorem HC.add {m : ℕ} {f g : ℕ → Plane → ℂ} (hf : HC m f) (hg : HC m g) :
    HC m fun n x => f n x + g n x := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), fun J hJ => ?_⟩
  simp only [fun n => iterD_fun_add (d := e) (hf.smooth n) (hg.smooth n) J]
  exact (hf.l2c J hJ).add (hg.l2c J hJ)

/-- Images under a continuous real linear map. -/
theorem HC.clm {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC m f) (L : ℂ →L[ℝ] ℂ) :
    HC m fun n x => L (f n x) := by
  refine ⟨fun n => L.contDiff.comp (hf.smooth n), fun J hJ => ?_⟩
  simp only [fun n => iterD_clm_comp e L (hf.smooth n) J]
  exact (hf.l2c J hJ).clm L

/-- Multiples. -/
theorem HC.const_mul {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC m f) (c : ℂ) :
    HC m fun n x => c * f n x :=
  hf.clm (ContinuousLinearMap.mul ℝ ℂ c)

/-- Negatives. -/
theorem HC.neg {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC m f) : HC m fun n x => -f n x := by
  simpa using hf.const_mul (-1)

/-- Differences. -/
theorem HC.sub {m : ℕ} {f g : ℕ → Plane → ℂ} (hf : HC m f) (hg : HC m g) :
    HC m fun n x => f n x - g n x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Derivatives. -/
theorem HC.deriv {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC (m + 1) f) (j : Fin 2) :
    HC m fun n x => fderiv ℝ (f n) x (e j) := by
  refine ⟨fun n => ((hf.smooth n).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    fun J hJ => ?_⟩
  simp only [fun n => (iterD_concat (f n) J j).symm]
  exact hf.l2c _ (by simpa using hJ)

/-- The Sobolev embedding `H² ⊂ L^∞`. -/
theorem exists_sup_le : ∃ C : ℝ≥0, ∀ (g : Plane → ℂ) (B : ℝ≥0), ContDiff ℝ ∞ g →
    (∀ K : List (Fin 2), K.length ≤ 2 → eLpNorm (iterD e K g) 2 volume ≤ B) →
    ∀ x, ‖g x‖ₑ ≤ C * B := by
  obtain ⟨C, hC⟩ := norm_le_hNorm_two
  refine ⟨14 * C, fun g B hg hB x => ?_⟩
  have key : ∀ L : ℂ →L[ℝ] ℝ, ‖L‖₊ ≤ 1 → ‖L (g x)‖ₑ ≤ (C * (7 * B) : ℝ≥0) := by
    intro L hL
    have hs : ContDiff ℝ ∞ fun y => L (g y) := L.contDiff.comp hg
    have hw : ∀ K : List (Fin 2), K.length ≤ 2 →
        eLpNorm (iterD e K fun y => L (g y)) 2 volume ≤ B := by
      intro K hK
      rw [iterD_clm_comp e L hg K]
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := 1)
        (L.continuous.comp_aestronglyMeasurable
          (contDiff_iterD hg K).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_) 2).trans
        (by rw [ENNReal.coe_one, one_mul]; exact hB K hK)
      exact (L.le_opENorm _).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hL) _)
    have h2 : hNorm 2 (fun y => L (g y)) ≤ (7 * B : ℝ≥0) := by
      have h3 : ∀ n ≤ 2, gradNorm n 2 (fun y => L (g y)) ≤ (2 ^ n : ℕ) * (B : ℝ≥0∞) := by
        intro n hn
        refine (Finset.sum_le_card_nsmul _ _ (B : ℝ≥0∞) fun J _ =>
          hw _ (by simpa using hn)).trans_eq ?_
        simp
      rw [hNorm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      refine (add_le_add (add_le_add (h3 0 (by omega)) (h3 1 (by omega)))
        (h3 2 le_rfl)).trans_eq ?_
      push_cast
      ring
    refine (hC _ hs (h2.trans_lt ENNReal.coe_lt_top) x).trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul_right h2 _
  have h1 := key Complex.reCLM Complex.reCLM_nnNorm.le
  have h2 := key Complex.imCLM Complex.imCLM_nnNorm.le
  have h3 : ‖g x‖ₑ ≤ ‖Complex.reCLM (g x)‖ₑ + ‖Complex.imCLM (g x)‖ₑ := by
    have := Complex.norm_le_abs_re_add_abs_im (g x)
    simp only [← ofReal_norm, Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal this
  refine h3.trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.coe_add, ← ENNReal.coe_mul]
  congr 1
  ring

/-- A sequence in `H^m` has bounded uniformly convergent derivatives of order `≤ m - 2`. -/
theorem HC.supC {m : ℕ} {f : ℕ → Plane → ℂ} (hf : HC m f) (J : List (Fin 2))
    (hJ : J.length + 2 ≤ m) : SupC fun n => iterD e J (f n) := by
  obtain ⟨C, hC⟩ := exists_sup_le
  have hs : ∀ n, ContDiff ℝ ∞ (iterD e J (f n)) := fun n => contDiff_iterD (hf.smooth n) J
  have hlen : ∀ K : List (Fin 2), K.length ≤ 2 → (K ++ J).length ≤ m := fun K hK => by
    rw [List.length_append]; omega
  have hbdd : ∀ K : List (Fin 2), ∃ B : ℝ≥0, K.length ≤ 2 → ∀ n,
      eLpNorm (iterD e (K ++ J) (f n)) 2 volume ≤ B := fun K => by
    by_cases hK : K.length ≤ 2
    · obtain ⟨B, hB⟩ := (hf.l2c _ (hlen K hK)).bdd
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hK⟩
  choose B hB using hbdd
  set W : Finset (List (Fin 2)) := (Finset.range 3).biUnion fun n =>
    (Finset.univ : Finset (Fin n → Fin 2)).image List.ofFn with hW
  have hmem : ∀ K : List (Fin 2), K.length ≤ 2 → K ∈ W := fun K hK => by
    refine Finset.mem_biUnion.2 ⟨K.length, Finset.mem_range.2 (by omega), ?_⟩
    exact Finset.mem_image.2 ⟨K.get, Finset.mem_univ _, List.ofFn_get K⟩
  have hlenW : ∀ K ∈ W, K.length ≤ 2 := fun K hK => by
    obtain ⟨n, hn, hK⟩ := Finset.mem_biUnion.1 hK
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hK
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  refine ⟨fun n => (hs n).continuous, ⟨C * ∑ K ∈ W, B K, fun n x => ?_⟩,
    fun ε hε => ?_⟩
  · rw [ENNReal.coe_mul]
    refine hC _ _ (hs n) (fun K hK => ?_) x
    rw [← iterD_append]
    refine (hB K hK n).trans (ENNReal.coe_le_coe.2 ?_)
    exact Finset.single_le_sum (fun _ _ => zero_le) (hmem K hK)
  · obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_le C hε
    have hev : ∀ᶠ q : ℕ × ℕ in atTop, ∀ K ∈ W,
        eLpNorm (fun x => iterD e (K ++ J) (f q.1) x - iterD e (K ++ J) (f q.2) x) 2 volume
          ≤ δ := by
      refine (Finset.eventually_all _).2 fun K hK => ?_
      obtain ⟨n₀, hn₀⟩ := (hf.l2c _ (hlen K (hlenW K hK))).cauchy δ hδ
      exact eventually_atTop.2 ⟨(n₀, n₀), fun q hq => hn₀ _ hq.1 _ hq.2⟩
    obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 hev
    refine ⟨max q₀.1 q₀.2, fun n hn p hp x => ?_⟩
    have h := hC (fun y => iterD e J (f n) y - iterD e J (f p) y) δ ((hs n).sub (hs p))
      (fun K hK => by
        have h1 : (fun y => iterD e J (f n) y - iterD e J (f p) y) =
            fun y => iterD e J (f n) y + (-1 : ℝ) • iterD e J (f p) y := by
          funext y; rw [neg_one_smul, sub_eq_add_neg]
        have h2 : iterD e K (fun y => iterD e J (f n) y - iterD e J (f p) y) =
            fun y => iterD e (K ++ J) (f n) y - iterD e (K ++ J) (f p) y := by
          rw [h1, iterD_fun_add (hs n) ((hs p).const_smul (-1 : ℝ))]
          funext y
          rw [iterD_append, iterD_append]
          have := congrFun (iterD_clm_comp e ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ) (hs p) K) y
          simp only [smul_apply, ContinuousLinearMap.id_apply] at this
          rw [this, neg_one_smul, sub_eq_add_neg]
        rw [h2]
        exact hq₀ (n, p) ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hp⟩ K
          (hmem K hK)) x
    refine h.trans ?_
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 hδε

/-! ### Products -/

/-- Leibniz' formula for a product of smooth functions. -/
theorem iterD_mul {f g : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (J : List (Fin 2)) : iterD e J (fun x => f x * g x) =
      fun x => ((jetSplits J).map fun p => iterD e p.1 f x * iterD e p.2 g x).sum := by
  induction J with
  | nil => funext x; simp [jetSplits, iterD]
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J fun x => f x * g x) x (e j) = _
    rw [ih]
    have hd : ∀ {h : Plane → ℂ}, ContDiff ℝ ∞ h → ∀ K, DifferentiableAt ℝ (iterD e K h) x :=
      fun hh K => (contDiff_iterD hh K).differentiable (by simp) x
    have key : ∀ l : List (List (Fin 2) × List (Fin 2)),
        HasFDerivAt (fun y => (l.map fun p => iterD e p.1 f y * iterD e p.2 g y).sum)
          (l.map fun p => iterD e p.1 f x • fderiv ℝ (iterD e p.2 g) x +
            iterD e p.2 g x • fderiv ℝ (iterD e p.1 f) x).sum x := by
      intro l
      induction l with
      | nil => exact hasFDerivAt_const _ _
      | cons p l ihl =>
        simp only [List.map_cons, List.sum_cons]
        exact ((hd hf p.1).hasFDerivAt.mul (hd hg p.2).hasFDerivAt).add ihl
    rw [(key _).fderiv]
    simp only [jetSplits]
    induction jetSplits J with
    | nil => simp
    | cons p l ihl =>
      simp only [List.map_cons, List.sum_cons, add_apply, List.flatMap_cons, List.map_append,
        List.map_nil, List.sum_append, List.sum_nil, ihl, add_zero,
        smul_apply, smul_eq_mul]
      change _ = iterD e (j :: p.1) f x * iterD e p.2 g x +
        iterD e p.1 f x * iterD e (j :: p.2) g x + _
      simp only [iterD_cons]
      ring

/-- A finite sum over a list of Cauchy sequences. -/
theorem L2C.listSum {α : Type*} (F : α → ℕ → Plane → ℂ) (l : List α) (h : ∀ a ∈ l, L2C (F a)) :
    L2C fun n x => (l.map fun a => F a n x).sum := by
  induction l with
  | nil => exact L2C.const MemLp.zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

/-- Products, if in every term of Leibniz' formula one factor is bounded. -/
theorem HC.mul_of {m : ℕ} {f g : ℕ → Plane → ℂ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (h : ∀ p q : List (Fin 2), p.length + q.length ≤ m →
      (SupC (fun n => iterD e p (f n)) ∧ L2C fun n => iterD e q (g n)) ∨
        (L2C (fun n => iterD e p (f n)) ∧ SupC fun n => iterD e q (g n))) :
    HC m fun n x => f n x * g n x := by
  refine ⟨fun n => (hf n).mul (hg n), fun J hJ => ?_⟩
  simp only [fun n => iterD_mul (hf n) (hg n) J]
  refine L2C.listSum (fun (p : List (Fin 2) × List (Fin 2)) n x =>
    iterD e p.1 (f n) x * iterD e p.2 (g n) x) _ fun p hp => ?_
  rcases h p.1 p.2 (by rw [length_of_mem_jetSplits p hp]; exact hJ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1.mul_l2c h2
  · simp only [mul_comm (iterD e p.1 (f _) _)]
    exact h2.mul_l2c h1

/-- `H^N × H^m ⊂ H^m` for `m ≤ N`, `N ≥ 3`. -/
theorem HC.mul {N m : ℕ} {f g : ℕ → Plane → ℂ} (hf : HC N f) (hg : HC m g) (hN : 3 ≤ N)
    (hm : m ≤ N) : HC m fun n x => f n x * g n x := by
  refine HC.mul_of hf.smooth hg.smooth fun p q hpq => ?_
  rcases le_or_gt (p.length + 2) N with hp | hp
  · exact Or.inl ⟨hf.supC p hp, hg.l2c q (by omega)⟩
  · exact Or.inr ⟨hf.l2c p (by omega), hg.supC q (by omega)⟩

/-- Multiplication by a function which is bounded with all its derivatives. -/
theorem HC.bdd_mul {m : ℕ} {c : Plane → ℂ} {g : ℕ → Plane → ℂ} (hc : ContDiff ℝ ∞ c)
    (hcb : ∀ p : List (Fin 2), ∃ B : ℝ≥0, ∀ x, ‖iterD e p c x‖ₑ ≤ B) (hg : HC m g) :
    HC m fun n x => c x * g n x := by
  refine HC.mul_of (f := fun _ => c) (fun _ => hc) hg.smooth fun p q hpq => Or.inl ?_
  obtain ⟨B, hB⟩ := hcb p
  exact ⟨SupC.const (contDiff_iterD hc p).continuous hB, hg.l2c q (by omega)⟩

end Magnetic.FiniteOrder
