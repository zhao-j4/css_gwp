module

public import css_gwp.Strichartz.Defs
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.CovariantIdentities
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The commutator of the paradifferential operator with covariant derivatives

Section 8 of the paper, Lemma 8.2, (8.4). For a word `J` of length `n + 1`, the commutator
`[i𝐃_t + 𝐃^j𝐃_j, 𝐃_J] u` is a linear combination, with coefficients depending only on `J`, of
`∂_K F_{tj} 𝐃_L u` with `|K| + |L| = n` and `∂_K F₁₂ 𝐃_L u` with `|K| + |L| = n + 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace Magnetic

namespace ParaComm

/-- A smooth connection and a smooth scalar field on the slab, with a point of it. -/
private structure Dom where
  T : ℝ
  A : HConn
  u : HPlane → ℂ
  z : HPlane
  hA : ContDiffOn ℝ ∞ A (slab T)
  hu : ContDiffOn ℝ ∞ u (slab T)
  hz : z ∈ slab T

/-- The labels of the terms: `∂_K F_{tj} 𝐃_L u` and `∂_K F₁₂ 𝐃_L u`. -/
private abbrev Gen := (List (Fin 2) × List (Fin 2) × Fin 2) ⊕ (List (Fin 2) × List (Fin 2))

/-- The term with label `g`, as a function on space-time. -/
private def term (A : HConn) (u : HPlane → ℂ) : Gen → HPlane → ℂ
  | .inl (K, L, j), z =>
      iterD ex K (fun w => (curv A es (ex j) w : ℂ)) z * iterCovD A ex L u z
  | .inr (K, L), z =>
      iterD ex K (fun w => (curv A (ex 0) (ex 1) w : ℂ)) z * iterCovD A ex L u z

/-- The term with label `g`, as a function of the data. -/
private def val (g : Gen) (p : Dom) : ℂ := term p.A p.u g p.z

/-- The words of length `m`. -/
private def words (m : ℕ) : Finset (List (Fin 2)) :=
  Finset.univ.image (List.ofFn : (Fin m → Fin 2) → List (Fin 2))

private theorem mem_words {m : ℕ} {K : List (Fin 2)} : K ∈ words m ↔ K.length = m := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.2 ⟨K.get, Finset.mem_univ _, List.ofFn_get K⟩

/-- The pairs of words of total length `n`. -/
private def pairs (n : ℕ) : Finset (List (Fin 2) × List (Fin 2)) :=
  (Finset.antidiagonal n).biUnion fun m => words m.1 ×ˢ words m.2

private theorem mem_pairs {n : ℕ} {K L : List (Fin 2)} :
    (K, L) ∈ pairs n ↔ K.length + L.length = n := by
  simp only [pairs, Finset.mem_biUnion, Finset.mem_product, mem_words,
    Finset.mem_antidiagonal]
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    omega
  · intro h
    exact ⟨(K.length, L.length), h, rfl, rfl⟩

private theorem sum_pairs (n : ℕ) (f : List (Fin 2) → List (Fin 2) → ℂ) :
    ∑ p ∈ pairs n, f p.1 p.2 =
      ∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
        f (List.ofFn K) (List.ofFn L) := by
  unfold pairs
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_product]
    unfold words
    rw [Finset.sum_image (List.ofFn_injective.injOn)]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.sum_image (List.ofFn_injective.injOn)]
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun p ha hb => hab ?_
    rw [Finset.mem_product, mem_words, mem_words] at ha hb
    exact Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)

/-- The labels at level `n`. -/
private def level (n : ℕ) : Finset Gen :=
  ((pairs n ×ˢ Finset.univ).image fun p => (p.1.1, p.1.2, p.2)).disjSum (pairs (n + 1))

private theorem inl_mem_level {n : ℕ} {K L : List (Fin 2)} {j : Fin 2}
    (h : K.length + L.length = n) : (Sum.inl (K, L, j) : Gen) ∈ level n := by
  refine Finset.inl_mem_disjSum.2 (Finset.mem_image.2 ⟨((K, L), j), ?_, rfl⟩)
  exact Finset.mem_product.2 ⟨mem_pairs.2 h, Finset.mem_univ j⟩

private theorem inr_mem_level {n : ℕ} {K L : List (Fin 2)}
    (h : K.length + L.length = n + 1) : (Sum.inr (K, L) : Gen) ∈ level n :=
  Finset.inr_mem_disjSum.2 (mem_pairs.2 h)

/-- The linear combinations of the terms of level `n`. -/
private def Comb (n : ℕ) : Submodule ℂ (Dom → ℂ) := Submodule.span ℂ (val '' (level n : Set Gen))

private theorem val_mem {n : ℕ} {g : Gen} (h : g ∈ level n) : val g ∈ Comb n :=
  Submodule.subset_span ⟨g, h, rfl⟩

/-- `ε_{kj}`, so that `F_{kj} = ε_{kj} F₁₂`. -/
private def sg (k j : Fin 2) : ℂ := if k = j then 0 else if k = 0 then 1 else -1

private theorem curv_ex (A : HConn) (k j : Fin 2) (w : HPlane) :
    (curv A (ex k) (ex j) w : ℂ) = sg k j * (curv A (ex 0) (ex 1) w : ℂ) := by
  fin_cases k <;> fin_cases j <;> simp [sg, curv_self, curv_antisymm A (ex 1) (ex 0)]

/-- The commutator `[i𝐃_t + 𝐃^j𝐃_j, 𝐃_J] u`. -/
private def pcomm (J : List (Fin 2)) (p : Dom) : ℂ :=
  paraOp p.A (iterCovD p.A ex J p.u) p.z - iterCovD p.A ex J (paraOp p.A p.u) p.z

private theorem isOpen_slab' (T : ℝ) : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ

private theorem smooth_paraOp {T : ℝ} {A : HConn} {u : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hu : ContDiffOn ℝ ∞ u (slab T)) :
    ContDiffOn ℝ ∞ (paraOp A u) (slab T) :=
  (contDiffOn_const.mul (contDiffOn_covD (isOpen_slab' T) hA hu es)).add
    (ContDiffOn.sum fun j _ => contDiffOn_covD (isOpen_slab' T) hA
      (contDiffOn_covD (isOpen_slab' T) hA hu (ex j)) (ex j))

/-- `[i𝐃_t + 𝐃^j𝐃_j, 𝐃_k] w = F_{tk} w + 2i ∑_j F_{kj} 𝐃_j w + i ∑_j ∂_j F_{kj} w`. -/
private theorem one_step {T : ℝ} {A : HConn} {w : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab T))
    (hw : ContDiffOn ℝ ∞ w (slab T)) {z : HPlane} (hz : z ∈ slab T) (k : Fin 2) :
    paraOp A (covD A (ex k) w) z - covD A (ex k) (paraOp A w) z =
      (curv A es (ex k) z : ℂ) * w z
        + 2 * Complex.I * ∑ j, (curv A (ex k) (ex j) z : ℂ) * covD A (ex j) w z
        + Complex.I * ∑ j, ((fderiv ℝ (curv A (ex k) (ex j)) z (ex j) : ℝ) : ℂ) * w z := by
  have hn := (isOpen_slab' T).mem_nhds hz
  have hAz : ContDiffAt ℝ 2 A z := (hA.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top)
  have hwz : ContDiffAt ℝ 3 w z := (hw.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top)
  have hA1 : DifferentiableAt ℝ A z := hAz.differentiableAt (by norm_num)
  have h1 := covD_commutator hA1 (hwz.of_le (by norm_num)) es (ex k)
  have h2 := covLap_commutator hAz hwz ex (ex k)
  have d1 : DifferentiableAt ℝ (covD A es w) z :=
    ((contDiffOn_covD (isOpen_slab' T) hA hw es).contDiffAt hn).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (covLap A ex w) z :=
    (((ContDiffOn.sum fun j _ => contDiffOn_covD (isOpen_slab' T) hA
      (contDiffOn_covD (isOpen_slab' T) hA hw (ex j)) (ex j) :
        ContDiffOn ℝ ∞ (fun y => ∑ j, covD A (ex j) (covD A (ex j) w) y) (slab T))).contDiffAt
      hn).differentiableAt (by simp)
  have h3 : covD A (ex k) (paraOp A w) z =
      Complex.I * covD A (ex k) (covD A es w) z + covD A (ex k) (covLap A ex w) z := by
    change covD A (ex k) (fun y => Complex.I * covD A es w y + covLap A ex w y) z = _
    rw [covD_add (d1.const_mul Complex.I) d2, covD_const_mul _ d1]
  rw [h3, paraOp, Complex.ofReal_sum, ← Finset.sum_mul] at *
  have h4 : (curv A es (ex k) z : ℂ) * w z =
      Complex.I * (-Complex.I * (curv A es (ex k) z : ℂ) * w z) := by
    linear_combination ((curv A es (ex k) z : ℂ) * w z) * Complex.I_mul_I
  rw [h4]
  linear_combination Complex.I * h1 - h2

private theorem fderiv_curv_ex {T : ℝ} {A : HConn} (hA : ContDiffOn ℝ ∞ A (slab T)) {z : HPlane}
    (hz : z ∈ slab T) (k j : Fin 2) :
    ((fderiv ℝ (curv A (ex k) (ex j)) z (ex j) : ℝ) : ℂ) =
      sg k j * iterD ex [j] (fun w => (curv A (ex 0) (ex 1) w : ℂ)) z := by
  have hn := (isOpen_slab' T).mem_nhds hz
  have hd : ∀ a b : HPlane, DifferentiableAt ℝ (curv A a b) z := fun a b =>
    ((contDiffOn_curv (isOpen_slab' T) hA a b).contDiffAt hn).differentiableAt (by simp)
  rw [← fderiv_ofReal (hd _ _), funext (curv_ex A k j),
    fderiv_const_mul (differentiableAt_ofReal (hd _ _))]
  rfl

/-- The one-step commutator applied to `𝐃_J u` is of level `|J|`. -/
private theorem step_mem (J : List (Fin 2)) (k : Fin 2) :
    (fun p : Dom => paraOp p.A (covD p.A (ex k) (iterCovD p.A ex J p.u)) p.z
      - covD p.A (ex k) (paraOp p.A (iterCovD p.A ex J p.u)) p.z) ∈ Comb J.length := by
  have e : (fun p : Dom => paraOp p.A (covD p.A (ex k) (iterCovD p.A ex J p.u)) p.z
      - covD p.A (ex k) (paraOp p.A (iterCovD p.A ex J p.u)) p.z) =
      val (.inl ([], J, k)) + (∑ j, (2 * Complex.I * sg k j) • val (.inr ([], j :: J)))
        + ∑ j, (Complex.I * sg k j) • val (.inr ([j], J)) := by
    funext p
    rw [one_step p.hA (contDiffOn_iterCovD (isOpen_slab' p.T) p.hA p.hu ex J) p.hz k]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) ?_
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [curv_ex]
      simp only [val, term, iterD, iterCovD]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_curv_ex p.hA p.hz]
      simp only [val, term]
      ring
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ (val_mem (inl_mem_level (by simp))) ?_) ?_
  · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (val_mem (inr_mem_level ?_))
    simp
  · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (val_mem (inr_mem_level ?_))
    simp [add_comm]

/-- The effect of `∂_k` on the labels. -/
private def left (k : Fin 2) : Gen → Gen
  | .inl (K, L, j) => .inl (k :: K, L, j)
  | .inr (K, L) => .inr (k :: K, L)

/-- The effect of `𝐃_k` on the labels. -/
private def right (k : Fin 2) : Gen → Gen
  | .inl (K, L, j) => .inl (K, k :: L, j)
  | .inr (K, L) => .inr (K, k :: L)

private theorem mem_level_shift {n : ℕ} {g : Gen} (hg : g ∈ level n) (k : Fin 2) :
    left k g ∈ level (n + 1) ∧ right k g ∈ level (n + 1) := by
  rcases Finset.mem_disjSum.1 hg with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨⟨⟨K, L⟩, j⟩, h, rfl⟩ := Finset.mem_image.1 ha
    have h' := mem_pairs.1 (Finset.mem_product.1 h).1
    refine ⟨inl_mem_level ?_, inl_mem_level ?_⟩ <;> simp only [List.length_cons] <;> omega
  · have h' := mem_pairs.1 hb
    refine ⟨inr_mem_level ?_, inr_mem_level ?_⟩ <;> simp only [List.length_cons] <;> omega

private theorem smooth_term {T : ℝ} {A : HConn} {u : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hu : ContDiffOn ℝ ∞ u (slab T)) (g : Gen) :
    ContDiffOn ℝ ∞ (term A u g) (slab T) := by
  have hc : ∀ (a b : HPlane) (K : List (Fin 2)),
      ContDiffOn ℝ ∞ (iterD ex K (fun w => (curv A a b w : ℂ))) (slab T) := fun a b K =>
    contDiffOn_iterD (isOpen_slab' T)
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_curv (isOpen_slab' T) hA a b)) ex K
  rcases g with ⟨K, L, j⟩ | ⟨K, L⟩
  · exact (hc _ _ K).mul (contDiffOn_iterCovD (isOpen_slab' T) hA hu ex L)
  · exact (hc _ _ K).mul (contDiffOn_iterCovD (isOpen_slab' T) hA hu ex L)

private theorem covD_term {T : ℝ} {A : HConn} {u : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hu : ContDiffOn ℝ ∞ u (slab T)) {z : HPlane}
    (hz : z ∈ slab T) (k : Fin 2) (g : Gen) :
    covD A (ex k) (term A u g) z = term A u (left k g) z + term A u (right k g) z := by
  have hn := (isOpen_slab' T).mem_nhds hz
  have hc : ∀ (a b : HPlane) (K : List (Fin 2)),
      DifferentiableAt ℝ (iterD ex K (fun w => (curv A a b w : ℂ))) z := fun a b K =>
    ((contDiffOn_iterD (isOpen_slab' T) (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_curv (isOpen_slab' T) hA a b)) ex K).contDiffAt hn).differentiableAt (by simp)
  have hD : ∀ L, DifferentiableAt ℝ (iterCovD A ex L u) z := fun L =>
    ((contDiffOn_iterCovD (isOpen_slab' T) hA hu ex L).contDiffAt hn).differentiableAt (by simp)
  rcases g with ⟨K, L, j⟩ | ⟨K, L⟩
  · exact covD_mul (hc _ _ K) (hD L) (ex k)
  · exact covD_mul (hc _ _ K) (hD L) (ex k)

private theorem comm_mem (n : ℕ) : ∀ J : List (Fin 2), J.length = n + 1 → pcomm J ∈ Comb n := by
  induction n with
  | zero =>
    intro J hJ
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 hJ
    exact step_mem [] k
  | succ n ih =>
    intro J hJ
    match J, hJ with
    | k :: J, hJ =>
      have hJ' : J.length = n + 1 := by simpa using hJ
      obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 (ih J hJ')
      have e : pcomm (k :: J) =
          (fun p : Dom => paraOp p.A (covD p.A (ex k) (iterCovD p.A ex J p.u)) p.z
            - covD p.A (ex k) (paraOp p.A (iterCovD p.A ex J p.u)) p.z)
          + ∑ g ∈ level n, c g • (val (left k g) + val (right k g)) := by
        funext p
        have hΩ := isOpen_slab' p.T
        have hn := hΩ.mem_nhds p.hz
        have hv := contDiffOn_iterCovD hΩ p.hA p.hu ex J
        have hP := smooth_paraOp p.hA hv
        have hQ := contDiffOn_iterCovD hΩ p.hA (smooth_paraOp p.hA p.hu) ex J
        have hEq : EqOn (fun y => paraOp p.A (iterCovD p.A ex J p.u) y
            - iterCovD p.A ex J (paraOp p.A p.u) y)
            (fun y => ∑ g ∈ level n, c g * term p.A p.u g y) (slab p.T) := by
          intro y hy
          have := congrFun hc ⟨p.T, p.A, p.u, y, p.hA, p.hu, hy⟩
          rw [Finset.sum_apply] at this
          exact this.symm
        have h1 := covD_congr_of_eventuallyEq (hEq.eventuallyEq_of_mem hn) p.A (ex k)
        have d1 := (hP.contDiffAt hn).differentiableAt (by simp)
        have d2 := (hQ.contDiffAt hn).differentiableAt (by simp)
        have dt : ∀ g, DifferentiableAt ℝ (term p.A p.u g) p.z := fun g =>
          ((smooth_term p.hA p.hu g).contDiffAt hn).differentiableAt (by simp)
        rw [covD_sub d1 d2, covD_sum _ (fun g _ => (dt g).const_mul (c g))] at h1
        have h2 : ∀ g : Gen, covD p.A (ex k) (fun y => c g * term p.A p.u g y) p.z =
            c g * (val (left k g) p + val (right k g) p) := fun g => by
          rw [covD_const_mul _ (dt g), covD_term p.hA p.hu p.hz]
          rfl
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← h2, ← h1]
        unfold pcomm
        simp only [iterCovD]
        ring
      rw [e]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_)
      · rw [← hJ']
        exact step_mem J k
      · exact Submodule.add_mem _ (val_mem (mem_level_shift hg k).1)
          (val_mem (mem_level_shift hg k).2)

end ParaComm

open ParaComm in
/-- **Lemma 8.2, (8.4)** (`eq:low-high-commutator`): for a word `J` of length `n + 1`,
`[i𝐃_t + 𝐃^j𝐃_j, 𝐃_J] u` is a linear combination of the terms `∂_K F_{tj} 𝐃_L u` with
`|K| + |L| = n` and `∂_K F₁₂ 𝐃_L u` with `|K| + |L| = n + 1`. The coefficients only depend on
`J`. -/
theorem low_high_commutator (n : ℕ) (J : Fin (n + 1) → Fin 2) :
    ∃ (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ),
      ∀ (T : ℝ) (A : HConn) (u : HPlane → ℂ), ContDiffOn ℝ ∞ A (slab T) →
        ContDiffOn ℝ ∞ u (slab T) → ∀ z ∈ slab T,
        paraOp A (iterCovD A ex (List.ofFn J) u) z - iterCovD A ex (List.ofFn J) (paraOp A u) z =
          ∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
              c (List.ofFn K) (List.ofFn L) j *
                iterD ex (List.ofFn K) (fun w => (curv A es (ex j) w : ℂ)) z *
                  iterCovD A ex (List.ofFn L) u z +
            ∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
              d (List.ofFn K) (List.ofFn L) *
                iterD ex (List.ofFn K) (fun w => (curv A (ex 0) (ex 1) w : ℂ)) z *
                  iterCovD A ex (List.ofFn L) u z := by
  have h := comm_mem n (List.ofFn J) List.length_ofFn
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 h
  refine ⟨fun K L j => c (Sum.inl (K, L, j)), fun K L => c (Sum.inr (K, L)),
    fun T A u hA hu z hz => ?_⟩
  have h2 : pcomm (List.ofFn J) ⟨T, A, u, z, hA, hu, hz⟩ =
      ∑ g ∈ level n, c g * term A u g z := by
    rw [← congrFun hc ⟨T, A, u, z, hA, hu, hz⟩, Finset.sum_apply]
    rfl
  unfold pcomm at h2
  simp only at h2
  rw [h2, level, Finset.sum_disjSum, Finset.sum_image, Finset.sum_product]
  · rw [sum_pairs n fun K L => ∑ j, c (.inl (K, L, j)) * term A u (.inl (K, L, j)) z,
      sum_pairs (n + 1) fun K L => c (.inr (K, L)) * term A u (.inr (K, L)) z]
    simp only [term, mul_assoc]
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Prod.ext hab.1 hab.2.1) hab.2.2

end Magnetic
