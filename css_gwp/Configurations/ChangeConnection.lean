module

public import css_gwp.Configurations.ProductJet
public import css_gwp.Magnetic.MagneticInterpolation
public import css_gwp.Magnetic.Analysis.MagneticJet
public import css_gwp.Caloric.Defs

/-!
# Change of the connection in magnetic Sobolev spaces (Appendix B, Lemma B.8)

With `δ = a - b` and `δ ∈ H^{n-1}`-like (norm `connNorm`, `‖δ‖₄ + ‖∇δ‖_{H^{n-2}}`), `n ≥ 2`:

* `jetNorm_mul_change`: multiplication by `δ` maps `H^m_b` to `H^{m-1}_b`, `1 ≤ m ≤ n`;
* `covJet_change`: `H^n_b ⊂ H^n_a` with the bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Elementary facts -/

/-- The component of `conn a` in the direction `e_j` is `a_j`. -/
theorem conn_apply_basis (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn a x (e j) = a j x := by
  simp [conn, e, Fin.sum_univ_two]
  fin_cases j <;> simp

/-- A connection with components in `L²_loc` is in `L²_loc`. -/
theorem memLpLoc_conn {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLpLoc (a k) 2) :
    MemLpLoc (conn a) 2 := by
  intro K hK
  have h : ∀ k : Fin 2, MemLp (fun x => a k x • (EuclideanSpace.proj k : Plane →L[ℝ] ℝ)) 2
      (volume.restrict K) := fun k =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.proj k : Plane →L[ℝ] ℝ)).comp_memLp' (ha k K hK)
  exact memLp_finsetSum Finset.univ fun k _ => h k

/-- Interpolation of two bounds: `X^{1/2} Y^{1/2} ≤ M` if `X, Y ≤ M`. -/
private lemma rpow_half_mul_le {X Y M : ℝ≥0∞} (hX : X ≤ M) (hY : Y ≤ M) :
    X ^ ((2 : ℝ) / 4) * Y ^ (1 - (2 : ℝ) / 4) ≤ M := by
  have h : (0 : ℝ) ≤ 2 / 4 := by norm_num
  have h' : (0 : ℝ) ≤ 1 - 2 / 4 := by norm_num
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hX h) (ENNReal.rpow_le_rpow hY h')).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ h h', show (2 : ℝ) / 4 + (1 - 2 / 4) = 1 by norm_num,
    ENNReal.rpow_one]

/-- `H¹ ⊂ L⁴` for a real function, as a bound by `M` when all norms are at most `M`. -/
theorem exists_eLpNorm_four_le_real : ∃ C : ℝ≥0, ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℝ)
    (M : ℝ≥0∞), M < ⊤ → (∀ j, HasWeakDeriv univ (e j) u (g j)) → eLpNorm u 2 volume ≤ M →
    (∀ j, eLpNorm (g j) 2 volume ≤ M) → eLpNorm u 4 volume ≤ C * M := by
  obtain ⟨C, hC⟩ := gn_scalar (p := 4) (by norm_num)
  refine ⟨C * 2, fun u g M hM hw hu hg => ?_⟩
  have h := hC u g (memLp_of_eLpNorm_lt_top' two_ne_zero (hu.trans_lt hM)) hw
    fun j => memLp_of_eLpNorm_lt_top' two_ne_zero ((hg j).trans_lt hM)
  rw [show ENNReal.ofReal 4 = 4 by norm_num] at h
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
  rw [mul_assoc] at h
  refine h.trans (mul_le_mul_right (rpow_half_mul_le (M := 2 * M) ?_ ?_) _)
  · exact hu.trans (le_mul_of_one_le_left' one_le_two)
  · rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hg 0) (hg 1)

/-- `H¹_A ⊂ L⁴` (diamagnetic inequality), as a bound by `M` when all norms are at most `M`. -/
theorem exists_eLpNorm_four_le_cov : ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (W : Plane → ℂ)
    (DW : Fin 2 → Plane → ℂ) (M : ℝ≥0∞), M < ⊤ → (∀ j, HasWeakCovD univ A (e j) W (DW j)) →
    eLpNorm W 2 volume ≤ M → (∀ j, eLpNorm (DW j) 2 volume ≤ M) → eLpNorm W 4 volume ≤ C * M := by
  obtain ⟨C, hC⟩ := gn_covariant (p := 4) (by norm_num)
  refine ⟨C * 2, fun A W DW M hM hw hu hg => ?_⟩
  have h := hC A W DW hw (memLp_of_eLpNorm_lt_top' two_ne_zero (hu.trans_lt hM))
    fun j => memLp_of_eLpNorm_lt_top' two_ne_zero ((hg j).trans_lt hM)
  rw [show ENNReal.ofReal 4 = 4 by norm_num] at h
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
  rw [mul_assoc] at h
  refine h.trans (mul_le_mul_right (rpow_half_mul_le (M := 2 * M) ?_ ?_) _)
  · exact hu.trans (le_mul_of_one_le_left' one_le_two)
  · rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hg 0) (hg 1)

/-! ### The norm of one component of a connection -/

/-- `‖δ‖_{L⁴} + ∑_{1 ≤ i ≤ N} ‖∇^{(i)}δ‖₂` for one component, with jet `V`. -/
@[expose] noncomputable def compNorm (V : List (Fin 2) → Plane → ℝ) (N : ℕ) : ℝ≥0∞ :=
  eLpNorm (V []) 4 volume + ∑ n ∈ Finset.Icc 1 N, wordNorm V n 2

/-- `connNorm` is the sum of the norms of the components. -/
theorem connNorm_eq_sum (W : Fin 2 → List (Fin 2) → Plane → ℝ) (N : ℕ) :
    connNorm W N = ∑ k, compNorm (W k) N := rfl

/-- One component is controlled by `connNorm`. -/
theorem compNorm_le_connNorm (W : Fin 2 → List (Fin 2) → Plane → ℝ) (N : ℕ) (k : Fin 2) :
    compNorm (W k) N ≤ connNorm W N :=
  Finset.single_le_sum (f := fun k => compNorm (W k) N) (fun _ _ => zero_le) (Finset.mem_univ k)

/-- A derivative of order `1 ≤ |L| ≤ N` in `L²` is controlled by `compNorm`. -/
theorem eLpNorm_two_le_compNorm (V : List (Fin 2) → Plane → ℝ) {L : List (Fin 2)} {N : ℕ}
    (h1 : 1 ≤ L.length) (h2 : L.length ≤ N) : eLpNorm (V L) 2 volume ≤ compNorm V N :=
  (eLpNorm_le_wordNorm V L 2).trans ((Finset.single_le_sum (f := fun n => wordNorm V n 2)
    (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans le_add_self)

/-! ### Multiplication by the difference of the connections -/

/-- The estimate of the products `∂^i δ · 𝐃^l Φ`, `i + l ≤ m - 1`, in `L²`, for `1 ≤ m ≤ n`. -/
theorem exists_eLpNorm_mul_jet_le {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ≥0,
    ∀ (m : ℕ) (b : Fin 2 → Plane → ℝ) (δ : Plane → ℝ) (Φ : Plane → ℂ)
      (V : List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ),
      m ≤ n → (∀ k, MemLpLoc (b k) 2) → IsWeakJet (n - 1) δ V → IsCovJet (conn b) m Φ U →
      sobNorm U m < ⊤ → compNorm V (n - 1) < ⊤ →
      ∀ p q : List (Fin 2), p.length + q.length + 1 ≤ m →
        MemLp (fun x => (V p x : ℂ) * U q x) 2 volume ∧
        eLpNorm (fun x => (V p x : ℂ) * U q x) 2 volume ≤
          C * compNorm V (n - 1) * sobNorm U m := by
  obtain ⟨C4, h4⟩ := exists_eLpNorm_four_le_real
  obtain ⟨C4', h4'⟩ := exists_eLpNorm_four_le_cov
  obtain ⟨Ca, ha⟩ := magnetic_agmon
  refine ⟨(C4 + 1) * C4' + Ca, fun m b δ Φ V U hmn hb hV hU hS hd p q hpq => ?_⟩
  set d := compNorm V (n - 1) with hddef
  set S := sobNorm U m with hSdef
  have hUS : ∀ L : List (Fin 2), L.length ≤ m → eLpNorm (U L) 2 volume ≤ S := fun L hL =>
    eLpNorm_le_sobNorm U hL
  have hUm : ∀ L : List (Fin 2), L.length ≤ m → AEStronglyMeasurable (U L) volume := fun L hL =>
    (memLp_of_eLpNorm_lt_top' two_ne_zero ((hUS L hL).trans_lt hS)).aestronglyMeasurable
  have hUq : AEStronglyMeasurable (U q) volume := hUm q (by omega)
  suffices h : AEStronglyMeasurable (V p) volume ∧
      eLpNorm (fun x => (V p x : ℂ) * U q x) 2 volume ≤
        (((C4 + 1) * C4' + Ca : ℝ≥0) : ℝ≥0∞) * d * S by
    refine ⟨memLp_of_eLpNorm_lt_top' two_ne_zero (h.2.trans_lt ?_), h.2⟩
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hd) hS
  have hprod : ∀ r : ℝ≥0∞, ∀ s : ℝ≥0∞, ENNReal.HolderTriple r s 2 →
      AEStronglyMeasurable (V p) volume →
      eLpNorm (fun x => (V p x : ℂ) * U q x) 2 volume ≤
        eLpNorm (V p) r volume * eLpNorm (U q) s volume := by
    intro r s _ hVm
    have h := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := r) (q := s) (r := 2) hVm hUq
    simpa only [Pi.smul_def', Complex.real_smul] using h
  by_cases hp : p.length + 2 ≤ n
  · -- both factors in `L⁴`
    have hV4 : eLpNorm (V p) 4 volume ≤ ((C4 + 1 : ℝ≥0) : ℝ≥0∞) * d := by
      rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
      rcases p with _ | ⟨i, p'⟩
      · exact le_add_left le_self_add
      · refine le_add_right (h4 (V (i :: p')) (fun k => V (k :: i :: p')) d hd
          (fun k => hV.cons k (i :: p') (by omega)) ?_ fun k => ?_)
        · exact eLpNorm_two_le_compNorm V (by simp) (by omega)
        · refine eLpNorm_two_le_compNorm V (by simp) ?_
          simp only [List.length_cons] at hp ⊢
          omega
    have hVm : AEStronglyMeasurable (V p) volume :=
      (memLp_of_eLpNorm_lt_top' (by norm_num)
        (hV4.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hd))).aestronglyMeasurable
    have hU4 : eLpNorm (U q) 4 volume ≤ (C4' : ℝ≥0∞) * S := by
      refine h4' (conn b) (U q) (fun k => U (k :: q)) S hS
        (fun k => hU.cons k q (by omega)) (hUS q (by omega)) fun k => hUS _ ?_
      simp only [List.length_cons]
      omega
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inr two_ne_zero), ← mul_add,
        ENNReal.inv_two_add_inv_two, mul_one]⟩
    refine ⟨hVm, (hprod 4 4 this hVm).trans ((mul_le_mul' hV4 hU4).trans ?_)⟩
    calc ((C4 + 1 : ℝ≥0) : ℝ≥0∞) * d * (C4' * S)
        = (((C4 + 1) * C4' : ℝ≥0) : ℝ≥0∞) * d * S := by rw [ENNReal.coe_mul]; ring
      _ ≤ _ := by gcongr; exact le_self_add
  · -- the top derivative of `δ` in `L²`, `Φ` bounded
    have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hmn' : m = n := by omega
    subst hq
    have hV2 : eLpNorm (V p) 2 volume ≤ d := eLpNorm_two_le_compNorm V (by omega) (by omega)
    have hVm : AEStronglyMeasurable (V p) volume :=
      (memLp_of_eLpNorm_lt_top' two_ne_zero (hV2.trans_lt hd)).aestronglyMeasurable
    have hjet : ∀ i ≤ 2, jetNorm U i 2 < ⊤ := fun i hi => by
      refine lt_of_le_of_lt ?_ hS
      exact Finset.single_le_sum (f := fun i => wordNorm U i 2) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
    have hA := ha (conn b) Φ U (memLpLoc_conn hb) ⟨hU.mono_order (by omega), hjet⟩
    have h0 : eLpNorm Φ 2 volume ≤ S := by
      simpa only [hU.nil] using hUS [] (Nat.zero_le _)
    have h2 : jetNorm U 2 2 ≤ S :=
      Finset.single_le_sum (f := fun i => wordNorm U i 2) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
    have htop : eLpNorm (U []) ⊤ volume ≤ Ca * S := by
      rw [hU.nil]
      refine hA.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      have h := rpow_half_mul_le h0 h2
      rwa [show (1 : ℝ) - 2 / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 4 = 1 / 2 by norm_num] at h
    refine ⟨hVm, (hprod 2 ⊤ inferInstance hVm).trans ((mul_le_mul' hV2 htop).trans ?_)⟩
    calc d * (Ca * S) = (Ca : ℝ≥0∞) * d * S := by ring
      _ ≤ _ := by gcongr; exact le_add_self

/-- **Multiplication lemma**: for `δ` with a weak jet of order `n - 1` and `Φ ∈ H^m_b`,
`1 ≤ m ≤ n`, the Leibniz jet is a `b`-covariant jet of `δ Φ` of order `m - 1`, and
`‖δ Φ‖_{H^{m-1}_b} ≤ C (‖δ‖₄ + ‖∇δ‖_{H^{n-2}}) ‖Φ‖_{H^m_b}`. -/
theorem jetNorm_mul_change {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ≥0,
    ∀ (m : ℕ) (b : Fin 2 → Plane → ℝ) (δ : Plane → ℝ) (Φ : Plane → ℂ)
      (V : List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ),
      1 ≤ m → m ≤ n → (∀ k, MemLpLoc (b k) 2) → IsWeakJet (n - 1) δ V →
      IsCovJet (conn b) m Φ U → sobNorm U m < ⊤ → compNorm V (n - 1) < ⊤ →
      IsCovJet (conn b) (m - 1) (fun x => (δ x : ℂ) * Φ x) (leibJet V U) ∧
        MemLp (fun x => (δ x : ℂ) * Φ x) 2 volume ∧
        sobNorm (leibJet V U) (m - 1) ≤ C * compNorm V (n - 1) * sobNorm U m := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_mul_jet_le hn
  set K : ℕ := (∑ i ∈ Finset.range n, 2 ^ i) * 2 ^ n with hK
  refine ⟨K * C, fun m b δ Φ V U hm1 hmn hb hV hU hS hd => ?_⟩
  have H := hC m b δ Φ V U hmn hb hV hU hS hd
  have hprod : ∀ p q : List (Fin 2), p.length + q.length + 1 ≤ m →
      MemLp (fun x => ‖V p x‖ * ‖U q x‖) 2 volume := fun p q h =>
    (H p q h).1.norm.ae_eq (Eventually.of_forall fun x => by
      simp only [norm_mul, Complex.norm_real])
  have hjet : IsCovJet (conn b) (m - 1) (fun x => (δ x : ℂ) * Φ x) (leibJet V U) := by
    refine IsCovJet.leibniz (hV.mono_order (by omega)) (hU.mono_order (by omega))
      (fun p q h => (hprod p q (by omega)).locallyIntegrable one_le_two) fun j p q h => ?_
    refine locallyIntegrable_iff.2 fun K hK => ?_
    simp only [conn_apply_basis]
    exact (hb j K hK).norm.integrable_mul ((hprod p q (by omega)).restrict K)
  have h00 := (H [] [] (by simpa using hm1)).1
  refine ⟨hjet, by simpa only [hV.nil, hU.nil] using h00, ?_⟩
  set B := (C : ℝ≥0∞) * compNorm V (n - 1) * sobNorm U m with hB
  have hword : ∀ L : List (Fin 2), L.length ≤ m - 1 →
      eLpNorm (leibJet V U L) 2 volume ≤ (2 ^ n : ℕ) * B := by
    intro L hL
    have hq : ∀ q ∈ jetSplits L, q.1.length + q.2.length + 1 ≤ m := fun q hq => by
      have := length_of_mem_jetSplits q hq
      omega
    refine (eLpNorm_leibJet_le one_le_two V U L B fun q h => (H _ _ (hq q h)).2).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _
  refine (sobNorm_le_of_forall _ hword).trans ?_
  have hle : (∑ i ∈ Finset.range (m - 1 + 1), 2 ^ i : ℕ) * 2 ^ n ≤ K := by
    refine Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (Finset.range_mono ?_))
    omega
  calc ((∑ i ∈ Finset.range (m - 1 + 1), 2 ^ i : ℕ) : ℝ≥0∞) * (((2 ^ n : ℕ) : ℝ≥0∞) * B)
      = (((∑ i ∈ Finset.range (m - 1 + 1), 2 ^ i) * 2 ^ n : ℕ) : ℝ≥0∞) * B := by
        rw [← mul_assoc, ← Nat.cast_mul]
    _ ≤ (K : ℝ≥0∞) * B := mul_le_mul_left (Nat.cast_le.2 hle) _
    _ = _ := by rw [hB, ENNReal.coe_mul, ENNReal.coe_natCast]; ring

/-! ### Change of connection -/

/-- One step of the induction in `covJet_change`, order by order. -/
private lemma covJet_change_aux {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n) : ∃ C : ℝ≥0,
    ∀ (a b : Fin 2 → Plane → ℝ) (V : Fin 2 → List (Fin 2) → Plane → ℝ),
      (∀ k, MemLpLoc (b k) 2) → (∀ k, IsWeakJet (n - 1) (fun x => a k x - b k x) (V k)) →
      connNorm V (n - 1) < ⊤ → ∀ (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ),
      IsCovJet (conn b) m Φ U → sobNorm U m < ⊤ →
      ∃ U', IsCovJet (conn a) m Φ U' ∧
        sobNorm U' m ≤ C * (1 + connNorm V (n - 1)) ^ m * sobNorm U m := by
  induction m with
  | zero =>
    refine ⟨1, fun a b V _ _ _ Φ U hU _ => ⟨U, ⟨hU.nil, fun j J h => (by omega : False).elim⟩,
      by simp⟩⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih (by omega)
    obtain ⟨M, hM⟩ := jetNorm_mul_change hn
    refine ⟨1 + 2 * (C * (1 + M)), fun a b V hb hV hd Φ U hU hS => ?_⟩
    set d := connNorm V (n - 1) with hddef
    set S := sobNorm U (m + 1) with hSdef
    have hdj : ∀ j, compNorm (V j) (n - 1) ≤ d := fun j => compNorm_le_connNorm V _ j
    have H := fun j => hM (m + 1) b _ Φ (V j) U (by omega) hm hb (hV j) hU hS
      ((hdj j).trans_lt hd)
    simp only [Nat.add_sub_cancel] at H
    set Y : Fin 2 → List (Fin 2) → Plane → ℂ :=
      fun j J x => U (J ++ [j]) x + (-Complex.I) * leibJet (V j) U J x with hY
    set Ψ : Fin 2 → Plane → ℂ :=
      fun j x => U [j] x + (-Complex.I) * (((a j x - b j x : ℝ) : ℂ) * Φ x) with hΨ
    have hYjet : ∀ j, IsCovJet (conn b) m (Ψ j) (Y j) := fun j =>
      (hU.shift j).add_const_mul (H j).1 (-Complex.I)
    have hsplit : ∀ j, sobNorm (Y j) m ≤ (1 + (M : ℝ≥0∞) * d) * S := by
      intro j
      have h1 : sobNorm (Y j) m ≤
          sobNorm (fun J => U (J ++ [j])) m + sobNorm (leibJet (V j) U) m := by
        unfold sobNorm wordNorm
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun J _ => (eLpNorm_add_le one_le_two).trans
          (add_le_add le_rfl ?_)
        refine eLpNorm_mono_ae
          ((memLp_of_eLpNorm_lt_top' two_ne_zero ?_).aestronglyMeasurable.const_mul _)
          (Eventually.of_forall fun x => ?_)
        · refine lt_of_le_of_lt (eLpNorm_le_sobNorm (leibJet (V j) U) (N := m) ?_) ?_
          · rw [List.length_ofFn]
            exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          · exact (H j).2.2.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
              ENNReal.coe_lt_top ((hdj j).trans_lt hd)) hS)
        · simp
      rw [add_mul, one_mul]
      refine h1.trans (add_le_add (sobNorm_shift_le U m j) ((H j).2.2.trans ?_))
      gcongr
      exact hdj j
    have hfin : ∀ j, sobNorm (Y j) m < ⊤ := fun j =>
      (hsplit j).trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top hd⟩) hS)
    choose Z hZ hZle using fun j => hC a b V hb hV hd (Ψ j) (Y j) (hYjet j) (hfin j)
    have hcov : ∀ j, HasWeakCovD univ (conn a) (e j) Φ (Ψ j) := by
      intro j
      have hb' : HasWeakCovD univ (conn b) (e j) Φ (U [j]) := by
        simpa only [hU.nil] using hU.cons j [] (by simp)
      have hδ : LocallyIntegrable (fun x => ((a j x - b j x : ℝ) : ℂ) * Φ x) :=
        (H j).2.1.locallyIntegrable one_le_two
      refine ⟨?_, hb'.2.congr_right MeasurableSet.univ fun x _ => ?_⟩
      · refine (hb'.1.add (locallyIntegrableOn_univ.2 hδ)).congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply, conn_apply_basis, Complex.ofReal_sub]
        ring
      · simp only [hΨ, conn_apply_basis, Complex.ofReal_sub]
        ring
    refine ⟨glueJet Φ Z, IsCovJet.glue hcov hZ, ?_⟩
    rw [sobNorm_succ]
    simp only [glueJet_concat, glueJet_nil]
    have h0 : eLpNorm Φ 2 volume ≤ (1 + d) ^ (m + 1) * S := by
      refine le_trans ?_ (le_mul_of_one_le_left' (one_le_pow₀ le_self_add))
      simpa only [hU.nil] using eLpNorm_le_sobNorm U (L := []) (N := m + 1) (by simp)
    have h1 : ∀ j, sobNorm (Z j) m ≤ ((C * (1 + M) : ℝ≥0) : ℝ≥0∞) * ((1 + d) ^ (m + 1) * S) := by
      intro j
      have h2 : 1 + (M : ℝ≥0∞) * d ≤ (1 + M) * (1 + d) := by
        rw [mul_add, mul_one, add_mul, one_mul]
        exact add_le_add le_self_add le_add_self
      calc sobNorm (Z j) m ≤ C * (1 + d) ^ m * sobNorm (Y j) m := hZle j
        _ ≤ C * (1 + d) ^ m * ((1 + M) * (1 + d) * S) := by
          gcongr
          exact (hsplit j).trans (mul_le_mul_left h2 _)
        _ = _ := by
          rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, pow_succ]
          ring
    refine (add_le_add h0 (Finset.sum_le_sum fun j _ => h1 j)).trans_eq ?_
    rw [Fin.sum_univ_two, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul 2, ENNReal.coe_ofNat]
    ring

/-- **Change of connection** (Lemma B.8): for `n ≥ 2`, if `δ = a - b` has weak jets of order
`n - 1` with `‖δ‖₄ + ‖∇δ‖_{H^{n-2}} < ∞` and `Φ ∈ H^n_b`, then `Φ ∈ H^n_a` with
`‖Φ‖_{H^n_a} ≤ C (1 + (‖δ‖₄ + ‖∇δ‖_{H^{n-2}})^n) ‖Φ‖_{H^n_b}`. -/
theorem covJet_change {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ≥0, ∀ (a b : Fin 2 → Plane → ℝ)
    (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ) (V : Fin 2 → List (Fin 2) → Plane → ℝ),
    (∀ k, MemLpLoc (b k) 2) → IsCovJet (conn b) n Φ U → sobNorm U n < ⊤ →
    (∀ k, IsWeakJet (n - 1) (fun x => a k x - b k x) (V k)) → connNorm V (n - 1) < ⊤ →
    ∃ U' : List (Fin 2) → Plane → ℂ, IsCovJet (conn a) n Φ U' ∧
      sobNorm U' n ≤ C * (1 + connNorm V (n - 1) ^ n) * sobNorm U n := by
  obtain ⟨C, hC⟩ := covJet_change_aux hn n le_rfl
  refine ⟨C * 2 ^ n, fun a b Φ U V hb hU hS hV hd => ?_⟩
  obtain ⟨U', hU', hle⟩ := hC a b V hb hV hd Φ U hU hS
  refine ⟨U', hU', hle.trans (mul_le_mul_left ?_ _)⟩
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, mul_assoc]
  refine mul_le_mul_right ?_ _
  set d := connNorm V (n - 1)
  have h1 : 1 + d ≤ 2 * max 1 d := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (pow_le_pow_left' h1 n).trans ?_
  rw [mul_pow]
  refine mul_le_mul_right ?_ _
  rcases le_total 1 d with h | h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h, one_pow]
    exact le_self_add

end Magnetic
