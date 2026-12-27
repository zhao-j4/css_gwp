module

public import css_gwp.Configurations.HigherLipschitz.Core

/-!
# The covariant derivatives of a perturbation in `X^{n+1}` (Appendix B, Proposition B.9)

For `u` with `u ∈ L^∞`, `∇^{(l)} u ∈ L²` (`1 ≤ l ≤ n`, `n ≥ 2`) and a connection `A` with
`‖A‖₄ + ‖∇A‖_{H^{n-1}} < ∞`, the covariant derivatives `𝐃_{A,L} u` are in `L⁴` for
`1 ≤ |L| < n` and in `L² + L⁴` for `|L| = n`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The weak jets `p ↦ ∂_p 𝐃_{A,L} u`, built from the jets `A k p = ∂_p A_k` and `Z p = ∂_p u`. -/
@[expose] noncomputable def affJet (A : Fin 2 → List (Fin 2) → Plane → ℝ)
    (Z : List (Fin 2) → Plane → ℂ) : List (Fin 2) → List (Fin 2) → Plane → ℂ
  | [] => Z
  | j :: L => fun p x =>
      affJet A Z L (p ++ [j]) x + (-Complex.I) * leibJet (A j) (affJet A Z L) p x

/-- The bounds on the jets `affJet A Z L`, by induction on `|L|`. -/
theorem exists_affJet_bounds {n : ℕ} (K M : ℝ≥0) : ∀ l ≤ n, ∃ c : ℝ≥0,
    ∀ (a : Fin 2 → Plane → ℝ) (A : Fin 2 → List (Fin 2) → Plane → ℝ) (u : Plane → ℂ)
      (Z : List (Fin 2) → Plane → ℂ), (∀ k, IsWeakJet n (a k) (A k)) →
      (∀ k, CoefBound n K (A k)) → IsWeakJet n u Z → eLpNorm (Z []) ⊤ volume ≤ M →
      (∀ p : List (Fin 2), 1 ≤ p.length → p.length + 1 ≤ n → eLpNorm (Z p) 4 volume ≤ M) →
      (∀ p : List (Fin 2), 1 ≤ p.length → p.length = n → eLpNorm (Z p) 2 volume ≤ M) →
      ∀ L : List (Fin 2), L.length = l →
        IsWeakJet (n - l) (affJet A Z L []) (affJet A Z L) ∧
        (∀ p : List (Fin 2), p.length + l + 1 ≤ n → 1 ≤ p.length + l →
          eLpNorm (affJet A Z L p) 4 volume ≤ c) ∧
        (∀ p : List (Fin 2), p.length + l = n → 1 ≤ p.length + l →
          normSum 2 4 (affJet A Z L p) ≤ c) := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨M, fun a A u Z _ _ hZ _ h4 h2 L hL => ?_⟩
    obtain rfl := List.eq_nil_of_length_eq_zero hL
    refine ⟨⟨rfl, hZ.cons⟩, fun p hp h1 => h4 p (by omega) (by omega), fun p hp h1 => ?_⟩
    exact (normSum_le_two _).trans (h2 p (by omega) (by omega))
  | succ l ih =>
    intro hl
    obtain ⟨c, hc⟩ := ih (by omega)
    refine ⟨c + 2 ^ n * (K * (c + M)), fun a A u Z ha hA hZ htop h4 h2 L hL => ?_⟩
    obtain ⟨j, L₀, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    have hL₀ : L₀.length = l := by simpa using hL
    obtain ⟨hjet, hfour, hmix⟩ := hc a A u Z ha hA hZ htop h4 h2 L₀ hL₀
    set Y := affJet A Z L₀ with hY
    set P : ℝ≥0∞ := K * (c + M) with hP
    have hPt : P < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)
    have hprod : ∀ p q : List (Fin 2), p.length + q.length + l + 1 ≤ n →
        eLpNorm (fun x => (A j p x : ℂ) * Y q x) 4 volume ≤ P := by
      intro p q hpq
      by_cases h0 : l + q.length = 0
      · have hl0 : l = 0 := by omega
        obtain rfl : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain rfl : L₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
        have h := eLpNorm_ofReal_mul_le (p := 4) (q := ⊤) (r := 4) (by norm_num) (by simp)
          ((hA j).four p (by omega)) htop ENNReal.coe_lt_top ENNReal.coe_lt_top
        exact h.trans (mul_le_mul_right le_add_self _)
      · have h := eLpNorm_ofReal_mul_le (p := ⊤) (q := 4) (r := 4) (by simp) (by norm_num)
          ((hA j).top p (by omega)) (hfour q (by omega) (by omega)) ENNReal.coe_lt_top
          ENNReal.coe_lt_top
        exact h.trans (mul_le_mul_right le_self_add _)
    have hloc : ∀ p q : List (Fin 2), p.length + q.length + l + 1 ≤ n →
        LocallyIntegrable (fun x => ‖A j p x‖ * ‖Y q x‖) := by
      intro p q hpq
      have h : MemLp (fun x => (A j p x : ℂ) * Y q x) 4 volume :=
        memLp_of_eLpNorm_lt_top' (by norm_num) ((hprod p q hpq).trans_lt hPt)
      exact (h.norm.locallyIntegrable (by norm_num)).congr
        (Eventually.of_forall fun x => by simp only [norm_mul, Complex.norm_real])
    have hY0 : IsCovJet (conn fun _ _ => 0) (n - l) (Y []) Y := isCovJet_conn_zero_iff.2 hjet
    have hleib : IsCovJet (conn fun _ _ => 0) (n - (l + 1))
        (fun x => (a j x : ℂ) * Y [] x) (leibJet (A j) Y) := by
      refine IsCovJet.leibniz ((ha j).mono_order (by omega)) (hY0.mono_order (by omega))
        (fun p q h => hloc p q (by omega)) fun i p q _ => ?_
      simp only [conn_apply_basis, norm_zero, zero_mul]
      exact locallyIntegrable_zero
    have hsum := (hY0.shift j).add_const_mul
      (show IsCovJet (conn fun _ _ => 0) (n - l - 1) (fun x => (a j x : ℂ) * Y [] x)
        (leibJet (A j) Y) by rwa [show n - l - 1 = n - (l + 1) by omega]) (-Complex.I)
    have hlb : ∀ p : List (Fin 2), p.length + l + 1 ≤ n →
        eLpNorm (fun x => (-Complex.I) * leibJet (A j) Y p x) 4 volume ≤ 2 ^ n * P := by
      intro p hp
      have e : (fun x => (-Complex.I) * leibJet (A j) Y p x) =
          -(fun x => Complex.I * leibJet (A j) Y p x) := by
        funext x
        simp
      rw [e, eLpNorm_neg, eLpNorm_I_mul]
      refine (eLpNorm_leibJet_le (by norm_num) (A j) Y p P fun q hq => ?_).trans
        (mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _)
      have := length_of_mem_jetSplits q hq
      exact hprod _ _ (by omega)
    have hcst : ((c + 2 ^ n * (K * (c + M)) : ℝ≥0) : ℝ≥0∞) = c + 2 ^ n * P := by
      rw [hP]
      simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
    refine ⟨?_, fun p hp _ => ?_, fun p hp _ => ?_⟩
    · have h := isCovJet_conn_zero_iff.1 (show IsCovJet (conn fun _ _ => 0) (n - (l + 1))
          (affJet A Z (j :: L₀) []) (affJet A Z (j :: L₀)) from
        ⟨rfl, fun i J hJ => hsum.cons i J (by omega)⟩)
      exact h
    · have hlen : (p ++ [j]).length = p.length + 1 := by simp
      rw [hcst]
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ (hlb p (by omega)))
      exact hfour (p ++ [j]) (by omega) (by omega)
    · have hlen : (p ++ [j]).length = p.length + 1 := by simp
      rw [hcst]
      refine (normSum_add_four_le _ _).trans (add_le_add ?_ (hlb p (by omega)))
      exact hmix (p ++ [j]) (by omega) (by omega)

/-- The covariant jet `L ↦ 𝐃_{A,L} u = affJet A Z L []` of order `n`. -/
theorem isCovJet_affJet {n : ℕ} {a : Fin 2 → Plane → ℝ} {A : Fin 2 → List (Fin 2) → Plane → ℝ}
    {u : Plane → ℂ} {Z : List (Fin 2) → Plane → ℂ} (ha : ∀ k, IsWeakJet n (a k) (A k))
    (hZ : Z [] = u)
    (hjet : ∀ L : List (Fin 2), L.length ≤ n →
      IsWeakJet (n - L.length) (affJet A Z L []) (affJet A Z L))
    (hloc : ∀ (j : Fin 2) (L : List (Fin 2)), L.length < n →
      LocallyIntegrable (fun x => (a j x : ℂ) * affJet A Z L [] x)) :
    IsCovJet (conn a) n u (fun L => affJet A Z L []) := by
  refine ⟨hZ, fun j L hL => ⟨?_, ?_⟩⟩
  · simp only [conn_apply_basis]
    exact locallyIntegrableOn_univ.2 (hloc j L hL)
  · have h := (hjet L hL.le).cons j [] (Nat.sub_pos_of_lt hL)
    refine h.congr_right MeasurableSet.univ fun x _ => ?_
    simp only [conn_apply_basis, affJet, leibJet_nil, (ha j).nil, List.nil_append]
    ring

/-! ### The bounds for the jet of `Φ₀ + u` in the connection `a₀ + a` -/

/-- One word of positive length at most `n` is controlled by the `X^n` norm. -/
theorem eLpNorm_two_le_zhidNorm (V : List (Fin 2) → Plane → ℂ) {L : List (Fin 2)} {n : ℕ}
    (h1 : 1 ≤ L.length) (h2 : L.length ≤ n) : eLpNorm (V L) 2 volume ≤ zhidNorm V n :=
  (eLpNorm_le_wordNorm V L 2).trans ((Finset.single_le_sum (f := fun m => wordNorm V m 2)
    (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans le_add_self)

/-- The `L^∞` part of the `X^n` norm. -/
theorem eLpNorm_top_le_zhidNorm (V : List (Fin 2) → Plane → ℂ) (n : ℕ) :
    eLpNorm (V []) ⊤ volume ≤ zhidNorm V n := le_self_add

/-! ### The steps of the proof of `exists_coreBound_affine` -/

/-- A potential whose weak jets have connection norm at most `B` is in `L⁴` with norm `≤ B`. -/
private theorem eLpNorm_four_le_of_connNorm {n : ℕ} {a : Fin 2 → Plane → ℝ}
    {V : Fin 2 → List (Fin 2) → Plane → ℝ} (hV : ∀ k, IsWeakJet n (a k) (V k)) {B : ℝ≥0∞}
    (h : connNorm V n ≤ B) (k : Fin 2) : eLpNorm (a k) 4 volume ≤ B := by
  have h' : eLpNorm (V k []) 4 volume ≤ B :=
    (le_self_add.trans (compNorm_le_connNorm V n k)).trans h
  rwa [(hV k).nil] at h'

/-- A function in `L⁴` is locally in `L²`. -/
private theorem memLpLoc_two_of_four {f : Plane → ℝ} {B : ℝ≥0}
    (hf : eLpNorm f 4 volume ≤ B) : MemLpLoc f 2 := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h4 : MemLp f 4 volume :=
    memLp_of_eLpNorm_lt_top' (by norm_num) (hf.trans_lt ENNReal.coe_lt_top)
  exact (h4.restrict K).mono_exponent (by norm_num)

/-- The bounds of `exists_affJet_bounds`, with one constant for all words of length at most `n`. -/
private theorem exists_affJet_uniform (n : ℕ) (K M : ℝ≥0) : ∃ c : ℝ≥0,
    ∀ (a : Fin 2 → Plane → ℝ) (A : Fin 2 → List (Fin 2) → Plane → ℝ) (u : Plane → ℂ)
      (Z : List (Fin 2) → Plane → ℂ), (∀ k, IsWeakJet n (a k) (A k)) →
      (∀ k, CoefBound n K (A k)) → IsWeakJet n u Z → eLpNorm (Z []) ⊤ volume ≤ M →
      (∀ p : List (Fin 2), 1 ≤ p.length → p.length + 1 ≤ n → eLpNorm (Z p) 4 volume ≤ M) →
      (∀ p : List (Fin 2), 1 ≤ p.length → p.length = n → eLpNorm (Z p) 2 volume ≤ M) →
      ∀ L : List (Fin 2), L.length ≤ n →
        IsWeakJet (n - L.length) (affJet A Z L []) (affJet A Z L) ∧
        (∀ p : List (Fin 2), p.length + L.length + 1 ≤ n → 1 ≤ p.length + L.length →
          eLpNorm (affJet A Z L p) 4 volume ≤ c) ∧
        (∀ p : List (Fin 2), p.length + L.length = n → 1 ≤ p.length + L.length →
          normSum 2 4 (affJet A Z L p) ≤ c) := by
  have haff : ∀ l : ℕ, ∃ c : ℝ≥0, l ≤ n →
      ∀ (a : Fin 2 → Plane → ℝ) (A : Fin 2 → List (Fin 2) → Plane → ℝ) (u : Plane → ℂ)
        (Z : List (Fin 2) → Plane → ℂ), (∀ k, IsWeakJet n (a k) (A k)) →
        (∀ k, CoefBound n K (A k)) → IsWeakJet n u Z → eLpNorm (Z []) ⊤ volume ≤ M →
        (∀ p : List (Fin 2), 1 ≤ p.length → p.length + 1 ≤ n → eLpNorm (Z p) 4 volume ≤ M) →
        (∀ p : List (Fin 2), 1 ≤ p.length → p.length = n → eLpNorm (Z p) 2 volume ≤ M) →
        ∀ L : List (Fin 2), L.length = l →
          IsWeakJet (n - l) (affJet A Z L []) (affJet A Z L) ∧
          (∀ p : List (Fin 2), p.length + l + 1 ≤ n → 1 ≤ p.length + l →
            eLpNorm (affJet A Z L p) 4 volume ≤ c) ∧
          (∀ p : List (Fin 2), p.length + l = n → 1 ≤ p.length + l →
            normSum 2 4 (affJet A Z L p) ≤ c) := fun l => by
    by_cases hl : l ≤ n
    · obtain ⟨c, hc⟩ := exists_affJet_bounds K M l hl
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  choose ca hca using haff
  refine ⟨∑ l ∈ Finset.range (n + 1), ca l,
    fun a A u Z hA hK hZ htop h4 h2 L hL => ?_⟩
  have hle : ca L.length ≤ ∑ l ∈ Finset.range (n + 1), ca l :=
    Finset.single_le_sum (f := ca) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  obtain ⟨h1, h2', h3⟩ := hca L.length hL a A u Z hA hK hZ htop h4 h2 L rfl
  exact ⟨h1, fun p x y => (h2' p x y).trans (ENNReal.coe_le_coe.2 hle),
    fun p x y => (h3 p x y).trans (ENNReal.coe_le_coe.2 hle)⟩

/-- The first covariant derivative of `Φ₀ + u` in `L⁴`, by changing the connection from `a₀` and
from `0` to `A = a₀ + a`. -/
private theorem eLpNorm_first_order_le {a₀ a A : Fin 2 → Plane → ℝ} {Φ₀ u : Plane → ℂ}
    {U₀ UΦ Zu : List (Fin 2) → Plane → ℂ} {M Cn C2 C4 : ℝ≥0} {N : ℕ}
    (hA : ∀ k x, A k x = a₀ k x + a k x)
    (hU₀ : IsCovJet (conn a₀) (N + 1) Φ₀ U₀) (hZu : IsWeakJet (N + 1) u Zu)
    (hUΦ : IsCovJet (conn A) (N + 1) (fun x => Φ₀ x + u x) UΦ)
    (htopU : eLpNorm (U₀ []) ⊤ volume ≤ M) (htopZ : eLpNorm (Zu []) ⊤ volume ≤ M)
    (ha4 : ∀ k, eLpNorm (a k) 4 volume ≤ (Cn * M : ℝ≥0))
    (hA4 : ∀ k, eLpNorm (A k) 4 volume ≤ ((1 + Cn) * M : ℝ≥0)) (j : Fin 2)
    (hU₀j : eLpNorm (U₀ [j]) 4 volume ≤ (C2 * M : ℝ≥0))
    (hZj : eLpNorm (Zu [j]) 4 volume ≤ C4 * M) :
    eLpNorm (UΦ [j]) 4 volume ≤
      (C2 * M + Cn * M * M + (C4 * M + (1 + Cn) * M * M) : ℝ≥0) := by
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have hZ0 : IsCovJet (conn fun _ _ => 0) (N + 1) u Zu := isCovJet_conn_zero_iff.2 hZu
  have hp₀ : eLpNorm (fun x => ((a₀ j x - A j x : ℝ) : ℂ) * Φ₀ x) 4 volume ≤
      (Cn * M : ℝ≥0) * M := by
    refine eLpNorm_ofReal_mul_le (p := 4) (q := ⊤) (r := 4) (by norm_num) (by simp) ?_
      (by rwa [← hU₀.nil]) ENNReal.coe_lt_top hM
    have e : (fun x => a₀ j x - A j x) = -a j := by
      funext x
      simp [hA]
    rw [e, eLpNorm_neg]
    exact ha4 j
  have hpu : eLpNorm (fun x => ((0 - A j x : ℝ) : ℂ) * u x) 4 volume ≤
      ((1 + Cn) * M : ℝ≥0) * M := by
    refine eLpNorm_ofReal_mul_le (p := 4) (q := ⊤) (r := 4) (by norm_num) (by simp) ?_
      (by rwa [← hZu.nil]) ENNReal.coe_lt_top hM
    have e : (fun x => 0 - A j x) = -A j := by
      funext x
      simp
    rw [e, eLpNorm_neg]
    exact hA4 j
  have hli : ∀ (f : Plane → ℂ) (B : ℝ≥0∞), B < ⊤ → eLpNorm f 4 volume ≤ B →
      LocallyIntegrable f := fun f B hB hf =>
    (memLp_of_eLpNorm_lt_top' (by norm_num) (hf.trans_lt hB)).locallyIntegrable (by norm_num)
  have e₀ : HasWeakCovD univ (conn a₀) (e j) Φ₀ (U₀ [j]) := by
    simpa only [hU₀.nil] using hU₀.cons j [] (by simp)
  have eu : HasWeakCovD univ (conn fun _ _ => 0) (e j) u (Zu [j]) := by
    simpa only [hZ0.nil] using hZ0.cons j [] (by simp)
  have h₀ := e₀.change_conn (b := A)
    (hli _ _ (ENNReal.mul_lt_top ENNReal.coe_lt_top hM) hp₀)
  have hu := eu.change_conn (b := A)
    (hli _ _ (ENNReal.mul_lt_top ENNReal.coe_lt_top hM) hpu)
  have hΦ : HasWeakCovD univ (conn A) (e j) (fun x => Φ₀ x + u x) (UΦ [j]) := by
    simpa only [hUΦ.nil] using hUΦ.cons j [] (by simp)
  have hae := hΦ.ae_eq_of_ae_eq (h₀.add_fun hu) (EventuallyEq.refl _ _)
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add hU₀j ((eLpNorm_I_mul _ 4).le.trans hp₀)))
    ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add hZj ((eLpNorm_I_mul _ 4).le.trans hpu)))).trans ?_)
  refine le_of_eq ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one]

/-- The fields `affJet Wa Zu L []` are the covariant derivatives of `u` for `A`. -/
private theorem isCovJet_affine {n : ℕ} {A : Fin 2 → Plane → ℝ}
    {Wa : Fin 2 → List (Fin 2) → Plane → ℝ} {u : Plane → ℂ} {Zu : List (Fin 2) → Plane → ℂ}
    (hWa : ∀ k, IsWeakJet n (A k) (Wa k)) (hZu : IsWeakJet (n + 1) u Zu) {M B : ℝ≥0} {c : ℝ≥0}
    (htopZ : eLpNorm (Zu []) ⊤ volume ≤ M) (hA4 : ∀ k, eLpNorm (A k) 4 volume ≤ B)
    (hjet : ∀ L : List (Fin 2), L.length ≤ n →
      IsWeakJet (n - L.length) (affJet Wa Zu L []) (affJet Wa Zu L))
    (h4 : ∀ L : List (Fin 2), 1 ≤ L.length → L.length + 1 ≤ n →
      eLpNorm (affJet Wa Zu L []) 4 volume ≤ c) :
    IsCovJet (conn A) n u (fun L => affJet Wa Zu L []) := by
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  refine isCovJet_affJet hWa hZu.nil hjet fun j L hL => ?_
  rcases L with _ | ⟨i, L⟩
  · have h := eLpNorm_ofReal_mul_le (p := 4) (q := ⊤) (r := 4) (by norm_num) (by simp)
      (hA4 j) htopZ ENNReal.coe_lt_top hM
    exact (memLp_of_eLpNorm_lt_top' (by norm_num)
      (h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hM))).locallyIntegrable (by norm_num)
  · have h := eLpNorm_ofReal_mul_le (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num)
      (hA4 j) (h4 (i :: L) (by simp) (by omega)) ENNReal.coe_lt_top ENNReal.coe_lt_top
    exact (memLp_of_eLpNorm_lt_top' two_ne_zero (h.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top))).locallyIntegrable
      one_le_two

/-- The covariant jets of `Φ₀` for the connections `a₀` and `A = a₀ + a` differ in `L²` by a
bounded amount, up to order `n`. -/
private theorem exists_covJet_diff_le (n : ℕ) (M C2 Cn : ℝ≥0) : ∃ E : ℝ≥0,
    ∀ (a₀ a A : Fin 2 → Plane → ℝ) (Φ₀ : Plane → ℂ) (U₀ U1 : List (Fin 2) → Plane → ℂ)
      (Va : Fin 2 → List (Fin 2) → Plane → ℝ), (∀ k x, A k x = a₀ k x + a k x) →
      (∀ k, IsWeakJet n (a k) (Va k)) → ∑ k, sobNorm (Va k) n ≤ M →
      (∀ k, eLpNorm (a₀ k) 4 volume ≤ M) →
      (∀ k, eLpNorm (A k) 4 volume ≤ ((1 + Cn) * M : ℝ≥0)) →
      IsCovJet (conn a₀) (n + 1) Φ₀ U₀ → (∀ m ≤ n, CoreBound m (C2 * M : ℝ≥0) U₀) →
      IsCovJet (conn A) n Φ₀ U1 → ∀ L : List (Fin 2), L.length ≤ n →
        eLpNorm (fun x => U1 L x - U₀ L x) 2 volume ≤ E := by
  choose Cd hCd using fun m => exists_jet_diff_le m
  set M₂ : ℝ≥0 := (C2 + 1) * M with hM₂
  set E : ℝ≥0 := ∑ m ∈ Finset.range n, Cd m M₂ * M₂ with hE
  refine ⟨E, fun a₀ a A Φ₀ U₀ U1 Va hA hVa hSa ha₀4 hA4 hU₀ hcore hU1jet => ?_⟩
  intro L hL
  rcases L with _ | ⟨i, L'⟩
  · have e : (fun x => U1 [] x - U₀ [] x) = fun _ => 0 := by
      funext x
      rw [hU1jet.nil, hU₀.nil, sub_self]
    simp [e]
  set L := i :: L' with hLdef
  set m := L'.length with hm
  have hmn : m < n := by simpa [hLdef, hm] using hL
  have hneg : ∀ k, IsWeakJet m (fun x => a₀ k x - A k x) (fun J x => -Va k J x) := by
    intro k
    have h := (hVa k).mono_order (M := m) hmn.le
    refine ⟨funext fun x => ?_, fun l J hJ => (h.cons l J hJ).neg⟩
    rw [h.nil]
    simp [hA]
  have hsum : ∑ k, sobNorm (fun J x => -Va k J x) m ≤ M := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hSa
    rw [sobNorm_neg]
    exact sobNorm_mono_order _ hmn.le
  have hMM : M ≤ M₂ := le_mul_of_one_le_left' le_add_self
  have h := hCd m M₂ a₀ A (fun k J x => -Va k J x) Φ₀ U₀ U1
    (fun k => memLpLoc_two_of_four (ha₀4 k)) (fun k => memLpLoc_two_of_four (hA4 k)) hneg
    (hsum.trans (ENNReal.coe_le_coe.2 hMM)) (hU₀.mono_order (by omega))
    ((hcore m hmn.le).mono (ENNReal.coe_le_coe.2 (mul_le_mul_left le_self_add _)))
    (hU1jet.mono_order hmn) L (by simp [hLdef, hm])
  refine h.trans ((mul_le_mul_right (hsum.trans (ENNReal.coe_le_coe.2 hMM)) _).trans ?_)
  rw [← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := fun m => Cd m M₂ * M₂)
    (fun _ _ => zero_le) (Finset.mem_range.2 hmn))

/-- The difference of the two jets of `Φ₀` in `L⁴`, below the top order: its covariant derivative
is controlled in `L²` by the difference at the next order and the change of the connection. -/
private theorem eLpNorm_four_diff_le {n : ℕ} {a₀ a A : Fin 2 → Plane → ℝ} {Φ₀ : Plane → ℂ}
    {U₀ U1 : List (Fin 2) → Plane → ℂ} {M C2 Cn C4 E : ℝ≥0}
    (h4c : ∀ (A : Plane → Plane →L[ℝ] ℝ) (W : Plane → ℂ) (DW : Fin 2 → Plane → ℂ) (M : ℝ≥0∞),
      M < ⊤ → (∀ j, HasWeakCovD univ A (e j) W (DW j)) → eLpNorm W 2 volume ≤ M →
      (∀ j, eLpNorm (DW j) 2 volume ≤ M) → eLpNorm W 4 volume ≤ C4 * M)
    (hA : ∀ k x, A k x = a₀ k x + a k x) (ha4 : ∀ k, eLpNorm (a k) 4 volume ≤ (Cn * M : ℝ≥0))
    (hU₀ : IsCovJet (conn a₀) (n + 1) Φ₀ U₀) (hU1jet : IsCovJet (conn A) n Φ₀ U1)
    (hdiffle : ∀ L : List (Fin 2), L.length ≤ n →
      eLpNorm (fun x => U1 L x - U₀ L x) 2 volume ≤ E)
    {L : List (Fin 2)} (hLn : L.length + 1 ≤ n)
    (hU₀L : eLpNorm (U₀ L) 4 volume ≤ (C2 * M : ℝ≥0)) :
    eLpNorm (fun x => U1 L x + (-1) * U₀ L x) 4 volume ≤
      C4 * (E + Cn * M * (C2 * M) : ℝ≥0) := by
  have haU : ∀ j, eLpNorm (fun x => ((a₀ j x - A j x : ℝ) : ℂ) * U₀ L x) 2 volume ≤
      (Cn * M : ℝ≥0) * (C2 * M : ℝ≥0) := by
    intro j
    refine eLpNorm_ofReal_mul_le (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num) ?_
      hU₀L ENNReal.coe_lt_top ENNReal.coe_lt_top
    have e : (fun x => a₀ j x - A j x) = -a j := by
      funext x
      simp [hA]
    rw [e, eLpNorm_neg]
    exact ha4 j
  set Wd : List (Fin 2) → Plane → ℂ := fun J x => U1 J x + (-1) * U₀ J x with hWd
  have hWd2 : ∀ J : List (Fin 2), J.length ≤ n → eLpNorm (Wd J) 2 volume ≤ E := by
    intro J hJ
    have e : Wd J = fun x => U1 J x - U₀ J x := by
      funext x
      simp only [hWd]
      ring
    rw [e]
    exact hdiffle J hJ
  have hDW : ∀ j : Fin 2, HasWeakCovD univ (conn A) (e j) (Wd L)
      (fun x => U1 (j :: L) x + (-1) * (U₀ (j :: L) x +
        Complex.I * (((a₀ j x - A j x : ℝ) : ℂ) * U₀ L x))) := by
    intro j
    have h0 := (hU₀.cons j L (by omega)).change_conn (b := A)
      ((memLp_of_eLpNorm_lt_top' two_ne_zero ((haU j).trans_lt (ENNReal.mul_lt_top
        ENNReal.coe_lt_top ENNReal.coe_lt_top))).locallyIntegrable one_le_two)
    exact (hU1jet.cons j L (by omega)).add_fun (h0.const_mul_fun (-1))
  have hbound : ∀ j : Fin 2, eLpNorm (fun x => U1 (j :: L) x + (-1) * (U₀ (j :: L) x +
      Complex.I * (((a₀ j x - A j x : ℝ) : ℂ) * U₀ L x))) 2 volume ≤
      (E + Cn * M * (C2 * M) : ℝ≥0) := by
    intro j
    have e : (fun x => U1 (j :: L) x + (-1) * (U₀ (j :: L) x +
        Complex.I * (((a₀ j x - A j x : ℝ) : ℂ) * U₀ L x))) =
        fun x => Wd (j :: L) x -
          Complex.I * (((a₀ j x - A j x : ℝ) : ℂ) * U₀ L x) := by
      funext x
      simp only [hWd]
      ring
    rw [e, ENNReal.coe_add, ENNReal.coe_mul (Cn * M)]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add (hWd2 _ (by simpa using hLn)) ?_)
    exact (eLpNorm_I_mul _ 2).le.trans (haU j)
  have hW4 : eLpNorm (Wd L) 4 volume ≤ C4 * (E + Cn * M * (C2 * M) : ℝ≥0) :=
    h4c (conn A) (Wd L) _ _ ENNReal.coe_lt_top hDW
      ((hWd2 L (by omega)).trans (ENNReal.coe_le_coe.2 le_self_add)) hbound
  exact hW4

/-- The `L^∞` bound of `Φ₀ + u`. -/
private theorem eLpNorm_top_sum_le {Φ₀ u : Plane → ℂ} {U₀ UΦ Zu : List (Fin 2) → Plane → ℂ}
    {M : ℝ≥0} (hΦ : UΦ [] = fun x => Φ₀ x + u x) (h₀ : U₀ [] = Φ₀) (hZ : Zu [] = u)
    (htopU : eLpNorm (U₀ []) ⊤ volume ≤ M) (htopZ : eLpNorm (Zu []) ⊤ volume ≤ M) :
    eLpNorm (UΦ []) ⊤ volume ≤ (2 * M : ℝ≥0) := by
  have e : UΦ [] = fun x => U₀ [] x + Zu [] x := by
    rw [hΦ, h₀, hZ]
  rw [e, ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul]
  exact (eLpNorm_add_le le_top).trans (add_le_add htopU htopZ)

/-- The covariant derivatives of the data `Φ₀` are in the classes `CoreBound` of all orders
`m ≤ n`. -/
private theorem coreBound_data {n : ℕ} {a₀ : Fin 2 → Plane → ℝ} {Φ₀ : Plane → ℂ}
    {U₀ : List (Fin 2) → Plane → ℂ} {M C2 : ℝ≥0}
    (h2c : ∀ (n : ℕ) (a : Fin 2 → Plane → ℝ) (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ)
      (M : ℝ≥0∞), M < ⊤ → IsCovJet (conn a) (n + 1) Φ U → eLpNorm (U []) ⊤ volume ≤ M →
      (∀ L : List (Fin 2), 1 ≤ L.length → L.length ≤ n → eLpNorm (U L) 2 volume ≤ M) →
      (n = 1 → ∀ L : List (Fin 2), L.length = 2 → eLpNorm (U L) 2 volume ≤ M) →
      CoreBound n (C2 * M) U)
    (hU₀ : IsCovJet (conn a₀) (n + 1) Φ₀ U₀) (hzU : zhidNorm U₀ n ≤ M)
    (h1U : n = 1 → wordNorm U₀ 2 2 ≤ M) : ∀ m ≤ n, CoreBound m (C2 * M : ℝ≥0) U₀ := by
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have htopU : eLpNorm (U₀ []) ⊤ volume ≤ M := (eLpNorm_top_le_zhidNorm U₀ n).trans hzU
  intro m hm
  rw [ENNReal.coe_mul]
  refine h2c m a₀ Φ₀ U₀ M hM (hU₀.mono_order (by omega)) htopU
    (fun L h1 h2 => (eLpNorm_two_le_zhidNorm U₀ h1 (h2.trans hm)).trans hzU) fun hm1 L hL => ?_
  rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
  · exact (by simpa only [hL] using eLpNorm_le_wordNorm U₀ L 2 :
      eLpNorm (U₀ L) 2 volume ≤ wordNorm U₀ 2 2).trans (h1U h)
  · exact (eLpNorm_two_le_zhidNorm U₀ (by omega) (by omega : L.length ≤ n)).trans hzU

/-- The `L⁴` bound of a derivative of `u` of order `≤ n`, from the next order in `L²`. -/
private theorem eLpNorm_four_le_of_zhid {n : ℕ} {u : Plane → ℂ} {Zu : List (Fin 2) → Plane → ℂ}
    {M C4 : ℝ≥0}
    (h4c : ∀ (A : Plane → Plane →L[ℝ] ℝ) (W : Plane → ℂ) (DW : Fin 2 → Plane → ℂ) (M : ℝ≥0∞),
      M < ⊤ → (∀ j, HasWeakCovD univ A (e j) W (DW j)) → eLpNorm W 2 volume ≤ M →
      (∀ j, eLpNorm (DW j) 2 volume ≤ M) → eLpNorm W 4 volume ≤ C4 * M)
    (hZu : IsWeakJet (n + 1) u Zu) (hzZ : zhidNorm Zu n ≤ M) :
    ∀ p : List (Fin 2), 1 ≤ p.length → p.length ≤ n →
      (∀ k : Fin 2, eLpNorm (Zu (k :: p)) 2 volume ≤ M) → eLpNorm (Zu p) 4 volume ≤ C4 * M := by
  intro p hp1 hpn h
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have hZ0 : IsCovJet (conn fun _ _ => 0) (n + 1) u Zu := isCovJet_conn_zero_iff.2 hZu
  exact h4c (conn fun _ _ => 0) (Zu p) (fun k => Zu (k :: p)) M hM
    (fun k => hZ0.cons k p (by omega))
    ((eLpNorm_two_le_zhidNorm Zu hp1 hpn).trans hzZ) h

/-- The top order in `L² + L⁴`: the derivatives of `u` plus the jet of `Φ₀`, which differs from
the data by a bounded amount in `L²`. -/
private theorem normSum_top_le {Uu U1 U₀ : List (Fin 2) → Plane → ℂ} {L : List (Fin 2)}
    {M c E : ℝ≥0} (hUu : normSum 2 4 (Uu L) ≤ c) (hU₀ : eLpNorm (U₀ L) 2 volume ≤ M)
    (hdiff : eLpNorm (fun x => U1 L x - U₀ L x) 2 volume ≤ E) :
    normSum 2 4 (fun x => Uu L x + U1 L x) ≤ (c + (M + E) : ℝ≥0) := by
  have hU12 : eLpNorm (U1 L) 2 volume ≤ (M + E : ℝ≥0) := by
    have e1 : U1 L = fun x => U₀ L x + (U1 L x - U₀ L x) := by
      funext x
      ring
    rw [e1, ENNReal.coe_add]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hU₀ hdiff)
  refine (normSum_add_two_le _ _).trans ((add_le_add hUu hU12).trans ?_)
  rw [← ENNReal.coe_add]

/-! ### The bound -/

/-- The jet of `Φ₀ + u` for the connection `a₀ + a` is in the class `CoreBound`, with a constant
depending only on the bound `M` of the data (the hypotheses of (B.13)). -/
theorem exists_coreBound_affine (n : ℕ) (M : ℝ≥0) : ∃ M₁ : ℝ≥0,
    ∀ (a₀ a : Fin 2 → Plane → ℝ) (Φ₀ u : Plane → ℂ) (U₀ UΦ Zu : List (Fin 2) → Plane → ℂ)
      (W₀ Va : Fin 2 → List (Fin 2) → Plane → ℝ),
      IsCovJet (conn a₀) (n + 1) Φ₀ U₀ → (∀ k, IsWeakJet n (a₀ k) (W₀ k)) →
      (∀ k, IsWeakJet n (a k) (Va k)) → IsWeakJet (n + 1) u Zu →
      IsCovJet (conn fun k x => a₀ k x + a k x) (n + 1) (fun x => Φ₀ x + u x) UΦ →
      connNorm W₀ n ≤ M → zhidNorm U₀ n ≤ M → ∑ k, sobNorm (Va k) n ≤ M →
      zhidNorm Zu n ≤ M → (n = 1 → wordNorm U₀ 2 2 ≤ M) → (n = 1 → wordNorm Zu 2 2 ≤ M) →
      CoreBound n M₁ UΦ := by
  obtain ⟨C2, h2c⟩ := exists_coreBound_of_two
  obtain ⟨Cn, hcn⟩ := exists_connNorm_le_sobNorm
  obtain ⟨C4, h4c⟩ := exists_eLpNorm_four_le_cov
  obtain ⟨Cco, hco⟩ := exists_coefBound_of_connNorm
  set Kc : ℝ≥0 := Cco * ((1 + Cn) * M) with hKc
  set Mz : ℝ≥0 := (C4 + 1) * M with hMz
  obtain ⟨c, hcaff⟩ := exists_affJet_uniform n Kc Mz
  obtain ⟨E, hEd⟩ := exists_covJet_diff_le n M C2 Cn
  refine ⟨2 * M + C2 * M + C4 * (E + Cn * M * (C2 * M)) + c + M + E +
    (C2 * M + Cn * M * M + C4 * M + (1 + Cn) * M * M), ?_⟩
  intro a₀ a Φ₀ u U₀ UΦ Zu W₀ Va hU₀ hW₀ hVa hZu hUΦ hdW hzU hSa hzZ h1U h1Z
  -- Step 1: the sup bound, which settles the case `n = 0`
  set A : Fin 2 → Plane → ℝ := fun k x => a₀ k x + a k x with hA
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have htopU : eLpNorm (U₀ []) ⊤ volume ≤ M := (eLpNorm_top_le_zhidNorm U₀ n).trans hzU
  have htopZ : eLpNorm (Zu []) ⊤ volume ≤ M := (eLpNorm_top_le_zhidNorm Zu n).trans hzZ
  have htop : eLpNorm (UΦ []) ⊤ volume ≤ (2 * M : ℝ≥0) :=
    eLpNorm_top_sum_le hUΦ.nil hU₀.nil hZu.nil htopU htopZ
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · refine ⟨htop.trans (ENNReal.coe_le_coe.2 ?_), fun L hL h => ?_, fun h => ?_⟩
    · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
        le_self_add))))
    · omega
    · omega
  -- Step 2: the bounds for the potentials
  have hSk : ∀ k, sobNorm (Va k) n ≤ M := fun k => (Finset.single_le_sum
    (f := fun k => sobNorm (Va k) n) (fun _ _ => zero_le) (Finset.mem_univ k)).trans hSa
  have hda : connNorm Va n ≤ (Cn * M : ℝ≥0) := by
    refine (hcn n a Va hn1 hVa fun k => (hSk k).trans_lt hM).trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul_right hSa _
  set Wa : Fin 2 → List (Fin 2) → Plane → ℝ := fun k J x => W₀ k J x + Va k J x with hWadef
  have hWa : ∀ k, IsWeakJet n (A k) (Wa k) := fun k => (hW₀ k).add_jet (hVa k)
  have hdWa : connNorm Wa n ≤ ((1 + Cn) * M : ℝ≥0) := by
    refine (connNorm_add_le W₀ Va n).trans ?_
    refine (add_le_add hdW hda).trans_eq ?_
    rw [← ENNReal.coe_add, add_mul, one_mul]
  have ha4 : ∀ k, eLpNorm (a k) 4 volume ≤ (Cn * M : ℝ≥0) :=
    eLpNorm_four_le_of_connNorm hVa hda
  have hA4 : ∀ k, eLpNorm (A k) 4 volume ≤ ((1 + Cn) * M : ℝ≥0) :=
    eLpNorm_four_le_of_connNorm hWa hdWa
  have ha₀4 : ∀ k, eLpNorm (a₀ k) 4 volume ≤ M := eLpNorm_four_le_of_connNorm hW₀ hdW
  -- Step 3: the classes of `U₀` of all orders `m ≤ n`, and the `L⁴` bounds for `u`
  have hcore := coreBound_data (h2c := h2c) hU₀ hzU h1U
  have hZ4 := eLpNorm_four_le_of_zhid h4c hZu hzZ
  rcases (show n = 1 ∨ 2 ≤ n by omega) with hn | hn2
  -- Step 4: the case `n = 1`
  · refine ⟨htop.trans (ENNReal.coe_le_coe.2 ?_), fun L hL h => ?_, fun h => by omega⟩
    · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
        le_self_add))))
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 (show L.length = 1 by omega)
    have hU₀j : eLpNorm (U₀ [j]) 4 volume ≤ (C2 * M : ℝ≥0) :=
      (hcore 1 (by omega)).four [j] (by simp) (Or.inr ⟨rfl, rfl⟩)
    have hZj : eLpNorm (Zu [j]) 4 volume ≤ C4 * M := by
      refine hZ4 [j] (by simp) (by simp; omega) fun k => ?_
      exact (by simpa using eLpNorm_le_wordNorm Zu [k, j] 2 :
        eLpNorm (Zu [k, j]) 2 volume ≤ wordNorm Zu 2 2).trans (h1Z hn)
    refine (eLpNorm_first_order_le (fun _ _ => rfl) hU₀ hZu hUΦ htopU htopZ ha4 hA4 j
      hU₀j hZj).trans (ENNReal.coe_le_coe.2 ?_)
    refine le_trans (le_of_eq ?_) le_add_self
    ring
  · -- Step 5: `n ≥ 2`; the covariant derivatives of `u`
    have hcoef : ∀ k, CoefBound n Kc (Wa k) := by
      intro k
      rw [hKc, ENNReal.coe_mul]
      exact hco n A Wa _ ENNReal.coe_lt_top hWa hdWa k
    have hbounds := hcaff A Wa u Zu hWa hcoef (hZu.mono_order (by omega))
      (htopZ.trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self)))
      (fun p hp1 hpn => by
        refine (hZ4 p hp1 (by omega) fun k => ?_).trans ?_
        · exact (eLpNorm_two_le_zhidNorm Zu (by simp) (by simpa using hpn)).trans hzZ
        · rw [hMz, ENNReal.coe_mul]
          exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _)
      (fun p hp1 hpn => ((eLpNorm_two_le_zhidNorm Zu hp1 hpn.le).trans hzZ).trans
        (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self)))
    set Uu : List (Fin 2) → Plane → ℂ := fun L => affJet Wa Zu L [] with hUu
    have hUu4 : ∀ L : List (Fin 2), 1 ≤ L.length → L.length + 1 ≤ n →
        eLpNorm (Uu L) 4 volume ≤ c := fun L h1 h2 =>
      (hbounds L (by omega)).2.1 [] (by simpa using h2) (by simpa using h1)
    have hUujet : IsCovJet (conn A) n u Uu :=
      isCovJet_affine hWa hZu htopZ hA4 (fun L hL => (hbounds L hL).1) hUu4
    -- Step 6: the jet of `Φ₀` for the connection `a₀ + a`, compared with `U₀`
    set U1 : List (Fin 2) → Plane → ℂ := fun L x => UΦ L x + (-1) * Uu L x with hU1
    have hU1jet : IsCovJet (conn A) n Φ₀ U1 := by
      have h := (hUΦ.mono_order (Nat.le_succ n)).add_const_mul hUujet (-1)
      have e : (fun x => Φ₀ x + u x + (-1) * u x) = Φ₀ := by
        funext x
        ring
      rwa [e] at h
    have hdiffle := hEd a₀ a A Φ₀ U₀ U1 Va (fun _ _ => rfl) hVa hSa ha₀4 hA4 hU₀ hcore hU1jet
    refine ⟨htop.trans (ENNReal.coe_le_coe.2 ?_), fun L hL h => ?_, fun _ L hL => ?_⟩
    · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
        le_self_add))))
    · have hLn : L.length + 1 ≤ n := by omega
      have hU₀L : eLpNorm (U₀ L) 4 volume ≤ (C2 * M : ℝ≥0) :=
        (hcore n le_rfl).four L hL (Or.inl hLn)
      -- Step 7: below the top order, in `L⁴`
      have hW4 := eLpNorm_four_diff_le h4c (fun _ _ => rfl) ha4 hU₀ hU1jet hdiffle hLn hU₀L
      set Wd : List (Fin 2) → Plane → ℂ := fun J x => U1 J x + (-1) * U₀ J x with hWd
      have e : UΦ L = fun x => U₀ L x + Wd L x + Uu L x := by
        funext x
        simp only [hWd, hU1]
        ring
      rw [e]
      refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add
        ((eLpNorm_add_le (by norm_num)).trans (add_le_add hU₀L hW4)) (hUu4 L hL hLn)).trans ?_)
      have h : C2 * M + C4 * (E + Cn * M * (C2 * M)) + c ≤
          2 * M + C2 * M + C4 * (E + Cn * M * (C2 * M)) + c + M + E +
            (C2 * M + Cn * M * M + C4 * M + (1 + Cn) * M * M) := by
        refine le_add_right (le_add_right (le_add_right ?_))
        rw [add_assoc (2 * M), add_assoc (2 * M)]
        exact le_add_self
      refine le_trans (le_of_eq ?_) (ENNReal.coe_le_coe.2 h)
      simp only [ENNReal.coe_add, ENNReal.coe_mul]
    -- Step 8: the top order, in `L² + L⁴`
    · have e : UΦ L = fun x => Uu L x + U1 L x := by
        funext x
        simp only [hU1]
        ring
      rw [e]
      refine (normSum_top_le (Uu := Uu) (U1 := U1) (U₀ := U₀) (L := L) (M := M) (c := c)
        ((hbounds L hL.le).2.2 [] (by simpa using hL)
        (by simp; omega)) ((eLpNorm_two_le_zhidNorm U₀ (by omega) hL.le).trans hzU)
        (hdiffle L hL.le)).trans (ENNReal.coe_le_coe.2 ?_)
      refine le_add_right ?_
      rw [← add_assoc]
      exact add_le_add (add_le_add le_add_self le_rfl) le_rfl

end Magnetic
