module

public import css_gwp.Configurations.MagneticSobolev
public import css_gwp.Magnetic.Analysis.SobolevScalar

/-!
# Bounds used for the higher order Lipschitz estimates (Appendix B, Proposition B.9)

Hölder's inequality for a real coefficient times a complex field, the Sobolev bounds
`H^n ⊂ W^{n-1,4} ∩ W^{n-2,∞}` for jets of coefficients, and the class `CoreBound n M` of covariant
jets for which the Lipschitz estimate of order `n + 1` holds.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Hölder -/

/-- The Hölder triple `1/4 + 1/4 = 1/2`. -/
instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inr two_ne_zero), ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]⟩

/-- A function with finite `L^p` norm is a.e. strongly measurable. -/
theorem aesm_of_eLpNorm_le {F : Type*} [NormedAddCommGroup F] {f : Plane → F} {p A : ℝ≥0∞}
    (hp : p ≠ 0) (h : eLpNorm f p volume ≤ A) (hA : A < ⊤) : AEStronglyMeasurable f volume :=
  (memLp_of_eLpNorm_lt_top' hp (h.trans_lt hA)).aestronglyMeasurable

/-- Hölder's inequality for a real coefficient times a complex field. -/
theorem eLpNorm_ofReal_mul_le {v : Plane → ℝ} {f : Plane → ℂ} {p q r A B : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hp : p ≠ 0) (hq : q ≠ 0) (hv : eLpNorm v p volume ≤ A)
    (hf : eLpNorm f q volume ≤ B) (hA : A < ⊤) (hB : B < ⊤) :
    eLpNorm (fun x => (v x : ℂ) * f x) r volume ≤ A * B := by
  have h := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := p) (q := q) (r := r)
    (aesm_of_eLpNorm_le hp hv hA) (aesm_of_eLpNorm_le hq hf hB)
  simp only [Pi.smul_def', Complex.real_smul] at h
  exact h.trans (mul_le_mul' hv hf)

/-- Multiplication by `i` preserves the `L^p` norms. -/
theorem eLpNorm_I_mul (f : Plane → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => Complex.I * f x) p volume = eLpNorm f p volume := by
  have h := eLpNorm_const_smul Complex.I f p volume
  have h1 : ‖Complex.I‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  rw [h1, one_mul] at h
  exact h

/-! ### Sobolev bounds for coefficients -/

/-- `X^{1/2} Y^{1/2} ≤ M` if `X, Y ≤ M`. -/
private lemma rpow_half_mul_le' {X Y M : ℝ≥0∞} (hX : X ≤ M) (hY : Y ≤ M) :
    X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) ≤ M := by
  have h : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hX h) (ENNReal.rpow_le_rpow hY h)).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ h h, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
    ENNReal.rpow_one]

/-- `W^{1,4} ⊂ L^∞`, as a bound by `M` when all norms are at most `M`. -/
theorem exists_eLpNorm_top_le_real : ∃ C : ℝ≥0, ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℝ)
    (M : ℝ≥0∞), M < ⊤ → (∀ j, HasWeakDeriv univ (e j) u (g j)) → eLpNorm u 4 volume ≤ M →
    (∀ j, eLpNorm (g j) 4 volume ≤ M) → eLpNorm u ⊤ volume ≤ C * M := by
  obtain ⟨C, hC⟩ := sobolev_scalar_Linfty
  refine ⟨C * 2, fun u g M hM hw hu hg => ?_⟩
  have h := hC u g (memLp_of_eLpNorm_lt_top' (by norm_num) (hu.trans_lt hM)) hw
    fun j => memLp_of_eLpNorm_lt_top' (by norm_num) ((hg j).trans_lt hM)
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
  rw [mul_assoc] at h
  refine h.trans (mul_le_mul_right (rpow_half_mul_le' (M := 2 * M) ?_ ?_) _)
  · exact hu.trans (le_mul_of_one_le_left' one_le_two)
  · rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hg 0) (hg 1)

/-- The bounds `‖∂^p f‖₄ ≤ K`, `|p| < n`, and `‖∂^p f‖_∞ ≤ K`, `|p| + 1 < n`, for a jet `V`. -/
structure CoefBound (n : ℕ) (K : ℝ≥0∞) (V : List (Fin 2) → Plane → ℝ) : Prop where
  four : ∀ p : List (Fin 2), p.length + 1 ≤ n → eLpNorm (V p) 4 volume ≤ K
  top : ∀ p : List (Fin 2), p.length + 2 ≤ n → eLpNorm (V p) ⊤ volume ≤ K

/-- `CoefBound` for a jet with `‖∂^p f‖₄ ≤ M`, `|p| < n`. -/
private lemma coefBound_of_four {C4 CI : ℝ≥0}
    (hI : ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℝ) (M : ℝ≥0∞), M < ⊤ →
      (∀ j, HasWeakDeriv univ (e j) u (g j)) → eLpNorm u 4 volume ≤ M →
      (∀ j, eLpNorm (g j) 4 volume ≤ M) → eLpNorm u ⊤ volume ≤ CI * M)
    {n : ℕ} {f : Plane → ℝ} {V : List (Fin 2) → Plane → ℝ} {S : ℝ≥0∞} (hS : S < ⊤)
    (hV : IsWeakJet n f V)
    (h4 : ∀ p : List (Fin 2), p.length + 1 ≤ n → eLpNorm (V p) 4 volume ≤ (C4 + 1 : ℝ≥0) * S) :
    CoefBound n (((CI + 1) * (C4 + 1) : ℝ≥0) * S) V := by
  refine ⟨fun p hp => (h4 p hp).trans (mul_le_mul_left ?_ _), fun p hp => ?_⟩
  · exact ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_add_self)
  · have h := hI (V p) (fun j => V (j :: p)) (((C4 + 1 : ℝ≥0) : ℝ≥0∞) * S)
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hS) (fun j => hV.cons j p (by omega))
      (h4 p (by omega)) fun j => h4 (j :: p) (by simp only [List.length_cons]; omega)
    refine h.trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 (mul_le_mul_left le_self_add _)) _

/-- `H^n ⊂ W^{n-1,4} ∩ W^{n-2,∞}` for real jets. -/
theorem exists_coefBound_of_sobNorm : ∃ C : ℝ≥0, ∀ (n : ℕ) (f : Plane → ℝ)
    (V : List (Fin 2) → Plane → ℝ) (S : ℝ≥0∞), S < ⊤ → IsWeakJet n f V → sobNorm V n ≤ S →
    CoefBound n (C * S) V := by
  obtain ⟨C4, h4⟩ := exists_eLpNorm_four_le_real
  obtain ⟨CI, hI⟩ := exists_eLpNorm_top_le_real
  refine ⟨(CI + 1) * (C4 + 1), fun n f V S hS hV hle => ?_⟩
  refine coefBound_of_four hI hS hV fun p hp => ?_
  have h := h4 (V p) (fun j => V (j :: p)) S hS (fun j => hV.cons j p (by omega))
    ((eLpNorm_le_sobNorm V (by omega)).trans hle)
    fun j => (eLpNorm_le_sobNorm V (by simp only [List.length_cons]; omega)).trans hle
  exact h.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _)

/-- The coefficient bounds from `‖A‖₄ + ‖∇A‖_{H^{n-1}}`. -/
theorem exists_coefBound_of_connNorm : ∃ C : ℝ≥0, ∀ (n : ℕ) (a : Fin 2 → Plane → ℝ)
    (W : Fin 2 → List (Fin 2) → Plane → ℝ) (K : ℝ≥0∞), K < ⊤ → (∀ k, IsWeakJet n (a k) (W k)) →
    connNorm W n ≤ K → ∀ k, CoefBound n (C * K) (W k) := by
  obtain ⟨C4, h4⟩ := exists_eLpNorm_four_le_real
  obtain ⟨CI, hI⟩ := exists_eLpNorm_top_le_real
  refine ⟨(CI + 1) * (C4 + 1), fun n a W K hK hW hle k => ?_⟩
  have hk : compNorm (W k) n ≤ K := (compNorm_le_connNorm W n k).trans hle
  refine coefBound_of_four hI hK (hW k) fun p hp => ?_
  rcases p with _ | ⟨i, p⟩
  · refine (le_self_add.trans hk).trans (le_mul_of_one_le_left' ?_)
    exact_mod_cast le_add_self
  · have h := h4 (W k (i :: p)) (fun j => W k (j :: i :: p)) K hK
      (fun j => (hW k).cons j (i :: p) (by omega))
      ((eLpNorm_two_le_compNorm (W k) (N := n) (by simp) (by omega)).trans hk)
      fun j => (eLpNorm_two_le_compNorm (W k) (N := n) (by simp)
        (by simp only [List.length_cons] at hp ⊢; omega)).trans hk
    exact h.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _)

/-! ### Triangle inequalities for the norms of jets -/

/-- `sobNorm` of a difference. -/
theorem sobNorm_sub_le {F : Type*} [NormedAddCommGroup F] (V V' : List (Fin 2) → Plane → F)
    (N : ℕ) : sobNorm (fun J x => V J x - V' J x) N ≤ sobNorm V N + sobNorm V' N := by
  unfold sobNorm wordNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun J _ => eLpNorm_sub_le one_le_two

/-- `connNorm` of a sum. -/
theorem connNorm_add_le (V V' : Fin 2 → List (Fin 2) → Plane → ℝ) (N : ℕ) :
    connNorm (fun k J x => V k J x + V' k J x) N ≤ connNorm V N + connNorm V' N := by
  unfold connNorm wordNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  refine add_le_add (eLpNorm_add_le (by norm_num)) (Finset.sum_le_sum fun n _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun J _ => eLpNorm_add_le one_le_two

/-- `connNorm` is even. -/
theorem connNorm_neg (V : Fin 2 → List (Fin 2) → Plane → ℝ) (N : ℕ) :
    connNorm (fun k J x => -V k J x) N = connNorm V N := by
  have h : ∀ (f : Plane → ℝ) (p : ℝ≥0∞), eLpNorm (fun x => -f x) p volume =
      eLpNorm f p volume := fun f p => eLpNorm_neg f p volume
  simp only [connNorm, wordNorm, h]

/-- `sobNorm` is even. -/
theorem sobNorm_neg (V : List (Fin 2) → Plane → ℝ) (N : ℕ) :
    sobNorm (fun J x => -V J x) N = sobNorm V N := by
  have h : ∀ (f : Plane → ℝ) (p : ℝ≥0∞), eLpNorm (fun x => -f x) p volume =
      eLpNorm f p volume := fun f p => eLpNorm_neg f p volume
  simp only [sobNorm, wordNorm, h]

/-- Difference of weak jets. -/
theorem IsWeakJet.sub_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    {f g : Plane → F} {V V' : List (Fin 2) → Plane → F} (h : IsWeakJet N f V)
    (h' : IsWeakJet N g V') :
    IsWeakJet N (fun x => f x - g x) (fun J x => V J x - V' J x) :=
  ⟨by simp only [h.nil, h'.nil], fun j J hJ => (h.cons j J hJ).sub (h'.cons j J hJ)⟩

/-- Sum of weak jets. -/
theorem IsWeakJet.add_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    {f g : Plane → F} {V V' : List (Fin 2) → Plane → F} (h : IsWeakJet N f V)
    (h' : IsWeakJet N g V') :
    IsWeakJet N (fun x => f x + g x) (fun J x => V J x + V' J x) :=
  ⟨by simp only [h.nil, h'.nil], fun j J hJ => (h.cons j J hJ).add (h'.cons j J hJ)⟩

/-! ### The class of jets -/

/-- The bounds on a covariant jet `U` of `Φ` used for the estimate of order `n + 1`:
`‖Φ‖_∞ ≤ M`, `‖𝐃^l Φ‖₄ ≤ M` for `1 ≤ l < n` (and `l = 1` if `n = 1`), and
`‖𝐃^n Φ‖_{L² + L⁴} ≤ M` if `n ≥ 2`. -/
structure CoreBound (n : ℕ) (M : ℝ≥0∞) (U : List (Fin 2) → Plane → ℂ) : Prop where
  top : eLpNorm (U []) ⊤ volume ≤ M
  four : ∀ L : List (Fin 2), 1 ≤ L.length → (L.length + 1 ≤ n ∨ n = 1 ∧ L.length = 1) →
    eLpNorm (U L) 4 volume ≤ M
  mix : 2 ≤ n → ∀ L : List (Fin 2), L.length = n → normSum 2 4 (U L) ≤ M

/-- `CoreBound` is monotone in the constant. -/
theorem CoreBound.mono {n : ℕ} {M M' : ℝ≥0∞} {U : List (Fin 2) → Plane → ℂ}
    (h : CoreBound n M U) (hM : M ≤ M') : CoreBound n M' U :=
  ⟨h.top.trans hM, fun L h1 h2 => (h.four L h1 h2).trans hM,
    fun hn L hL => (h.mix hn L hL).trans hM⟩

/-- `‖f‖_{L² + L⁴} ≤ ‖f‖₂`. -/
theorem normSum_le_two (f : Plane → ℂ) : normSum 2 4 f ≤ eLpNorm f 2 volume :=
  (iInf_le _ f).trans (by simp)

/-- `‖f + h‖_{L² + L⁴} ≤ ‖f‖_{L² + L⁴} + ‖h‖₄`. -/
theorem normSum_add_four_le (f h : Plane → ℂ) :
    normSum 2 4 (fun x => f x + h x) ≤ normSum 2 4 f + eLpNorm h 4 volume := by
  unfold normSum
  rw [ENNReal.iInf_add]
  refine le_iInf fun g => (iInf_le _ g).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have e : (fun x => f x + h x - g x) = fun x => (f x - g x) + h x := by
    funext x
    ring
  rw [e]
  exact eLpNorm_add_le (by norm_num)

/-- `‖f + h‖_{L² + L⁴} ≤ ‖f‖_{L² + L⁴} + ‖h‖₂`. -/
theorem normSum_add_two_le (f h : Plane → ℂ) :
    normSum 2 4 (fun x => f x + h x) ≤ normSum 2 4 f + eLpNorm h 2 volume := by
  unfold normSum
  rw [ENNReal.iInf_add]
  refine le_iInf fun g => (iInf_le _ (fun x => g x + h x)).trans ?_
  have e : (fun x => f x + h x - (g x + h x)) = fun x => f x - g x := by
    funext x
    ring
  rw [e, add_right_comm]
  exact add_le_add (eLpNorm_add_le one_le_two) le_rfl

/-- A splitting of `f ∈ L² + L⁴`. -/
theorem exists_split_of_normSum_le {f : Plane → ℂ} {M : ℝ≥0∞} (hM : M < ⊤)
    (h : normSum 2 4 f ≤ M) : ∃ g : Plane → ℂ, eLpNorm g 2 volume ≤ M + 1 ∧
      eLpNorm (fun x => f x - g x) 4 volume ≤ M + 1 := by
  have h' : normSum 2 4 f < M + 1 := h.trans_lt (ENNReal.lt_add_right hM.ne one_ne_zero)
  obtain ⟨g, hg⟩ := iInf_lt_iff.1 h'
  exact ⟨g, le_self_add.trans hg.le, le_add_self.trans hg.le⟩

/-- The jets with `‖Φ‖_∞ ≤ M`, `‖𝐃^l Φ‖₂ ≤ M` for `1 ≤ l ≤ n` (and `l = 2` if `n = 1`) are in the
class `CoreBound`, by `H¹_A ⊂ L⁴`. -/
theorem exists_coreBound_of_two : ∃ C : ℝ≥0, ∀ (n : ℕ) (a : Fin 2 → Plane → ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ) (M : ℝ≥0∞), M < ⊤ → IsCovJet (conn a) (n + 1) Φ U →
    eLpNorm (U []) ⊤ volume ≤ M →
    (∀ L : List (Fin 2), 1 ≤ L.length → L.length ≤ n → eLpNorm (U L) 2 volume ≤ M) →
    (n = 1 → ∀ L : List (Fin 2), L.length = 2 → eLpNorm (U L) 2 volume ≤ M) →
    CoreBound n (C * M) U := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_le_cov
  refine ⟨C + 1, fun n a Φ U M hM hU htop h2 h1 => ?_⟩
  have hle : M ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) * M :=
    le_mul_of_one_le_left' (by exact_mod_cast le_add_self)
  refine ⟨htop.trans hle, fun L hL hcase => ?_, fun hn L hL => ?_⟩
  · have hLn : L.length ≤ n := by omega
    have h2' : ∀ k, eLpNorm (U (k :: L)) 2 volume ≤ M := by
      intro k
      rcases hcase with h | ⟨hn, hl⟩
      · exact h2 _ (by simp) (by simpa using h)
      · exact h1 hn _ (by simp [hl])
    refine (hC (conn a) (U L) (fun k => U (k :: L)) M hM
      (fun k => hU.cons k L (by omega)) (h2 L hL hLn) h2').trans ?_
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _
  · exact ((normSum_le_two _).trans (h2 L (by omega) hL.le)).trans hle

end Magnetic
