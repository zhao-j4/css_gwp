module

public import css_gwp.Continuation.Defs
public import css_gwp.Conservation.Conservation.Bounds
public import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import css_gwp.Picard.Background.Jet

/-!
# The two forms of the covariant energy

Section 4 of the paper. The energy `energyAt N` (sums of squares of `L²` norms) and `covEnergy N`
(squares of sums of `L²` norms) of a smooth solution are comparable (`energyAt_comparable`).
The file also records the smoothness of the time slices of a smooth solution and the uniform bounds in
`L²_x`, for `t ∈ [0, T]`, of `𝐃_J φ(t)` (`J ≠ []`), `∂_J G(t)` and `1 - |φ(t)|²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Squares of `L²` norms -/

/-- `‖f‖²_{L²} = ∫ |f|²` for `f ∈ L²`. -/
theorem eLpNorm_two_sq_eq_ofReal_integral {α F : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup F] {f : α → F} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- A finite family of numbers in `[0, ∞]`: the sum of the squares is at most the square of the sum,
which is at most the number of terms times the sum of the squares. -/
private theorem sum_sq_comparable {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 ∧
      (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  constructor
  · rw [sq (∑ i ∈ s, f i), Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_right (Finset.single_le_sum (fun _ _ => zero_le) hi) _
  · have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s f (p := 2) (by norm_num)
    norm_num at h
    exact h

/-! ### Nonnegativity and monotonicity of the energy -/

/-- `‖1 - |φ|²‖²_{L²} ≥ 0`. -/
theorem chargeSq_nonneg (φ : Plane → ℂ) : 0 ≤ chargeSq φ :=
  integral_nonneg fun _ => sq_nonneg _

/-- `‖∇^{(n)} f‖²_{L²} ≥ 0`. -/
theorem gradSq_nonneg (n : ℕ) (f : Plane → ℝ) : 0 ≤ gradSq n f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- `‖𝐃^{(n)} φ‖²_{L²} ≥ 0`. -/
theorem covSq_nonneg (n : ℕ) (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) : 0 ≤ covSq n A φ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The covariant energy `𝓔^N` is nonnegative. -/
theorem energySq_nonneg (N : ℕ) (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) :
    0 ≤ energySq N A φ :=
  add_nonneg (add_nonneg (chargeSq_nonneg φ) (Finset.sum_nonneg fun _ _ => gradSq_nonneg _ _))
    (Finset.sum_nonneg fun _ _ => covSq_nonneg _ _ _)

/-- The covariant energy of a time slice is nonnegative. -/
theorem energyAt_nonneg (N : ℕ) (A : HConn) (φ : HPlane → ℂ) (t : ℝ) : 0 ≤ energyAt N A φ t :=
  energySq_nonneg _ _ _

/-! ### Time slices of a smooth solution -/

variable {lam T t : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-- The spatial connection `A_x(t)` of a smooth solution is smooth, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.contDiff_sliceA (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (sliceA A t) :=
  ContDiff.clm_comp (contDiff_timeSlice h.smooth_A ht) contDiff_const

/-- The scalar field `φ(t)` of a smooth solution is smooth, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.contDiff_sl (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (sl φ t) :=
  contDiff_timeSlice h.smooth_φ ht

/-- `𝐃_J φ(t)` is smooth, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.contDiff_iterCovD_sl (h : IsSmoothSolution lam T A φ X)
    (ht : t ∈ Icc 0 T) (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterCovD (sliceA A t) e J (sl φ t)) :=
  contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ (h.contDiff_sliceA ht).contDiffOn
    (h.contDiff_sl ht).contDiffOn e J)

/-- The Gauss tension field `G(t)` of a smooth solution is smooth, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.contDiff_slG (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (slG A φ t) := by
  have hF : ContDiff ℝ ∞ (curv (sliceA A t) (e 0) (e 1)) :=
    contDiff_iff_contDiffAt.2 fun x =>
      contDiffAt_curv (m := ∞) (h.contDiff_sliceA ht).contDiffAt le_rfl _ _
  exact ContDiff.sub (ContDiff.div_const (ContDiff.sub contDiff_const
    (ContDiff.norm_sq ℝ (h.contDiff_sl ht))) 2) hF

/-- `∂_J G(t)` is smooth, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.contDiff_iterD_slG (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T)
    (J : List (Fin 2)) : ContDiff ℝ ∞ (iterD e J (slG A φ t)) :=
  contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ (h.contDiff_slG ht).contDiffOn e J)

/-! ### Uniform bounds in `L²_x` -/

/-- A term of a finite sum of squares bounded by `M` is bounded by `M + 1`. -/
private theorem le_add_one_of_sq_le {a M : ℝ≥0∞} (h : a ^ 2 ≤ M) : a ≤ M + 1 := by
  rcases le_total a 1 with h1 | h1
  · exact h1.trans le_add_self
  · exact (le_self_pow h1 two_ne_zero).trans (h.trans le_self_add)

/-- Uniform bounds on `[0, T]` in `L²_x` for `1 - |φ|²`, for `∂_J G` with `|J| ≤ N` and for
`𝐃_J φ` with `1 ≤ |J| ≤ N`. -/
theorem IsSmoothSolution.exists_slice_bounds (h : IsSmoothSolution lam T A φ X) (N : ℕ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => 1 - ‖sl φ t x‖ ^ 2) 2 volume ≤ M ∧
      (∀ J : List (Fin 2), J.length ≤ N → eLpNorm (iterD e J (slG A φ t)) 2 volume ≤ M) ∧
      ∀ J : List (Fin 2), J ≠ [] → J.length ≤ N →
        eLpNorm (iterCovD (sliceA A t) e J (sl φ t)) 2 volume ≤ M := by
  obtain ⟨M, hM, hb⟩ := h.energy N
  have hM1 : M + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩
  refine ⟨(M + 1).toNNReal, fun t ht => ?_⟩
  rw [ENNReal.coe_toNNReal hM1]
  have hE : covEnergy N (sliceA A t) (sl φ t) ≤ M := hb t ht
  unfold covEnergy at hE
  refine ⟨le_add_one_of_sq_le (le_trans (le_trans le_self_add le_self_add) hE), ?_, ?_⟩
  · intro J hJ
    have h1 : gradNorm J.length 2 (slG A φ t) ^ 2 ≤ M :=
      le_trans (le_trans (le_trans (Finset.single_le_sum
        (f := fun n => gradNorm n 2 (slG A φ t) ^ 2) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hJ))) le_add_self) le_self_add) hE
    refine le_trans ?_ (le_add_one_of_sq_le h1)
    have h2 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
      eLpNorm (iterD e (List.ofFn K) (slG A φ t)) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ J.get)
    beta_reduce at h2
    rwa [List.ofFn_get] at h2
  · intro J hJne hJ
    have h1 : jetNorm (fun K => iterCovD (sliceA A t) e K (sl φ t)) J.length 2 ^ 2 ≤ M :=
      le_trans (le_trans (Finset.single_le_sum
        (f := fun n => jetNorm (fun K => iterCovD (sliceA A t) e K (sl φ t)) n 2 ^ 2)
        (fun _ _ => zero_le)
        (Finset.mem_Icc.2 ⟨List.length_pos_iff.2 hJne, hJ⟩)) le_add_self) hE
    refine le_trans ?_ (le_add_one_of_sq_le h1)
    have h2 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
      eLpNorm (iterCovD (sliceA A t) e (List.ofFn K) (sl φ t)) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ J.get)
    beta_reduce at h2
    rwa [List.ofFn_get] at h2

/-- `1 - |φ(t)|²` is in `L²`, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.memLp_charge (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T) :
    MemLp (fun x => 1 - ‖sl φ t x‖ ^ 2) 2 volume := by
  obtain ⟨M, hM⟩ := h.exists_slice_bounds 0
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hM t ht).1.trans_lt ENNReal.coe_lt_top)

/-- `∂_J G(t)` is in `L²`, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.memLp_iterD_slG (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T)
    (J : List (Fin 2)) : MemLp (iterD e J (slG A φ t)) 2 volume := by
  obtain ⟨M, hM⟩ := h.exists_slice_bounds J.length
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (((hM t ht).2.1 J le_rfl).trans_lt ENNReal.coe_lt_top)

/-- `𝐃_J φ(t)` is in `L²` for every nonempty word `J` and `t ∈ [0, T]`. -/
theorem IsSmoothSolution.memLp_iterCovD_sl (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T)
    {J : List (Fin 2)} (hJ : J ≠ []) : MemLp (iterCovD (sliceA A t) e J (sl φ t)) 2 volume := by
  obtain ⟨M, hM⟩ := h.exists_slice_bounds J.length
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (((hM t ht).2.2 J hJ le_rfl).trans_lt ENNReal.coe_lt_top)

/-! ### Comparison of the two energies -/

/-- The two forms of the covariant energy are comparable. -/
theorem energyAt_comparable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}
    (h : IsSmoothSolution lam T A φ X) (N : ℕ) : ∀ t ∈ Icc 0 T,
    ENNReal.ofReal (energyAt N A φ t) ≤ covEnergy N (sliceA A t) (sl φ t) ∧
      covEnergy N (sliceA A t) (sl φ t) ≤ 2 ^ N * ENNReal.ofReal (energyAt N A φ t) := by
  intro t ht
  -- the sums of squares
  set c : ℝ≥0∞ := eLpNorm (fun x => 1 - ‖sl φ t x‖ ^ 2) 2 volume ^ 2 with hc
  set g : ℕ → ℝ≥0∞ := fun n => ∑ J : Fin n → Fin 2,
    eLpNorm (iterD e (List.ofFn J) (slG A φ t)) 2 volume ^ 2 with hg
  set d : ℕ → ℝ≥0∞ := fun n => ∑ J : Fin n → Fin 2,
    eLpNorm (iterCovD (sliceA A t) e (List.ofFn J) (sl φ t)) 2 volume ^ 2 with hd
  have hgn : ∀ n, ENNReal.ofReal (gradSq n (slG A φ t)) = g n := by
    intro n
    rw [gradSq, ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [eLpNorm_two_sq_eq_ofReal_integral (h.memLp_iterD_slG ht _)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hdn : ∀ n ∈ Finset.Icc 1 N,
      ENNReal.ofReal (covSq n (sliceA A t) (sl φ t)) = d n := by
    intro n hn
    rw [covSq, ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hJ : List.ofFn J ≠ [] := by
      rw [Ne, List.ofFn_eq_nil_iff]
      have := (Finset.mem_Icc.1 hn).1
      omega
    rw [eLpNorm_two_sq_eq_ofReal_integral (h.memLp_iterCovD_sl ht hJ)]
  have hcn : ENNReal.ofReal (chargeSq (sl φ t)) = c := by
    rw [hc, eLpNorm_two_sq_eq_ofReal_integral (h.memLp_charge ht), chargeSq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hE : ENNReal.ofReal (energyAt N A φ t) =
      c + ∑ n ∈ Finset.range (N + 1), g n + ∑ n ∈ Finset.Icc 1 N, d n := by
    change ENNReal.ofReal (chargeSq (sl φ t) + ∑ n ∈ Finset.range (N + 1), gradSq n (slG A φ t) +
      ∑ n ∈ Finset.Icc 1 N, covSq n (sliceA A t) (sl φ t)) = _
    rw [ENNReal.ofReal_add (add_nonneg (chargeSq_nonneg _)
        (Finset.sum_nonneg fun _ _ => gradSq_nonneg _ _))
        (Finset.sum_nonneg fun _ _ => covSq_nonneg _ _ _),
      ENNReal.ofReal_add (chargeSq_nonneg _) (Finset.sum_nonneg fun _ _ => gradSq_nonneg _ _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => gradSq_nonneg _ _,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => covSq_nonneg _ _ _, hcn,
      Finset.sum_congr rfl fun n _ => hgn n, Finset.sum_congr rfl hdn]
  have hC : covEnergy N (sliceA A t) (sl φ t) =
      c + ∑ n ∈ Finset.range (N + 1), gradNorm n 2 (slG A φ t) ^ 2 +
        ∑ n ∈ Finset.Icc 1 N, jetNorm (fun J => iterCovD (sliceA A t) e J (sl φ t)) n 2 ^ 2 := rfl
  -- comparison of each term
  have hcard : ∀ n : ℕ, (Finset.univ : Finset (Fin n → Fin 2)).card = 2 ^ n := fun n => by simp
  have h2N : ∀ n ≤ N, ((2 ^ n : ℕ) : ℝ≥0∞) ≤ 2 ^ N := fun n hn => by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two hn
  have hG : ∀ n ≤ N, g n ≤ gradNorm n 2 (slG A φ t) ^ 2 ∧
      gradNorm n 2 (slG A φ t) ^ 2 ≤ 2 ^ N * g n := by
    intro n hn
    have h1 := sum_sq_comparable Finset.univ (fun J : Fin n → Fin 2 =>
      eLpNorm (iterD e (List.ofFn J) (slG A φ t)) 2 volume)
    rw [hcard] at h1
    exact ⟨h1.1, h1.2.trans (mul_le_mul_left (h2N n hn) _)⟩
  have hD : ∀ n ∈ Finset.Icc 1 N,
      d n ≤ jetNorm (fun J => iterCovD (sliceA A t) e J (sl φ t)) n 2 ^ 2 ∧
        jetNorm (fun J => iterCovD (sliceA A t) e J (sl φ t)) n 2 ^ 2 ≤ 2 ^ N * d n := by
    intro n hn
    have h1 := sum_sq_comparable Finset.univ (fun J : Fin n → Fin 2 =>
      eLpNorm (iterCovD (sliceA A t) e (List.ofFn J) (sl φ t)) 2 volume)
    rw [hcard] at h1
    exact ⟨h1.1, h1.2.trans (mul_le_mul_left (h2N n (Finset.mem_Icc.1 hn).2) _)⟩
  rw [hE, hC]
  constructor
  · exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun n hn =>
      (hG n (Nat.le_of_lt_succ (Finset.mem_range.1 hn))).1))
      (Finset.sum_le_sum fun n hn => (hD n hn).1)
  · rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (add_le_add (le_mul_of_one_le_left' (one_le_pow₀ one_le_two))
      (Finset.sum_le_sum fun n hn => (hG n (Nat.le_of_lt_succ (Finset.mem_range.1 hn))).2))
      (Finset.sum_le_sum fun n hn => (hD n hn).2)

end Magnetic
