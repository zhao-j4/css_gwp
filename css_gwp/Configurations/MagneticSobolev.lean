module

public import css_gwp.Configurations.ChangeConnection

/-!
# Magnetic Sobolev spaces and Sobolev spaces (Appendix B, Lemma B.8)

The comparisons (B.10) `magnetic_sobolev_equiv` and (B.11) `magnetic_sobolev_le`,
`sobolev_le_magnetic`, from the change of connection `covJet_change`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A weak jet is a covariant jet for the zero connection, and conversely. -/
theorem isCovJet_conn_zero_iff {N : ℕ} {Φ : Plane → ℂ} {U : List (Fin 2) → Plane → ℂ} :
    IsCovJet (conn fun _ _ => 0) N Φ U ↔ IsWeakJet N Φ U := by
  have h : ∀ (j : Fin 2) (f g : Plane → ℂ),
      HasWeakCovD univ (conn fun _ _ => 0) (e j) f g ↔ HasWeakDeriv univ (e j) f g := by
    intro j f g
    simp only [HasWeakCovD, conn_apply_basis, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    exact ⟨fun h => h.2, fun h => ⟨locallyIntegrableOn_zero, h⟩⟩
  exact ⟨fun hU => ⟨hU.nil, fun j J hJ => (h j _ _).1 (hU.cons j J hJ)⟩,
    fun hU => ⟨hU.nil, fun j J hJ => (h j _ _).2 (hU.cons j J hJ)⟩⟩

/-- `‖δ‖₄ + ‖∇δ‖_{H^{N-1}} ≤ C ‖δ‖_{H^N}` for both components, `N ≥ 1`. -/
theorem exists_connNorm_le_sobNorm : ∃ C : ℝ≥0, ∀ (N : ℕ) (δ : Fin 2 → Plane → ℝ)
    (V : Fin 2 → List (Fin 2) → Plane → ℝ), 1 ≤ N → (∀ k, IsWeakJet N (δ k) (V k)) →
    (∀ k, sobNorm (V k) N < ⊤) → connNorm V N ≤ C * ∑ k, sobNorm (V k) N := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_le_real
  refine ⟨C + 1, fun N δ V hN hV hS => ?_⟩
  rw [connNorm_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  refine add_le_add (hC (V k []) (fun j => V k [j]) _ (hS k)
    (fun j => (hV k).cons j [] (show 0 < N by omega))
    (eLpNorm_le_sobNorm (V k) (by simp))
    (fun j => eLpNorm_le_sobNorm (V k) (by simpa using hN))) ?_
  unfold sobNorm
  refine Finset.sum_le_sum_of_subset fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  exact Finset.mem_range.2 (by omega)

/-- `1 + (K s)^n ≤ (1 + K^n) (1 + s^n)`. -/
private lemma one_add_mul_pow_le (K s : ℝ≥0∞) (n : ℕ) :
    1 + (K * s) ^ n ≤ (1 + K ^ n) * (1 + s ^ n) := by
  rw [mul_pow, add_mul, one_mul, mul_add, mul_one]
  exact add_le_add le_self_add le_add_self

/-- Lemma B.8, (B.10), in the stronger form with the norm of `H^{n-1}` on both sides: if
`A - B ∈ H^{n-1}` and `Φ ∈ H^n_B`, then `Φ ∈ H^n_A` with the bound. The reverse inequality is the
same statement with `A` and `B` exchanged. -/
theorem magnetic_sobolev_equiv {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ≥0, ∀ (a b : Fin 2 → Plane → ℝ)
    (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ) (V : Fin 2 → List (Fin 2) → Plane → ℝ),
    (∀ k, MemLpLoc (b k) 2) → IsCovJet (conn b) n Φ U → sobNorm U n < ⊤ →
    (∀ k, IsWeakJet (n - 1) (fun x => a k x - b k x) (V k)) → (∀ k, sobNorm (V k) (n - 1) < ⊤) →
    ∃ U' : List (Fin 2) → Plane → ℂ, IsCovJet (conn a) n Φ U' ∧
      sobNorm U' n ≤ C * (1 + (∑ k, sobNorm (V k) (n - 1)) ^ n) * sobNorm U n := by
  obtain ⟨C, hC⟩ := covJet_change hn
  obtain ⟨K, hK⟩ := exists_connNorm_le_sobNorm
  refine ⟨C * (1 + K ^ n), fun a b Φ U V hb hU hS hV hSV => ?_⟩
  have hd := hK (n - 1) _ V (by omega) hV hSV
  have hdt : connNorm V (n - 1) < ⊤ :=
    hd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.2 fun k _ => hSV k))
  obtain ⟨U', hU', hle⟩ := hC a b Φ U V hb hU hS hV hdt
  refine ⟨U', hU', hle.trans (mul_le_mul_left ?_ _)⟩
  rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_pow, mul_assoc]
  refine mul_le_mul_right ?_ _
  exact (add_le_add le_rfl (pow_le_pow_left' hd n)).trans (one_add_mul_pow_le _ _ n)

/-- Lemma B.8, (B.11), first half: `‖Φ‖_{H^n_A} ≲ (1 + ‖A‖_{L⁴}^n + ‖∇A‖_{H^{n-2}}^n) ‖Φ‖_{H^n}`. -/
theorem magnetic_sobolev_le {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ)
    (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ) (W : Fin 2 → List (Fin 2) → Plane → ℝ),
    IsWeakJet n Φ U → sobNorm U n < ⊤ → (∀ k, IsWeakJet (n - 1) (a k) (W k)) →
    connNorm W (n - 1) < ⊤ → ∃ U' : List (Fin 2) → Plane → ℂ, IsCovJet (conn a) n Φ U' ∧
      sobNorm U' n ≤ C * (1 + connNorm W (n - 1) ^ n) * sobNorm U n := by
  obtain ⟨C, hC⟩ := covJet_change hn
  refine ⟨C, fun a Φ U W hU hS hW hd => ?_⟩
  exact hC a (fun _ _ => 0) Φ U W (fun _ _ _ => MemLp.zero) (isCovJet_conn_zero_iff.2 hU) hS
    (fun k => by simpa only [sub_zero] using hW k) hd

/-- Lemma B.8, (B.11), second half:
`‖Φ‖_{H^n} ≲ (1 + ‖A‖_{L⁴}^n + ‖∇A‖_{H^{n-2}}^n) ‖Φ‖_{H^n_A}`. -/
theorem sobolev_le_magnetic {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ)
    (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ) (W : Fin 2 → List (Fin 2) → Plane → ℝ),
    IsCovJet (conn a) n Φ U → sobNorm U n < ⊤ → (∀ k, IsWeakJet (n - 1) (a k) (W k)) →
    connNorm W (n - 1) < ⊤ → ∃ U' : List (Fin 2) → Plane → ℂ, IsWeakJet n Φ U' ∧
      sobNorm U' n ≤ C * (1 + connNorm W (n - 1) ^ n) * sobNorm U n := by
  obtain ⟨C, hC⟩ := covJet_change hn
  refine ⟨C, fun a Φ U W hU hS hW hd => ?_⟩
  have ha : ∀ k, MemLpLoc (a k) 2 := by
    intro k K hK
    have h4 : eLpNorm (W k []) 4 volume < ⊤ :=
      (le_self_add.trans (compNorm_le_connNorm W (n - 1) k)).trans_lt hd
    have h := memLp_of_eLpNorm_lt_top' (by norm_num) h4
    rw [(hW k).nil] at h
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (h.restrict K).mono_exponent (by norm_num)
  have hneg : ∀ k, IsWeakJet (n - 1) (fun x => (0 : ℝ) - a k x) (fun J x => -W k J x) := by
    intro k
    refine ⟨funext fun x => ?_, fun j J hJ => ((hW k).cons j J hJ).neg⟩
    rw [(hW k).nil, zero_sub]
  have hnorm : connNorm (fun k J x => -W k J x) (n - 1) = connNorm W (n - 1) := by
    have h : ∀ (f : Plane → ℝ) (p : ℝ≥0∞), eLpNorm (fun x => -f x) p volume =
        eLpNorm f p volume := fun f p => eLpNorm_neg f p volume
    simp only [connNorm, wordNorm, h]
  obtain ⟨U', hU', hle⟩ := hC (fun _ _ => 0) a Φ U (fun k J x => -W k J x) ha hU hS hneg
    (by rwa [hnorm])
  rw [hnorm] at hle
  exact ⟨U', isCovJet_conn_zero_iff.1 hU', hle⟩

end Magnetic
