module

public import css_gwp.Picard.ConnBounds.Basic
import css_gwp.Magnetic.Covariant.IterD

/-!
# Equivalence of the Sobolev norms on a time slice (Lemma C.8, (C.24))

The classical norm of `H^N` and the norms of `H^N_Å` and `H^N_Â` are equivalent for smooth fields.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace AffineBounds

/-- The classical derivatives of a smooth function are weak jets. -/
theorem isWeakJet_iterD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Plane → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) : IsWeakJet n f (fun J => iterD e J f) :=
  ⟨rfl, fun j J _ => hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    ((contDiff_iterD hf J).of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).contDiffOn (e j)⟩

/-- A weak jet of a smooth function consists a.e. of its derivatives. -/
theorem ae_eq_of_isWeakJet {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) {n : ℕ}
    {V : List (Fin 2) → Plane → ℂ} (hV : IsWeakJet n f V) :
    ∀ J : List (Fin 2), J.length ≤ n → V J =ᵐ[volume] iterD e J f := by
  intro J
  induction J with
  | nil => exact fun _ => Eventually.of_forall fun x => by rw [hV.nil]; rfl
  | cons j J ih =>
    intro hJ
    have hJ' : J.length < n := by simpa [Nat.succ_le_iff] using hJ
    have h1 := (isWeakJet_iterD hf n).cons j J hJ'
    have h2 := (hV.cons j J hJ').congr_ae (ae_restrict_of_ae (ih hJ'.le)) Filter.EventuallyEq.rfl
    have h3 := h2.ae_unique isOpen_univ h1
    rwa [Measure.restrict_univ] at h3

/-- Jets which agree a.e. have the same norms. -/
theorem sobNorm_congr {U V : List (Fin 2) → Plane → ℂ} {N : ℕ}
    (h : ∀ J : List (Fin 2), J.length ≤ N → U J =ᵐ[volume] V J) : sobNorm U N = sobNorm V N :=
  Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun J _ =>
    eLpNorm_congr_ae (h _ (by simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))

/-- The comparison of `H^N` and `H^N_a` for smooth fields, in terms of
`D = ‖a‖_{L⁴} + ‖∇a‖_{H^{N-2}}`. -/
theorem equiv_smooth (N : ℕ) (hN : 2 ≤ N) : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ)
    (u : Plane → ℂ) (D : ℝ≥0), (∀ k, ContDiff ℝ ∞ (a k)) → Hinf u →
    ∑ k, (eLpNorm (a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (a k)) ≤ D →
    sobNorm (fun J => iterCovD (conn a) e J u) N ≤ (C * (1 + D ^ N) : ℝ≥0) * hNorm N u ∧
      hNorm N u ≤ (C * (1 + D ^ N) : ℝ≥0) * sobNorm (fun J => iterCovD (conn a) e J u) N := by
  obtain ⟨C1, h1⟩ := magnetic_sobolev_le hN
  obtain ⟨C2, h2⟩ := sobolev_le_magnetic hN
  refine ⟨C1 + C2, fun a u D ha hu hD => ?_⟩
  set W : Fin 2 → List (Fin 2) → Plane → ℝ := fun k J => iterD e J (a k) with hW
  have hWj : ∀ k, IsWeakJet (N - 1) (a k) (W k) := fun k => isWeakJet_iterD (ha k) _
  have hd : connNorm W (N - 1) ≤ D := hD
  have hdt : connNorm W (N - 1) < ⊤ := hd.trans_lt ENNReal.coe_lt_top
  have hCle : ∀ C : ℝ≥0, C ≤ C1 + C2 →
      (C : ℝ≥0∞) * (1 + connNorm W (N - 1) ^ N) ≤ ((C1 + C2) * (1 + D ^ N) : ℝ≥0) := by
    intro C hC
    rw [ENNReal.coe_mul, ENNReal.coe_add 1, ENNReal.coe_one, ENNReal.coe_pow]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 hC) (add_le_add le_rfl (pow_le_pow_left' hd N))
  have hfin : hNorm N u < ⊤ :=
    ENNReal.sum_lt_top.2 fun n _ => hinf_gradNorm_lt_top hu n
  have hle : sobNorm (fun J => iterCovD (conn a) e J u) N ≤
      ((C1 + C2) * (1 + D ^ N) : ℝ≥0) * hNorm N u := by
    obtain ⟨U', hU', hle⟩ := h1 a u (fun J => iterD e J u) W (isWeakJet_iterD hu.1 N) hfin hWj hdt
    rw [sobNorm_congr (ae_eq_iterCovD_of_covJet ha hu.1 hU')] at hle
    exact hle.trans (mul_le_mul' (hCle C1 le_self_add) le_rfl)
  refine ⟨hle, ?_⟩
  obtain ⟨U', hU', hle'⟩ := h2 a u (fun J => iterCovD (conn a) e J u) W
    (isCovJet_of_contDiff (contDiff_conn_of ha) hu.1 N)
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)) hWj hdt
  rw [sobNorm_congr (ae_eq_of_isWeakJet hu.1 hU')] at hle'
  exact hle'.trans (mul_le_mul' (hCle C2 le_add_self) le_rfl)

end AffineBounds

open AffineBounds

/-- Lemma C.8, (C.24): on every time slice the norms of `H^N`, `H^N_Å` and `H^N_Â` are equivalent,
with constants depending on `‖Å‖_{L⁴} + ‖∇Å‖_{H^{N-2}}` and `‖Â - Å‖_{H^{N-1}}`. -/
theorem iterate_equiv (N : ℕ) (hN : 2 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (K : ℝ≥0) (X₀ : FEConfig)
    (a : Fin 2 → Plane → ℝ) (u : Plane → ℂ), IsBackground X₀ →
    (∀ k, Hinf fun x => a k x - X₀.a k x) → Hinf u →
    ∑ k, (eLpNorm (X₀.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (X₀.a k)) +
      ∑ k, hNorm (N - 1) (fun x => a k x - X₀.a k x) ≤ K →
    (∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn a) e J u) n 2 ≤ C K * hNorm N u ∧
      hNorm N u ≤ C K *
        ∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn a) e J u) n 2) ∧
    (∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn X₀.a) e J u) n 2 ≤
        C K * hNorm N u ∧
      hNorm N u ≤
        C K * ∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn X₀.a) e J u) n 2) := by
  obtain ⟨C, hC⟩ := equiv_smooth N hN
  obtain ⟨C4, h4⟩ := exists_eLpNorm_four_le_real
  refine ⟨fun K => C * (1 + ((C4 + 2) * K) ^ N), fun K X₀ a u hX hv hu hK => ?_⟩
  have ha : ∀ k, ContDiff ℝ ∞ (a k) := fun k => by
    have h1 : ContDiff ℝ ∞ fun x => (a k x - X₀.a k x) + X₀.a k x := (hv k).1.add (hX.smooth_a k)
    simpa only [sub_add_cancel] using h1
  have hbg : ∑ k, (eLpNorm (X₀.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1),
      gradNorm n 2 (X₀.a k)) ≤ K := le_self_add.trans hK
  have h4v : ∀ k, eLpNorm (fun x => a k x - X₀.a k x) 4 volume ≤
      C4 * hNorm (N - 1) (fun x => a k x - X₀.a k x) := by
    intro k
    set v : Plane → ℝ := fun x => a k x - X₀.a k x with hvdef
    have hle : ∀ n, n ≤ 1 → gradNorm n 2 v ≤ hNorm (N - 1) v := fun n hn =>
      Finset.single_le_sum (f := fun n => gradNorm n 2 v) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
    refine h4 v (fun j => iterD e [j] v) _
      (ENNReal.sum_lt_top.2 fun n _ => hinf_gradNorm_lt_top (hv k) n)
      (fun j => (isWeakJet_iterD (hv k).1 1).cons j [] zero_lt_one) ?_ fun j => ?_
    · exact (gradNorm_zero_eq 2 v).ge.trans (hle 0 zero_le_one)
    · exact (term_le_gradNorm [j] 2 v).trans (hle 1 le_rfl)
  have hgrad : ∀ k, ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (fun x => a k x - X₀.a k x) ≤
      hNorm (N - 1) (fun x => a k x - X₀.a k x) := by
    intro k
    refine Finset.sum_le_sum_of_subset fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_range.2 (by omega)
  have hD : ∑ k, (eLpNorm (a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (a k)) ≤
      (((C4 + 2) * K : ℝ≥0) : ℝ≥0∞) := by
    have hk : ∀ k, eLpNorm (a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (a k) ≤
        (eLpNorm (X₀.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (X₀.a k)) +
          ((C4 : ℝ≥0∞) + 1) * hNorm (N - 1) (fun x => a k x - X₀.a k x) := by
      intro k
      have e1 : a k = fun x => X₀.a k x + (a k x - X₀.a k x) := by funext x; ring
      have h1 : eLpNorm (a k) 4 volume ≤ eLpNorm (X₀.a k) 4 volume +
          C4 * hNorm (N - 1) (fun x => a k x - X₀.a k x) := by
        conv_lhs => rw [e1]
        exact (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (h4v k))
      have h2 : ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (a k) ≤
          ∑ n ∈ Finset.Icc 1 (N - 1), gradNorm n 2 (X₀.a k) +
            hNorm (N - 1) (fun x => a k x - X₀.a k x) := by
        refine le_trans ?_ (add_le_add le_rfl (hgrad k))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        conv_lhs => rw [e1]
        exact gradNorm_add_le (hX.smooth_a k) (hv k).1 n one_le_two
      refine (add_le_add h1 h2).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ENNReal.coe_mul, ENNReal.coe_add,
      ENNReal.coe_ofNat, show ((C4 : ℝ≥0∞) + 2) * K = K + ((C4 : ℝ≥0∞) + 1) * K by ring]
    exact add_le_add hbg (mul_le_mul' le_rfl (le_add_self.trans hK))
  have hD0 : ∑ k, (eLpNorm (X₀.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1),
      gradNorm n 2 (X₀.a k)) ≤ (((C4 + 2) * K : ℝ≥0) : ℝ≥0∞) :=
    hbg.trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left zero_le
      (le_add_left one_le_two)))
  exact ⟨hC a u _ ha hu hD, hC X₀.a u _ hX.smooth_a hu hD0⟩

end Magnetic
