module

public import css_gwp.Picard.Existence.Data
public import css_gwp.Picard.Contraction
import css_gwp.Picard.FixedPoint
import css_gwp.Magnetic.Covariant.IterD

/-!
# The approximate solutions are Cauchy

Auxiliary file for Theorem C.1: from the difference estimate and the convergence of the smooth data
to the convergence of the smooth solutions in `L²`, uniformly in `t`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-- The approximate solutions are Cauchy in `L²`, uniformly in `t`: the difference estimate `hest`
(with `T C ≤ ½`) is absorbed, and the data are Cauchy. -/
theorem cauchy_solutions {lam T : ℝ} {C : ℝ≥0} {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    (hT : 0 < T) (hTC : ENNReal.ofReal T * C ≤ 2⁻¹) {aI : ℕ → Fin 2 → Plane → ℝ}
    {φI : ℕ → Plane → ℂ} {a : ℕ → Pot} {φ : ℕ → HPlane → ℂ}
    (hI : ∀ n, IsAffineDatum X₀ (aI n) (φI n)) (hpath : ∀ n, IsAffinePath T X₀ (a n) (φ n))
    (heq : ∀ n, ∀ z ∈ slab T, SolvesCSSDT lam (a n) (φ n) z)
    (hinit_a : ∀ n k x, a n k (0, x) = aI n k x) (hinit_φ : ∀ n x, φ n (0, x) = φI n x)
    (hest : ∀ (D D₀ : ℝ≥0∞) (n m : ℕ) (adf acf bdf bcf : Pot),
      IterationStep lam T X₀ (aI n) (φI n) (a n) (φ n) adf acf (φ n) →
      IterationStep lam T X₀ (aI m) (φI m) (a m) (φ m) bdf bcf (φ m) →
      SolvesPrev T (a n) (φ n) → SolvesPrev T (a m) (φ m) →
      ∑ k, hNorm 2 (fun x => aI n k x - aI m k x) ≤ 1 →
      ∑ k, eLpNorm (fun x => aI n k x - aI m k x) 2 volume +
        eLpNorm (fun x => φI n x - φI m x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn (aI n)) (e j) (φI n) x -
          covD (conn (aI m)) (e j) (φI m) x) 2 volume +
        hNorm 1 (fun x => gaussI (aI n) (φI n) x - gaussI (aI m) (φI m) x) ≤ D₀ →
      (∀ t ∈ Ioo 0 T, eLpNorm (fun x => sl (φ n) t x - sl (φ m) t x) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => covD (spConn (a n)) (ex j) (φ n) (t, x) -
          covD (spConn (a m)) (ex j) (φ m) (t, x)) 2 volume ≤ D) →
      ∀ t ∈ Ioo 0 T, covDist (hat adf acf) (hat bdf bcf) (φ n) (φ m) t ≤
        C * (D₀ + ENNReal.ofReal T * D))
    (K : ℝ≥0) (hK : ∀ n, ∀ t ∈ Icc 0 T, ∑ k, hNorm 2 (fun x => (a n).at t k x - X₀.a k x) +
      hNorm 2 (fun x => sl (φ n) t x - X₀.φ x) ≤ K)
    (hKI : ∀ n, ∑ k, hNorm 2 (fun x => aI n k x - X₀.a k x) +
      hNorm 2 (fun x => φI n x - X₀.φ x) ≤ K)
    (happ : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀,
      ∑ k, hNorm 2 (fun x => aI n k x - aI m k x) + hNorm 2 (fun x => φI n x - φI m x) +
        hNorm 1 (fun x => gaussI (aI n) (φI n) x - gaussI (aI m) (φI m) x) ≤ ε) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Ioo 0 T,
      ∑ k, eLpNorm (fun x => (a n).at t k x - (a m).at t k x) 2 volume +
        eLpNorm (fun x => sl (φ n) t x - sl (φ m) t x) 2 volume ≤ ε := by
  obtain ⟨L, hL⟩ := exists_covD_sub_le hX₀ K
  intro ε hε
  set c : ℝ≥0 := 2 * C * (4 + 6 * L) + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨n₀, hn₀⟩ := happ (min 1 (ε / c)) (lt_min one_pos (div_pos hε hc0))
  refine ⟨n₀, fun n hn m hm => ?_⟩
  set δ : ℝ≥0 := min 1 (ε / c) with hδ
  have hsum := hn₀ n hn m hm
  have h1 : ∑ k, hNorm 2 (fun x => aI n k x - aI m k x) ≤ δ :=
    le_trans (le_trans le_self_add le_self_add) hsum
  have h2 : hNorm 2 (fun x => φI n x - φI m x) ≤ δ :=
    le_trans (le_trans le_add_self le_self_add) hsum
  have h3 : hNorm 1 (fun x => gaussI (aI n) (φI n) x - gaussI (aI m) (φI m) x) ≤ δ :=
    le_trans le_add_self hsum
  have hak : ∀ k, hNorm 2 (fun x => aI n k x - aI m k x) ≤ δ := fun k =>
    le_trans (Finset.single_le_sum (f := fun k => hNorm 2 (fun x => aI n k x - aI m k x))
      (fun _ _ => zero_le) (Finset.mem_univ k)) h1
  have haL : ∀ k, eLpNorm (fun x => aI n k x - aI m k x) 2 volume ≤ δ := fun k =>
    (le_hNorm (f := fun x => aI n k x - aI m k x) [] (Nat.zero_le _)).trans (hak k)
  have hφL : eLpNorm (fun x => φI n x - φI m x) 2 volume ≤ δ :=
    (le_hNorm (f := fun x => φI n x - φI m x) [] (Nat.zero_le _)).trans h2
  have hKa : ∀ n k, hNorm 2 (fun x => aI n k x - X₀.a k x) ≤ K := fun n k =>
    le_trans (le_trans (Finset.single_le_sum
      (f := fun k => hNorm 2 (fun x => aI n k x - X₀.a k x)) (fun _ _ => zero_le)
      (Finset.mem_univ k)) le_self_add) (hKI n)
  have hKφ : ∀ n, hNorm 2 (fun x => φI n x - X₀.φ x) ≤ K := fun n =>
    le_trans le_add_self (hKI n)
  have hcov : ∀ j, eLpNorm (fun x => covD (conn (aI n)) (e j) (φI n) x -
      covD (conn (aI m)) (e j) (φI m) x) 2 volume ≤ L * (δ + δ + δ) := by
    intro j
    refine (hL _ _ _ _ (hI n).a (hI m).φ (hI n).φ (hI m).a (hKa n) (hKφ m) j).trans
      (mul_le_mul' le_rfl (add_le_add (add_le_add ?_ hφL) (haL j)))
    exact (le_hNorm (f := fun x => φI n x - φI m x) [j] (by simp)).trans h2
  set D₀ : ℝ≥0∞ := (((4 + 6 * L) * δ : ℝ≥0) : ℝ≥0∞) with hD₀
  have hdata : ∑ k, eLpNorm (fun x => aI n k x - aI m k x) 2 volume +
      eLpNorm (fun x => φI n x - φI m x) 2 volume +
      ∑ j, eLpNorm (fun x => covD (conn (aI n)) (e j) (φI n) x -
        covD (conn (aI m)) (e j) (φI m) x) 2 volume +
      hNorm 1 (fun x => gaussI (aI n) (φI n) x - gaussI (aI m) (φI m) x) ≤ D₀ := by
    refine (add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun k _ => haL k) hφL)
      (Finset.sum_le_sum fun j _ => hcov j)) h3).trans_eq ?_
    simp only [Fin.sum_univ_two, hD₀]
    push_cast
    ring
  have hclose : ∑ k, hNorm 2 (fun x => aI n k x - aI m k x) ≤ 1 :=
    h1.trans (by exact_mod_cast min_le_left _ _)
  -- the solutions are fixed points of the iteration map
  have hfix : ∀ n, ∃ adf acf : Pot, hat adf acf = a n ∧
      IterationStep lam T X₀ (aI n) (φI n) (a n) (φ n) adf acf (φ n) ∧
        SolvesPrev T (a n) (φ n) := by
    intro n
    obtain ⟨adf, acf, hsplit, hstep, hprev⟩ := (fixed_point_iff hT hX₀ (hI n) (hpath n)).2
      ⟨heq n, hinit_a n, hinit_φ n⟩
    refine ⟨adf, acf, ?_, hstep, hprev⟩
    funext k z
    exact (hsplit k z).symm
  obtain ⟨adf, acf, ha, hs, hp⟩ := hfix n
  obtain ⟨bdf, bcf, hb, hs', hp'⟩ := hfix m
  set g : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x => sl (φ n) t x - sl (φ m) t x) 2 volume +
    ∑ j, eLpNorm (fun x : Plane => covD (spConn (a n)) (ex j) (φ n) (t, x) -
      covD (spConn (a m)) (ex j) (φ m) (t, x)) 2 volume with hg
  set f : ℝ → ℝ≥0∞ := fun t => covDist (a n) (a m) (φ n) (φ m) t with hf
  have hgf : ∀ t ∈ Ioo 0 T, g t ≤ f t := fun t _ => by
    simp only [hg, hf, covDist]
    rw [add_assoc]
    exact le_add_self
  -- the supremum is finite
  have hfin : (⨆ t ∈ Ioo 0 T, g t) ≠ ⊤ := by
    have hB : (((K + K) + ∑ _j : Fin 2, L * ((K + K) + (K + K) + (K + K)) : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.coe_ne_top
    refine ne_top_of_le_ne_top hB (iSup₂_le fun t ht => ?_)
    have ht' := Ioo_subset_Icc_self ht
    have hsa : ∀ n k, Hinf fun x => (a n).at t k x - X₀.a k x := fun n k =>
      ((hpath n).a k).slice hT t ht'
    have hsφ : ∀ n, Hinf fun x => sl (φ n) t x - X₀.φ x := fun n => (hpath n).φ.slice hT t ht'
    have hna : ∀ n k, hNorm 2 (fun x => (a n).at t k x - X₀.a k x) ≤ K := fun n k =>
      le_trans (le_trans (Finset.single_le_sum
        (f := fun k => hNorm 2 (fun x => (a n).at t k x - X₀.a k x)) (fun _ _ => zero_le)
        (Finset.mem_univ k)) le_self_add) (hK n t ht')
    have hnφ : ∀ n, hNorm 2 (fun x => sl (φ n) t x - X₀.φ x) ≤ K := fun n =>
      le_trans le_add_self (hK n t ht')
    have hdφ : ∀ J : List (Fin 2), J.length ≤ 2 →
        eLpNorm (iterD e J fun x => sl (φ n) t x - sl (φ m) t x) 2 volume ≤ (K + K : ℝ≥0) := by
      intro J hJ
      have h5 : (fun x => sl (φ n) t x - sl (φ m) t x) = fun x =>
          (sl (φ n) t x - X₀.φ x) + (-ContinuousLinearMap.id ℝ ℂ) (sl (φ m) t x - X₀.φ x) := by
        funext x; simp
      rw [h5, iterD_fun_add (g := fun x => (-ContinuousLinearMap.id ℝ ℂ)
        (sl (φ m) t x - X₀.φ x)) (hsφ n).1
        ((-ContinuousLinearMap.id ℝ ℂ).contDiff.comp (hsφ m).1),
        iterD_clm_comp e (-ContinuousLinearMap.id ℝ ℂ) (hsφ m).1, ENNReal.coe_add]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ((le_hNorm J hJ).trans (hnφ n)) ?_)
      have h6 : (fun x => (-ContinuousLinearMap.id ℝ ℂ)
          (iterD e J (fun x => sl (φ m) t x - X₀.φ x) x)) =
          -iterD e J fun x => sl (φ m) t x - X₀.φ x := by
        funext x; simp
      rw [h6, eLpNorm_neg]
      exact (le_hNorm J hJ).trans (hnφ m)
    have hda : ∀ j, eLpNorm (fun x => (a n).at t j x - (a m).at t j x) 2 volume ≤
        (K + K : ℝ≥0) := by
      intro j
      have h5 : (fun x => (a n).at t j x - (a m).at t j x) =
          (fun x => (a n).at t j x - X₀.a j x) - fun x => (a m).at t j x - X₀.a j x := by
        funext x; simp
      rw [h5, ENNReal.coe_add]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add
        ((le_hNorm (f := fun x => (a n).at t j x - X₀.a j x) [] (Nat.zero_le _)).trans (hna n j))
        ((le_hNorm (f := fun x => (a m).at t j x - X₀.a j x) [] (Nat.zero_le _)).trans (hna m j)))
    rw [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
    refine add_le_add (hdφ [] (Nat.zero_le _)) (Finset.sum_le_sum fun j _ => ?_)
    have h7 : (fun x : Plane => covD (spConn (a n)) (ex j) (φ n) (t, x) -
        covD (spConn (a m)) (ex j) (φ m) (t, x)) = fun x =>
        covD (conn ((a n).at t)) (e j) (sl (φ n) t) x -
          covD (conn ((a m).at t)) (e j) (sl (φ m) t) x := by
      funext x
      rw [Contraction.covD_slice (a := a n) hs.contDiffOn_new ht,
        Contraction.covD_slice (a := a m) hs'.contDiffOn_new ht]
    rw [h7]
    refine (hL _ _ _ _ (hsa n) (hsφ m) (hsφ n) (hsa m) (hna n) (hnφ m) j).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_add (K + K + (K + K)), ENNReal.coe_add (K + K)]
    exact mul_le_mul' le_rfl (add_le_add (add_le_add (hdφ [j] (by simp)) (hdφ [] (Nat.zero_le _)))
      (hda j))
  have hf' : ∀ t ∈ Ioo 0 T, f t ≤ 2 * C * D₀ := by
    refine le_of_absorb hTC hgf hfin fun D hD t ht => ?_
    have h5 := hest D D₀ n m adf acf bdf bcf hs hs' hp hp' hclose hdata hD t ht
    rwa [ha, hb] at h5
  intro t ht
  have h5 : ∑ k, eLpNorm (fun x => (a n).at t k x - (a m).at t k x) 2 volume +
      eLpNorm (fun x => sl (φ n) t x - sl (φ m) t x) 2 volume ≤ f t := le_self_add
  refine h5.trans ((hf' t ht).trans ?_)
  have h6 : 2 * C * ((4 + 6 * L) * δ) ≤ ε := by
    calc 2 * C * ((4 + 6 * L) * δ) = (2 * C * (4 + 6 * L)) * δ := by ring
      _ ≤ c * (ε / c) := mul_le_mul' (le_self_add) (min_le_right _ _)
      _ = ε := mul_div_cancel₀ _ hc0.ne'
  rw [hD₀]
  exact_mod_cast h6

end Magnetic.FiniteOrder
