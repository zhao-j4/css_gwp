module

public import css_gwp.Picard.FiniteOrder.Sup
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import css_gwp.Magnetic.Covariant.IterD

/-!
# Weak jets of limits of bounded sequences

Auxiliary file for Appendix C (`FiniteOrder`): if `f_n ∈ H^∞` is bounded in `H^N` and Cauchy in
`L²`, then the limit has weak derivatives up to order `N` in `L²` (weak compactness and Riesz).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate InnerProductSpace

public section

namespace Magnetic.FiniteOrder

/-- A bounded sequence in a Hilbert space converges weakly along an ultrafilter. -/
theorem exists_weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : Ultrafilter ℕ) (g : ℕ → E) (B : ℝ) (hg : ∀ n, ‖g n‖ ≤ B) :
    ∃ y : E, ‖y‖ ≤ B ∧ ∀ x : E, Tendsto (fun n => ⟪x, g n⟫_ℂ) U (𝓝 ⟪x, y⟫_ℂ) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg 0)
  have hb : ∀ (x : E) (n : ℕ), ‖⟪g n, x⟫_ℂ‖ ≤ B * ‖x‖ := fun x n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _))
  have hlim : ∀ x : E, ∃ c : ℂ, Tendsto (fun n => ⟪g n, x⟫_ℂ) U (𝓝 c) := by
    intro x
    have hK := isCompact_closedBall (0 : ℂ) (B * ‖x‖)
    obtain ⟨c, _, hc⟩ := hK.ultrafilter_le_nhds (U.map fun n => ⟪g n, x⟫_ℂ) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact mem_map.2 (Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hb x n)))
    exact ⟨c, hc⟩
  choose L hL using hlim
  have hadd : ∀ x y, L (x + y) = L x + L y := fun x y => by
    refine tendsto_nhds_unique (hL (x + y)) ?_
    simp only [inner_add_right]
    exact (hL x).add (hL y)
  have hsmul : ∀ (c : ℂ) x, L (c • x) = c • L x := fun c x => by
    refine tendsto_nhds_unique (hL (c • x)) ?_
    simp only [inner_smul_right]
    exact (hL x).const_mul c
  set ℓ : E →ₗ[ℂ] ℂ := ⟨⟨L, hadd⟩, hsmul⟩ with hℓ
  have hbd : ∀ x, ‖ℓ x‖ ≤ B * ‖x‖ := fun x =>
    le_of_tendsto (hL x).norm (Eventually.of_forall (hb x))
  set y : E := (InnerProductSpace.toDual ℂ E).symm (ℓ.mkContinuous B hbd) with hy
  have hyx : ∀ x, ⟪y, x⟫_ℂ = L x := fun x => by
    rw [hy, InnerProductSpace.toDual_symm_apply]; rfl
  refine ⟨y, ?_, fun x => ?_⟩
  · rw [hy, LinearIsometryEquiv.norm_map]
    exact ℓ.mkContinuous_norm_le hB hbd
  · have h := (Complex.continuous_conj.tendsto _).comp (hL x)
    rw [← hyx] at h
    simpa only [Function.comp_def, inner_conj_symm] using h

/-- The pairing with a test function, as an inner product in `L²`. -/
theorem integral_smul_eq_inner {ψ : Plane → ℝ} {g : Plane → ℂ}
    (hψ : MemLp (fun x => (ψ x : ℂ)) 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, ψ x • g x = ⟪hψ.toLp _, hg.toLp g⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

/-- A limit in `L²` of a sequence bounded in `H^N` has a weak jet of order `N`. -/
theorem exists_weakJet_of_limit {N : ℕ} {f : ℕ → Plane → ℂ} {w : Plane → ℂ} (B : ℝ≥0)
    (hf : ∀ n, Hinf (f n))
    (hB : ∀ n (J : List (Fin 2)), J.length ≤ N → eLpNorm (iterD e J (f n)) 2 volume ≤ B)
    (hw : MemLp w 2 volume)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - w x) 2 volume) atTop (𝓝 0)) :
    ∃ V : List (Fin 2) → Plane → ℂ, IsWeakJet N w V ∧
      sobNorm V N ≤ (∑ n ∈ Finset.range (N + 1), (2 ^ n : ℕ)) * (B : ℝ≥0∞) := by
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have hUle : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hmem : ∀ n J, MemLp (iterD e J (f n)) 2 volume := fun n J => (hf n).2 J
  have htest : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      MemLp (fun x => (ψ x : ℂ)) 2 volume := fun ψ hψ hc =>
    SobolevScalar.memLp_complex_ofReal (hψ.continuous.memLp_of_hasCompactSupport hc)
  -- the weak limits of the derivatives
  have hex : ∀ J : List (Fin 2), ∃ g : Plane → ℂ, J.length ≤ N → J ≠ [] →
      MemLp g 2 volume ∧ eLpNorm g 2 volume ≤ B ∧
        ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          Tendsto (fun n => ∫ x, ψ x • iterD e J (f n) x) U (𝓝 (∫ x, ψ x • g x)) := by
    intro J
    by_cases hJ : J.length ≤ N
    swap
    · exact ⟨0, fun h => absurd h hJ⟩
    obtain ⟨y, hy, ht⟩ := exists_weak_limit U (fun n => (hmem n J).toLp _) B fun n => by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_coe_of_le_coe (hB n J hJ)
    refine ⟨y, fun _ _ => ⟨Lp.memLp y, ?_, fun ψ hψ hc => ?_⟩⟩
    · rw [← ENNReal.ofReal_toReal (Lp.memLp y).eLpNorm_ne_top, ← Lp.norm_def,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hy
    · have h1 := htest ψ hψ hc
      rw [integral_smul_eq_inner h1 (Lp.memLp y), Lp.toLp_coeFn]
      refine (ht (h1.toLp _)).congr fun n => ?_
      exact (integral_smul_eq_inner h1 (hmem n J)).symm
  choose g hg using hex
  set V : List (Fin 2) → Plane → ℂ := fun J => if J = [] then w else g J with hV
  have hw0 : eLpNorm w 2 volume ≤ B := by
    refine le_of_tendsto (tendsto_eLpNorm_of_sub hw.eLpNorm_ne_top hlim)
      (Eventually.of_forall fun n => ?_)
    exact hB n [] (Nat.zero_le _)
  have hVm : ∀ J : List (Fin 2), J.length ≤ N → MemLp (V J) 2 volume ∧
      eLpNorm (V J) 2 volume ≤ B ∧
        ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          Tendsto (fun n => ∫ x, ψ x • iterD e J (f n) x) U (𝓝 (∫ x, ψ x • V J x)) := by
    intro J hJ
    by_cases h0 : J = []
    swap
    · simp only [hV, ite_eq_right h0]
      exact hg J hJ h0
    subst h0
    simp only [hV, ite_true]
    refine ⟨hw, hw0, fun ψ hψ hc => ?_⟩
    have h1 := htest ψ hψ hc
    have h2 : Tendsto (fun n => (hmem n []).toLp _) atTop (𝓝 (hw.toLp w)) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (hlim.congr fun n => ?_)
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hmem n []).coeFn_toLp, hw.coeFn_toLp] with x a b
      rw [Pi.sub_apply, a, b]
      rfl
    rw [integral_smul_eq_inner h1 hw]
    refine ((tendsto_const_nhds.inner h2).mono_left hUle).congr fun n => ?_
    exact (integral_smul_eq_inner h1 (hmem n [])).symm
  refine ⟨V, ⟨ite_eq_left rfl, fun j J hJ => ?_⟩, ?_⟩
  · have hJ' : (j :: J).length ≤ N := by simpa using hJ
    obtain ⟨m1, _, t1⟩ := hVm J hJ.le
    obtain ⟨m2, _, t2⟩ := hVm (j :: J) hJ'
    refine ⟨(m1.locallyIntegrable one_le_two).locallyIntegrableOn _,
      (m2.locallyIntegrable one_le_two).locallyIntegrableOn _, fun ψ hψ hc _ => ?_⟩
    have hd : ContDiff ℝ ∞ fun x => fderiv ℝ ψ x (e j) :=
      (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    refine tendsto_nhds_unique (t1 _ hd (hc.fderiv_apply ℝ (e j))) ?_
    refine (t2 ψ hψ hc).neg.congr fun n => ?_
    have h := (weakDeriv_smooth (contDiff_iterD (d := e) (hf n).1 J) j).2.2 ψ hψ hc (subset_univ _)
    rw [h]
    rfl
  · rw [sobNorm, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    refine (Finset.sum_le_card_nsmul _ _ (B : ℝ≥0∞) fun J _ => (hVm _ ?_).2.1).trans_eq
      (by simp)
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)

end Magnetic.FiniteOrder
