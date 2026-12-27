module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Picard.Defs
public import css_gwp.Caloric.ExtDefs
import css_gwp.Gauge.Bounds.Common
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Gauge.HalfNorm
import css_gwp.Tension.Slice
import css_gwp.Caloric.Uniqueness
import css_gwp.Magnetic.Helmholtz
import css_gwp.Gauge.CaloricBound

/-!
# Proposition 7.4, (7.7): the divergence free part of the magnetic potential

At a fixed time the solution is a caloric extension, to which Proposition 7.5 applies. The endpoint
`s = 0` follows from Fatou's lemma.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- At a fixed time, a solution in caloric gauge is a caloric extension of `X t 0`. -/
theorem IsSmoothDP.exists_caloricExt_conn {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ E : CaloricExt lam S, ∀ s ∈ Ioc 0 S, E.conn s = A.pot t s := by
  obtain ⟨B', ψ, θ, hext, -, -, hsl, h0⟩ := h.exists_caloricSlice hlam hT hS ht
  have hθ : θ = 0 := h0 hA
  have hequiv : (X t 0).Equiv (X t 0) := ⟨fun _ => EventuallyEq.rfl, EventuallyEq.rfl⟩
  refine ⟨⟨X t 0, Gauge.zero, X t 0, B', ψ, hext, hequiv.isGaugeTransform⟩, fun s hs => ?_⟩
  funext k x
  have h1 := congrFun (hsl s hs).1 x
  have h2 := congrArg (fun L : Plane →L[ℝ] ℝ => L (e k)) h1
  have h3 : (fun x : Plane => θ (s, x)) = fun _ => (0 : ℝ) := by
    rw [hθ]
    rfl
  rw [h3] at h2
  simp only [gaugeA, fderiv_const_apply, add_zero] at h2
  change B' (s, x) (ex k) + 0 = _
  rw [add_zero]
  exact h2

/-- The bound (7.7) for `0 < s ≤ S`. -/
private theorem dfB_pos {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0, ∀ (T : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (B C : Fin 2 → DSpace → ℝ) (t s : ℝ),
    0 < T → IsSmoothDP lam T S A φ X → (∀ z ∈ dboxClosed T S, A z ds = 0) →
    IsPotentialDecomp T S A B C → t ∈ Icc 0 T → s ∈ Ioc 0 S →
    ∑ k, eLpNorm (dslice (B k) t s) 4 volume +
      ∑ j, ∑ k, halfNorm (fun x => fderiv ℝ (dslice (B k) t s) x (e j)) ≤ K := by
  obtain ⟨K, hK⟩ := CaloricExt.df_bound hlam hS 0
  refine ⟨K, fun T A φ X B C t s hT h hA hBC ht hs => ?_⟩
  obtain ⟨E, hE⟩ := h.exists_caloricExt_conn hlam hT hS hA ht
  obtain ⟨Bc, Cc, hdec, -, -, hbound⟩ := hK E
  obtain ⟨hH, hBc⟩ := hdec s hs
  rw [hE s hs] at hH
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have heq : ∀ k, Bc s k = dslice (B k) t s := by
    intro k
    have hae := (hH.unique (by norm_num) (by norm_num) (hBC.helmholtz t ht s hsI) k).1
    exact ((hBc k).continuous.ae_eq_iff_eq volume
      (contDiff_slice_box (hBC.smooth_df k) hsI ht).continuous).1 hae
  have := hbound s hs
  simpa only [heq] using this

/-- **Proposition 7.4, (7.7)** (`eq:Ax-ctc-df`). -/
theorem df_bound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0, ∀ (T : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (B C : Fin 2 → DSpace → ℝ) (t s : ℝ),
    0 < T → IsSmoothDP lam T S A φ X → (∀ z ∈ dboxClosed T S, A z ds = 0) →
    IsPotentialDecomp T S A B C → t ∈ Icc 0 T → s ∈ Icc 0 S →
    ∑ k, eLpNorm (dslice (B k) t s) 4 volume +
      ∑ j, ∑ k, halfNorm (fun x => fderiv ℝ (dslice (B k) t s) x (e j)) ≤ K := by
  obtain ⟨K, hK⟩ := dfB_pos hlam hS
  refine ⟨10 * K, fun T A φ X B C t s hT h hA hBC ht hs => ?_⟩
  rcases hs.1.lt_or_eq with hs0 | rfl
  · refine (hK T A φ X B C t s hT h hA hBC ht ⟨hs0, hs.2⟩).trans ?_
    exact_mod_cast le_mul_of_one_le_left (zero_le (a := K)) (by norm_num : (1 : ℝ≥0) ≤ 10)
  set u : ℕ → ℝ := fun n => S / (n + 1) with hu
  have hu0 : ∀ n, u n ∈ Ioc 0 S := fun n => by
    refine ⟨div_pos hS (by positivity), div_le_self hS.le ?_⟩
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hulim : Tendsto u atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S
    rw [mul_zero] at this
    simpa only [hu, mul_one_div] using this
  have h0I : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  have huI : ∀ n, u n ∈ Icc 0 S := fun n => Ioc_subset_Icc_self (hu0 n)
  -- pointwise convergence of functions which are continuous on the closed box
  have hpt : ∀ g : DSpace → ℝ, ContinuousOn g (dboxClosed T S) → ∀ x : Plane,
      Tendsto (fun n => g (u n, (t, x))) atTop (𝓝 (g (0, (t, x)))) := by
    intro g hg x
    have hc : ContinuousOn (fun r : ℝ => g (r, (t, x))) (Icc 0 S) :=
      hg.comp (f := fun r : ℝ => ((r, (t, x)) : DSpace)) (by fun_prop)
        fun r hr => ⟨hr, ht, mem_univ _⟩
    exact (hc 0 h0I).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hulim, Eventually.of_forall huI⟩)
  have hcont : ∀ g : DSpace → ℝ, ContinuousOn g (dboxClosed T S) → ∀ r ∈ Icc 0 S,
      Continuous fun x : Plane => g (r, (t, x)) := fun g hg r hr =>
    hg.comp_continuous (f := fun x : Plane => ((r, (t, x)) : DSpace)) (by fun_prop)
      fun x => ⟨hr, ht, mem_univ _⟩
  have hbound := fun n => hK T A φ X B C t (u n) hT h hA hBC ht (hu0 n)
  have h4 : ∀ k, eLpNorm (dslice (B k) t 0) 4 volume ≤ K := by
    intro k
    have hg := (hBC.smooth_df k).continuousOn
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => dslice (B k) t (u n))
      (fun n => (hcont _ hg _ (huI n)).aestronglyMeasurable) (dslice (B k) t 0)
      (hcont _ hg 0 h0I).aestronglyMeasurable (Eventually.of_forall (hpt _ hg))).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans ((Finset.single_le_sum (f := fun k => eLpNorm (dslice (B k) t (u n)) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans (le_self_add.trans (hbound n)))
  have hhalf : ∀ j k, halfNorm (fun x => fderiv ℝ (dslice (B k) t 0) x (e j)) ≤ 2 * K := by
    intro j k
    have hg : ContDiffOn ℝ ∞ (dBox T S (some (some j)) (B k)) (dboxClosed T S) :=
      contDiffOn_dBox hT hS (hBC.smooth_df k) _
    have hsl : ∀ r ∈ Icc 0 S, (fun x => fderiv ℝ (dslice (B k) t r) x (e j)) =
        fun x => dBox T S (some (some j)) (B k) (r, (t, x)) := fun r hr =>
      iterD_slice_eq_boxX hT hS (hBC.smooth_df k) hr ht [j]
    rw [hsl 0 h0I]
    refine halfNorm_le_of_tendsto (fun n => hcont _ hg.continuousOn _ (huI n))
      (hpt _ hg.continuousOn) fun n => ?_
    rw [← hsl _ (huI n)]
    refine le_trans ?_ (le_add_self.trans (hbound n))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => ∑ k, halfNorm fun x => fderiv ℝ (dslice (B k) t (u n)) x (e j))
      (fun _ _ => zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum
      (f := fun k => halfNorm fun x => fderiv ℝ (dslice (B k) t (u n)) x (e j))
      (fun _ _ => zero_le) (Finset.mem_univ k)
  refine (add_le_add (Finset.sum_le_sum fun k _ => h4 k)
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hhalf j k)).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_two]
  push_cast
  ring

end Magnetic
