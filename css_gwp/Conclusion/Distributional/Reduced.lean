module

public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Caloric.GeneralMetric
import css_gwp.Conclusion.Distributional.Ampere
import css_gwp.Conclusion.Distributional.HeatDivPot.Pairing
import css_gwp.Conclusion.Distributional.Potential.Basic
import css_gwp.Conclusion.Distributional.Potential.Flux
import css_gwp.Introduction.Topology
import css_gwp.Conclusion.Distributional.Limit.Pairings

/-!
# The reduced equations give a solution in caloric-temporal gauge

A path solving the equations at `s = 0` with the electric potential `FEConfig.elecPot` is, together
with its caloric extensions, a finite-energy solution in caloric-temporal gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A continuous path in `𝔈` has continuous caloric extensions. -/
private theorem reduced_continuousE1 {lam S : ℝ} (hlam : 0 < lam) {I : Set ℝ}
    {X : ℝ → FEConfig} (hX : ContinuousOn X I) {E : ℝ → CaloricExt lam S}
    (hE : ∀ t, (E t).X = X t) : CaloricExt.ContinuousE1 I E := by
  intro N M t ht
  have h0 : Tendsto (fun r => edist (X r) (X t)) (𝓝[I] t) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hX t ht)
  have hd : Tendsto (fun r => distE (X r) (X t)) (𝓝[I] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun r => distE_le_edist _ _
  have hG : Tendsto (fun r => eLpNorm (fun x => (X r).G x - (X t).G x) ⊤ volume) (𝓝[I] t)
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun r => le_add_self.trans_eq (FEConfig.edist_def _ _).symm
  set K : ℝ≥0 := (∑ k, eLpNorm ((X t).a k) 4 volume).toNNReal + 1 with hK
  have hfin : ∑ k, eLpNorm ((X t).a k) 4 volume ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k _ => ((X t).memLp_a k).eLpNorm_ne_top
  have hKc : (K : ℝ≥0∞) = (∑ k, eLpNorm ((X t).a k) 4 volume) + 1 := by
    rw [hK, ENNReal.coe_add, ENNReal.coe_toNNReal hfin, ENNReal.coe_one]
  have hKt : ∀ k, eLpNorm ((E t).X.a k) 4 volume ≤ K := fun k => by
    rw [hE, hKc]
    exact (Finset.single_le_sum (f := fun k => eLpNorm ((X t).a k) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_self_add
  obtain ⟨C, hC⟩ := CaloricExt.dist1_le_distE (S := S) hlam K N M
  have hKr : ∀ᶠ r in 𝓝[I] t, ∀ k, eLpNorm ((E r).X.a k) 4 volume ≤ K := by
    filter_upwards [hd.eventually_le_const zero_lt_one] with r hr k
    have h1 : eLpNorm (fun x => (X r).a k x - (X t).a k x) 4 volume ≤ 1 := by
      refine le_trans ?_ hr
      unfold distE distA
      refine le_trans ?_ (le_trans le_add_self le_self_add)
      refine le_trans ?_ le_self_add
      exact Finset.single_le_sum (f := fun k => eLpNorm (fun x => (X r).a k x - (X t).a k x) 4
        volume) (fun _ _ => zero_le) (Finset.mem_univ k)
    have e : (X r).a k = (X t).a k + fun x => (X r).a k x - (X t).a k x := by
      funext x
      simp
    rw [hE, hKc, e]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ h1)
    exact Finset.single_le_sum (f := fun k => eLpNorm ((X t).a k) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  have h1 : Tendsto (fun r => (E r).dist1 N M (E t)) (𝓝[I] t) (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hd (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hKr] with r hr
    have h3 := hC (E r) (E t) hr hKt
    rwa [hE r, hE t] at h3
  have h2 := h1.add hG
  rw [add_zero] at h2
  exact h2.congr fun r => by rw [hE r, hE t]

/-- **Reduced solutions are solutions in caloric-temporal gauge**: if `X` solves the equations at
`s = 0` with `A_t = FEConfig.elecPot` and `E t` is the caloric extension of `X t`, then
`(E, A_t)` is a finite-energy solution of (CSS) in caloric-temporal gauge. -/
theorem IsReducedCT.isSolutionCT {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsReducedCT lam S (Icc 0 T) X) {E : ℝ → CaloricExt lam S}
    (hE : ∀ t, (E t).X = X t) :
    IsSolutionCT lam S (Icc 0 T) E fun t s => (X t).elecPot S s := by
  have _ := hT
  have hdist : ∀ t ∈ Icc 0 T, Tendsto (fun r => distE (X r) (X t)) (𝓝[Icc 0 T] t) (𝓝 0) :=
    fun t ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 (h.continuousOn t ht)) (fun _ => zero_le)
      fun r => distE_le_edist _ _
  have hweak : ∀ ψ : Plane → ℝ, MemLp ψ 2 volume →
      ContinuousOn (fun p : ℝ × ℝ => ∫ x, (X p.1).elecPot S p.2 x * ψ x) (Icc 0 T ×ˢ Icc 0 S) :=
    fun ψ hψ => elecPot_continuousOn_pairing hS hdist hψ
  refine
    { continuous := reduced_continuousE1 hlam h.continuousOn hE
      memLp := fun t _ s hs => elecPot_memLp hS (X t) hs
      weak_continuous := hweak
      temporal := fun t _ => Eventually.of_forall fun x => by
        simp [FEConfig.elecPot, heatDivPot]
      heat_t := ?_
      schrodinger := fun ψ hψ hc t ht => ?_
      ampere := fun j ψ hψ hc t ht => ?_ }
  rotate_left
  · have h1 := h.schrodinger ψ hψ hc t ht
    simpa only [hE] using h1
  · have h1 := h.ampere j ψ hψ hc t ht
    simp only [hE]
    rw [FEConfig.amperePair_eq (X t) j hψ hc]
    exact h1
  intro ψ hψ hc a ha hac has b hb hbc hbs
  rw [interior_Icc] at has
  set W : ℝ → ℝ → ℝ := fun t s => ∫ x, (X t).elecPot S s x * planeLap ψ x with hW
  set V : ℝ → ℝ → ℝ := fun t s => ∫ x, (X t).elecPot S s x * ψ x with hV
  set Q : ℝ → ℝ := fun t => ∑ l, ∫ x, (X t).a l x * fderiv ℝ ψ x (e l) with hQ
  set D : ℝ → ℝ := fun t => elecPotDrift S (X t) ψ with hD
  have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
  have hΔ2 : MemLp (planeLap ψ) 2 volume :=
    (contDiff_planeLap hψ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_planeLap hc)
  have hdψ : ∀ l, ContDiff ℝ ∞ fun x => fderiv ℝ ψ x (e l) := fun l => contDiff_dirDeriv hψ (e l)
  have hdψc : ∀ l, HasCompactSupport fun x => fderiv ℝ ψ x (e l) := fun l =>
    hc.fderiv_apply ℝ (e l)
  -- `D` is continuous
  have hIoo : ∀ t ∈ Ioo 0 T, Icc 0 T ∈ 𝓝 t := fun t ht => Icc_mem_nhds ht.1 ht.2
  have hDc : ContinuousOn D (Ioo 0 T) := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hd : Tendsto (fun r => distE (X r) (X t)) (𝓝 t) (𝓝 0) := by
      have := hdist t htI
      rwa [nhdsWithin_eq_nhds.2 (hIoo t ht)] at this
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ =>
      tendsto_distE_elecField_weight hd j (hdψ j).continuous (hdψc j)
    have h2 := elecPot_tendsto_pairing (σ := fun _ => (0 : ℝ)) (s := 0) hS hd
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_const_nhds
        (Eventually.of_forall fun _ => left_mem_Icc.2 hS.le)) (left_mem_Icc.2 hS.le) hΔ2
    have e : ∀ r, D r = (∑ j, ∫ x, (X r).elecField j x * fderiv ℝ ψ x (e j)) - W r 0 := by
      intro r
      simp only [hD, hW, elecPot_zero_planeLap hS (X r) hψ hc]
      ring
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rw [funext e]
    exact h1.sub h2
  -- the time derivative of `Q`
  have hQd : ∀ t ∈ Ioo 0 T, HasDerivAt Q (D t) t := by
    intro t ht
    have h1 : ∀ l, HasDerivAt (fun r => ∫ x, (X r).a l x * fderiv ℝ ψ x (e l))
        ((∫ x, (X t).elecField l x * fderiv ℝ ψ x (e l)) - ∫ x, (X t).elecPot S 0 x *
          fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e l)) t := fun l =>
      h.ampere l _ (hdψ l) (hdψc l) t (by rwa [interior_Icc])
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => h1 l).congr_deriv ?_
    have hi : ∀ l : Fin 2, Integrable (fun x => (X t).elecPot S 0 x *
        fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e l)) volume := by
      intro l
      have hm : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e l)) 2 volume :=
        (contDiff_dirDeriv (hdψ l) (e l)).continuous.memLp_of_hasCompactSupport
          ((hdψc l).fderiv_apply ℝ (e l))
      exact (elecPot_memLp hS (X t) (left_mem_Icc.2 hS.le)).integrable_mul hm
    have h2 : ∑ l : Fin 2, ∫ x, (X t).elecPot S 0 x *
        fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e l) = W t 0 := by
      rw [← integral_finsetSum _ fun l _ => hi l]
      simp only [hW, planeLap, Finset.mul_sum]
    rw [Finset.sum_sub_distrib, h2]
    simp only [hW, hD, elecPot_zero_planeLap hS (X t) hψ hc]
    ring
  -- the inner integral
  have haIoo : ∀ t, t ∉ Ioo 0 T → a t = 0 ∧ deriv a t = 0 := fun t ht =>
    ⟨image_eq_zero_of_notMem_tsupport fun h' => ht (has h'),
      image_eq_zero_of_notMem_tsupport fun h' => ht (has (tsupport_deriv_subset h'))⟩
  have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hbc
  have inner : ∀ t, (∫ s, (a t * deriv b s * (∫ x, (X t).elecPot S s x * ψ x) +
      a t * b s * (∫ x, (X t).elecPot S s x * planeLap ψ x) -
      deriv a t * b s * ∑ l, ∫ x, (E t).conn s l x * fderiv ℝ ψ x (e l))) =
      -(∫ s, b s) * (a t * D t + deriv a t * Q t) := by
    intro t
    by_cases ht : t ∈ Ioo 0 T
    swap
    · simp [(haIoo t ht).1, (haIoo t ht).2]
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hcs : ∀ (φ : Plane → ℝ), MemLp φ 2 volume →
        ContinuousOn (fun s => ∫ x, (X t).elecPot S s x * φ x) (Icc 0 S) := fun φ hφ =>
      ContinuousOn.comp (g := fun p : ℝ × ℝ => ∫ x, (X p.1).elecPot S p.2 x * φ x)
        (f := fun s : ℝ => (t, s)) (hweak φ hφ) (Continuous.prodMk_right t).continuousOn
        fun s hs => mk_mem_prod htI hs
    have hmul : ∀ (g W : ℝ → ℝ), Continuous g → tsupport g ⊆ Ioo 0 S → HasCompactSupport g →
        ContinuousOn W (Icc 0 S) → Integrable fun s => g s * W s := by
      intro g W hg hgs hgc hW
      exact ((hg.continuousOn.mul (hW.mono Ioo_subset_Icc_self)).continuous_of_tsupport_subset
        isOpen_Ioo (tsupport_mul_subset_left.trans hgs)).integrable_of_hasCompactSupport
        hgc.mul_right
    have hb' : Continuous (deriv b) := hb.continuous_deriv (by simp)
    have i1 := hmul _ _ hb' (tsupport_deriv_subset.trans hbs) hbc.deriv (hcs ψ hψ2)
    have i2 := hmul _ _ hb.continuous hbs hbc (hcs _ hΔ2)
    have ibp : ∫ s, (deriv b s * V t s + b s * (W t s + D t)) = 0 := by
      refine elecPot_line_ibp hb hbc hbs (fun s hs => ?_)
        (((hcs _ hΔ2).mono Ioo_subset_Icc_self).add continuousOn_const)
      exact elecPot_hasDerivAt hs (X t) hψ hc
    have e1 : (fun s => deriv b s * V t s + b s * (W t s + D t)) =
        fun s => (deriv b s * V t s + b s * W t s) + b s * D t := by
      funext s
      ring
    have i12 : Integrable fun s => deriv b s * V t s + b s * W t s := i1.add i2
    rw [e1, integral_add i12 (hbi.mul_const _), integral_mul_const] at ibp
    have e2 : (fun s => a t * deriv b s * (∫ x, (X t).elecPot S s x * ψ x) +
        a t * b s * (∫ x, (X t).elecPot S s x * planeLap ψ x) -
        deriv a t * b s * ∑ l, ∫ x, (E t).conn s l x * fderiv ℝ ψ x (e l)) =
        fun s => a t * (deriv b s * V t s + b s * W t s) - deriv a t * Q t * b s := by
      funext s
      by_cases hs : s ∈ Ioo 0 S
      · rw [(E t).sum_integral_conn_mul_fderiv hψ hc (Ioo_subset_Ioc_self hs), hE t]
        simp only [hV, hW, hQ]
        ring
      · have h0 : b s = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (hbs h')
        rw [h0]
        simp only [hV, hW]
        ring
    rw [e2, integral_sub (i12.const_mul _) (hbi.const_mul _), integral_const_mul,
      integral_const_mul]
    linear_combination (a t) * ibp
  simp only [inner]
  rw [integral_const_mul]
  have hzero : ∫ t, (deriv a t * Q t + a t * D t) = 0 := by
    refine elecPot_line_ibp ha hac has (fun t ht => hQd t ht) hDc
  have e3 : (fun t => a t * D t + deriv a t * Q t) = fun t => deriv a t * Q t + a t * D t := by
    funext t
    ring
  rw [e3, hzero, mul_zero]

end Magnetic
