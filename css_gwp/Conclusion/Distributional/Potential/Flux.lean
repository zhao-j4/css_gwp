module

public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Caloric.Evolution
import css_gwp.Conclusion.Distributional.HeatDivPot.Pairing
import css_gwp.Caloric.Slices.Connection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The pairing of the connection with gradients

For a caloric extension, `∑_l ∫ A_l(s) ∂_lψ` does not depend on `s ∈ (0, S]`: it equals its value
`∑_l ∫ A_l ∂_lψ` at the data. This is `∂_s ∂^ℓA_ℓ = ∂^ℓ∂^kF_{kℓ} = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic

/-- The pairing of a solution of the Yang–Mills heat flow in caloric gauge with the gradient of a
test function is constant in heat-time. -/
private lemma flux_hasDerivAt {T : ℝ} {B : HConn} (hB : ContDiffOn ℝ ∞ B (slab T))
    (hder : ∀ r ∈ Ioo 0 T, ∀ (x : Plane) (l : Fin 2), HasDerivAt (fun r => B (r, x) (ex l))
      (∑ k, fderiv ℝ (curv B (ex k) (ex l)) (r, x) (ex k)) r)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun r => ∑ l, ∫ x, B (r, x) (ex l) * fderiv ℝ ψ x (e l)) 0 r := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hcomp : ∀ l, ContDiffOn ℝ ∞ (fun z => B z (ex l)) (slab T) := fun l =>
    hB.clm_apply contDiffOn_const
  have hcurv : ∀ k l, ContDiffOn ℝ ∞ (curv B (ex k) (ex l)) (slab T) := fun k l => by
    have h : ∀ v w : HPlane, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => B y w) z v) (slab T) :=
      fun v w => ((hB.clm_apply contDiffOn_const).fderiv_of_isOpen hopen (by simp)).clm_apply
        contDiffOn_const
    exact (h _ _).sub (h _ _)
  have hG : ∀ l, ContinuousOn
      (fun z => ∑ k, fderiv ℝ (curv B (ex k) (ex l)) z (ex k)) (slab T) := fun l =>
    continuousOn_finsetSum _ fun k _ =>
      ((hcurv k l).continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
  have hdψ : ∀ l, ContDiff ℝ ∞ fun x => fderiv ℝ ψ x (e l) := fun l => contDiff_dirDeriv hψ (e l)
  have hdψc : ∀ l, HasCompactSupport fun x => fderiv ℝ ψ x (e l) := fun l =>
    hc.fderiv_apply ℝ (e l)
  have hslice : ∀ (u : HPlane → ℝ), ContDiffOn ℝ ∞ u (slab T) → ∀ t ∈ Ioo 0 T,
      ContDiff ℝ ∞ (fun x : Plane => u (t, x)) := by
    intro u hu t ht
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact (hu.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).comp x
      (contDiff_prodMk_right t).contDiffAt
  have hfd : ∀ (u : HPlane → ℝ), ContDiffOn ℝ ∞ u (slab T) → ∀ t ∈ Ioo 0 T, ∀ (x : Plane)
      (j : Fin 2), fderiv ℝ (fun y : Plane => u (t, y)) x (e j) = fderiv ℝ u (t, x) (ex j) := by
    intro u hu t ht x j
    have h1 := ((hu.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    rw [show (fun y : Plane => u (t, y)) = u ∘ (Prod.mk t) from rfl, h1.fderiv]
    rfl
  -- differentiation under the integral sign
  have hd : ∀ l, HasDerivAt (fun r => ∫ x, B (r, x) (ex l) * fderiv ℝ ψ x (e l))
      (∫ x, (∑ k, fderiv ℝ (curv B (ex k) (ex l)) (r, x) (ex k)) * fderiv ℝ ψ x (e l)) r := by
    intro l
    set I : Set ℝ := Icc (r / 2) ((r + T) / 2) with hI
    have hIsub : I ⊆ Ioo 0 T := fun t ht =>
      ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩
    have hInhds : I ∈ 𝓝 r := Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])
    set K := tsupport fun x => fderiv ℝ ψ x (e l)
    have hK : IsCompact K := hdψc l
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      ((hG l).mono (prod_mono hIsub (subset_univ K)))
    have hcont : ∀ t ∈ Ioo 0 T, Continuous fun x => B (t, x) (ex l) * fderiv ℝ ψ x (e l) :=
      fun t ht => (hslice _ (hcomp l) t ht).continuous.mul (hdψ l).continuous
    have hGs : ∀ t ∈ Ioo 0 T, Continuous fun x =>
        ∑ k, fderiv ℝ (curv B (ex k) (ex l)) (t, x) (ex k) := fun t ht =>
      (hG l).comp_continuous (by fun_prop) fun x => ⟨ht, mem_univ x⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun t x => (∑ k, fderiv ℝ (curv B (ex k) (ex l)) (t, x) (ex k)) *
        fderiv ℝ ψ x (e l))
      (bound := fun x => M * ‖fderiv ℝ ψ x (e l)‖) hInhds ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using (hcont t ht).aestronglyMeasurable
    · exact (hcont r hr).integrable_of_hasCompactSupport (hdψc l).mul_left
    · exact ((hGs r hr).mul (hdψ l).continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun x t ht => ?_
      rw [norm_mul]
      by_cases hx : x ∈ K
      · exact mul_le_mul_of_nonneg_right (hM (t, x) ⟨ht, hx⟩) (norm_nonneg _)
      · have h0 : fderiv ℝ ψ x (e l) = 0 := image_eq_zero_of_notMem_tsupport
          (f := fun x => fderiv ℝ ψ x (e l)) hx
        simp [h0]
    · exact (((hdψ l).continuous.integrable_of_hasCompactSupport (hdψc l)).norm).const_mul M
    · exact Eventually.of_forall fun x t ht => (hder t (hIsub ht) x l).mul_const _
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hd l).congr_deriv ?_
  -- integration by parts and antisymmetry
  set F : Fin 2 → Fin 2 → Plane → ℝ := fun k l x => curv B (ex k) (ex l) (r, x) with hF
  have hFs : ∀ k l, ContDiff ℝ ∞ (F k l) := fun k l => hslice _ (hcurv k l) r hr
  set J : Fin 2 → Fin 2 → ℝ := fun k l =>
    ∫ x, F k l x * fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e k) with hJ
  have h1 : ∀ l, ∫ x, (∑ k, fderiv ℝ (curv B (ex k) (ex l)) (r, x) (ex k)) * fderiv ℝ ψ x (e l)
      = -∑ k, J k l := by
    intro l
    have e1 : (fun x => (∑ k, fderiv ℝ (curv B (ex k) (ex l)) (r, x) (ex k)) *
        fderiv ℝ ψ x (e l)) = fun x => ∑ k, fderiv ℝ (F k l) x (e k) * fderiv ℝ ψ x (e l) := by
      funext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hF, hfd _ (hcurv k l) r hr]
    rw [e1, integral_finsetSum, ← Finset.sum_neg_distrib]
    · exact Finset.sum_congr rfl fun k _ => integral_dirDeriv_mul (hFs k l) (hdψ l) (hdψc l) (e k)
    · exact fun k _ => ((contDiff_dirDeriv (hFs k l) (e k)).continuous.mul
        (hdψ l).continuous).integrable_of_hasCompactSupport (hdψc l).mul_left
  have hanti : ∀ k l, J k l = -J l k := by
    intro k l
    simp only [hJ]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h2 : F k l x = -F l k x := by simp only [hF, curv]; ring
    change F k l x * _ = -(F l k x * _)
    rw [h2, dirDeriv_comm hψ (e k) (e l), neg_mul]
  rw [Fin.sum_univ_two, h1, h1]
  simp only [Fin.sum_univ_two]
  linarith [hanti 0 0, hanti 0 1, hanti 1 1]

/-- **The divergence of the connection is constant in heat-time**, tested against a gradient:
`∑_l ∫ A_l(s) ∂_lψ = ∑_l ∫ A_l ∂_lψ` for a caloric extension and `0 < s ≤ S`. -/
public theorem CaloricExt.sum_integral_conn_mul_fderiv {lam S : ℝ} (E : CaloricExt lam S)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) :
    ∑ l, ∫ x, E.conn s l x * fderiv ℝ ψ x (e l) =
      ∑ l, ∫ x, E.X.a l x * fderiv ℝ ψ x (e l) := by
  obtain ⟨T, hT, f⟩ := E.smoothExt.flow
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hT⟩
  have hT0 : 0 < T := hs.1.trans hsT.2
  set Φ : ℝ → ℝ := fun r => ∑ l, ∫ x, E.B (r, x) (ex l) * fderiv ℝ ψ x (e l) with hΦ
  have hΦd : ∀ r ∈ Ioo 0 T, HasDerivAt Φ 0 r := fun r hr =>
    flux_hasDerivAt f.ym.smooth (fun t ht x l => f.hasDerivAt_conn ht x l) hψ hc hr
  have hconst : ∀ r ∈ Ioo 0 T, Φ r = Φ s := fun r hr =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hΦd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hΦd t ht).deriv) hr hsT
  have hdψ : ∀ l, Continuous fun x => fderiv ℝ ψ x (e l) := fun l =>
    (contDiff_dirDeriv hψ (e l)).continuous
  have hdψc : ∀ l, HasCompactSupport fun x => fderiv ℝ ψ x (e l) := fun l =>
    hc.fderiv_apply ℝ (e l)
  have hBc : ∀ r ∈ Ioo 0 T, ∀ l, Continuous fun x => E.B (r, x) (ex l) := by
    intro r hr l
    exact (f.ym.smooth.clm_apply (contDiffOn_const (c := ex l))).continuousOn.comp_continuous
      (by fun_prop : Continuous fun x : Plane => ((r, x) : HPlane))
      fun x => ⟨hr, mem_univ x⟩
  have hint : ∀ (g : Plane → ℝ), LocallyIntegrable g → ∀ l,
      Integrable fun x => g x * fderiv ℝ ψ x (e l) := fun g hg l =>
    hg.integrable_smul_right_of_hasCompactSupport (hdψ l) (hdψc l)
  have hYa : ∀ l, LocallyIntegrable (E.Y.a l) := fun l =>
    (E.Y.memLp_a l).locallyIntegrable (by norm_num)
  -- the limit at heat-time zero
  have hlim : Tendsto Φ (𝓝[>] 0) (𝓝 (∑ l, ∫ x, E.Y.a l x * fderiv ℝ ψ x (e l))) := by
    refine tendsto_finsetSum _ fun l _ => ?_
    set K := tsupport fun x => fderiv ℝ ψ x (e l) with hKd
    have hK : IsCompact K := hdψc l
    obtain ⟨M, hM⟩ := (hdψc l).exists_bound_of_continuous (hdψ l)
    have h0 := f.trace_a l K hK
    have h1 : Tendsto (fun r => M * (eLpNorm (fun x => E.B (r, x) (ex l) - E.Y.a l x) 1
        (volume.restrict K)).toReal) (𝓝[>] 0) (𝓝 0) := by
      have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0).const_mul M
      rwa [ENNReal.toReal_zero, mul_zero] at h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [Ioo_mem_nhdsGT hT0] with r hr
    have hBl : LocallyIntegrable fun x => E.B (r, x) (ex l) := (hBc r hr l).locallyIntegrable
    have hdiff : Integrable (fun x => E.B (r, x) (ex l) - E.Y.a l x) (volume.restrict K) :=
      (hBl.sub (hYa l)).integrableOn_isCompact hK
    rw [← integral_sub (hint _ hBl l) (hint _ (hYa l) l)]
    have hsupp : ∀ x, x ∉ K → E.B (r, x) (ex l) * fderiv ℝ ψ x (e l) -
        E.Y.a l x * fderiv ℝ ψ x (e l) = 0 := fun x hx => by
      have h0 : fderiv ℝ ψ x (e l) = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun x => fderiv ℝ ψ x (e l)) hx
      simp [h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      eLpNorm_one_eq_lintegral_eNorm hdiff.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hdiff.aestronglyMeasurable, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hdiff.norm.const_mul M) (Eventually.of_forall fun x => ?_)
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hΦs : Φ s = ∑ l, ∫ x, E.Y.a l x * fderiv ℝ ψ x (e l) := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [Ioo_mem_nhdsGT hT0] with r hr using (hconst r hr).symm
  -- the gauge part
  have hdχ : ∀ l, LocallyIntegrable (E.g.dχ l) := fun l =>
    (E.g.memLp_d l).locallyIntegrable (by norm_num)
  have h1 : ∀ l, ∫ x, E.conn s l x * fderiv ℝ ψ x (e l) =
      (∫ x, E.B (s, x) (ex l) * fderiv ℝ ψ x (e l)) +
        ∫ x, E.g.dχ l x * fderiv ℝ ψ x (e l) := by
    intro l
    rw [← integral_add (hint _ (hBc s hsT l).locallyIntegrable l) (hint _ (hdχ l) l)]
    exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
  have h2 : ∀ l, ∫ x, E.X.a l x * fderiv ℝ ψ x (e l) =
      (∫ x, E.Y.a l x * fderiv ℝ ψ x (e l)) + ∫ x, E.g.dχ l x * fderiv ℝ ψ x (e l) := by
    intro l
    rw [← integral_add (hint _ (hYa l) l) (hint _ (hdχ l) l)]
    refine integral_congr_ae ((E.gauge.a l).mono fun x hx => ?_)
    simp only [hx, add_mul]
  simp only [h1, h2, Finset.sum_add_distrib]
  rw [← hΦs]

end Magnetic
