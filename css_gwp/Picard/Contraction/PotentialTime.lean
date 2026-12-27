module

public import css_gwp.Picard.Contraction.PotentialBounds
import css_gwp.Picard.Fields
import css_gwp.Picard.Fields.Calc
import css_gwp.Caloric.DivCurl

/-!
# Estimates in time for the difference of two magnetic potentials

The curl free part of `w = Â - B̂` solves a heat equation and the time derivative of the divergence
free part is the divergence free part of the difference of the fluxes. This gives the bounds for `w`
of Lemma C.10 of the paper.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

namespace Pair

variable {lam T M N : ℝ} {X₀ : FEConfig} {aI bI : Fin 2 → Plane → ℝ} {φI χI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}
  (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) {D D₀ : ℝ≥0∞}

include P

/-! #### The curl free part -/

/-- The source of the heat equation for the difference of the curl free parts. -/
theorem exists_source (j : Fin 2) : ∃ g : HPlane → ℝ, HinfPath T g ∧
    (∀ z ∈ slab T, fderiv ℝ (wcf acf bcf j) z es - lap ex (wcf acf bcf j) z = g z) ∧
    ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => g (r, x)) 2 volume ≤
      (∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) - fluxK b χ i (r, x)) 2 volume) +
        eLpNorm (fun x => fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j))
          2 volume := by
  have hw := P.path_wcf j
  have h1 : ∀ i, HinfPath T (Magnetic.sderiv i (Magnetic.sderiv i (wcf acf bcf j))) := fun i =>
    (hw.sderiv P.pos i).sderiv P.pos i
  set g : HPlane → ℝ := fun z => Magnetic.tderiv T (wcf acf bcf j) z -
    (Magnetic.sderiv 0 (Magnetic.sderiv 0 (wcf acf bcf j)) z +
      Magnetic.sderiv 1 (Magnetic.sderiv 1 (wcf acf bcf j)) z) with hg
  have hgp : HinfPath T g := (hw.tderiv P.pos).sub ((h1 0).add (h1 1))
  have heq : ∀ z ∈ slab T, fderiv ℝ (wcf acf bcf j) z es - lap ex (wcf acf bcf j) z = g z := by
    intro z hz
    have h2 : ∀ i, Magnetic.sderiv i (Magnetic.sderiv i (wcf acf bcf j)) z =
        fderiv ℝ (fun y => fderiv ℝ (wcf acf bcf j) y (ex i)) z (ex i) := fun i => by
      rw [sderiv_eq (hw.sderiv P.pos i).1 i z hz]
      congr 1
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [(isOpen_slab_picard T).mem_nhds hz] with y hy
      exact sderiv_eq hw.1 i y hy
    simp only [hg, tderiv_eq hw.1 z hz, h2, lap, Fin.sum_univ_two]
  refine ⟨g, hgp, heq, fun r hr => ?_⟩
  obtain ⟨Kdf, Kcf, hK, hae⟩ := P.step.heat_ae r hr
  obtain ⟨Kdf', Kcf', hK', hae'⟩ := P.step'.heat_ae r hr
  have hH := hK.sub_smul hK' 1
  simp only [one_mul] at hH
  have hG := P.hinf_gauss_sub
  have hgae : (fun x : Plane => g (r, x)) =ᵐ[volume] (fun x => Kcf j x - Kcf' j x) +
      fun x => fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j) := by
    filter_upwards [hae j, hae' j] with x h3 h4
    have z : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ _⟩
    have h5 : g (r, x) = slabHeat (acf j) (r, x) - slabHeat (bcf j) (r, x) := by
      rw [← heq _ z]
      exact slabHeat_sub (isOpen_slab_picard T) (P.step.contDiffOn_acf j)
        (P.step'.contDiffOn_acf j) z
    simp only [Pi.add_apply]
    rw [h5, h3, h4]
    ring
  rw [eLpNorm_congr_ae hgae]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
  exact (hH.eLpNorm_le j).2

theorem source_le (S : Small T aI φI a φ bI χI b χ D D₀) {r : ℝ} (hr : r ∈ Ioo 0 T)
    (j : Fin 2) :
    (∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) - fluxK b χ i (r, x)) 2 volume) +
        eLpNorm (fun x => fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j))
          2 volume ≤ ENNReal.ofReal (6 * M) * D + D₀ := by
  have hM := P.M_nonneg
  refine add_le_add ?_ (P.gauss_d_le S j)
  rw [Fin.sum_univ_two]
  refine (add_le_add (P.flux_sub_le S hr 0) (P.flux_sub_le S hr 1)).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

theorem source_unif {r : ℝ} (hr : r ∈ Ioo 0 T) (j : Fin 2) :
    (∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) - fluxK b χ i (r, x)) 2 volume) +
        eLpNorm (fun x => fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j))
          2 volume ≤ ENNReal.ofReal (12 * M ^ 2 + 2 * N) := by
  have hN := P.N_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (P.gauss_d_unif j)
  rw [Fin.sum_univ_two]
  refine (add_le_add (P.flux_sub_le_unif hr 0) (P.flux_sub_le_unif hr 1)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! #### The initial time -/

/-- At `t = 0` the two parts of `w` are the Helmholtz decomposition of `aI - bI`. -/
theorem helmholtz_zero :
    IsHelmholtz 2 (fun k x => aI k x - bI k x) (fun k x => wdf adf acf bdf bcf k (0, x))
      (fun k x => wcf acf bcf k (0, x)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, P.pos.le⟩
  have hB : ∀ k, Hinf fun x => wdf adf acf bdf bcf k (0, x) := fun k =>
    HinfPath.slice P.pos (P.path_wdf k) 0 h0
  have hC : ∀ k, Hinf fun x => wcf acf bcf k (0, x) := fun k =>
    HinfPath.slice P.pos (P.path_wcf k) 0 h0
  have hcl : (Icc 0 T ×ˢ (univ : Set Plane)) ⊆ closure (slab T) := by
    rw [slab, closure_prod_eq, closure_Ioo P.pos.ne, closure_univ]
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) := slab_subset_closed T
  have hdiv : EqOn (fun z => Magnetic.sderiv 0 (wdf adf acf bdf bcf 0) z +
      Magnetic.sderiv 1 (wdf adf acf bdf bcf 1) z) (fun _ => 0) (Icc 0 T ×ˢ univ) := by
    refine EqOn.of_subset_closure (s := slab T) (fun z hz => ?_)
      ((((P.path_wdf 0).sderiv P.pos 0).1.continuousOn).add
        (((P.path_wdf 1).sderiv P.pos 1).1.continuousOn)) continuousOn_const hsub hcl
    obtain ⟨r, x⟩ := z
    have h1 := P.step.div_adf _ hz
    have h2 := P.step'.div_adf _ hz
    change fderiv ℝ (fun y => wdf adf acf bdf bcf 0 (r, y)) x (e 0) +
      fderiv ℝ (fun y => wdf adf acf bdf bcf 1 (r, y)) x (e 1) = 0
    rw [P.wdf_slice_diff hz.1, P.wdf_slice_diff hz.1]
    linarith
  have hcurl : EqOn (fun z => Magnetic.sderiv 0 (wcf acf bcf 1) z -
      Magnetic.sderiv 1 (wcf acf bcf 0) z) (fun _ => 0) (Icc 0 T ×ˢ univ) := by
    refine EqOn.of_subset_closure (s := slab T) (fun z hz => ?_)
      ((((P.path_wcf 1).sderiv P.pos 0).1.continuousOn).sub
        (((P.path_wcf 0).sderiv P.pos 1).1.continuousOn)) continuousOn_const hsub hcl
    obtain ⟨r, x⟩ := z
    have h1 := P.step.curl_acf _ hz
    have h2 := P.step'.curl_acf _ hz
    change fderiv ℝ (fun y => wcf acf bcf 1 (r, y)) x (e 0) -
      fderiv ℝ (fun y => wcf acf bcf 0 (r, y)) x (e 1) = 0
    rw [P.wcf_slice_diff hz.1, P.wcf_slice_diff hz.1]
    linarith
  refine ⟨fun k => (hB k).2 [], fun k => (hC k).2 [], fun k => ae_of_all _ fun x => ?_,
    fun η hη hc => ?_, fun η hη hc => ?_⟩
  · simp only [wdf, wpot]
    rw [(P.step.init P.pos).1, (P.step'.init P.pos).1]
    ring
  · have h := weak_of_classical (s := 1) (hB 0).1 (hB 1).1 (v := e 0) (w := e 1)
      (fun x => by
        rw [one_mul]
        exact hdiv (x := (0, x)) ⟨h0, mem_univ _⟩) hη hc
    simpa only [one_mul] using h
  · have h := weak_of_classical (s := -1) (hC 1).1 (hC 0).1 (v := e 0) (w := e 1)
      (fun x => by
        rw [neg_one_mul, ← sub_eq_add_neg]
        exact hcurl (x := (0, x)) ⟨h0, mem_univ _⟩) hη hc
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem sum_data_le : ∑ k, eLpNorm (fun x => aI k x - bI k x) 2 volume ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) P.close
  refine le_trans ?_ (Finset.single_le_sum (f := fun n =>
    gradNorm n 2 fun x => aI k x - bI k x) (fun _ _ => zero_le)
    (Finset.mem_range.2 (show 0 < 3 by norm_num)))
  rw [gradNorm_zero']

theorem wcf_zero_le (S : Small T aI φI a φ bI χI b χ D D₀) (j : Fin 2) :
    eLpNorm (fun x : Plane => wcf acf bcf j (0, x)) 2 volume ≤ D₀ ∧
      eLpNorm (fun x : Plane => wcf acf bcf j (0, x)) 2 volume ≤ 1 := by
  have h := (P.helmholtz_zero.eLpNorm_le j).2
  exact ⟨h.trans (le_self_add.trans S.data), h.trans P.sum_data_le⟩

theorem wdf_zero_le (S : Small T aI φI a φ bI χI b χ D D₀) (j : Fin 2) :
    eLpNorm (fun x : Plane => wdf adf acf bdf bcf j (0, x)) 2 volume ≤ D₀ ∧
      eLpNorm (fun x : Plane => wdf adf acf bdf bcf j (0, x)) 2 volume ≤ 1 := by
  have h := (P.helmholtz_zero.eLpNorm_le j).1
  exact ⟨h.trans (le_self_add.trans S.data), h.trans P.sum_data_le⟩

theorem grad_wcf_zero_le (j l : Fin 2) :
    eLpNorm (fun x => fderiv ℝ (fun y => wcf acf bcf j (0, y)) x (e l)) 2 volume ≤ 8 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, P.pos.le⟩
  have hA : ∀ k, Hinf fun x => aI k x - bI k x := fun k => by
    have h := ((hinfPath_space (T := T) (P.step.datum.a k)).sub
      (hinfPath_space (P.step'.datum.a k))).slice P.pos 0 h0
    refine (show (fun x => aI k x - bI k x) = _ from ?_) ▸ h
    funext x
    ring
  have h := helmholtz_gradNorm_le P.helmholtz_zero hA
    (fun k => (HinfPath.slice P.pos (P.path_wdf k) 0 h0).1)
    (fun k => (HinfPath.slice P.pos (P.path_wcf k) 0 h0).1) 1
  have hr : ∑ k, gradNorm 1 2 (fun x => aI k x - bI k x) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) P.close
    exact Finset.single_le_sum (f := fun n => gradNorm n 2 fun x => aI k x - bI k x)
      (fun _ _ => zero_le) (Finset.mem_range.2 (show 1 < 3 by norm_num))
  have h8 : ∑ k, (gradNorm 1 2 (fun x => wdf adf acf bdf bcf k (0, x)) +
      gradNorm 1 2 (fun x => wcf acf bcf k (0, x))) ≤ 8 :=
    h.trans ((mul_le_mul_right hr _).trans_eq (mul_one _))
  refine le_trans ?_ h8
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
  refine le_add_left ?_
  rw [gradNorm_one']
  exact Finset.single_le_sum (f := fun i => eLpNorm (fun x =>
    fderiv ℝ (fun y => wcf acf bcf j (0, y)) x (e i)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ l)

/-! #### The divergence free part -/

theorem dt_wdf_le {r : ℝ} (hr : r ∈ Ioo 0 T) (j : Fin 2) :
    eLpNorm (fun x : Plane => Magnetic.tderiv T (wdf adf acf bdf bcf j) (r, x)) 2 volume ≤
      ∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) - fluxK b χ i (r, x)) 2 volume := by
  obtain ⟨Kcf, hK⟩ := P.step.transport P.prev r hr
  obtain ⟨Kcf', hK'⟩ := P.step'.transport P.prev' r hr
  have hH := hK.sub_smul hK' 1
  simp only [one_mul] at hH
  have e1 : (fun x : Plane => Magnetic.tderiv T (wdf adf acf bdf bcf j) (r, x)) =
      fun x => fderiv ℝ (adf j) (r, x) es - fderiv ℝ (bdf j) (r, x) es := by
    funext x
    have z : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ _⟩
    have hn := (isOpen_slab_picard T).mem_nhds z
    rw [tderiv_eq (P.path_wdf j).1 _ z, wdf_apply, fderiv_fun_sub
      (((P.step.contDiffOn_adf j).contDiffAt hn).differentiableAt (by simp))
      (((P.step'.contDiffOn_adf j).contDiffAt hn).differentiableAt (by simp))]
    rfl
  rw [e1]
  exact (hH.eLpNorm_le j).1

/-- `‖w^df(t) - w^df(0)‖₂` is bounded by `t` times a bound for the difference of the fluxes. -/
theorem wdf_sub_le {t : ℝ} (ht : t ∈ Ioo 0 T) (j : Fin 2) {B : ℝ≥0∞}
    (hB : ∀ r ∈ Ioo 0 T, ∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) -
      fluxK b χ i (r, x)) 2 volume ≤ B) :
    eLpNorm (fun x : Plane => wdf adf acf bdf bcf j (t, x) - wdf adf acf bdf bcf j (0, x))
      2 volume ≤ B * ENNReal.ofReal T := by
  have hp := P.path_wdf j
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, P.pos.le⟩
  have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have h := eLpNorm_two_le_of_le_lintegral (a := 0) (b := t)
    (h := Magnetic.tderiv T (wdf adf acf bdf bcf j))
    (k := fun x => wdf adf acf bdf bcf j (t, x) - wdf adf acf bdf bcf j (0, x)) (M := B)
    ((hp.tderiv P.pos).1.continuousOn.mono (prod_mono (Icc_subset_Icc_right ht.2.le) subset_rfl))
    (((HinfPath.slice P.pos hp t htc).1.continuous.sub
      (HinfPath.slice P.pos hp 0 h0).1.continuous).aestronglyMeasurable)
    (fun x => hp.enorm_sub_le_lintegral P.pos h0 htc ht.1.le x)
    (fun r hr => by
      have hr' : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      exact (P.dt_wdf_le hr' j).trans (hB r hr'))
  rw [sub_zero] at h
  exact h.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ht.2.le) _)

end Pair

end Magnetic.Contraction
