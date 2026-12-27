module

public import css_gwp.Magnetic.HeatPropagator
public import css_gwp.Magnetic.ParabolicEnergy
import css_gwp.Magnetic.Heat.Initial
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.YangMillsHeatFlow

/-!
# Smoothing of the magnetic field

Along a solution of the abelian Yang–Mills heat flow with square integrable magnetic field and
initial data `F₀ ∈ L²`, the magnetic field is the heat flow of `F₀`. Hence the estimates for
`e^{sΔ}` apply to it.

## Main statements

* `magField_eq_heat`: `F₁₂(s) = e^{sΔ} F₀`.
* `magField_smoothing`: the `L^∞_s L^p_x` smoothing estimates.
* `magField_strichartz`: the `L²_{ds/s} L^p_x` estimates.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

private lemma eLpNorm_ofReal_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => (f x : ℂ)) p μ = eLpNorm f p μ :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun x => Complex.norm_real (f x))

private lemma memLp_slab_heat {S : ℝ} {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun z : HPlane => heat z.1 f z.2) 2 (volume.restrict (slab S)) := by
  have hadm : Heat.HeatAdm f := Heat.heatAdm_of_memLp one_le_two hf
  have hm : AEStronglyMeasurable (fun z : HPlane => heat z.1 f z.2)
      (volume.restrict (slab S)) :=
    aestronglyMeasurable_of_continuousOn_slab
      ((Heat.contDiffOn_heat hadm).continuousOn.mono (prod_mono Ioo_subset_Ioi_self Subset.rfl))
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hsl : (volume : Measure HPlane).restrict (slab S) =
      ((volume : Measure ℝ).restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
    rw [slab, show (volume : Measure HPlane) = (volume : Measure ℝ).prod (volume : Measure Plane)
      from rfl, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hsl] at hm ⊢
  refine ne_top_of_le_ne_top (b := ∫⁻ _s in Ioo (0 : ℝ) S, eLpNorm f 2 volume ^ 2) ?_ ?_
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hf.eLpNorm_ne_top) measure_Ioo_lt_top.ne
  · rw [lintegral_prod _ (hm.eNorm.pow_const _)]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
    have hs2 : MemLp (heat s f) 2 volume := Heat.memLp_heat hs.1 one_le_two le_rfl hf
    have h := Heat.eLpNorm_heat_le_self (F := ℂ) hf.aestronglyMeasurable hs.1 (p := 2) one_le_two
    refine le_trans (le_of_eq ?_) (pow_le_pow_left' h 2)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hs2.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num

private lemma magField_eq_heat_complex {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {F₀ : Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hF : HasMagneticData S A F₀) (hF₀ : MemLp F₀ 2 volume)
    {s : ℝ} (hs : s ∈ Ioo 0 S) (x : Plane) :
    (magField A (s, x) : ℂ) = heat s (fun y => (F₀ y : ℂ)) x := by
  set f : Plane → ℂ := fun y => (F₀ y : ℂ) with hfdef
  have hf : MemLp f 2 volume := hF₀.ofReal (K := ℂ)
  have hadm : Heat.HeatAdm f := Heat.heatAdm_of_memLp one_le_two hf
  set G : HPlane → ℂ := fun z => (magField A z : ℂ) with hGdef
  set H : HPlane → ℂ := fun z => heat z.1 f z.2 with hHdef
  set W : HPlane → ℂ := fun z => G z - H z with hWdef
  have hmag : ContDiffOn ℝ ∞ (magField A) (slab S) := contDiffOn_magField (isOpen_slab S) hA.smooth
  have hG : ContDiffOn ℝ ∞ G (slab S) := Complex.ofRealCLM.contDiff.comp_contDiffOn hmag
  have hH : ContDiffOn ℝ ∞ H (slab S) :=
    (Heat.contDiffOn_heat hadm).mono (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  have hW : ContDiffOn ℝ ∞ W (slab S) := hG.sub hH
  have hA0 : ContDiffOn ℝ ∞ (0 : HPlane → HPlane →L[ℝ] ℝ) (slab S) := contDiffOn_const
  have hslice : ∀ t ∈ Ioo 0 S, ContDiff ℝ ∞ (fun y => G (t, y)) := by
    intro t ht
    rw [← contDiffOn_univ]
    exact hG.comp (contDiff_prodMk_right t).contDiffOn fun y _ => ⟨ht, mem_univ y⟩
  have hheat : ∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (heat t f) := fun t ht => by
    have h := Heat.contDiff_iterD_heat hadm [] ht
    exact h
  -- the heat equation for `W`
  have hpar : ∀ z ∈ slab S, parOp 0 W z = (fun _ => (0 : ℂ)) z := by
    rintro ⟨t, y⟩ hz
    have ht : t ∈ Ioo 0 S := (mem_slab.1 hz)
    have hzn : slab S ∈ 𝓝 ((t, y) : HPlane) := (isOpen_slab S).mem_nhds hz
    have hcov : parOp 0 W (t, y) = fderiv ℝ W (t, y) es - ∑ j, iterD ex [j, j] W (t, y) := by
      have h1 : ∀ (v : HPlane) (U : HPlane → ℂ), covD 0 v U = fun z => fderiv ℝ U z v := by
        intro v U
        funext z
        simp [covD_apply]
      simp only [parOp_apply, covLap, h1, iterD]
    -- time derivative
    have htime : fderiv ℝ W (t, y) es = ((fderiv ℝ (magField A) (t, y) es : ℝ) : ℂ) -
        ∑ j, fderiv ℝ (fun w => fderiv ℝ (heat t f) w (e j)) y (e j) := by
      have hd : HasDerivAt (fun r => W (r, y)) (fderiv ℝ W (t, y) es) t := by
        have h := ((hW.contDiffAt hzn).differentiableAt (by simp)).hasFDerivAt
        exact (h.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y)).hasDerivAt
      have hdm : HasDerivAt (fun r => magField A (r, y)) (fderiv ℝ (magField A) (t, y) es) t := by
        have h := ((hmag.contDiffAt hzn).differentiableAt (by simp)).hasFDerivAt
        exact (h.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y)).hasDerivAt
      exact hd.unique (hdm.ofReal_comp.sub (Heat.hasDerivAt_heat_time hadm ht.1 y))
    -- space derivatives
    have hspace : ∀ j, iterD ex [j, j] W (t, y) =
        ((iterD ex [j, j] (magField A) (t, y) : ℝ) : ℂ) -
          fderiv ℝ (fun w => fderiv ℝ (heat t f) w (e j)) y (e j) := by
      intro j
      have hGs := hslice t ht
      have hHs := hheat t ht.1
      have hW1 : iterD ex [j, j] W (t, y) = iterD e [j, j] (fun w => G (t, w) - heat t f w) y :=
        iterD_slice hW ht [j, j] y
      have hG1 : iterD ex [j, j] G (t, y) = iterD e [j, j] (fun w => G (t, w)) y :=
        iterD_slice hG ht [j, j] y
      have hG2 : iterD ex [j, j] G (t, y) = ((iterD ex [j, j] (magField A) (t, y) : ℝ) : ℂ) :=
        iterD_ofReal (isOpen_slab S) hmag ex [j, j] hz
      have hsub : ∀ u v : Plane → ℂ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
          iterD e [j, j] (fun w => u w - v w) y = iterD e [j, j] u y - iterD e [j, j] v y := by
        intro u v hu hv
        have hdu : Differentiable ℝ u := hu.differentiable (by simp)
        have hdv : Differentiable ℝ v := hv.differentiable (by simp)
        have hu1 : Differentiable ℝ (fun w => fderiv ℝ u w (e j)) :=
          ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
        have hv1 : Differentiable ℝ (fun w => fderiv ℝ v w (e j)) :=
          ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
        have h1 : (fun w => fderiv ℝ (fun w => u w - v w) w (e j)) =
            fun w => fderiv ℝ u w (e j) - fderiv ℝ v w (e j) := by
          funext w
          rw [fderiv_fun_sub (hdu w) (hdv w), sub_apply]
        simp only [iterD]
        rw [h1, fderiv_fun_sub (hu1 y) (hv1 y), sub_apply]
      rw [hW1, hsub _ _ hGs hHs, ← hG1, hG2]
      rfl
    have hmh := magField_heat hA hz
    have hlap : lap ex (magField A) (t, y) = ∑ j, iterD ex [j, j] (magField A) (t, y) := rfl
    rw [hlap, sub_eq_zero] at hmh
    rw [hcov, htime, Finset.sum_congr rfl fun j _ => hspace j, Finset.sum_sub_distrib, hmh]
    push_cast
    ring
  -- square integrability and zero initial data
  have hWmem : MemLp W 2 (volume.restrict (slab S)) :=
    (hF.memLp.ofReal (K := ℂ)).sub (memLp_slab_heat hf)
  have htr : HasTrace 2 W 0 := by
    intro K hK
    have h1 := hF.trace K hK
    have h2 := Heat.tendsto_eLpNorm_heat_sub hf
    have h12 := h1.add h2
    rw [add_zero] at h12
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT (hs.1.trans hs.2)] with t ht
    have hFt : AEStronglyMeasurable (fun w => magField A (t, w) - F₀ w) (volume.restrict K) := by
      refine AEStronglyMeasurable.sub ?_ hF₀.aestronglyMeasurable.restrict
      exact (hmag.continuousOn.comp_continuous (Continuous.prodMk_right t)
        fun w => ⟨ht, mem_univ w⟩).aestronglyMeasurable
    have hHt : AEStronglyMeasurable (heat t f - f) volume :=
      (hheat t ht.1).continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable
    have heq : (fun w => W (t, w) - (0 : Plane → ℂ) w) =
        (fun w => ((magField A (t, w) - F₀ w : ℝ) : ℂ)) - (heat t f - f) := by
      funext w
      simp only [hWdef, hGdef, hHdef, hfdef, Pi.zero_apply, sub_zero, Pi.sub_apply,
        Complex.ofReal_sub]
      ring
    rw [heq]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add (le_of_eq ?_) ?_)
    · exact eLpNorm_ofReal_comp hFt
    · exact eLpNorm_mono_measure _ Measure.restrict_le_self
  obtain ⟨C, hC⟩ := parabolic_energy
  have hE := hC S 0 W (fun _ => 0) 0 hA0 hW hpar hWmem htr
  have hsrc : scaleNorm (Ioo 0 S) 1 (parNorm 0 1 0 2 (fun _ => (0 : ℂ))) = 0 := by
    have : parNorm 0 1 0 2 (fun _ => (0 : ℂ)) = fun _ => 0 := by
      funext r
      simp [parNorm]
    rw [this]
    simp [scaleNorm]
  rw [hsrc, eLpNorm_zero, add_zero, mul_zero] at hE
  have hsup : parNorm 0 0 0 2 W s = 0 := by
    have h := (le_add_right le_rfl).trans hE
    exact le_antisymm ((le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S) => parNorm 0 0 0 2 W r) s hs).trans
      h) zero_le
  have hcont : Continuous (fun y => W (s, y)) :=
    hW.continuousOn.comp_continuous (Continuous.prodMk_right s) fun y => ⟨hs, mem_univ y⟩
  have h0 : eLpNorm (fun y => W (s, y)) 2 volume = 0 := by
    simpa [parNorm, iterCovD] using hsup
  have hae : (fun y => W (s, y)) =ᵐ[volume] fun _ => 0 :=
    (eLpNorm_eq_zero_iff two_ne_zero).1 h0
  have := congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) x
  exact sub_eq_zero.1 this

/-- **The magnetic field is the heat flow of its initial data**, `F₁₂(s) = e^{sΔ} F₀`
(paper: Proposition "Magnetic field smoothing"). -/
theorem magField_eq_heat {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {F₀ : Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hF : HasMagneticData S A F₀) (hF₀ : MemLp F₀ 2 volume)
    {s : ℝ} (hs : s ∈ Ioo 0 S) (x : Plane) : magField A (s, x) = heat s F₀ x := by
  have h := magField_eq_heat_complex hA hF hF₀ hs x
  have h2 : heat s (fun y => (F₀ y : ℂ)) x = ((heat s F₀ x : ℝ) : ℂ) := by
    simp only [heat]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  rw [h2] at h
  exact_mod_cast h

private lemma parNorm_magField {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {F₀ : Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hF : HasMagneticData S A F₀) (hF₀ : MemLp F₀ 2 volume)
    {s : ℝ} (hs : s ∈ Ioo 0 S) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    parNorm 0 α n p (fun z => (magField A z : ℂ)) s =
      ENNReal.ofReal (s ^ (α + n / 2)) * gradNorm n p (heat s (fun y => (F₀ y : ℂ))) := by
  have hG : ContDiffOn ℝ ∞ (fun z => (magField A z : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_magField (isOpen_slab S) hA.smooth)
  have hsl : (fun y => (magField A (s, y) : ℂ)) = heat s (fun y => (F₀ y : ℂ)) :=
    funext fun y => magField_eq_heat_complex hA hF hF₀ hs y
  unfold parNorm gradNorm
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  funext x
  rw [iterCovD_zero, iterD_slice hG hs, hsl]

/-- **Magnetic field smoothing**, `L^∞_s L^p_x` (paper: Proposition "Magnetic field smoothing"). -/
theorem magField_smoothing (n : ℕ) : ∃ C : ℝ≥0, ∀ (p : ℝ≥0∞) (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ : Plane → ℝ), 2 ≤ p → IsYMHeatFlow S A → HasMagneticData S A F₀ →
    supNorm (Ioo 0 S) (parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (fun z => (magField A z : ℂ))) ≤
      C * eLpNorm F₀ 2 volume := by
  obtain ⟨C, hC⟩ := heat_smoothing n
  refine ⟨C + 1, fun p S A F₀ hp hA hF => ?_⟩
  by_cases htop : eLpNorm F₀ 2 volume = ⊤
  · rw [htop, ENNReal.mul_top (by simp)]
    exact le_top
  have hF₀ : MemLp F₀ 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 htop)
  refine iSup₂_le fun s hs => ?_
  have h := hC p 2 (fun y => (F₀ y : ℂ)) s one_le_two hp (hF₀.ofReal (K := ℂ)) hs.1
  rw [eLpNorm_ofReal_comp hF₀.aestronglyMeasurable,
    show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp] at h
  rw [parNorm_magField hA hF hF₀ hs]
  refine h.trans ?_
  gcongr
  exact le_self_add

/-- **Magnetic field smoothing**, `L²_{ds/s} L^p_x` (paper: Proposition "Magnetic field smoothing"). -/
theorem magField_strichartz (n : ℕ) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpn : ¬(p = 2 ∧ n = 0)) :
    ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (F₀ : Plane → ℝ),
    IsYMHeatFlow S A → HasMagneticData S A F₀ →
    scaleNorm (Ioo 0 S) 2 (parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (fun z => (magField A z : ℂ))) ≤
      C * eLpNorm F₀ 2 volume := by
  obtain ⟨C, hC⟩ := heat_strichartz n hp hpn
  refine ⟨C + 1, fun S A F₀ hA hF => ?_⟩
  by_cases htop : eLpNorm F₀ 2 volume = ⊤
  · rw [htop, ENNReal.mul_top (by simp)]
    exact le_top
  have hF₀ : MemLp F₀ 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 htop)
  have h := hC (fun y => (F₀ y : ℂ)) (hF₀.ofReal (K := ℂ))
  rw [eLpNorm_ofReal_comp hF₀.aestronglyMeasurable] at h
  have hae : parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (fun z => (magField A z : ℂ))
      =ᵐ[heatMeasure (Ioo 0 S)] fun s => ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) *
        gradNorm n p (heat s (fun y => (F₀ y : ℂ))) :=
    (heatMeasure_absolutelyContinuous _).ae_le
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        parNorm_magField hA hF hF₀ hs _ n p)
  calc scaleNorm (Ioo 0 S) 2 (parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (fun z => (magField A z : ℂ)))
      = scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) *
          gradNorm n p (heat s (fun y => (F₀ y : ℂ)))) := eLpNorm_congr_ae hae
    _ ≤ scaleNorm (Ioi 0) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) *
          gradNorm n p (heat s (fun y => (F₀ y : ℂ)))) :=
        scaleNorm_mono_set Ioo_subset_Ioi_self _ _
    _ ≤ C * eLpNorm F₀ 2 volume := h
    _ ≤ (C + 1 : ℝ≥0) * eLpNorm F₀ 2 volume := by gcongr; exact le_self_add

end Magnetic
