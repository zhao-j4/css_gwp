module

public import css_gwp.Strichartz.Classical.Paths
public import TauCeti.Analysis.PDE.Schrodinger.Basic
import css_gwp.Strichartz.Classical.Weak
import css_gwp.Strichartz.Classical.Duhamel.Group
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel's formula for `H^∞` solutions

Section 8 of the paper, Lemma 8.3. For `u ∈ C^∞([0, T]; H^∞)` with `N = (i∂_t + Δ) u`,
`u(t) = S(t) u(0) - i ∫_0^t S(t - r) N(r) dr`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate SchwartzMap Laplacian InnerProductSpace

public section

namespace Magnetic

variable {T : ℝ} {u : HPlane → ℂ}

/-- The derivative of `s ↦ ⟨S(s) φ, u(s)⟩` is `-i ⟨S(s) φ, N(s)⟩`. -/
private theorem duhamel_pairing_deriv (hT : 0 < T) (hu : HinfPath T u) (φ : 𝓢(Plane, ℂ))
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt
      (fun r => ⟪TauCeti.schrodingerPropagator ℂ r (φ.toLp 2), classicalPath T u r⟫_ℂ)
      (-Complex.I * ⟪TauCeti.schrodingerPropagator ℂ s (φ.toLp 2),
        classicalPath T (classicalSrc T u) s⟫_ℂ) s := by
  set ψ : ℝ → Lp ℂ 2 (volume : Measure Plane) :=
    fun r => TauCeti.schrodingerPropagator ℂ r (φ.toLp 2) with hψ
  set v := classicalPath T u with hv
  set w := classicalPath T (classicalSrc T u) with hw
  set d : Lp ℂ 2 (volume : Measure Plane) :=
    TauCeti.schrodingerPropagator ℂ s ((Δ φ).toLp 2) with hd
  have hN := classicalSrc_hinfPath hT hu
  have hnhds : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hvc : ContinuousAt v s := (classicalPath_continuousOn hT hu).continuousAt hnhds
  -- the term where the Schrödinger group is differentiated
  have hA : HasDerivAt (fun r => ⟪ψ r - ψ s, v r⟫_ℂ) ⟪Complex.I • d, v s⟫_ℂ s := by
    have hψd : HasDerivAt ψ (Complex.I • d) s := duhamel_hasDerivAt φ s
    rw [hasDerivAt_iff_tendsto_slope]
    refine Tendsto.congr (f₁ := fun r => ⟪slope ψ s r, v r⟫_ℂ) (fun r => ?_)
      ((hasDerivAt_iff_tendsto_slope.1 hψd).inner (hvc.tendsto.mono_left nhdsWithin_le_nhds))
    simp only [slope_def_module, sub_self, inner_zero_left, sub_zero]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (r - s)⁻¹ (ψ r - ψ s), inner_smul_left,
      RCLike.conj_ofReal, Complex.real_smul]
    rfl
  -- the term where the solution is differentiated, by the weak form of the equation
  have hB : HasDerivAt (fun r => ⟪ψ s, v r⟫_ℂ)
      (Complex.I * (⟪d, v s⟫_ℂ - ⟪ψ s, w s⟫_ℂ)) s := by
    have hprim : ∀ (a : Lp ℂ 2 (volume : Measure Plane)) (g : HPlane → ℂ), HinfPath T g →
        HasDerivAt (fun r => ∫ q in (0 : ℝ)..r, ⟪a, classicalPath T g q⟫_ℂ)
          ⟪a, classicalPath T g s⟫_ℂ s := by
      intro a g hg
      have hi : Integrable (fun q => ⟪a, classicalPath T g q⟫_ℂ) volume :=
        (classicalPath_integrable hT hg).const_inner a
      have hc : ContinuousOn (fun q => ⟪a, classicalPath T g q⟫_ℂ) (Ioo 0 T) :=
        continuousOn_const.inner
          ((classicalPath_continuousOn hT hg).mono Ioo_subset_Icc_self)
      exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
        (hc.stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hc.continuousAt (isOpen_Ioo.mem_nhds hs))
    have h := (((hprim d u hu).sub (hprim (ψ s) _ hN)).const_mul Complex.I).const_add
      ⟪ψ s, v 0⟫_ℂ
    refine h.congr_of_eventuallyEq (eventually_of_mem hnhds fun r hr => ?_)
    have hψs : ψ s = (duhamelSchwartz s φ).toLp 2 := duhamel_propagator_toLp s φ
    have hds : d = (Δ (duhamelSchwartz s φ)).toLp 2 := (duhamel_laplacian_toLp s φ).symm
    have hweak := classical_weak hT hu (duhamelSchwartz s φ) hr
    rw [← hψs, ← hds] at hweak
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
    exact hweak
  have h := hA.add hB
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · change ⟪ψ r, v r⟫_ℂ = ⟪ψ r - ψ s, v r⟫_ℂ + ⟪ψ s, v r⟫_ℂ
    rw [inner_sub_left, sub_add_cancel]
  · change ⟪Complex.I • d, v s⟫_ℂ + Complex.I * (⟪d, v s⟫_ℂ - ⟪ψ s, w s⟫_ℂ) =
      -Complex.I * ⟪ψ s, w s⟫_ℂ
    rw [inner_smul_left, Complex.conj_I]
    ring

/-- **Duhamel's formula** (Section 8, Lemma 8.3): a smooth solution of `(i∂_t + Δ) u = N` is
`u(t) = S(t) u(0) - i ∫_0^t S(t - r) N(r) dr`, with the Schrödinger group of Tau Ceti. -/
theorem classical_duhamel {T : ℝ} {u : HPlane → ℂ} (hT : 0 < T) (hu : HinfPath T u) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    classicalPath T u t = TauCeti.schrodingerPropagator ℂ t (classicalPath T u 0) -
      Complex.I • ∫ r in (0 : ℝ)..t,
        TauCeti.schrodingerPropagator ℂ (t - r) (classicalPath T (classicalSrc T u) r) := by
  set v := classicalPath T u with hv
  set w := classicalPath T (classicalSrc T u) with hw
  set J := ∫ r in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - r) (w r) with hJ
  set X := v t - (TauCeti.schrodingerPropagator ℂ t (v 0) - Complex.I • J) with hX
  have hN := classicalSrc_hinfPath hT hu
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hJi : IntervalIntegrable (fun r => TauCeti.schrodingerPropagator ℂ (t - r) (w r))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact duhamel_continuousOn (continuous_const.sub continuous_id)
      ((classicalPath_continuousOn hT hN).mono hsub)
  have key : ∀ φ : 𝓢(Plane, ℂ),
      ⟪TauCeti.schrodingerPropagator ℂ t (φ.toLp 2), X⟫_ℂ = 0 := by
    intro φ
    set g : Lp ℂ 2 (volume : Measure Plane) := φ.toLp 2 with hg
    set ψ : ℝ → Lp ℂ 2 (volume : Measure Plane) :=
      fun r => TauCeti.schrodingerPropagator ℂ r g with hψ
    have hψc : Continuous ψ :=
      TauCeti.continuous_phasePropagator_apply TauCeti.laplacianSymbol g
    have hwc : ContinuousOn w (Icc 0 t) := (classicalPath_continuousOn hT hN).mono hsub
    have hftc : ∫ r in (0 : ℝ)..t, -Complex.I * ⟪ψ r, w r⟫_ℂ =
        ⟪ψ t, v t⟫_ℂ - ⟪ψ 0, v 0⟫_ℂ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun r => ⟪ψ r, v r⟫_ℂ) ht.1
        (hψc.continuousOn.inner ((classicalPath_continuousOn hT hu).mono hsub))
        (fun s hs => duhamel_pairing_deriv hT hu φ (Ioo_subset_Ioo le_rfl ht.2 hs)) ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact continuousOn_const.mul (hψc.continuousOn.inner hwc)
    have h0 : ψ 0 = g := by
      simp only [hψ, TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_zero,
        ContinuousLinearMap.id_apply]
    have h1 : ⟪ψ t, TauCeti.schrodingerPropagator ℂ t (v 0)⟫_ℂ = ⟪g, v 0⟫_ℂ := by
      simp only [hψ, TauCeti.schrodingerPropagator_def, TauCeti.inner_phasePropagator_apply]
    have h2 : ⟪ψ t, J⟫_ℂ = ∫ r in (0 : ℝ)..t, ⟪ψ r, w r⟫_ℂ := by
      have h := (innerSL ℂ (ψ t)).intervalIntegral_comp_comm hJi
      simp only [innerSL_apply_apply] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun r _ => ?_
      have e1 : ψ t = TauCeti.schrodingerPropagator ℂ (t - r) (ψ r) := by
        simp only [hψ, TauCeti.schrodingerPropagator_def]
        rw [← TauCeti.phasePropagator_add_apply, sub_add_cancel]
      change ⟪ψ t, TauCeti.schrodingerPropagator ℂ (t - r) (w r)⟫_ℂ = ⟪ψ r, w r⟫_ℂ
      rw [e1, TauCeti.schrodingerPropagator_def, TauCeti.inner_phasePropagator_apply]
    rw [intervalIntegral.integral_const_mul, ← h2, h0] at hftc
    change ⟪ψ t, X⟫_ℂ = 0
    rw [hX, inner_sub_right, inner_sub_right, inner_smul_right, h1]
    linear_combination -hftc
  have hall : ∀ a : Lp ℂ 2 (volume : Measure Plane),
      ⟪TauCeti.schrodingerPropagator ℂ t a, X⟫_ℂ = 0 := by
    intro a
    have hd := SchwartzMap.denseRange_toLpCLM (E := Plane) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top
    refine hd.induction_on (p := fun a => ⟪TauCeti.schrodingerPropagator ℂ t a, X⟫_ℂ = 0) a
      (isClosed_eq ((TauCeti.schrodingerPropagator ℂ t).continuous.inner continuous_const)
        continuous_const) fun φ => ?_
    simpa only [SchwartzMap.toLpCLM_apply] using key φ
  have h := hall (TauCeti.schrodingerPropagator ℂ (-t) X)
  rw [TauCeti.schrodingerPropagator_def, TauCeti.schrodingerPropagator_def,
    TauCeti.phasePropagator_apply_phasePropagator_neg_apply, inner_self_eq_zero] at h
  exact sub_eq_zero.1 h

end Magnetic
