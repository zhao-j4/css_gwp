module

public import css_gwp.Conclusion.Basic
public import css_gwp.Caloric.MetricDefs
import css_gwp.Conclusion.Limit.Fields
import css_gwp.Conclusion.Limit.Complete
import css_gwp.Caloric.Energy
import css_gwp.Configurations.ChangeConnection

/-!
# Section 11: limits of finite-energy configurations

The space `𝔈` with the metric `dist_𝔈` is complete on the sets where the Gauss tension field is
uniformly bounded, and uniform limits of paths which are continuous in time, with a Gauss tension
field independent of time, are again such paths.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

private theorem limit_cauchy_of_le {u v : ℕ × ℕ → ℝ≥0∞} (h : Tendsto v atTop (𝓝 0))
    (huv : ∀ p, u p ≤ v p) : Tendsto u atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) huv

/-- A sequence of finite-energy configurations with uniformly bounded Gauss tension fields which is
Cauchy in `dist_𝔈` converges in `dist_𝔈`, and the limit obeys the same bound. -/
theorem exists_distE_limit {Z : ℕ → FEConfig} {Γ : ℝ}
    (hG : ∀ n, eLpNorm (Z n).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h : Tendsto (fun p : ℕ × ℕ => distE (Z p.1) (Z p.2)) atTop (𝓝 0)) :
    ∃ Y : FEConfig, Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0) ∧
      eLpNorm Y.G ⊤ volume ≤ ENNReal.ofReal Γ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  -- the limits of the fields
  have hA : ∀ k, ∃ g : Plane → ℝ, MemLp g 4 volume ∧
      Tendsto (fun n => eLpNorm (fun x => (Z n).a k x - g x) 4 volume) atTop (𝓝 0) := fun k =>
    exists_memLp_limit_of_cauchy (fun n => (Z n).memLp_a k)
      (limit_cauchy_of_le h fun p => eLpNorm_a_le_distE _ _ k)
  choose A hAm hAt using hA
  have hdA : ∀ j k, ∃ g : Plane → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => (Z n).da j k x - g x) 2 volume) atTop (𝓝 0) :=
    fun j k => exists_memLp_limit_of_cauchy (fun n => (Z n).memLp_da j k)
      (limit_cauchy_of_le h fun p => eLpNorm_da_le_distE _ _ j k)
  choose dA hdAm hdAt using hdA
  have hD : ∀ j, ∃ g : Plane → ℂ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => (Z n).Dφ j x - g x) 2 volume) atTop (𝓝 0) := fun j =>
    exists_memLp_limit_of_cauchy (fun n => (Z n).memLp_Dφ j)
      (limit_cauchy_of_le h fun p => eLpNorm_Dφ_le_distE _ _ j)
  choose D hDm hDt using hD
  have hdG : ∀ j, ∃ g : Plane → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => (Z n).dG j x - g x) 2 volume) atTop (𝓝 0) := fun j =>
    exists_memLp_limit_of_cauchy (fun n => (Z n).memLp_dG j)
      (limit_cauchy_of_le h fun p => eLpNorm_dG_le_distE _ _ j)
  choose dG hdGm hdGt using hdG
  obtain ⟨g, hgm, hgt⟩ := exists_memLp_limit_of_cauchy (p := 2) (f := fun n => (Z n).G)
    (fun n => (Z n).memLp_G_two) (limit_cauchy_of_le h fun p => eLpNorm_G_le_distE _ _)
  obtain ⟨ψ, hψm, hψt, ns, hns, hψae⟩ := exists_normL2Linf_limit
    (fun n => (Z n).aestronglyMeasurable_φ)
    (limit_cauchy_of_le h fun p => normL2Linf_φ_le_distE _ _)
  -- the magnetic field and the charge
  set F : Plane → ℝ := fun x => dA 0 1 x - dA 1 0 x with hF
  have hFm : MemLp F 2 volume := (hdAm 0 1).sub (hdAm 1 0)
  have hFt : Tendsto (fun n => eLpNorm (fun x => (Z n).F x - F x) 2 volume) atTop (𝓝 0) := by
    have h2 := (hdAt 0 1).add (hdAt 1 0)
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    have e : (fun x => (Z n).F x - F x) = (fun x => (Z n).da 0 1 x - dA 0 1 x) -
        fun x => (Z n).da 1 0 x - dA 1 0 x := by
      funext x; simp only [FEConfig.F, hF, Pi.sub_apply]; ring
    rw [e]
    exact eLpNorm_sub_le one_le_two
  have hct : Tendsto (fun n => eLpNorm (fun x => (1 - ‖(Z n).φ x‖ ^ 2) - 2 * (g x + F x)) 2
      volume) atTop (𝓝 0) := by
    have h2 := hgt.add hFt
    rw [add_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ‖(2 : ℝ)‖ₑ) h2 (Or.inr (by simp))
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun n => ?_
    have e : (fun x => (1 - ‖(Z n).φ x‖ ^ 2) - 2 * (g x + F x)) = (2 : ℝ) •
        ((fun x => (Z n).G x - g x) + fun x => (Z n).F x - F x) := by
      funext x
      rw [(Z n).charge_eq_G_add_F]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [e, eLpNorm_const_smul]
    gcongr
    exact eLpNorm_add_le one_le_two
  have hcae : ∀ᵐ x, 1 - ‖ψ x‖ ^ 2 = 2 * (g x + F x) := by
    obtain ⟨ms, hms, hae⟩ := exists_ae_tendsto_of_eLpNorm_two (hct.comp hns.tendsto_atTop)
    filter_upwards [hae, hψae] with x h1 h2
    refine tendsto_nhds_unique ?_ h1
    exact tendsto_const_nhds.sub (((h2.comp hms.tendsto_atTop).norm).pow 2)
  have hgauss : gaussTension ψ F =ᵐ[volume] g := by
    filter_upwards [hcae] with x hx
    simp only [gaussTension, hx]
    ring
  have hgtop : ∀ᵐ x, ‖g x‖ₑ ≤ ENNReal.ofReal Γ := by
    obtain ⟨ms, _, hae⟩ := exists_ae_tendsto_of_eLpNorm_two hgt
    have hb : ∀ᵐ x, ∀ n, ‖(Z n).G x‖ₑ ≤ ENNReal.ofReal Γ := by
      refine ae_all_iff.2 fun n => ?_
      have h1 := ae_le_eLpNormEssSup (f := (Z n).G) (μ := (volume : Measure Plane))
      filter_upwards [h1] with x hx
      rw [← eLpNorm_exponent_top (Z n).memLp_G_two.aestronglyMeasurable] at hx
      exact hx.trans (hG n)
    filter_upwards [hae, hb] with x h1 h2
    exact le_of_tendsto' h1.eNorm fun k => h2 (ms k)
  have hGtop : eLpNorm (gaussTension ψ F) ⊤ volume ≤ ENNReal.ofReal Γ := by
    rw [eLpNorm_congr_ae hgauss, eLpNorm_exponent_top hgm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hgtop
  -- local convergence
  have hfin : ∀ K : Set Plane, IsCompact K → volume K ≠ ⊤ := fun K hK => hK.measure_lt_top.ne
  have hloc : ∀ {E : Type} [NormedAddCommGroup E] {p : ℝ≥0∞}, 1 ≤ p → ∀ (u : ℕ → Plane → E)
      (u₀ : Plane → E), (∀ n, AEStronglyMeasurable (u n) volume) →
      AEStronglyMeasurable u₀ volume →
      Tendsto (fun n => eLpNorm (fun x => u n x - u₀ x) p volume) atTop (𝓝 0) →
      ∀ K : Set Plane, IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => u n x - u₀ x) 1 (volume.restrict K)) atTop (𝓝 0) := by
    intro E _ p hp u u₀ hu hu₀ ht K hK
    refine tendsto_eLpNorm_one_of_restrict hp (hfin K hK)
      (Eventually.of_forall fun n => ((hu n).sub hu₀).restrict) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
  have hψK : ∀ K : Set Plane, IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => (Z n).φ x - ψ x) 2 (volume.restrict K)) atTop (𝓝 0) := by
    intro K hK
    have hC : 1 + volume K ^ (1 / 2 : ℝ) ≠ ⊤ := by
      simp [ENNReal.rpow_eq_top_iff, hfin K hK]
    have h1 := ENNReal.Tendsto.const_mul (a := 1 + volume K ^ (1 / 2 : ℝ)) hψt (Or.inr hC)
    rw [mul_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => eLpNorm_two_restrict_le_normL2Linf _ (hfin K hK)
  have hψ2 : ∀ K : Set Plane, IsCompact K → MemLp ψ 2 (volume.restrict K) := by
    intro K hK
    obtain ⟨n, hn⟩ := ((hψK K hK).eventually_lt_const ENNReal.zero_lt_top).exists
    have h1 : MemLp (fun x => (Z n).φ x - ψ x) 2 (volume.restrict K) :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn
    refine (((Z n).memLp_φ_two_restrict (hfin K hK)).sub h1).ae_eq
      (Eventually.of_forall fun x => ?_)
    simp
  have h22 : ENNReal.HolderTriple 2 2 1 := inferInstance
  have hcast : ∀ (a : Plane → ℝ), MemLp a 4 volume → ∀ K : Set Plane, IsCompact K →
      MemLp (fun x => (a x : ℂ)) 2 (volume.restrict K) := by
    intro a ha K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact ((ha.ofReal (K := ℂ)).restrict K).mono_exponent (by norm_num)
  have haψ : ∀ j (K : Set Plane), IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => ((Z n).a j x : ℂ) * (Z n).φ x - (A j x : ℂ) * ψ x) 1
        (volume.restrict K)) atTop (𝓝 0) := by
    intro j K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    refine tendsto_eLpNorm_mul_sub (p := 2) (q := 2) (r := 1) le_rfl one_le_two
      (hcast _ (hAm j) K hK) (hψ2 K hK)
      (Eventually.of_forall fun n => (hcast _ ((Z n).memLp_a j) K hK).aestronglyMeasurable)
      (Eventually.of_forall fun n => (Z n).aestronglyMeasurable_φ.restrict) ?_ (hψK K hK)
    have h4 : Tendsto (fun n => eLpNorm (fun x => ((Z n).a j x : ℂ) - (A j x : ℂ)) 4
        (volume.restrict K)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hAt j)
        (fun _ => zero_le) fun n => ?_
      have hm : AEStronglyMeasurable (fun x => (Z n).a j x - A j x) volume :=
        (((Z n).memLp_a j).sub (hAm j)).aestronglyMeasurable
      have e : (fun x => ((Z n).a j x : ℂ) - (A j x : ℂ)) =
          fun x => (((Z n).a j x - A j x : ℝ) : ℂ) := by
        funext x; push_cast; rfl
      rw [e]
      exact (eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hm.restrict) hm.restrict (Eventually.of_forall fun x => Complex.norm_real _)).le.trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have h5 := ENNReal.Tendsto.mul_const
      (b := (volume.restrict K) univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)) h4
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
    rw [zero_mul] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) ?_
    exact ((hcast _ ((Z n).memLp_a j) K hK).aestronglyMeasurable.sub
      (hcast _ (hAm j) K hK).aestronglyMeasurable)
  have hAloc : ∀ k, LocallyIntegrable (A k) volume := fun k =>
    (hAm k).locallyIntegrable (by norm_num)
  have haψloc : ∀ j, LocallyIntegrable (fun x => (A j x : ℂ) * ψ x) volume := by
    intro j
    refine locallyIntegrable_iff.2 fun K hK => ?_
    exact memLp_one_iff_integrable.1 (MemLp.mul (p := 2) (q := 2) (r := 1) (hcast _ (hAm j) K hK)
      (hψ2 K hK))
  have hψloc : LocallyIntegrable ψ volume := by
    refine locallyIntegrable_iff.2 fun K hK => ?_
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_one_iff_integrable.1 ((hψ2 K hK).mono_exponent one_le_two)
  have hψ1 : ∀ K : Set Plane, IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => (Z n).φ x - ψ x) 1 (volume.restrict K)) atTop (𝓝 0) :=
    fun K hK => tendsto_eLpNorm_one_of_restrict one_le_two (hfin K hK)
      (Eventually.of_forall fun n => ((Z n).aestronglyMeasurable_φ.sub hψm).restrict) (hψK K hK)
  -- the weak derivatives
  have wda : ∀ j k, HasWeakDeriv univ (e j) (A k) (dA j k) := fun j k =>
    HasWeakDeriv.of_tendsto_eLpNorm_one (l := atTop) (fun n => (Z n).weak_da j k) (hAloc k)
      ((hdAm j k).locallyIntegrable one_le_two)
      (hloc (p := 4) (by norm_num) _ _ (fun n => ((Z n).memLp_a k).aestronglyMeasurable)
        (hAm k).aestronglyMeasurable (hAt k))
      (hloc one_le_two _ _ (fun n => ((Z n).memLp_da j k).aestronglyMeasurable)
        (hdAm j k).aestronglyMeasurable (hdAt j k))
  have wD : ∀ j, HasWeakCovD univ (conn A) (e j) ψ (D j) := by
    intro j
    refine ⟨?_, ?_⟩
    · simp only [conn_apply_basis]
      exact locallyIntegrableOn_univ.2 (haψloc j)
    have hsum : LocallyIntegrable (fun x => D j x + Complex.I * ((A j x : ℂ) * ψ x)) volume :=
      ((hDm j).locallyIntegrable one_le_two).add ((haψloc j).smul Complex.I)
    have h1 : HasWeakDeriv univ (e j) ψ (fun x => D j x + Complex.I * ((A j x : ℂ) * ψ x)) := by
      refine HasWeakDeriv.of_tendsto_eLpNorm_one (l := atTop)
        (fun n => (Z n).hasWeakDeriv_φ j) hψloc hsum hψ1 fun K hK => ?_
      have hDK := hloc one_le_two _ _ (fun n => ((Z n).memLp_Dφ j).aestronglyMeasurable)
        (hDm j).aestronglyMeasurable (hDt j) K hK
      have h2 := hDK.add (haψ j K hK)
      rw [add_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun n => ?_
      have e1 : (fun x => ((Z n).Dφ j x + Complex.I * (((Z n).a j x : ℂ) * (Z n).φ x)) -
            (D j x + Complex.I * ((A j x : ℂ) * ψ x))) =
          (fun x => (Z n).Dφ j x - D j x) +
            Complex.I • fun x => ((Z n).a j x : ℂ) * (Z n).φ x - (A j x : ℂ) * ψ x := by
        funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1]
      refine (eLpNorm_add_le le_rfl).trans (add_le_add le_rfl ?_)
      rw [eLpNorm_const_smul, show ‖Complex.I‖ₑ = 1 by
        rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one], one_mul]
    simpa only [conn_apply_basis, mul_assoc] using h1
  have wG : ∀ j, HasWeakDeriv univ (e j) (gaussTension ψ F) (dG j) := by
    intro j
    have h1 : HasWeakDeriv univ (e j) g (dG j) :=
      HasWeakDeriv.of_tendsto_eLpNorm_one (l := atTop) (fun n => (Z n).weak_dG j)
        (hgm.locallyIntegrable one_le_two) ((hdGm j).locallyIntegrable one_le_two)
        (hloc one_le_two (fun n => (Z n).G) g
          (fun n => (Z n).memLp_G_two.aestronglyMeasurable) hgm.aestronglyMeasurable hgt)
        (hloc one_le_two _ _ (fun n => ((Z n).memLp_dG j).aestronglyMeasurable)
          (hdGm j).aestronglyMeasurable (hdGt j))
    exact HasWeakDeriv.congr_ae h1 (ae_restrict_of_ae hgauss.symm) EventuallyEq.rfl
  -- the limit configuration
  have hcharge : MemLp (fun x => 1 - ‖ψ x‖ ^ 2) 2 volume :=
    ((hgm.add hFm).const_mul 2).ae_eq (hcae.mono fun x hx => by
      simp only [Pi.add_apply, hx])
  let Y : FEConfig :=
    { a := A, φ := ψ, da := dA, Dφ := D, dG := dG, weak_da := wda, weak_Dφ := wD, weak_dG := wG
      memLp_a := hAm, memLp_da := hdAm, memLp_Dφ := hDm, memLp_charge := hcharge
      memLp_G := (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
        (hGtop.trans_lt ENNReal.ofReal_lt_top)
      memLp_dG := hdGm }
  refine ⟨Y, ?_, hGtop⟩
  have hsum2 : ∀ (u : Fin 2 → ℕ → ℝ≥0∞), (∀ j, Tendsto (u j) atTop (𝓝 0)) →
      Tendsto (fun n => ∑ j, u j n) atTop (𝓝 0) := by
    intro u hu
    simpa using tendsto_finsetSum Finset.univ fun j _ => hu j
  have hYG : ∀ n, eLpNorm (fun x => (Z n).G x - Y.G x) 2 volume =
      eLpNorm (fun x => (Z n).G x - g x) 2 volume := fun n =>
    eLpNorm_congr_ae (hgauss.mono fun x hx => by
      change (Z n).G x - gaussTension ψ F x = _
      rw [hx])
  have t1 := hsum2 _ hDt
  have t2 := (hgt.congr fun n => (hYG n).symm).add (hsum2 _ hdGt)
  have t3 := (hsum2 _ hAt).add (hsum2 _ fun j => hsum2 _ (hdAt j))
  have t := ((t1.add t2).add t3).add hψt
  simp only [add_zero] at t
  exact t

/-- Paths of finite-energy configurations with uniformly bounded Gauss tension fields which are
Cauchy in `dist_𝔈`, uniformly on `I`, converge uniformly on `I`. -/
theorem exists_distE_limit_path {I : Set ℝ} {Z : ℕ → ℝ → FEConfig} {Γ : ℝ}
    (hG : ∀ n, ∀ t ∈ I, eLpNorm (Z n t).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h : Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ I, distE (Z p.1 t) (Z p.2 t)) atTop (𝓝 0)) :
    ∃ Y : ℝ → FEConfig, Tendsto (fun n => ⨆ t ∈ I, distE (Z n t) (Y t)) atTop (𝓝 0) ∧
      ∀ t ∈ I, eLpNorm (Y t).G ⊤ volume ≤ ENNReal.ofReal Γ := by
  have H : ∀ t, ∃ Y : FEConfig, t ∈ I → Tendsto (fun n => distE (Z n t) Y) atTop (𝓝 0) ∧
      eLpNorm Y.G ⊤ volume ≤ ENNReal.ofReal Γ := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨Y, hY⟩ := exists_distE_limit (fun n => hG n t ht)
        (limit_cauchy_of_le h fun p =>
          le_iSup₂ (f := fun t _ => distE (Z p.1 t) (Z p.2 t)) t ht)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨Z 0 t, fun h => absurd h ht⟩
  choose Y hY using H
  exact ⟨Y, tendsto_iSup_distE_of_cauchy h fun t ht => (hY t ht).1, fun t ht => (hY t ht).2⟩

/-- A uniform limit in `dist_𝔈` of paths which are continuous on `I`, and whose Gauss tension
fields do not depend on time, is a path of the same kind. -/
theorem continuousOn_of_distE_limit {I : Set ℝ} {Z : ℕ → ℝ → FEConfig} {Y : ℝ → FEConfig}
    (hZ : ∀ n, ContinuousOn (Z n) I) (hG : ∀ n, ∀ s ∈ I, ∀ t ∈ I, (Z n s).G =ᵐ[volume] (Z n t).G)
    (h : Tendsto (fun n => ⨆ t ∈ I, distE (Z n t) (Y t)) atTop (𝓝 0)) :
    ContinuousOn Y I ∧ ∀ s ∈ I, ∀ t ∈ I, (Y s).G =ᵐ[volume] (Y t).G := by
  have hpt : ∀ n, ∀ t ∈ I, distE (Z n t) (Y t) ≤ ⨆ t ∈ I, distE (Z n t) (Y t) := fun n t ht =>
    le_iSup₂ (f := fun t _ => distE (Z n t) (Y t)) t ht
  have hptw : ∀ t ∈ I, Tendsto (fun n => distE (Z n t) (Y t)) atTop (𝓝 0) := fun t ht =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => hpt n t ht
  have hYG : ∀ s ∈ I, ∀ t ∈ I, (Y s).G =ᵐ[volume] (Y t).G := by
    intro s hs t ht
    have hle : ∀ n, eLpNorm (fun x => (Y s).G x - (Y t).G x) 2 volume ≤
        distE (Z n s) (Y s) + distE (Z n t) (Y t) := by
      intro n
      have e : (fun x => (Y s).G x - (Y t).G x) =ᵐ[volume]
          (fun x => (Y s).G x - (Z n s).G x) + fun x => (Z n t).G x - (Y t).G x := by
        filter_upwards [hG n s hs t ht] with x hx
        simp only [Pi.add_apply, hx, sub_add_sub_cancel]
      rw [eLpNorm_congr_ae e]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ (eLpNorm_G_le_distE _ _))
      rw [distE_symm]
      exact eLpNorm_G_le_distE _ _
    have h0 : eLpNorm (fun x => (Y s).G x - (Y t).G x) 2 volume = 0 := by
      refine le_antisymm ?_ zero_le
      have h2 := (hptw s hs).add (hptw t ht)
      rw [add_zero] at h2
      exact ge_of_tendsto' h2 hle
    filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h0] with x hx using sub_eq_zero.1 hx
  refine ⟨fun t₀ ht₀ => ?_, hYG⟩
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h _ h3).exists
  have hc : Tendsto (fun t => edist (Z n t) (Z n t₀)) (𝓝[I] t₀) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hZ n t₀ ht₀)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hc _ h3, self_mem_nhdsWithin] with t ht htI
  have e : edist (Y t) (Y t₀) = distE (Y t) (Y t₀) := by
    have h0 : eLpNorm (fun x => (Y t).G x - (Y t₀).G x) ⊤ volume = 0 := by
      rw [eLpNorm_congr_ae (g := fun _ => (0 : ℝ))
        ((hYG t htI t₀ ht₀).mono fun x hx => by simp [hx])]
      exact eLpNorm_zero
    rw [FEConfig.edist_def, h0, add_zero]
  rw [e]
  calc distE (Y t) (Y t₀) ≤ distE (Y t) (Z n t) + distE (Z n t) (Y t₀) := distE_triangle _ _ _
    _ ≤ distE (Y t) (Z n t) + (distE (Z n t) (Z n t₀) + distE (Z n t₀) (Y t₀)) :=
        add_le_add le_rfl (distE_triangle _ _ _)
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine add_le_add ?_ (add_le_add ((distE_le_edist _ _).trans ht) ?_)
        · rw [distE_symm]
          exact (hpt n t htI).trans hn
        · exact (hpt n t₀ ht₀).trans hn
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end Magnetic
