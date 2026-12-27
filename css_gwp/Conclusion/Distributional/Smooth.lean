module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Conclusion.CaloricTemporal
import css_gwp.Conclusion.Elec.Field
import css_gwp.Conclusion.Elec.Ampere
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Tension.HeatTools.Uniqueness
import css_gwp.Tension.Ampere.Basic
import css_gwp.Picard.Path.Sup
import css_gwp.Conservation.Conservation.Bounds
import css_gwp.Magnetic.Heat.HeatKernelBasic
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import css_gwp.Introduction.WeakForm
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# Section 11: smooth solutions in caloric-temporal gauge satisfy the reduced equations

A smooth solution of (dP-CSS) in caloric-temporal gauge satisfies `IsReducedCT`: the electric
field at heat-time `s` is `e^{sΔ}` of the field at `s = 0`, so that `A_t(0) = ∫₀^S ∂^jF_{tj}(r) dr`
is the electric potential `FEConfig.elecPot` of the slice, and the two equations at `s = 0` are
those of (CSS), tested against a function of `x`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-! ### The electric field is a heat flow -/

/-- The limit `ε → 0` of `e^{(r - ε)Δ}v(ε)` for a bounded continuous `v` on `[0, S] × ℝ²`. -/
private theorem smoothCT_tendsto_heat {S M r : ℝ} {v : HPlane → ℝ}
    (hv : ContinuousOn v (Icc 0 S ×ˢ univ))
    (hM : ∀ z ∈ Icc 0 S ×ˢ (univ : Set Plane), ‖v z‖ ≤ M) (hr : 0 < r) (hrS : r < S)
    (x : Plane) :
    Tendsto (fun ε => heat (r - ε) (fun y => v (ε, y)) x) (𝓝[>] 0)
      (𝓝 (heat r (fun y => v (0, y)) x)) := by
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (r / 2) :=
    Ioo_mem_nhdsGT (half_pos hr)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (0, x) ⟨⟨le_rfl, (hr.trans hrS).le⟩, mem_univ x⟩)
  have hslice : ∀ ε ∈ Icc 0 S, Continuous fun y : Plane => v (ε, y) := fun ε hε =>
    hv.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε, mem_univ y⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => 2 * heatKernel r (x - y) * M) ?_ ?_
    (((Heat.integrable_heatKernel_sub hr x).const_mul 2).mul_const M) ?_
  · filter_upwards [hI] with ε hε
    have hεS : ε ∈ Icc 0 S := ⟨hε.1.le, by linarith [hε.2]⟩
    exact (((Heat.continuous_heatKernel _).comp (continuous_const.sub continuous_id)).smul
      (hslice ε hεS)).aestronglyMeasurable
  · filter_upwards [hI] with ε hε
    have hεS : ε ∈ Icc 0 S := ⟨hε.1.le, by linarith [hε.2]⟩
    refine Eventually.of_forall fun y => ?_
    have ht : 0 < r - ε := by linarith [hε.2]
    have hk : heatKernel (r - ε) (x - y) ≤ 2 * heatKernel r (x - y) := by
      unfold heatKernel
      rw [← mul_assoc]
      refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      · rw [show 2 * (4 * Real.pi * r)⁻¹ = (4 * Real.pi * (r / 2))⁻¹ by
          field_simp]
        refine inv_anti₀ (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (by linarith [hε.2]) (by positivity)
      · rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hε.1])
    rw [norm_smul, Real.norm_of_nonneg (Heat.heatKernel_nonneg ht.le _)]
    exact mul_le_mul hk (hM (ε, y) ⟨hεS, mem_univ y⟩) (norm_nonneg _)
      (mul_nonneg zero_le_two (Heat.heatKernel_nonneg hr.le _))
  · refine Eventually.of_forall fun y => ?_
    have h1 : Tendsto (fun ε : ℝ => heatKernel (r - ε) (x - y)) (𝓝[>] 0)
        (𝓝 (heatKernel r (x - y))) := by
      have hc : ContinuousAt (fun ε : ℝ => heatKernel (r - ε) (x - y)) 0 := by
        have hne : 4 * Real.pi * (r - 0) ≠ 0 := by
          rw [sub_zero]; positivity
        have hne' : 4 * (r - 0) ≠ 0 := by
          rw [sub_zero]; positivity
        unfold heatKernel
        fun_prop (disch := assumption)
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [sub_zero] at this
    have h2 : Tendsto (fun ε : ℝ => v (ε, y)) (𝓝[>] 0) (𝓝 (v (0, y))) := by
      have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, (hr.trans hrS).le⟩
      have hc : ContinuousOn (fun ε => v (ε, y)) (Icc 0 S) :=
        hv.comp (continuous_id.prodMk continuous_const).continuousOn
          fun ε hε => ⟨hε, mem_univ y⟩
      refine (hc 0 h0).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      exact mem_of_superset (Ioo_mem_nhdsGT (hr.trans hrS)) Ioo_subset_Icc_self
    exact h1.smul h2

/-- In caloric gauge `F_{tj}(r) = e^{rΔ}F_{tj}(0)`. -/
private theorem smoothCT_heat_elec (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    (hT : 0 < T) (hS : 0 < S) (j : Fin 2) {t r : ℝ} (ht : t ∈ Ioo 0 T) (hr : r ∈ Ioo 0 S)
    (x : Plane) :
    heat r (fun y => elecBox T S A j (0, (t, y))) x = elecBox T S A j (r, (t, x)) := by
  set v : HPlane → ℝ := fun w => elecBox T S A j (w.1, (t, w.2)) with hv
  have hp : HinfPath S v := ElecAux.hinfPath_elec h hT hS j ht
  have hsub : slab S ⊆ Icc 0 S ×ˢ (univ : Set Plane) :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hvs : ContDiffOn ℝ ∞ v (slab S) := hp.1.mono hsub
  set u : HPlane → ℂ := fun w => (v w : ℂ) with hu
  have hus : ContDiffOn ℝ ∞ u (slab S) := Complex.ofRealCLM.contDiff.comp_contDiffOn hvs
  have heq : ∀ z ∈ slab S, fderiv ℝ u z es = lap ex u z := by
    intro z hz
    refine sub_eq_zero.1 ?_
    rw [heatOp_ofReal hvs hz, ElecAux.heat_elec h hA hT hS j ht hz, Complex.ofReal_zero]
  obtain ⟨B, hB, hb⟩ := hp.2 []
  have hb' : ∀ s ∈ Ioo 0 S, eLpNorm (fun y : Plane => u (s, y)) 2 volume ≤ B := by
    intro s hs
    have hc : Continuous fun y : Plane => v (s, y) :=
      hvs.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun y => ⟨hs, mem_univ y⟩
    refine le_of_eq_of_le ?_ (hb s hs)
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (Eventually.of_forall fun y => Complex.norm_real _)
  obtain ⟨M, hM⟩ := hp.exists_norm_le hS
  have hlim := smoothCT_tendsto_heat hp.1.continuousOn hM hr.1 hr.2 x
  have hconst : (fun ε => heat (r - ε) (fun y => v (ε, y)) x) =ᶠ[𝓝[>] 0] fun _ => v (r, x) := by
    filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε
    have h1 := heat_eq_of_solution (r := ε) (s := r) hus heq hB hb' hε.1 hε.2 hr.2 x
    have h2 : heat (r - ε) (fun y => u (ε, y)) x =
        ((heat (r - ε) (fun y => v (ε, y)) x : ℝ) : ℂ) := by
      unfold heat
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp only [hu, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul])
    rw [h2] at h1
    exact (Complex.ofReal_injective h1).symm
  exact tendsto_nhds_unique (hlim.congr' hconst) tendsto_const_nhds

/-- The electric field of the slice `X(t, 0)` is `F_{tj}(0)`. -/
private theorem smoothCT_elecField (h : IsSmoothDP lam T S A φ X) (hS : 0 < S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (j : Fin 2) :
    (X t 0).elecField j =ᵐ[volume] fun x => elecBox T S A j (0, (t, x)) := by
  filter_upwards [h.elec_zero_ae hS ht j] with x hx
  rw [← h.elec_eq ⟨le_rfl, hS.le⟩ ht j x, hx]
  rfl

/-- `A_t(t, 0)` is the electric potential of the slice `X(t, 0)`. -/
private theorem smoothCT_elecPot (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    (hT : 0 < T) (hS : 0 < S) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) :
    (X t 0).elecPot S 0 x = A (0, (t, x)) dt := by
  have htc := Ioo_subset_Icc_self ht
  have hb : ContDiffOn ℝ ∞ (connT A) (dboxClosed T S) := h.hinf_connT.1
  set d : ℝ → ℝ := fun r => dBox T S none (connT A) (r, (t, x)) with hd
  have hmaps : MapsTo (fun r : ℝ => ((r, (t, x)) : DSpace)) (Icc 0 S) (dboxClosed T S) :=
    fun r hr => ⟨hr, htc, mem_univ x⟩
  have hin : ContinuousOn (fun r : ℝ => ((r, (t, x)) : DSpace)) (Icc 0 S) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hdc : ContinuousOn d (Icc 0 S) :=
    (contDiffOn_dBox hT hS hb none).continuousOn.comp hin hmaps
  have hsum : ∀ r ∈ Ioo 0 S,
      (∑ j, fderiv ℝ (heat r ((X t 0).elecField j)) x (e j)) = -d r := by
    intro r hr
    have hz : ((r, (t, x)) : DSpace) ∈ dbox T S := ⟨hr, ht, mem_univ x⟩
    have hj : ∀ j, fderiv ℝ (heat r ((X t 0).elecField j)) x (e j) =
        dBox T S (some (some j)) (elecBox T S A j) (r, (t, x)) := by
      intro j
      have e1 : heat r ((X t 0).elecField j) =
          fun y => elecBox T S A j (r, (t, y)) := by
        funext y
        rw [← smoothCT_heat_elec h hA hT hS j ht hr y]
        unfold heat
        refine integral_congr_ae ?_
        filter_upwards [smoothCT_elecField h hS ht j] with w hw
        rw [hw]
      rw [e1]
      exact ElecAux.fderiv_slice_dbox (h.smooth_elecBox hT hS j) (Ioo_subset_Icc_self hr) ht j x
    simp only [hj, hd]
    rw [ElecAux.dBox_s_connT h hA hz, neg_neg]
  have hFTC : ∫ r in (0 : ℝ)..S, d r = connT A (S, (t, x)) - connT A (0, (t, x)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r => connT A (r, (t, x))) hS.le (hb.continuousOn.comp hin hmaps)
      (fun r hr => ?_) (hdc.intervalIntegrable_of_Icc hS.le)
    have hz : ((r, (t, x)) : DSpace) ∈ dbox T S := ⟨hr, ht, mem_univ x⟩
    have h1 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r (t, x))
    have h2 := ((hb.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt r h1
    refine h2.congr_deriv ?_
    rw [hd]
    exact (dBox_eq none hz).symm
  have htop : connT A (S, (t, x)) = 0 := hA.temporal t htc x
  have hint : ∫ r in (0 : ℝ)..S, (∑ j, fderiv ℝ (heat r ((X t 0).elecField j)) x (e j)) =
      ∫ r in (0 : ℝ)..S, -d r := by
    rw [intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_of_le hS.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hsum
  unfold FEConfig.elecPot heatDivPot
  rw [hint, intervalIntegral.integral_neg, hFTC, htop, zero_sub, neg_neg]
  rfl

/-! ### The equations -/

/-- A smooth solution of (dP-CSS) in caloric-temporal gauge, with data in Coulomb gauge, satisfies
the equations of `IsReducedCT` at `s = 0`. Section 11. -/
theorem IsSmoothCT.isReducedCT {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothCT lam T S A φ X) :
    IsReducedCT lam S (Icc 0 T) fun t => X t 0 := by
  have hs := h.dp.isSmoothSolution_zero hT hS
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have h1le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  set B : HConn := A.atS 0 with hB
  set u : HPlane → ℂ := fun w => φ (0, w) with hu
  have huS : ContDiffOn ℝ ∞ u (slab T) := hs.smooth_φ.mono hsub
  have hBS : ContDiffOn ℝ ∞ B (slab T) := hs.smooth_A.mono hsub
  have hBv : ∀ v : HPlane, ContDiffOn ℝ ∞ (fun w => B w v) (Icc 0 T ×ˢ univ) := fun v =>
    hs.smooth_A.clm_apply contDiffOn_const
  have hBt : ∀ w, B w es = A (0, w) dt := fun w => rfl
  refine ⟨h.continuousOn hT hS, ?_, ?_⟩
  -- the Schrödinger equation
  · intro ψ hψ hc t ht
    rw [interior_Icc] at ht
    have htc := Ioo_subset_Icc_self ht
    have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x =>
      hopen.mem_nhds ⟨ht, mem_univ x⟩
    have hψc : Continuous ψ := hψ.continuous
    have hψ1 : ∀ v : Plane, Continuous fun x => fderiv ℝ ψ x v := fun v =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have htime := hasDerivAt_integral_smul_slice (huS.of_le h1le) hψc hc ht
    have hcongr : (fun r => ∫ x, (X r 0).φ x * (ψ x : ℂ)) =ᶠ[𝓝 t]
        fun r => ∫ x, ψ x • u (r, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hs.slice_φ r (Ioo_subset_Icc_self hr), Complex.real_smul, hu]
      ring
    refine (htime.congr_of_eventuallyEq hcongr).congr_deriv ?_
    set g : Fin 2 → Plane → ℂ := fun j x => covD B (ex j) u (t, x) with hg
    set a : Fin 2 → Plane → ℝ := fun j x => B (t, x) (ex j) with ha
    set At : Plane → ℝ := fun x => A (0, (t, x)) dt with hAt
    have hgS : ∀ j, ContDiffOn ℝ ∞ (covD B (ex j) u) (slab T) := fun j =>
      contDiffOn_covD hopen hBS huS (ex j)
    have hgc : ∀ j, ContDiff ℝ 1 (g j) := fun j => contDiff_iff_contDiffAt.2 fun x =>
      (((hgS j).contDiffAt (hz x)).comp x (contDiff_prodMk_right t).contDiffAt).of_le h1le
    have hg0 : ∀ j, Continuous (g j) := fun j => (hgc j).continuous
    have hg1 : ∀ j, Continuous fun x => fderiv ℝ (g j) x (e j) := fun j =>
      ((hgc j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have ha0 : ∀ j, Continuous (a j) := fun j => (contDiff_timeSlice (hBv (ex j)) htc).continuous
    have hAtc : Continuous At := (contDiff_timeSlice (hBv es) htc).continuous
    have huc : ContDiff ℝ ∞ fun x : Plane => u (t, x) := contDiff_timeSlice hs.smooth_φ htc
    have hφc : Continuous fun x : Plane => u (t, x) := huc.continuous
    set V : Plane → ℂ := fun x => ((lam / 2 * (1 - ‖u (t, x)‖ ^ 2) : ℝ) : ℂ) * u (t, x) *
      (ψ x : ℂ) with hV
    set W : Plane → ℂ := fun x => (At x : ℂ) * u (t, x) * (ψ x : ℂ) with hW
    set Q : Fin 2 → Plane → ℂ := fun j x => Complex.I * (a j x : ℂ) * g j x * (ψ x : ℂ) with hQ
    have hψC : Continuous fun x => (ψ x : ℂ) := Complex.continuous_ofReal.comp hψc
    have hψCs : HasCompactSupport fun x => (ψ x : ℂ) := SobolevScalar.hasCompactSupport_ofReal hc
    have hVi : Integrable V :=
      (((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub
        (hφc.norm.pow 2)))).mul hφc).mul hψC).integrable_of_hasCompactSupport hψCs.mul_left
    have hWi : Integrable W :=
      (((Complex.continuous_ofReal.comp hAtc).mul hφc).mul
        hψC).integrable_of_hasCompactSupport hψCs.mul_left
    have hQi : ∀ j, Integrable (Q j) := fun j =>
      (((continuous_const.mul (Complex.continuous_ofReal.comp (ha0 j))).mul (hg0 j)).mul
        hψC).integrable_of_hasCompactSupport hψCs.mul_left
    have hPi : ∀ j, Integrable fun x => ψ x • fderiv ℝ (g j) x (e j) := fun j =>
      (hψc.smul (hg1 j)).integrable_of_hasCompactSupport hc.smul_right
    have hDi : ∀ j, Integrable fun x => fderiv ℝ ψ x (e j) • g j x := fun j =>
      ((hψ1 (e j)).smul (hg0 j)).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (e j)).smul_right
    -- the equation, pointwise
    have hpt : ∀ x : Plane, ψ x • fderiv ℝ u (t, x) es =
        Complex.I * ((∑ j, ψ x • fderiv ℝ (g j) x (e j)) - (∑ j, Q j x) + V x + W x) := by
      intro x
      have hcss := (hs.eq (t, x) ⟨ht, mem_univ x⟩).schrodinger
      have hD : ∀ j, fderiv ℝ (g j) x (e j) = fderiv ℝ (covD B (ex j) u) (t, x) (ex j) := by
        intro j
        exact fderiv_slice (((hgS j).contDiffAt (hz x)).differentiableAt (by simp)) (e j)
      have hL : covLap B ex u (t, x) =
          ∑ j, (fderiv ℝ (g j) x (e j) - Complex.I * (a j x : ℂ) * g j x) := by
        unfold covLap
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [covD_apply, hD]
      have h0 : covD B es u (t, x) =
          fderiv ℝ u (t, x) es - Complex.I * (At x : ℂ) * u (t, x) := by
        rw [covD_apply, hBt]
      rw [hL, h0] at hcss
      simp only [Complex.real_smul, hV, hW, hQ, Fin.sum_univ_two] at hcss ⊢
      linear_combination (-(Complex.I * (ψ x : ℂ))) * hcss +
        ((ψ x : ℂ) * (fderiv ℝ u (t, x) es - Complex.I * (At x : ℂ) * u (t, x))) *
          Complex.I_sq
    -- the right side
    have hrhs : (X t 0).covPair lam ψ =
        ∫ x, (∑ j, (-(fderiv ℝ ψ x (e j) • g j x) - Q j x)) + V x := by
      have hφ : (X t 0).φ = fun x => u (t, x) := hs.slice_φ t htc
      have hX : ∀ j, (X t 0).a j = a j := fun j => hs.slice_a t htc j
      have hDφ : ∀ j, (X t 0).Dφ j =ᵐ[volume] g j := by
        intro j
        have hφ1 : ContDiff ℝ 1 (X t 0).φ := by
          rw [hφ]; exact huc.of_le h1le
        filter_upwards [(X t 0).ae_eq_Dφ j hφ1] with x hx
        have hd : DifferentiableAt ℝ u (t, x) :=
          (huS.contDiffAt (hz x)).differentiableAt (by simp)
        simp only [hx, hg, covD_apply, hφ, conn_apply_basis, hX, fderiv_slice hd (e j)]
        rfl
      unfold FEConfig.covPair
      refine integral_congr_ae ?_
      filter_upwards [hDφ 0, hDφ 1] with x h0 h1
      simp only [Fin.sum_univ_two, h0, h1, hφ, hX, hQ, hV, Complex.real_smul]
      ring
    have hpot : (∫ x, ((X t 0).elecPot S 0 x : ℂ) * (X t 0).φ x * (ψ x : ℂ)) = ∫ x, W x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smoothCT_elecPot h.dp h.gauge hT hS ht, hs.slice_φ t htc, hW, hAt, hu]
    have hPsum : Integrable fun x => ∑ j, ψ x • fderiv ℝ (g j) x (e j) :=
      integrable_finsetSum _ fun j _ => hPi j
    have hQsum : Integrable fun x => ∑ j, Q j x := integrable_finsetSum _ fun j _ => hQi j
    have hterm : ∀ j, Integrable fun x => -(fderiv ℝ ψ x (e j) • g j x) - Q j x := fun j =>
      (hDi j).neg.sub (hQi j)
    have hPQ : Integrable fun x => (∑ j, ψ x • fderiv ℝ (g j) x (e j)) - (∑ j, Q j x) :=
      hPsum.sub hQsum
    have hPQV : Integrable fun x =>
        (∑ j, ψ x • fderiv ℝ (g j) x (e j)) - (∑ j, Q j x) + V x := hPQ.add hVi
    have htsum : Integrable fun x => ∑ j, (-(fderiv ℝ ψ x (e j) • g j x) - Q j x) :=
      integrable_finsetSum _ fun j _ => hterm j
    have hparts : (∫ x, ∑ j, ψ x • fderiv ℝ (g j) x (e j)) - (∫ x, ∑ j, Q j x) =
        ∫ x, ∑ j, (-(fderiv ℝ ψ x (e j) • g j x) - Q j x) := by
      rw [integral_finsetSum _ fun j _ => hPi j, integral_finsetSum _ fun j _ => hQi j,
        integral_finsetSum _ fun j _ => hterm j, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : ∫ x, (-(fderiv ℝ ψ x (e j) • g j x) - Q j x) =
          (-∫ x, fderiv ℝ ψ x (e j) • g j x) - ∫ x, Q j x := by
        rw [← integral_neg]
        exact integral_sub (hDi j).neg (hQi j)
      rw [e1, integral_smul_fderiv_eq (hgc j) hψ hc (e j)]
    rw [hrhs, hpot, integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
      integral_add hPQV hWi, integral_add hPQ hVi, integral_sub hPsum hQsum,
      integral_add htsum hVi, hparts]
  -- Ampère's law
  · intro j ψ hψ hc t ht
    rw [interior_Icc] at ht
    have htc := Ioo_subset_Icc_self ht
    have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x =>
      hopen.mem_nhds ⟨ht, mem_univ x⟩
    have hψc : Continuous ψ := hψ.continuous
    set F : HPlane → ℝ := fun w => B w (ex j) with hF
    have hFS : ContDiffOn ℝ ∞ F (slab T) := (hBv (ex j)).mono hsub
    have htime := hasDerivAt_integral_smul_slice (hFS.of_le h1le) hψc hc ht
    have hcongr : (fun r => ∫ x, (X r 0).a j x * ψ x) =ᶠ[𝓝 t]
        fun r => ∫ x, ψ x • F (r, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hs.slice_a r (Ioo_subset_Icc_self hr), smul_eq_mul, hF]
      ring
    refine (htime.congr_of_eventuallyEq hcongr).congr_deriv ?_
    set At : Plane → ℝ := fun x => A (0, (t, x)) dt with hAt
    set E : Plane → ℝ := fun x => elecBox T S A j (0, (t, x)) with hE
    have hAtc : ContDiff ℝ 1 At := (contDiff_timeSlice (hBv es) htc).of_le h1le
    have hEc : Continuous E :=
      (contDiff_slice_box (h.dp.smooth_elecBox hT hS j) ⟨le_rfl, hS.le⟩ htc).continuous
    have hd1 : Continuous fun x => fderiv ℝ At x (e j) :=
      (hAtc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hEi : Integrable fun x => ψ x * E x :=
      (hψc.mul hEc).integrable_of_hasCompactSupport hc.mul_right
    have hPi : Integrable fun x => ψ x • fderiv ℝ At x (e j) :=
      (hψc.smul hd1).integrable_of_hasCompactSupport hc.smul_right
    have hpt : ∀ x : Plane, ψ x • fderiv ℝ F (t, x) es =
        ψ x * E x + ψ x • fderiv ℝ At x (e j) := by
      intro x
      have h1 : A.elec t 0 j x = E x := h.dp.elec_eq ⟨le_rfl, hS.le⟩ ht j x
      have h2 : A.elec t 0 j x = fderiv ℝ F (t, x) es - fderiv ℝ At x (e j) := by
        change curv B es (ex j) (t, x) = _
        rw [curv_apply]
        refine congrArg₂ (· - ·) rfl ?_
        have hd : DifferentiableAt ℝ (fun w => B w es) (t, x) :=
          (((hBv es).mono hsub).contDiffAt (hz x)).differentiableAt (by simp)
        exact (fderiv_slice hd (e j)).symm
      have h3 : fderiv ℝ F (t, x) es = E x + fderiv ℝ At x (e j) := by
        rw [← h1, h2]; ring
      rw [h3, smul_add, smul_eq_mul]
    have hfield : (∫ x, (X t 0).elecField j x * ψ x) = ∫ x, ψ x * E x := by
      refine integral_congr_ae ?_
      filter_upwards [smoothCT_elecField h.dp hS ht j] with x hx
      rw [hx, mul_comm]
    have hpot : (∫ x, (X t 0).elecPot S 0 x * fderiv ℝ ψ x (e j)) =
        ∫ x, fderiv ℝ ψ x (e j) • At x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smoothCT_elecPot h.dp h.gauge hT hS ht, hAt, smul_eq_mul, mul_comm]
    rw [hfield, hpot, integral_congr_ae (Eventually.of_forall hpt), integral_add hEi hPi,
      integral_smul_fderiv_eq hAtc hψ hc (e j), ← sub_eq_add_neg]

end Magnetic
