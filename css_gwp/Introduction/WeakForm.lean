module

public import css_gwp.Introduction.Topology
public import css_gwp.Picard.Defs
import css_gwp.Configurations.ChangeConnection
import css_gwp.Conservation.Conservation
import css_gwp.Picard.Algebra
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth solutions are solutions in the energy class

A smooth solution of (CSS) in DeTurck gauge is a solution of (CSS-DT) in the sense of
`IsSolutionDT`: it is a continuous path in `𝔈`, and the equations hold after testing against a
test function of `x`. This checks the signs and factors in `FEConfig.schrPair` and
`FEConfig.heatPair`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Differentiation in `t` under `∫ ψ(x) F(t, x) dx` for `F` of class `C¹` on the open slab. -/
theorem hasDerivAt_integral_smul_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t : ℝ} {F : HPlane → E} (hF : ContDiffOn ℝ 1 F (slab T))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, ψ x • F (s, x)) (∫ x, ψ x • fderiv ℝ F (t, x) es) t := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds ht)
  have hD : ContinuousOn (fun z => fderiv ℝ F z es) (slab T) :=
    (hF.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  have hK : Metric.closedBall t r ×ˢ tsupport ψ ⊆ slab T := prod_mono hsub (subset_univ _)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t r).prod hc).exists_bound_of_continuousOn
    (hD.mono hK)
  have hslice : ∀ {G : HPlane → E}, ContinuousOn G (slab T) → ∀ s ∈ Ioo 0 T,
      Continuous fun x : Plane => ψ x • G (s, x) := fun hG s hs =>
    hψ.smul (hG.comp_continuous (by fun_prop) fun x => ⟨hs, mem_univ x⟩)
  have hint : ∀ {G : HPlane → E}, ContinuousOn G (slab T) → ∀ s ∈ Ioo 0 T,
      Integrable fun x : Plane => ψ x • G (s, x) := fun hG s hs =>
    (hslice hG s hs).integrable_of_hasCompactSupport hc.smul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => ψ x • F (s, x)) (F' := fun s x => ψ x • fderiv ℝ F (s, x) es)
    (bound := fun x => ‖ψ x‖ * M) (Metric.closedBall_mem_nhds t hr) ?_
    (hint hF.continuousOn t ht) (hslice hD t ht).aestronglyMeasurable ?_
    ((hψ.integrable_of_hasCompactSupport hc).norm.mul_const M) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hslice hF.continuousOn s hs).aestronglyMeasurable
  · refine ae_of_all _ fun x s hs => ?_
    by_cases hx : x ∈ tsupport ψ
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (s, x) ⟨hs, hx⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · refine ae_of_all _ fun x s hs => ?_
    have hz : slab T ∈ 𝓝 ((s, x) : HPlane) := hopen.mem_nhds ⟨hsub hs, mem_univ x⟩
    have h2 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact (((hF.contDiffAt hz).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      h2).const_smul (ψ x)

/-- Integration by parts against a test function. -/
theorem integral_smul_fderiv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Plane → F} (hf : ContDiff ℝ 1 f) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Plane) :
    ∫ x, ψ x • fderiv ℝ f x v = -∫ x, fderiv ℝ ψ x v • f x := by
  have h := (hasWeakDeriv_of_contDiffOn isOpen_univ hf.contDiffOn v).2.2 ψ hψ hc (subset_univ _)
  rw [h, neg_neg]

variable {lam T : ℝ} {a : Pot} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-- A smooth solution is a continuous path in the topology of `𝔈`. -/
private theorem IsSmoothSolution.continuousOn_path {A : HConn}
    (h : IsSmoothSolution lam T A φ X) : ContinuousOn X (Icc 0 T) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  refine (h.continuous t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hG : (fun x => (X s).G x - (X t).G x) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [h.gauss_eq s hs, h.gauss_eq t ht] with x h1 h2
    rw [h1, h2, sub_self]
  rw [FEConfig.edist_def, eLpNorm_congr_ae hG]
  simp

/-- The a.e. identification of the weak derivatives of a time slice with the classical ones. -/
private structure SliceData (a : Pot) (φ : HPlane → ℂ) (Z : FEConfig) (t : ℝ) : Prop where
  pot : ∀ j, Z.a j = fun x => a j (t, x)
  scalar : Z.φ = fun x => φ (t, x)
  da : ∀ l j, Z.da l j =ᵐ[volume] fun x => fderiv ℝ (fun y => a j (t, y)) x (e l)
  Dφ : ∀ j, Z.Dφ j =ᵐ[volume] fun x => covD (spConn a) (ex j) φ (t, x)
  dG : ∀ j, Z.dG j =ᵐ[volume] fun x => fderiv ℝ (gaussField (spConn a) φ) (t, x) (ex j)

/-- The potentials of a smooth solution in DeTurck gauge are smooth on `[0, T] × ℝ²`. -/
private theorem IsSmoothSolution.smooth_pot (h : IsSmoothSolution lam T (dtConn a) φ X)
    (k : Fin 2) : ContDiffOn ℝ ∞ (a k) (Icc 0 T ×ˢ univ) :=
  (h.smooth_A.clm_apply (contDiffOn_const (c := ex k))).congr fun z _ => (dtConn_ex a z k).symm

/-- The Gauss tension field of smooth potentials is smooth on the open slab. -/
private theorem contDiffOn_gaussField_spConn {Ω : Set HPlane} (hΩ : IsOpen Ω)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ContDiffOn ℝ ∞ (gaussField (spConn a) φ) Ω :=
  ((contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2).sub
    (contDiffOn_magField hΩ (contDiffOn_spConn ha))

private theorem IsSmoothSolution.sliceData (h : IsSmoothSolution lam T (dtConn a) φ X)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : SliceData a φ (X t) t := by
  have htc := Ioo_subset_Icc_self ht
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have haS : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T) := fun k => (h.smooth_pot k).mono hsub
  have hφS : ContDiffOn ℝ ∞ φ (slab T) := h.smooth_φ.mono hsub
  have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x =>
    hopen.mem_nhds ⟨ht, mem_univ x⟩
  have ha : ∀ j, (X t).a j = fun x => a j (t, x) := fun j => by
    rw [h.slice_a t htc j]
    simp only [dtConn_ex]
  have hs : (X t).φ = fun x => φ (t, x) := h.slice_φ t htc
  have hac : ∀ j, ContDiff ℝ 1 ((X t).a j) := fun j => by
    rw [ha j]
    exact (contDiff_timeSlice (h.smooth_pot j) htc).of_le (WithTop.coe_le_coe.2 le_top)
  have hsc : ContDiff ℝ 1 (X t).φ := by
    rw [hs]
    exact (contDiff_timeSlice h.smooth_φ htc).of_le (WithTop.coe_le_coe.2 le_top)
  have hda : ∀ l j, (X t).da l j =ᵐ[volume] fun x => fderiv ℝ (fun y => a j (t, y)) x (e l) :=
    fun l j => by
      have h1 := (X t).ae_eq_da (j := l) (k := j) (hac j)
      rwa [ha j] at h1
  refine ⟨ha, hs, hda, fun j => ?_, fun j => ?_⟩
  · filter_upwards [(X t).ae_eq_Dφ j hsc] with x hx
    have hd : DifferentiableAt ℝ φ (t, x) :=
      (hφS.contDiffAt (hz x)).differentiableAt (by simp)
    rw [hx, covD_apply, covD_apply, hs, conn_apply_basis, ha j, spConn_ex,
      fderiv_slice hd (e j)]
    rfl
  · have hG : (X t).G =ᵐ[volume] fun x => gaussField (spConn a) φ (t, x) := by
      filter_upwards [hda 0 1, hda 1 0] with x h1 h2
      have hd : ∀ k, DifferentiableAt ℝ (a k) (t, x) := fun k =>
        ((haS k).contDiffAt (hz x)).differentiableAt (by simp)
      simp only [FEConfig.G, FEConfig.F, gaussField, gaussTension, magField, curv_spConn_ex,
        h1, h2, hs]
      rw [fderiv_slice (hd 1), fderiv_slice (hd 0)]
      rfl
    have hgS := contDiffOn_gaussField_spConn hopen haS hφS
    have hgc : ContDiff ℝ 1 fun x : Plane => gaussField (spConn a) φ (t, x) :=
      contDiff_iff_contDiffAt.2 fun x =>
        ((hgS.contDiffAt (hz x)).comp x (contDiff_prodMk_right t).contDiffAt).of_le
          (WithTop.coe_le_coe.2 le_top)
    have h1 := HasWeakDeriv.congr_ae ((X t).weak_dG j)
      (f' := fun x => gaussField (spConn a) φ (t, x)) (g' := (X t).dG j)
      (by rw [Measure.restrict_univ]; exact hG) (by rfl)
    have h2 := h1.ae_unique isOpen_univ
      (hasWeakDeriv_of_contDiffOn isOpen_univ hgc.contDiffOn (e j))
    rw [Measure.restrict_univ] at h2
    filter_upwards [h2] with x hx
    rw [hx]
    exact fderiv_slice ((hgS.contDiffAt (hz x)).differentiableAt (by simp)) (e j)

/-- Consistency of the definition: smooth solutions of (CSS) in DeTurck gauge are solutions in the
sense of `IsSolutionDT`. -/
theorem IsSmoothSolution.isSolutionDT {lam T : ℝ} {a : Pot} {φ : HPlane → ℂ} {X : ℝ → FEConfig}
    (h : IsSmoothSolution lam T (dtConn a) φ X) : IsSolutionDT lam (Icc 0 T) X := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have haS : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T) := fun k => (h.smooth_pot k).mono hsub
  have hφS : ContDiffOn ℝ ∞ φ (slab T) := h.smooth_φ.mono hsub
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z :=
    (css_deturck_iff hopen (fun k => (haS k).of_le h2) (hφS.of_le h2)).1 h.eq
  refine ⟨h.continuousOn_path, ?_, ?_⟩
  -- the Schrödinger equation
  · intro ψ hψ hc t ht
    rw [interior_Icc] at ht
    have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x =>
      hopen.mem_nhds ⟨ht, mem_univ x⟩
    have hS := h.sliceData ht
    have hψc : Continuous ψ := hψ.continuous
    have hψ1 : ∀ v : Plane, Continuous fun x => fderiv ℝ ψ x v := fun v =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have htime := hasDerivAt_integral_smul_slice (hφS.of_le h1) hψc hc ht
    have hcongr : (fun s => ∫ x, (X s).φ x * (ψ x : ℂ)) =ᶠ[𝓝 t]
        fun s => ∫ x, ψ x • φ (s, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [h.slice_φ s (Ioo_subset_Icc_self hs), Complex.real_smul]
      ring
    refine (htime.congr_of_eventuallyEq hcongr).congr_deriv ?_
    -- the classical slices
    set f : Fin 2 → Plane → ℝ := fun j x => a j (t, x) with hf
    set g : Fin 2 → Plane → ℂ := fun j x => covD (spConn a) (ex j) φ (t, x) with hg
    have hfc : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
      contDiff_timeSlice (h.smooth_pot j) (Ioo_subset_Icc_self ht)
    have hgS : ∀ j, ContDiffOn ℝ ∞ (covD (spConn a) (ex j) φ) (slab T) := fun j =>
      contDiffOn_covD hopen (contDiffOn_spConn haS) hφS (ex j)
    have hgc : ∀ j, ContDiff ℝ 1 (g j) := fun j => contDiff_iff_contDiffAt.2 fun x =>
      (((hgS j).contDiffAt (hz x)).comp x (contDiff_prodMk_right t).contDiffAt).of_le h1
    have hg0 : ∀ j, Continuous (g j) := fun j => (hgc j).continuous
    have hg1 : ∀ j, Continuous fun x => fderiv ℝ (g j) x (e j) := fun j =>
      ((hgc j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hf0 : ∀ j, Continuous (f j) := fun j => (hfc j).continuous
    have hf1 : ∀ j, Continuous fun x => fderiv ℝ (f j) x (e j) := fun j =>
      ((hfc j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hφc : Continuous fun x : Plane => φ (t, x) :=
      (contDiff_timeSlice h.smooth_φ (Ioo_subset_Icc_self ht)).continuous
    set R : Plane → ℂ := fun x =>
      (∑ j, -(Complex.I * (f j x : ℂ) * g j x * (ψ x : ℂ))) +
        ((fderiv ℝ (f 0) x (e 0) + fderiv ℝ (f 1) x (e 1) +
          lam / 2 * (1 - ‖φ (t, x)‖ ^ 2) : ℝ) : ℂ) * φ (t, x) * (ψ x : ℂ) with hR
    have hRi : Integrable R := by
      have hψC : Continuous fun x => (ψ x : ℂ) := Complex.continuous_ofReal.comp hψc
      refine Continuous.integrable_of_hasCompactSupport (Continuous.add ?_ ?_) ?_
      · exact continuous_finsetSum _ fun j _ => ((((Complex.continuous_ofReal.comp
          (hf0 j)).const_mul Complex.I).mul (hg0 j)).mul hψC).neg
      · exact ((Complex.continuous_ofReal.comp (((hf1 0).add (hf1 1)).add
          (continuous_const.mul (continuous_const.sub (hφc.norm.pow 2))))).mul hφc).mul hψC
      · refine HasCompactSupport.intro hc fun x hx => ?_
        simp [hR, image_eq_zero_of_notMem_tsupport hx]
    have hPi : ∀ j, Integrable fun x => ψ x • fderiv ℝ (g j) x (e j) := fun j =>
      (hψc.smul (hg1 j)).integrable_of_hasCompactSupport hc.smul_right
    have hQi : ∀ j, Integrable fun x => fderiv ℝ ψ x (e j) • g j x := fun j =>
      ((hψ1 (e j)).smul (hg0 j)).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (e j)).smul_right
    -- the equation, pointwise
    have hpt : ∀ x : Plane, ψ x • fderiv ℝ φ (t, x) es =
        Complex.I * ((∑ j, ψ x • fderiv ℝ (g j) x (e j)) + R x) := by
      intro x
      have hs := (heq (t, x) ⟨ht, mem_univ x⟩).schrodinger
      have hdiv : sdiv a (t, x) = fderiv ℝ (f 0) x (e 0) + fderiv ℝ (f 1) x (e 1) := by
        rw [sdiv, Fin.sum_univ_two]
      have hcov : ∀ j, covD (spConn a) (ex j) (covD (spConn a) (ex j) φ) (t, x) =
          fderiv ℝ (g j) x (e j) - Complex.I * (f j x : ℂ) * g j x := by
        intro j
        have hd : DifferentiableAt ℝ (covD (spConn a) (ex j) φ) (t, x) :=
          ((hgS j).contDiffAt (hz x)).differentiableAt (by simp)
        rw [covD_apply, spConn_ex, hg, fderiv_slice hd (e j)]
        rfl
      simp only [schrOp, covLap, hcov, hdiv, higgsV, Fin.sum_univ_two] at hs
      simp only [hR, Fin.sum_univ_two, Complex.real_smul]
      push_cast at hs ⊢
      linear_combination (-(Complex.I * (ψ x : ℂ))) * hs +
        ((ψ x : ℂ) * fderiv ℝ φ (t, x) es) * Complex.I_mul_I
    have hrhs : (X t).schrPair lam ψ = (∑ j, -∫ x, fderiv ℝ ψ x (e j) • g j x) + ∫ x, R x := by
      have hae : (X t).schrPair lam ψ =
          ∫ x, (∑ j, -(fderiv ℝ ψ x (e j) • g j x)) + R x := by
        refine integral_congr_ae ?_
        filter_upwards [hS.da 0 0, hS.da 1 1, hS.Dφ 0, hS.Dφ 1] with x h00 h11 hD0 hD1
        simp only [hR, Fin.sum_univ_two, h00, h11, hD0, hD1, hS.pot, hS.scalar, Complex.real_smul,
          hf, hg]
        ring
      have hQn : ∀ j, Integrable fun x => -(fderiv ℝ ψ x (e j) • g j x) :=
        fun j => (hQi j).neg
      rw [hae, integral_add (integrable_finsetSum _ fun j _ => hQn j) hRi,
        integral_finsetSum _ fun j _ => hQn j]
      simp only [integral_neg]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
      integral_add (integrable_finsetSum _ fun j _ => hPi j) hRi,
      integral_finsetSum _ fun j _ => hPi j, hrhs]
    simp only [integral_smul_fderiv_eq (hgc _) hψ hc]
  -- the heat equations
  · intro j ψ hψ hc t ht
    rw [interior_Icc] at ht
    have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x =>
      hopen.mem_nhds ⟨ht, mem_univ x⟩
    have hS := h.sliceData ht
    have hψc : Continuous ψ := hψ.continuous
    have hψ1 : ∀ v : Plane, Continuous fun x => fderiv ℝ ψ x v := fun v =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have htime := hasDerivAt_integral_smul_slice ((haS j).of_le h1) hψc hc ht
    have hcongr : (fun s => ∫ x, (X s).a j x * ψ x) =ᶠ[𝓝 t]
        fun s => ∫ x, ψ x • a j (s, x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [(h.sliceData hs).pot, smul_eq_mul, mul_comm]
    refine (htime.congr_of_eventuallyEq hcongr).congr_deriv ?_
    set f : Plane → ℝ := fun x => a j (t, x) with hf
    have hfc : ContDiff ℝ ∞ f :=
      contDiff_timeSlice (h.smooth_pot j) (Ioo_subset_Icc_self ht)
    have hdf : ∀ l, ContDiff ℝ 1 fun x => fderiv ℝ f x (e l) := fun l =>
      (contDiff_infty_iff_fderiv.1 hfc).2.clm_apply contDiff_const |>.of_le h1
    have hdf0 : ∀ l, Continuous fun x => fderiv ℝ f x (e l) := fun l => (hdf l).continuous
    have hdf1 : ∀ l, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ f y (e l)) x (e l) :=
      fun l => ((hdf l).continuous_fderiv one_ne_zero).clm_apply continuous_const
    set S : Plane → ℝ := fun x => dtSource a φ (gaussField (spConn a) φ) j (t, x) with hSdef
    have hgS := contDiffOn_gaussField_spConn hopen haS hφS
    have hSc : Continuous S := by
      have hcov : ∀ k, ContinuousOn (covD (spConn a) (ex k) φ) (slab T) := fun k =>
        (contDiffOn_covD hopen (contDiffOn_spConn haS) hφS (ex k)).continuousOn
      have hdg : ∀ u, ContinuousOn (fun z => fderiv ℝ (gaussField (spConn a) φ) z u)
          (slab T) := fun u =>
        ((hgS.of_le h1).continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
      have hmom : ∀ k, ContinuousOn (moment a φ k) (slab T) := fun k =>
        Complex.continuous_re.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn hφS.continuousOn).mul (hcov k))
      have hcur : ∀ k, ContinuousOn (current (spConn a) φ (ex k)) (slab T) := fun k =>
        Complex.continuous_im.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn hφS.continuousOn).mul (hcov k))
      have hflux : ContinuousOn (fluxK a φ j) (slab T) :=
        (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hcur k)).neg.add (hmom j)
      have hsrc : ContinuousOn (dtSource a φ (gaussField (spConn a) φ) j) (slab T) :=
        (hflux.add (hdg (ex j))).add
          (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul ((hmom l).add (hdg (ex l))))
      exact hsrc.comp_continuous (by fun_prop) fun x => ⟨ht, mem_univ x⟩
    have hSi : Integrable fun x => S x * ψ x :=
      (hSc.mul hψc).integrable_of_hasCompactSupport hc.mul_left
    have hPi : ∀ l, Integrable fun x => ψ x • fderiv ℝ (fun y => fderiv ℝ f y (e l)) x (e l) :=
      fun l => (hψc.smul (hdf1 l)).integrable_of_hasCompactSupport hc.smul_right
    have hQi : ∀ l, Integrable fun x => fderiv ℝ ψ x (e l) • fderiv ℝ f x (e l) := fun l =>
      ((hψ1 (e l)).smul (hdf0 l)).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (e l)).smul_right
    have hpt : ∀ x : Plane, ψ x • fderiv ℝ (a j) (t, x) es =
        (∑ l, ψ x • fderiv ℝ (fun y => fderiv ℝ f y (e l)) x (e l)) + S x * ψ x := by
      intro x
      have hs := (heq (t, x) ⟨ht, mem_univ x⟩).heat j
      have hlap : lap ex (a j) (t, x) =
          ∑ l, fderiv ℝ (fun y => fderiv ℝ f y (e l)) x (e l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have haj : ∀ w ∈ slab T, DifferentiableAt ℝ (a j) w := fun w hw =>
          ((haS j).contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
        have hd : DifferentiableAt ℝ (fun w => fderiv ℝ (a j) w (ex l)) (t, x) :=
          (contDiffAt_fderiv_apply (n := 1) (((haS j).of_le h2).contDiffAt (hz x))
            (by norm_num) (ex l)).differentiableAt one_ne_zero
        have he : (fun y => fderiv ℝ f y (e l)) =
            fun y => fderiv ℝ (a j) (t, y) (ex l) := by
          funext y
          exact fderiv_slice (haj (t, y) ⟨ht, mem_univ y⟩) (e l)
        rw [he, fderiv_slice hd (e l)]
        rfl
      have hs' : fderiv ℝ (a j) (t, x) es =
          (∑ l, fderiv ℝ (fun y => fderiv ℝ f y (e l)) x (e l)) + S x := by
        rw [← hlap, hSdef]
        linarith only [hs]
      rw [hs']
      simp only [smul_eq_mul, Fin.sum_univ_two]
      ring
    have hrhs : (X t).heatPair j ψ =
        (∑ l, -∫ x, fderiv ℝ ψ x (e l) • fderiv ℝ f x (e l)) + ∫ x, S x * ψ x := by
      have hae : (X t).heatPair j ψ =
          ∫ x, (∑ l, -(fderiv ℝ ψ x (e l) • fderiv ℝ f x (e l))) + S x * ψ x := by
        refine integral_congr_ae ?_
        filter_upwards [hS.da 0 0, hS.da 0 1, hS.da 1 0, hS.da 1 1, hS.Dφ 0, hS.Dφ 1, hS.dG 0,
          hS.dG 1] with x h00 h01 h10 h11 hD0 hD1 hG0 hG1
        have hda : ∀ l, (X t).da l j x = fderiv ℝ f x (e l) := by
          intro l
          fin_cases j <;> fin_cases l <;> assumption
        have hD : ∀ k, (X t).Dφ k x = covD (spConn a) (ex k) φ (t, x) :=
          Fin.forall_fin_two.2 ⟨hD0, hD1⟩
        have hG : ∀ k, (X t).dG k x = fderiv ℝ (gaussField (spConn a) φ) (t, x) (ex k) :=
          Fin.forall_fin_two.2 ⟨hG0, hG1⟩
        have hsrc : (X t).heatSource j x = S x := by
          simp only [FEConfig.heatSource, FEConfig.current, hSdef, dtSource, fluxK, moment,
            current, hD, hG, hS.scalar, Fin.sum_univ_two]
          fin_cases j <;> simp [eps] <;> ring
        simp only [hda, hsrc, smul_eq_mul, Finset.sum_neg_distrib]
      have hQn : ∀ l, Integrable fun x => -(fderiv ℝ ψ x (e l) • fderiv ℝ f x (e l)) :=
        fun l => (hQi l).neg
      rw [hae, integral_add (integrable_finsetSum _ fun l _ => hQn l) hSi,
        integral_finsetSum _ fun l _ => hQn l]
      simp only [integral_neg]
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_add (integrable_finsetSum _ fun l _ => hPi l) hSi,
      integral_finsetSum _ fun l _ => hPi l, hrhs]
    simp only [integral_smul_fderiv_eq (hdf _) hψ hc]

end Magnetic
