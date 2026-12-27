module

public import css_gwp.Caloric.ExtDefs
public import css_gwp.Caloric.Uniqueness
public import css_gwp.Caloric.Extension.Existence
public import css_gwp.Caloric.Extension.Equations
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.GaugeCovariance
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Caloric extensions of general finite-energy data

## Main statements

* `exists_global_extension`, `exists_caloricExt` (in `css_gwp.Caloric.Extension.Existence`):
  existence.
* `IsGaugeTransform.flow_gauge`: two caloric flows for gauge equivalent data differ by a smooth
  gauge transformation which does not depend on `s`.
* `IsGaugeTransform.flow_unique`: uniqueness for general finite-energy data.
* `CaloricExt.unique`: uniqueness of the caloric extension (paper: lem:lwp-heat).
* `CaloricExt.weak_equations` (in `css_gwp.Caloric.Extension.Equations`): the equations of a
  caloric extension in the sense of distributions.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Weak derivatives and constants -/

/-- A locally integrable function on the plane with vanishing weak gradient is a.e. constant. -/
theorem ae_const_of_weakGrad_zero {u : Plane → ℝ}
    (hu : ∀ j, HasWeakDeriv univ (e j) u (fun _ => 0)) : ∃ k : ℝ, u =ᵐ[volume] fun _ => k := by
  have hl : LocallyIntegrable u := locallyIntegrableOn_univ.1 (hu 0).1
  have hm : ∀ n, ContDiff ℝ ∞ (moll n u) := fun n => contDiff_moll n hl
  have hd : ∀ n x, fderiv ℝ (moll n u) x = 0 := by
    intro n x
    have he : ∀ j, fderiv ℝ (moll n u) x (e j) = 0 := by
      intro j
      rw [fderiv_moll_eq_neg_integral hl]
      have htest : ContDiff ℝ ∞ (fun y => mollifier n (x - y) : Plane → ℝ) :=
        (contDiff_mollifier n).comp (contDiff_const.sub contDiff_id)
      have h := (hu j).2.2 _ htest
        ((hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)) (subset_univ _)
      simp only [smul_eq_mul, mul_zero, integral_zero, neg_zero] at h
      rw [h, neg_zero]
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • e 0 + v 1 • e 1 := by
      ext i
      fin_cases i <;> simp [e]
    rw [hv]
    simp [he]
  have hconst : ∀ n x, moll n u x = moll n u 0 := fun n x =>
    is_const_of_fderiv_eq_zero ((hm n).differentiable (by simp)) (hd n) x 0
  have h := ae_tendsto_moll hl
  obtain ⟨x₀, hx₀⟩ := h.exists
  refine ⟨u x₀, ?_⟩
  filter_upwards [h] with x hx
  refine tendsto_nhds_unique hx ?_
  have : (fun n => moll n u x) = fun n => moll n u x₀ := by
    funext n
    rw [hconst n x, hconst n x₀]
  rwa [this]

/-! ### Comparison of two flows -/

/-- Two caloric flows for gauge equivalent data differ by a smooth gauge transformation `e^{iη}`
which does not depend on `s`. -/
theorem IsGaugeTransform.flow_gauge {S : ℝ} (hS : 0 < S) {g g' : Gauge} {X X' Y Y' : FEConfig}
    {A A' : HConn} {φ φ' : HPlane → ℂ} (hg : IsGaugeTransform g Y X)
    (hg' : IsGaugeTransform g' Y' X') (hX : X.Equiv X') (h : IsCaloricFlow S Y A φ)
    (h' : IsCaloricFlow S Y' A' φ') : ∃ η : Plane → ℝ, ContDiff ℝ ∞ η ∧
      (∀ᵐ x, g.phase x * Complex.exp (Complex.I * (η x : ℂ)) = g'.phase x) ∧
      (∀ k, (fun x => g.dχ k x + fderiv ℝ η x (e k)) =ᵐ[volume] g'.dχ k) ∧
      (∀ z ∈ slab S, ∀ k, A z (ex k) = A' z (ex k) + fderiv ℝ η z.2 (e k)) ∧
      (∀ z ∈ slab S, φ z = Complex.exp (Complex.I * (η z.2 : ℂ)) * φ' z) ∧
      ∀ z ∈ slab S, magField A z = magField A' z := by
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hXf := hX.isGaugeTransform.fields
  have hF : Y.F =ᵐ[volume] Y'.F :=
    hg.fields.2.1.symm.trans (hXf.2.1.symm.trans hg'.fields.2.1)
  obtain ⟨c, hcs, hc, hcae, hcurl, hmag⟩ := h.conn_diff hS h' hF
  have hcχ : ∀ k, c k =ᵐ[volume] fun x => g'.dχ k x - g.dχ k x := by
    intro k
    filter_upwards [hcae k, hg.a k, hg'.a k, hX.1 k] with x h1 h2 h3 h4
    rw [h1]
    linarith
  -- a primitive of `c`
  have hω : ContDiff ℝ ∞ (conn c) := by
    unfold conn
    exact ContDiff.sum fun k _ => (hcs k).smul contDiff_const
  have hconn : ∀ x (j : Fin 2), conn c x (e j) = c j x := by
    intro x j
    simp [conn, e, Fin.sum_univ_two, PiLp.single_apply]
    fin_cases j <;> simp
  have hsym : ∀ x ∈ (univ : Set Plane), ∀ u v, fderiv ℝ (conn c) x u v =
      fderiv ℝ (conn c) x v u := by
    intro x _ u v
    have hdω : DifferentiableAt ℝ (conn c) x := hω.differentiable (by simp) x
    have h1 : ∀ i j : Fin 2, fderiv ℝ (conn c) x (e i) (e j) = fderiv ℝ (c j) x (e i) := by
      intro i j
      have h2 := fderiv_clm_apply hdω (differentiableAt_const (e j))
      have h3 : (fun y => conn c y (e j)) = c j := funext fun y => hconn y j
      rw [h3] at h2
      rw [h2]
      simp
    have h01 : fderiv ℝ (conn c) x (e 0) (e 1) = fderiv ℝ (conn c) x (e 1) (e 0) := by
      rw [h1, h1, hcurl]
    have hv : ∀ v : Plane, v = v 0 • e 0 + v 1 • e 1 := by
      intro v
      ext i
      fin_cases i <;> simp [e]
    rw [hv u, hv v]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h01]
    ring
  obtain ⟨p, hp⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hω.differentiable (by simp)).differentiableOn hsym
  have hpd : ∀ x, HasFDerivAt p (conn c x) x := fun x => hp x (mem_univ x)
  have hpf : fderiv ℝ p = conn c := funext fun x => (hpd x).fderiv
  have hps : ContDiff ℝ ∞ p :=
    contDiff_infty_iff_fderiv.2 ⟨fun x => (hpd x).differentiableAt, hpf ▸ hω⟩
  -- the constant
  have hpw : ∀ j, HasWeakDeriv univ (e j) p (c j) := by
    intro j
    have h1 := hasWeakDeriv_of_contDiffOn isOpen_univ
      (hps.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn (e j)
    have h2 : (fun x => fderiv ℝ p x (e j)) = c j := by
      funext x
      rw [hpf, hconn]
    rwa [h2] at h1
  have hzero : ∀ j, HasWeakDeriv univ (e j) (fun x => g'.χ x - g.χ x - p x) (fun _ => 0) := by
    intro j
    have h1 := (HasWeakDeriv.sub (HasWeakDeriv.sub (g'.weak_d j) (g.weak_d j)) (hpw j))
    refine h1.congr_ae EventuallyEq.rfl ?_
    rw [Measure.restrict_univ]
    filter_upwards [hcχ j] with x hx
    rw [hx, sub_self]
  obtain ⟨κ, hκ⟩ := ae_const_of_weakGrad_zero hzero
  set η : Plane → ℝ := fun x => p x + κ with hη
  have hηs : ContDiff ℝ ∞ η := hps.add contDiff_const
  have hηd : ∀ x, fderiv ℝ η x = conn c x := fun x => ((hpd x).add_const κ).fderiv
  have hηk : ∀ x k, fderiv ℝ η x (e k) = c k x := fun x k => by rw [hηd, hconn]
  have hphase : ∀ᵐ x, g.phase x * Complex.exp (Complex.I * (η x : ℂ)) = g'.phase x := by
    filter_upwards [hκ] with x hx
    rw [Gauge.phase, Gauge.phase, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 3
    simp only [hη]
    linarith
  have hAd : ∀ z ∈ slab S, ∀ k, A z (ex k) = A' z (ex k) + fderiv ℝ η z.2 (e k) := by
    intro z hz k
    rw [hηk, hc z hz k]
  -- the scalar fields
  set θ : HPlane → ℝ := fun z => η z.2 with hθ
  have hθs : ContDiff ℝ ∞ θ := hηs.comp contDiff_snd
  have hθd : ∀ (z v : HPlane), fderiv ℝ θ z v = fderiv ℝ η z.2 v.2 := by
    intro z v
    have h1 := (hηs.differentiable (by simp) z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    rw [show θ = η ∘ Prod.snd from rfl, h1.fderiv]
    rfl
  have hgauge : ∀ z ∈ slab S, gaugeA θ A' z = A z := by
    intro z hz
    refine hconn_ext ?_ fun k => ?_
    · change A' z es + fderiv ℝ θ z es = A z es
      rw [hθd, h.caloric z hz, h'.caloric z hz]
      simp [es]
    · change A' z (ex k) + fderiv ℝ θ z (ex k) = A z (ex k)
      rw [hθd, hAd z hz k]
      rfl
  set ψ : HPlane → ℂ := gaugeΦ θ φ' with hψ
  have hψs : ContDiffOn ℝ ∞ ψ (slab S) := by
    have h1 : ContDiff ℝ ∞ (fun z => Complex.exp (Complex.I * (θ z : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθs)).cexp
    exact h1.contDiffOn.mul h'.smooth
  have hcov : ∀ (v : HPlane) (f : HPlane → ℂ), (∀ z ∈ slab S, DifferentiableAt ℝ f z) →
      ∀ z ∈ slab S, covD A v (gaugeΦ θ f) z = gaugeΦ θ (covD A' v f) z := by
    intro v f hf z hz
    have h1 := covD_gauge (A := A') (hf z hz) (hθs.differentiable (by simp) z) v
    have h2 : covD (gaugeA θ A') v (gaugeΦ θ f) z = covD A v (gaugeΦ θ f) z := by
      simp only [covD_apply, hgauge z hz]
    rw [h2] at h1
    change _ = Complex.exp (Complex.I * (θ z : ℂ)) * covD A' v f z
    rw [h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hd' : ∀ (f : HPlane → ℂ), ContDiffOn ℝ ∞ f (slab S) →
      ∀ z ∈ slab S, DifferentiableAt ℝ f z := fun f hf z hz =>
    (hf.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hcovs' : ∀ v, ContDiffOn ℝ ∞ (covD A' v φ') (slab S) := fun v =>
    contDiffOn_covD hopen h'.ym.smooth h'.smooth v
  have hcov2 : ∀ (j : Fin 2), ∀ z ∈ slab S,
      covD A (ex j) (covD A (ex j) ψ) z = gaugeΦ θ (covD A' (ex j) (covD A' (ex j) φ')) z := by
    intro j z hz
    have hev : covD A (ex j) ψ =ᶠ[𝓝 z] gaugeΦ θ (covD A' (ex j) φ') := by
      filter_upwards [hopen.mem_nhds hz] with w hw using hcov _ _ (hd' _ h'.smooth) w hw
    have h1 : covD A (ex j) (covD A (ex j) ψ) z =
        covD A (ex j) (gaugeΦ θ (covD A' (ex j) φ')) z := by
      rw [covD_apply, covD_apply A (ex j) (gaugeΦ θ (covD A' (ex j) φ')), hev.fderiv_eq,
        hev.eq_of_nhds]
    rw [h1]
    exact hcov _ _ (hd' _ (hcovs' _)) z hz
  have hpar : ∀ z ∈ slab S, parOp A ψ z = 0 := by
    intro z hz
    have h1 : parOp A ψ z = Complex.exp (Complex.I * (θ z : ℂ)) * parOp A' φ' z := by
      simp only [parOp, covLap, hcov2 _ z hz]
      rw [hψ, hcov es φ' (hd' _ h'.smooth) z hz]
      simp only [gaugeΦ, mul_sub, Finset.mul_sum]
    rw [h1, h'.eq z hz, mul_zero]
  have hnorm : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := fun t => by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hb : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => covD A (ex j) ψ (s, x)) 2 volume ≤ M := by
    obtain ⟨M, hM, hb⟩ := h'.bound_Dφ
    refine ⟨M, hM, fun s hs j => le_trans (le_of_eq ?_) (hb s hs j)⟩
    have hz : ∀ x : Plane, ((s, x) : HPlane) ∈ slab S := fun x => ⟨hs, mem_univ _⟩
    have hsl : ∀ (f : HPlane → ℂ), ContinuousOn f (slab S) →
        AEStronglyMeasurable (fun x : Plane => f (s, x)) volume := fun f hf =>
      (hf.comp_continuous (Continuous.prodMk_right s) hz).aestronglyMeasurable
    refine eLpNorm_congr_norm_ae
      (hsl _ (contDiffOn_covD hopen h.ym.smooth hψs (ex j)).continuousOn)
      (hsl _ (hcovs' _).continuousOn) (Eventually.of_forall fun x => ?_)
    rw [hψ, hcov _ _ (hd' _ h'.smooth) _ (hz x), gaugeΦ, norm_mul, hnorm, one_mul]
  have heq : ∀ z ∈ slab S, φ z = ψ z := by
    refine eq_of_parOp_eq_zero h.ym.smooth h.caloric h.smooth hψs h.eq hpar h.bound_Dφ hb
      fun K hK => ?_
    have hlim := (h.trace_φ K hK).add (h'.trace_φ K hK)
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have hY : ∀ᵐ x, Y.φ x = Complex.exp (Complex.I * (η x : ℂ)) * Y'.φ x := by
      filter_upwards [hg.scalar, hg'.scalar, hX.2, hphase] with x h1 h2 h3 h4
      have h5 : g.phase x ≠ 0 := by
        rw [← norm_ne_zero_iff, g.norm_phase]
        exact one_ne_zero
      refine mul_left_cancel₀ h5 ?_
      rw [← h1, h3, h2, ← h4, mul_assoc]
    have hsl : ∀ (f : HPlane → ℂ), ContinuousOn f (slab S) →
        AEStronglyMeasurable (fun x : Plane => f (s, x)) volume := fun f hf =>
      (hf.comp_continuous (Continuous.prodMk_right s) fun x => ⟨hs, mem_univ _⟩
        ).aestronglyMeasurable
    have hY'm : AEStronglyMeasurable Y'.φ volume := by
      have := (Y'.weak_Dφ 0).2.1.aestronglyMeasurable
      rwa [Measure.restrict_univ] at this
    have hexp : AEStronglyMeasurable (fun x => Complex.exp (Complex.I * (η x : ℂ))) volume :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hηs.continuous)).cexp
        |>.aestronglyMeasurable
    have hmeq : eLpNorm (fun x => Complex.exp (Complex.I * (η x : ℂ)) * (φ' (s, x) - Y'.φ x)) 2
          (volume.restrict K) = eLpNorm (fun x => φ' (s, x) - Y'.φ x) 2 (volume.restrict K) := by
      have hm : AEStronglyMeasurable (fun x => φ' (s, x) - Y'.φ x) volume :=
        (hsl _ h'.smooth.continuousOn).sub hY'm
      refine eLpNorm_congr_norm_ae (hexp.mul hm).restrict hm.restrict
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, hnorm, one_mul]
    have hae : (fun x => φ (s, x) - ψ (s, x)) =ᵐ[volume.restrict K]
        (fun x => φ (s, x) - Y.φ x) -
          fun x => Complex.exp (Complex.I * (η x : ℂ)) * (φ' (s, x) - Y'.φ x) := by
      filter_upwards [ae_restrict_of_ae hY] with x hx
      simp only [Pi.sub_apply, hx, hψ, gaugeΦ, hθ]
      ring
    rw [eLpNorm_congr_ae hae, ← hmeq]
    exact eLpNorm_sub_le one_le_two
  refine ⟨η, hηs, hphase, fun k => ?_, hAd, fun z hz => heq z hz, hmag⟩
  filter_upwards [hcχ k] with x hx
  rw [hηk, hx]
  ring

/-- The covariant derivatives of two flows which differ by the gauge transformation `e^{iη}`. -/
theorem iterCovD_flow_gauge {S : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ} {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hA' : ContDiffOn ℝ ∞ A' (slab S)) (hφ' : ContDiffOn ℝ ∞ φ' (slab S))
    (hA : ∀ z ∈ slab S, ∀ k, A z (ex k) = A' z (ex k) + fderiv ℝ η z.2 (e k))
    (hφ : ∀ z ∈ slab S, φ z = Complex.exp (Complex.I * (η z.2 : ℂ)) * φ' z)
    (J : List (Fin 2)) : ∀ z ∈ slab S, iterCovD A ex J φ z =
      Complex.exp (Complex.I * (η z.2 : ℂ)) * iterCovD A' ex J φ' z := by
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  induction J with
  | nil => exact hφ
  | cons j J ih =>
    intro z hz
    set θ : HPlane → ℝ := fun z => η z.2 with hθ
    have hθs : ContDiff ℝ ∞ θ := hη.comp contDiff_snd
    set f := iterCovD A' ex J φ' with hf
    have hfd : DifferentiableAt ℝ f z :=
      ((contDiffOn_iterCovD hopen hA' hφ' ex J).contDiffAt (hopen.mem_nhds hz)).differentiableAt
        (by simp)
    have hev : iterCovD A ex J φ =ᶠ[𝓝 z] gaugeΦ θ f := by
      filter_upwards [hopen.mem_nhds hz] with w hw using ih w hw
    have hθd : fderiv ℝ θ z (ex j) = fderiv ℝ η z.2 (e j) := by
      have h1 := (hη.differentiable (by simp) z.2).hasFDerivAt.comp z
        (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
      rw [show θ = η ∘ Prod.snd from rfl, h1.fderiv]
      rfl
    have h1 := covD_gauge (A := A') hfd (hθs.differentiable (by simp) z) (ex j)
    have h2 : covD (gaugeA θ A') (ex j) (gaugeΦ θ f) z = covD A (ex j) (gaugeΦ θ f) z := by
      have : gaugeA θ A' z (ex j) = A z (ex j) := by
        change A' z (ex j) + fderiv ℝ θ z (ex j) = A z (ex j)
        rw [hθd, hA z hz j]
      simp only [covD_apply, this]
    rw [h2] at h1
    change covD A (ex j) (iterCovD A ex J φ) z = _
    have h3 : covD A (ex j) (iterCovD A ex J φ) z = covD A (ex j) (gaugeΦ θ f) z := by
      rw [covD_apply, covD_apply A (ex j) (gaugeΦ θ f), hev.fderiv_eq, hev.eq_of_nhds]
    rw [h3]
    change _ = Complex.exp (Complex.I * (θ z : ℂ)) * covD A' (ex j) f z
    rw [h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Uniqueness for general finite-energy data: the solution does not depend on the choice of the
gauge in which it is smooth. -/
theorem IsGaugeTransform.flow_unique {S : ℝ} {g g' : Gauge} {X X' Y Y' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (hg : IsGaugeTransform g Y X) (hg' : IsGaugeTransform g' Y' X')
    (hX : X.Equiv X') (h : IsCaloricFlow S Y A φ) (h' : IsCaloricFlow S Y' A' φ') {s : ℝ}
    (hs : s ∈ Ioo 0 S) :
    (∀ k, (fun x => A (s, x) (ex k) + g.dχ k x) =ᵐ[volume]
        fun x => A' (s, x) (ex k) + g'.dχ k x) ∧
      ∀ J, (fun x => g.phase x * iterCovD A ex J φ (s, x)) =ᵐ[volume]
        fun x => g'.phase x * iterCovD A' ex J φ' (s, x) := by
  obtain ⟨η, hη, hphase, hdχ, hA, hφ, -⟩ := hg.flow_gauge (hs.1.trans hs.2) hg' hX h h'
  have hz : ∀ x : Plane, ((s, x) : HPlane) ∈ slab S := fun x => ⟨hs, mem_univ _⟩
  refine ⟨fun k => ?_, fun J => ?_⟩
  · filter_upwards [hdχ k] with x hx
    rw [hA _ (hz x) k, ← hx]
    ring
  · filter_upwards [hphase] with x hx
    rw [iterCovD_flow_gauge hη h'.ym.smooth h'.smooth hA hφ J _ (hz x), ← hx, mul_assoc]

/-! ### Uniqueness of the caloric extension -/

/-- Uniqueness of the caloric extension of a general configuration. -/
theorem CaloricExt.unique {lam S : ℝ} (E E' : CaloricExt lam S) (h : E.X.Equiv E'.X) {s : ℝ}
    (hs : s ∈ Ioc 0 S) : (∀ k, E.conn s k =ᵐ[volume] E'.conn s k) ∧
      (∀ J, E.jet J s =ᵐ[volume] E'.jet J s) ∧ E.mag s = E'.mag s ∧
      (∀ x, gaussField E.B E.ψ (s, x) = gaussField E'.B E'.ψ (s, x)) ∧ E.env s = E'.env s := by
  have hS : 0 < S := hs.1.trans_le hs.2
  obtain ⟨T₁, hT₁, f₁⟩ := E.smoothExt.flow
  obtain ⟨T₂, hT₂, f₂⟩ := E'.smoothExt.flow
  set T := min T₁ T₂ with hT
  have hST : S < T := lt_min hT₁ hT₂
  have h1 := f₁.mono (min_le_left T₁ T₂)
  have h2 := f₂.mono (min_le_right T₁ T₂)
  rw [← hT] at h1 h2
  have hIoc : ∀ r ∈ Ioc 0 S, r ∈ Ioo 0 T := fun r hr => ⟨hr.1, hr.2.trans_lt hST⟩
  have hsT : s ∈ Ioo 0 T := hIoc s hs
  obtain ⟨hconn, hjet⟩ := E.gauge.flow_unique E'.gauge h h1 h2 hsT
  obtain ⟨η, hη, -, -, hA, hφ, hmag⟩ := E.gauge.flow_gauge (hS.trans hST) E'.gauge h h1 h2
  have hnorm : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := fun t => by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz : ∀ r ∈ Ioc 0 S, ∀ x : Plane, ((r, x) : HPlane) ∈ slab T := fun r hr x =>
    ⟨hIoc r hr, mem_univ _⟩
  have hψn : ∀ z ∈ slab T, ‖E.ψ z‖ = ‖E'.ψ z‖ := fun z hz => by
    rw [hφ z hz, norm_mul, hnorm, one_mul]
  -- the data of the smooth representatives
  have hXf := h.isGaugeTransform.fields
  have hf := E.gauge.fields
  have hf' := E'.gauge.fields
  have hF : E.Y.F =ᵐ[volume] E'.Y.F := hf.2.1.symm.trans (hXf.2.1.symm.trans hf'.2.1)
  have hG : E.Y.G =ᵐ[volume] E'.Y.G := hf.2.2.1.symm.trans (hXf.2.2.1.symm.trans hf'.2.2.1)
  have henergy : E.Y.higgsEnergy lam = E'.Y.higgsEnergy lam := by
    rw [(E.gauge.energy_eq lam).1, (E'.gauge.energy_eq lam).1,
      (h.isGaugeTransform.energy_eq lam).1]
  have hroot : ∀ r ∈ Ioc 0 S, rootProfile E.Y E.B E.ψ r = rootProfile E'.Y E'.B E'.ψ r := by
    intro r hr
    have hheat : heat r E.Y.G = heat r E'.Y.G := by
      funext x
      refine integral_congr_ae ?_
      filter_upwards [hG] with y hy
      rw [hy]
    have hpar : parNorm E.B (-(1 / 2)) 2 2 E.ψ r = parNorm E'.B (-(1 / 2)) 2 2 E'.ψ r := by
      unfold parNorm
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      have hsl : ∀ (B : HConn) (u : HPlane → ℂ), ContDiffOn ℝ ∞ B (slab T) →
          ContDiffOn ℝ ∞ u (slab T) → AEStronglyMeasurable
            (fun x : Plane => iterCovD B ex (List.ofFn J) u (r, x)) volume := fun B u hB hu =>
        ((contDiffOn_iterCovD (isOpen_Ioo.prod isOpen_univ) hB hu ex _).continuousOn
          |>.comp_continuous (Continuous.prodMk_right r) (hz r hr)).aestronglyMeasurable
      refine eLpNorm_congr_norm_ae (hsl _ _ h1.ym.smooth h1.smooth)
        (hsl _ _ h2.ym.smooth h2.smooth) (Eventually.of_forall fun x => ?_)
      rw [iterCovD_flow_gauge hη h2.ym.smooth h2.smooth hA hφ _ _ (hz r hr x), norm_mul, hnorm,
        one_mul]
    unfold rootProfile energyProfile
    rw [hheat, hpar]
  refine ⟨hconn, hjet, ?_, fun x => ?_, ?_⟩
  · funext x
    exact hmag _ (hz s hs x)
  · simp only [gaussField, gaussTension, hψn _ (hz s hs x), hmag _ (hz s hs x)]
  · have hmax : maxEnv S (rootProfile E.Y E.B E.ψ) s = maxEnv S (rootProfile E'.Y E'.B E'.ψ) s :=
      iSup_congr fun r => iSup_congr fun hr => by rw [hroot r hr]
    unfold CaloricExt.env freqEnv
    rw [hmax, henergy]

end Magnetic
