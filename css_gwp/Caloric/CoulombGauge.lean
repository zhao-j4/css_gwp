module

public import css_gwp.Caloric.ExtDefs
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import css_gwp.Magnetic.Analysis.WeakDeriv.Product
import css_gwp.Caloric.DivCurl
import css_gwp.Magnetic.HelmholtzLp
import css_gwp.Magnetic.HelmholtzPotential

/-!
# Gauge transformations of finite-energy configurations and the Coulomb gauge

## Main statements

* `IsGaugeTransform.fields`: the effect of a gauge transformation on the derivatives, `F₁₂`, `G`.
* `exists_coulomb_gauge`: every finite-energy configuration is a gauge transform of one in Coulomb
  gauge.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The phase -/

/-- A gauge function is locally integrable. -/
theorem Gauge.locallyIntegrable_χ (g : Gauge) : LocallyIntegrable g.χ :=
  locallyIntegrableOn_univ.1 (g.weak_d 0).1

/-- The phase `e^{iχ}` has modulus one. -/
theorem Gauge.norm_phase (g : Gauge) (x : Plane) : ‖g.phase x‖ = 1 := by
  rw [Gauge.phase, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The phase is a.e. strongly measurable. -/
theorem Gauge.aestronglyMeasurable_phase (g : Gauge) : AEStronglyMeasurable g.phase volume :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    ).comp_aestronglyMeasurable g.locallyIntegrable_χ.aestronglyMeasurable

/-- `∂_j e^{iχ} = i (∂_j χ) e^{iχ}` in the sense of distributions. -/
theorem Gauge.hasWeakDeriv_phase (g : Gauge) (j : Fin 2) :
    HasWeakDeriv univ (e j) g.phase (fun x => Complex.I * (g.dχ j x : ℂ) * g.phase x) := by
  set T : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ)) with hT
  have hd : ∀ t : ℝ, HasDerivAt T (Complex.I * T t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [hT, mul_comm] using h1.cexp
  have hTc : ContDiff ℝ 1 T :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hb : ∀ t, ‖fderiv ℝ T t‖ ≤ 1 := by
    intro t
    rw [← norm_deriv_eq_norm_fderiv, (hd t).deriv, norm_mul, Complex.norm_I, one_mul, hT]
    simp only
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h := (g.weak_d j).comp_smooth isOpen_univ hTc hb
  have e2 : (fun x => fderiv ℝ T (g.χ x) (g.dχ j x)) =
      fun x => Complex.I * (g.dχ j x : ℂ) * g.phase x := by
    funext x
    rw [(hd (g.χ x)).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, Gauge.phase, hT]
    ring
  rw [e2] at h
  exact h

/-- Weak second derivatives of a gauge function commute. -/
theorem Gauge.ae_ddχ_symm (g : Gauge) (j k : Fin 2) : g.ddχ j k =ᵐ[volume] g.ddχ k j := by
  have hli : ∀ j k, LocallyIntegrable (g.ddχ j k) := fun j k =>
    locallyIntegrableOn_univ.1 (g.weak_dd j k).2.1
  have key : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → ∀ a b : Fin 2,
      ∫ x, η x * g.ddχ a b x = ∫ x, fderiv ℝ (fun y => fderiv ℝ η y (e a)) x (e b) * g.χ x := by
    intro η hη hc a b
    have h1 := (g.weak_dd a b).2.2 η hη hc (subset_univ _)
    have hη' : ContDiff ℝ ∞ (fun y => fderiv ℝ η y (e a)) :=
      (hη.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
    have h2 := (g.weak_d b).2.2 _ hη' (hc.fderiv_apply ℝ (e a)) (subset_univ _)
    simp only [smul_eq_mul] at h1 h2
    rw [h2, h1, neg_neg]
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f := fun x => g.ddχ j k x - g.ddχ k j x) (μ := volume) ((hli j k).sub (hli k j))
    fun η hη hc => by
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub, key η hη hc, key η hη hc, sub_eq_zero]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        congr 1
        have h2 : ContDiffAt ℝ 2 η x := (contDiff_infty.1 hη 2).contDiffAt
        have hsym := h2.isSymmSndFDerivAt (by simp)
        have hD : DifferentiableAt ℝ (fderiv ℝ η) x :=
          (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have h3 : ∀ u v : Plane, fderiv ℝ (fun y => fderiv ℝ η y u) x v =
            fderiv ℝ (fderiv ℝ η) x v u := by
          intro u v
          rw [fderiv_clm_apply hD (differentiableAt_const u)]
          simp
        rw [h3, h3]
        exact hsym.eq _ _
      · simpa using (hli j k).integrable_smul_left_of_hasCompactSupport hη.continuous hc
      · simpa using (hli k j).integrable_smul_left_of_hasCompactSupport hη.continuous hc
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

/-- The inverse gauge transformation. -/
@[expose] noncomputable def Gauge.neg (g : Gauge) : Gauge where
  χ x := -g.χ x
  dχ k x := -g.dχ k x
  ddχ j k x := -g.ddχ j k x
  weak_d k := HasWeakDeriv.neg (g.weak_d k)
  weak_dd j k := HasWeakDeriv.neg (g.weak_dd j k)
  memLp_d k := (g.memLp_d k).neg
  memLp_dd j k := (g.memLp_dd j k).neg

/-- `e^{iχ} e^{-iχ} = 1`. -/
theorem Gauge.phase_mul_neg_phase (g : Gauge) (x : Plane) : g.phase x * g.neg.phase x = 1 := by
  simp only [Gauge.phase, Gauge.neg, Complex.ofReal_neg, mul_neg, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero]

/-! ### Local integrability -/

/-- The product of two functions in `L²_loc` is locally integrable. -/
private lemma li_norm {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : LocallyIntegrable f) : LocallyIntegrable (fun x => ‖f x‖) :=
  locallyIntegrable_iff.2 fun _ hK => (hf.integrableOn_isCompact hK).norm

private lemma li_mul {f h : Plane → ℝ} (hf : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K))
    (hh : ∀ K, IsCompact K → MemLp h 2 (volume.restrict K)) :
    LocallyIntegrable (fun x => f x * h x) :=
  locallyIntegrable_iff.2 fun K hK => (hf K hK).integrable_mul (hh K hK)

private lemma memLp_loc_of_four {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : MemLp f 4 volume) (K : Set Plane) (hK : IsCompact K) :
    MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hf.restrict K).mono_exponent (by norm_num)

/-- The scalar field of a finite-energy configuration is in `L²_loc`. -/
theorem FEConfig.memLp_restrict_φ (X : FEConfig) (K : Set Plane) (hK : IsCompact K) :
    MemLp X.φ 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hm : AEStronglyMeasurable X.φ volume := by
    have := (X.weak_Dφ 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  refine MemLp.mono' (g := fun x => 1 + |1 - ‖X.φ x‖ ^ 2|)
    ((memLp_const 1).add (X.memLp_charge.restrict K).abs) hm.restrict
    (Eventually.of_forall fun x => ?_)
  have h0 := norm_nonneg (X.φ x)
  have h1 := neg_le_abs (1 - ‖X.φ x‖ ^ 2)
  have h2 := abs_nonneg (1 - ‖X.φ x‖ ^ 2)
  rcases le_total ‖X.φ x‖ 1 with h | h
  · linarith
  · nlinarith

/-- Gauge covariance of the weak covariant derivative. -/
theorem Gauge.hasWeakCovD_phase (g : Gauge) {a : Fin 2 → Plane → ℝ} {φ Ψ : Plane → ℂ}
    {j : Fin 2} (ha : MemLp (a j) 4 volume)
    (hφ : ∀ K, IsCompact K → MemLp φ 2 (volume.restrict K))
    (h : HasWeakCovD univ (conn a) (e j) φ Ψ) :
    HasWeakCovD univ (conn fun k x => a k x + g.dχ k x) (e j) (fun x => g.phase x * φ x)
      (fun x => g.phase x * Ψ x) := by
  have hconn : ∀ (b : Fin 2 → Plane → ℝ) (x : Plane), conn b x (e j) = b j x := by
    intro b x
    simp [conn, e, Fin.sum_univ_two, PiLp.single_apply]
    fin_cases j <;> simp
  obtain ⟨h1, h2⟩ := h
  simp only [hconn] at h1 h2
  have hφm : AEStronglyMeasurable φ volume := by
    have := h2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  have hφn : ∀ K, IsCompact K → MemLp (fun x => ‖φ x‖) 2 (volume.restrict K) := fun K hK =>
    (hφ K hK).norm
  have hφ1 : LocallyIntegrable φ := locallyIntegrableOn_univ.1 h2.1
  have hb0 : LocallyIntegrable (fun x => ‖g.phase x‖ * ‖φ x‖) := by
    simp only [g.norm_phase, one_mul]
    exact li_norm hφ1
  have hdn : ∀ k, ∀ K, IsCompact K → MemLp (fun x => ‖g.dχ k x‖) 2 (volume.restrict K) :=
    fun k => memLp_loc_of_four (g.memLp_d k).norm
  have hb1 : LocallyIntegrable
      (fun x => ‖Complex.I * (g.dχ j x : ℂ) * g.phase x‖ * ‖φ x‖) := by
    have : (fun x => ‖Complex.I * (g.dχ j x : ℂ) * g.phase x‖ * ‖φ x‖) =
        fun x => ‖g.dχ j x‖ * ‖φ x‖ := by
      funext x
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, g.norm_phase, one_mul, mul_one]
    rw [this]
    exact li_mul (hdn j) hφn
  have hb2 : LocallyIntegrable
      (fun x => ‖g.phase x‖ * ‖Ψ x + Complex.I * (a j x : ℂ) * φ x‖) := by
    simp only [g.norm_phase, one_mul]
    exact li_norm (locallyIntegrableOn_univ.1 h2.2.1)
  have key := HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ
    (g.hasWeakDeriv_phase j) h2 (locallyIntegrableOn_univ.2 hb0)
    (locallyIntegrableOn_univ.2 hb1) (locallyIntegrableOn_univ.2 hb2)
  simp only [ContinuousLinearMap.mul_apply'] at key
  have hmeas : AEStronglyMeasurable (fun x => ((a j x + g.dχ j x : ℝ) : ℂ) * (g.phase x * φ x))
      volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.add (g.memLp_d j).aestronglyMeasurable)).mul
      (g.aestronglyMeasurable_phase.mul hφm)
  have hli : LocallyIntegrable
      (fun x => ((a j x + g.dχ j x : ℝ) : ℂ) * (g.phase x * φ x)) := by
    have hb : LocallyIntegrable (fun x => ‖a j x + g.dχ j x‖ * ‖φ x‖) :=
      li_mul (fun K hK => (memLp_loc_of_four (ha.add (g.memLp_d j)) K hK).norm) hφn
    refine locallyIntegrable_iff.2 fun K hK => ?_
    refine Integrable.mono' (hb.integrableOn_isCompact hK) hmeas.restrict
      (Eventually.of_forall fun x => le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, g.norm_phase, one_mul]
  refine ⟨?_, ?_⟩
  · simp only [hconn]
    exact locallyIntegrableOn_univ.2 hli
  · simp only [hconn]
    have e2 : (fun x => g.phase x * Ψ x +
          Complex.I * ((a j x + g.dχ j x : ℝ) : ℂ) * (g.phase x * φ x)) =
        fun x => Complex.I * (g.dχ j x : ℂ) * g.phase x * φ x +
          g.phase x * (Ψ x + Complex.I * (a j x : ℂ) * φ x) := by
      funext x
      push_cast
      ring
    rw [e2]
    exact key

/-! ### The fields of a gauge transform -/

/-- The effect of a gauge transformation on the derivatives, `F₁₂` and `G`. -/
theorem IsGaugeTransform.fields {g : Gauge} {Y X : FEConfig} (h : IsGaugeTransform g Y X) :
    (∀ j k, X.da j k =ᵐ[volume] fun x => Y.da j k x + g.ddχ j k x) ∧ X.F =ᵐ[volume] Y.F ∧
      X.G =ᵐ[volume] Y.G ∧ (∀ j, X.dG j =ᵐ[volume] Y.dG j) ∧
      ∀ j, X.Dφ j =ᵐ[volume] fun x => g.phase x * Y.Dφ j x := by
  have hda : ∀ j k, X.da j k =ᵐ[volume] fun x => Y.da j k x + g.ddχ j k x := by
    intro j k
    have h1 := ((Y.weak_da j k).add (g.weak_dd j k)).congr_ae (f' := X.a k)
      (by rw [Measure.restrict_univ]; exact (h.a k).symm) EventuallyEq.rfl
    have h2 := (X.weak_da j k).ae_unique isOpen_univ h1
    rwa [Measure.restrict_univ] at h2
  have hF : X.F =ᵐ[volume] Y.F := by
    filter_upwards [hda 0 1, hda 1 0, g.ae_ddχ_symm 0 1] with x h1 h2 h3
    simp only [FEConfig.F, h1, h2, h3]
    ring
  have hG : X.G =ᵐ[volume] Y.G := by
    filter_upwards [hF, h.scalar] with x h1 h2
    simp only [FEConfig.G, gaussTension, h1, h2, norm_mul, g.norm_phase, one_mul]
  refine ⟨hda, hF, hG, fun j => ?_, fun j => ?_⟩
  · have h1 : HasWeakDeriv univ (e j) X.G (Y.dG j) :=
      (Y.weak_dG j).congr_ae (by rw [Measure.restrict_univ]; exact hG.symm) EventuallyEq.rfl
    have h2 := HasWeakDeriv.ae_unique isOpen_univ (show HasWeakDeriv univ (e j) X.G (X.dG j) from
      X.weak_dG j) h1
    rwa [Measure.restrict_univ] at h2
  · have h1 := g.hasWeakCovD_phase (Y.memLp_a j) Y.memLp_restrict_φ (Y.weak_Dφ j)
    have hconn : ∀ (b : Fin 2 → Plane → ℝ) (x : Plane), conn b x (e j) = b j x := by
      intro b x
      simp [conn, e, Fin.sum_univ_two, PiLp.single_apply]
      fin_cases j <;> simp
    have h2 := h1.2
    simp only [hconn] at h2
    have h3 := (X.weak_Dφ j).2
    simp only [hconn] at h3
    have h4 := h3.congr_ae (f' := fun x => g.phase x * Y.φ x)
      (g' := fun x => X.Dφ j x + Complex.I * (X.a j x : ℂ) * X.φ x)
      (by rw [Measure.restrict_univ]; exact h.scalar) EventuallyEq.rfl
    have h5 := h4.ae_unique isOpen_univ h2
    rw [Measure.restrict_univ] at h5
    filter_upwards [h5, h.a j, h.scalar] with x h6 h7 h8
    rw [h7, h8] at h6
    exact add_right_cancel h6

/-- A gauge transformation preserves the abelian Higgs energy and the norm of `∇G`, hence the
neighbourhoods `𝔈(S)`. -/
theorem IsGaugeTransform.energy_eq {g : Gauge} {Y X : FEConfig} (h : IsGaugeTransform g Y X)
    (lam : ℝ) : Y.higgsEnergy lam = X.higgsEnergy lam ∧
      ∀ j, eLpNorm (Y.dG j) 2 volume = eLpNorm (X.dG j) 2 volume := by
  obtain ⟨-, hF, -, hdG, hDφ⟩ := h.fields
  refine ⟨?_, fun j => eLpNorm_congr_ae (hdG j).symm⟩
  have h1 : ∀ j, eLpNorm (Y.Dφ j) 2 volume = eLpNorm (X.Dφ j) 2 volume := fun j => by
    refine eLpNorm_congr_norm_ae (X.memLp_Dφ j).aestronglyMeasurable
      (Y.memLp_Dφ j).aestronglyMeasurable ?_ |>.symm
    filter_upwards [hDφ j] with x hx
    rw [hx, norm_mul, g.norm_phase, one_mul]
  have h2 : (fun x => 1 - ‖Y.φ x‖ ^ 2) =ᵐ[volume] fun x => 1 - ‖X.φ x‖ ^ 2 := by
    filter_upwards [h.scalar] with x hx
    rw [hx, norm_mul, g.norm_phase, one_mul]
  unfold FEConfig.higgsEnergy
  rw [eLpNorm_congr_ae hF, eLpNorm_congr_ae h2]
  simp only [h1]

/-- `𝔈(S)` is gauge invariant. -/
theorem IsGaugeTransform.memE {g : Gauge} {Y X : FEConfig} (h : IsGaugeTransform g Y X)
    {ε lam S : ℝ} (hX : MemE ε lam S X) : MemE ε lam S Y := by
  obtain ⟨h1, h2⟩ := h.energy_eq lam
  unfold MemE at hX ⊢
  rw [h1]
  simp only [h2]
  exact hX

/-! ### The Coulomb gauge -/

/-- The derivative of a mollification of a locally integrable function. -/
theorem fderiv_moll_eq_neg_integral {f : Plane → ℝ} (hf : LocallyIntegrable f) (n : ℕ) (x v : Plane) :
    fderiv ℝ (moll n f) x v =
      -∫ y, fderiv ℝ (fun y => mollifier n (x - y)) y v * f y := by
  have hρ : ContDiff ℝ 1 (mollifier n : Plane → ℝ) :=
    (contDiff_mollifier n).of_le (by exact_mod_cast le_top)
  have h := (hasCompactSupport_mollifier (E := Plane) n).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hρ hf x
  have h1 : fderiv ℝ (moll n f) x = _ := h.fderiv
  have hci : ConvolutionExistsAt (fderiv ℝ (mollifier n : Plane → ℝ)) f x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL Plane) volume :=
    ((hasCompactSupport_mollifier (E := Plane) n).fderiv ℝ).convolutionExists_left
      _ (hρ.continuous_fderiv (by simp)) hf x
  rw [h1, convolution_eq_swap]
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL Plane)
      (fderiv ℝ (mollifier n) (x - t)) (f t)) volume := by
    have := hci.integrable_swap
    exact this
  rw [ContinuousLinearMap.integral_apply hint, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 : fderiv ℝ (fun y => mollifier n (x - y) : Plane → ℝ) y v =
      -fderiv ℝ (mollifier n) (x - y) v := by
    have hd : DifferentiableAt ℝ (mollifier n : Plane → ℝ) (x - y) :=
      hρ.differentiable (by simp) _
    have h3 : HasFDerivAt (fun y => mollifier n (x - y) : Plane → ℝ)
        (-fderiv ℝ (mollifier n) (x - y)) y := by
      have := hd.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
      simpa [Function.comp_def, ContinuousLinearMap.comp_neg] using this
    rw [h3.fderiv, neg_apply]
  simp [h2]

/-- A curl free field in `L⁴` whose divergence is in `L²` has a weak gradient in `L²`. -/
private lemma exists_weakGrad_of_curl_free {C : Fin 2 → Plane → ℝ} {D : Plane → ℝ}
    (hC : ∀ k, MemLp (C k) 4 volume) (hD : MemLp D 2 volume)
    (hdiv : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * C 0 x + fderiv ℝ η x (e 1) * C 1 x) = -∫ x, η x * D x)
    (hcurl : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) = 0) :
    ∃ dC : Fin 2 → Fin 2 → Plane → ℝ, (∀ j k, MemLp (dC j k) 2 volume) ∧
      ∀ j k, HasWeakDeriv univ (e j) (C k) (dC j k) := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hCl : ∀ k, LocallyIntegrable (C k) := fun k => (hC k).locallyIntegrable h4
  have hDl : LocallyIntegrable D := hD.locallyIntegrable one_le_two
  have hsm : ∀ n k, ContDiff ℝ ∞ (moll n (C k)) := fun n k => contDiff_moll n (hCl k)
  set d : ℕ → Fin 2 → Fin 2 → Plane → ℝ :=
    fun n j k x => fderiv ℝ (moll n (C k)) x (e j) with hd
  -- the divergence and the curl of the mollification
  have htest : ∀ (n : ℕ) (x : Plane), ContDiff ℝ ∞ (fun y => mollifier n (x - y)) ∧
      HasCompactSupport (fun y : Plane => mollifier n (x - y)) := fun n x =>
    ⟨(contDiff_mollifier n).comp (contDiff_const.sub contDiff_id),
      (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)⟩
  have hint : ∀ (n : ℕ) (x v : Plane) (k : Fin 2),
      Integrable (fun y => fderiv ℝ (fun y => mollifier n (x - y)) y v * C k y) := by
    intro n x v k
    simpa using (hCl k).integrable_smul_left_of_hasCompactSupport
      (((htest n x).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((htest n x).2.fderiv_apply ℝ v)
  have hcurlm : ∀ n x, d n 0 1 x - d n 1 0 x = 0 := by
    intro n x
    have h := hcurl _ (htest n x).1 (htest n x).2
    rw [integral_sub (hint n x _ _) (hint n x _ _)] at h
    simp only [hd, fderiv_moll_eq_neg_integral (hCl _)]
    linarith
  have hdivm : ∀ n x, d n 0 0 x + d n 1 1 x = moll n D x := by
    intro n x
    have h := hdiv _ (htest n x).1 (htest n x).2
    rw [integral_add (hint n x _ _) (hint n x _ _)] at h
    have h2 : moll n D x = ∫ y, mollifier n (x - y) * D y := by
      rw [moll_apply]; rfl
    simp only [hd, fderiv_moll_eq_neg_integral (hCl _)]
    rw [h2]
    linarith
  obtain ⟨K, hK⟩ := eLpNorm_grad_le_div_curl
  have hmD : ∀ n, MemLp (moll n D) 2 volume := fun n =>
    memLp_moll one_le_two ENNReal.ofNat_ne_top n hD
  have hw : ∀ n j k, HasWeakDeriv univ (e j) (moll n (C k)) (d n j k) := fun n j k =>
    hasWeakDeriv_of_contDiffOn isOpen_univ
      ((hsm n k).of_le (by exact_mod_cast le_top)).contDiffOn (e j)
  have hbound : ∀ n m j k, eLpNorm (d n j k - d m j k) 2 volume ≤
      K * eLpNorm (moll n D - moll m D) 2 volume := by
    intro n m j k
    have h := hK (fun k => moll n (C k) - moll m (C k)) (fun j k => d n j k - d m j k)
      (fun k => (memLp_moll h4 ENNReal.ofNat_ne_top n (hC k)).sub
        (memLp_moll h4 ENNReal.ofNat_ne_top m (hC k)))
      (fun j k => (hw n j k).sub (hw m j k))
    have e1 : (fun x => (d n 0 1 - d m 0 1) x - (d n 1 0 - d m 1 0) x) = fun _ => (0 : ℝ) := by
      funext x
      simp only [Pi.sub_apply]
      linarith [hcurlm n x, hcurlm m x]
    have e2 : (fun x => (d n 0 0 - d m 0 0) x + (d n 1 1 - d m 1 1) x) =
        moll n D - moll m D := by
      funext x
      simp only [Pi.sub_apply]
      linarith [hdivm n x, hdivm m x]
    rw [e1, e2, eLpNorm_fun_zero, zero_add] at h
    exact (Finset.single_le_sum (f := fun k => eLpNorm (d n j k - d m j k) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (f := fun j => ∑ k, eLpNorm (d n j k - d m j k) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans h)
  have hdm : ∀ n j k, MemLp (d n j k) 2 volume := by
    intro n j k
    have h := hK (fun k => moll n (C k)) (d n)
      (fun k => memLp_moll h4 ENNReal.ofNat_ne_top n (hC k)) (hw n)
    have e1 : (fun x => d n 0 1 x - d n 1 0 x) = fun _ => (0 : ℝ) := funext (hcurlm n)
    have e2 : (fun x => d n 0 0 x + d n 1 1 x) = moll n D := funext (hdivm n)
    rw [e1, e2, eLpNorm_fun_zero, zero_add] at h
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    refine lt_of_le_of_lt ((Finset.single_le_sum (f := fun k => eLpNorm (d n j k) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (f := fun j => ∑ k, eLpNorm (d n j k) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans h)) ?_
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hmD n).eLpNorm_lt_top
  have hlimD := tendsto_eLpNorm_moll_sub one_le_two ENNReal.ofNat_ne_top hD
  have hex : ∀ j k, ∃ g : Plane → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (d n j k - g) 2 volume) atTop (𝓝 0) := by
    intro j k
    set F : ℕ → Lp ℝ 2 (volume : Measure Plane) := fun n => (hdm n j k).toLp _ with hF
    have hcau : CauchySeq F := by
      refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
      have hK1 : (K : ℝ≥0∞) + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, by simp⟩
      have hε' : ε / (2 * ((K : ℝ≥0∞) + 1)) ≠ 0 :=
        (ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK1)).ne'
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (ENNReal.tendsto_nhds_zero.1 hlimD _ (pos_iff_ne_zero.2 hε'))
      refine ⟨N + 0, fun m hm n hn => ?_⟩
      have hed : edist (F m) (F n) = eLpNorm (d m j k - d n j k) 2 volume :=
        Lp.edist_toLp_toLp _ _ (hdm m j k) (hdm n j k)
      rw [hed]
      have h1 : eLpNorm (moll m D - moll n D) 2 volume ≤
          ε / (2 * ((K : ℝ≥0∞) + 1)) + ε / (2 * ((K : ℝ≥0∞) + 1)) := by
        have e1 : moll m D - moll n D = (moll m D - D) - (moll n D - D) := by abel
        rw [e1]
        exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hN m (by omega)) (hN n (by omega)))
      refine (hbound m n j k).trans_lt ?_
      rcases eq_or_ne ε ⊤ with hεt | hεt
      · rw [hεt]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_of_le_of_lt
          (eLpNorm_sub_le one_le_two) (ENNReal.add_lt_top.2
            ⟨(hmD m).eLpNorm_lt_top, (hmD n).eLpNorm_lt_top⟩))
      calc (K : ℝ≥0∞) * eLpNorm (moll m D - moll n D) 2 volume
          ≤ K * (ε / (2 * ((K : ℝ≥0∞) + 1)) + ε / (2 * ((K : ℝ≥0∞) + 1))) := by gcongr
        _ = K * (ε / ((K : ℝ≥0∞) + 1)) := by
            congr 1
            rw [← two_mul, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ two_ne_zero
              ENNReal.ofNat_ne_top]
        _ < ((K : ℝ≥0∞) + 1) * (ε / ((K : ℝ≥0∞) + 1)) :=
            ENNReal.mul_lt_mul_left (ENNReal.div_pos hε.ne' hK1).ne'
              (ENNReal.div_ne_top hεt (by simp))
              (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero)
        _ = ε := ENNReal.mul_div_cancel (by simp) hK1
    obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨G, Lp.memLp G, ?_⟩
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).1 hG
    refine h.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hdm n j k).coeFn_toLp] with x hx
    simp only [hF, Pi.sub_apply, hx]
  choose g hg hlim using hex
  refine ⟨g, hg, fun j k => ?_⟩
  have h1p : ∀ (K : Set Plane), IsCompact K → ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {f : ℕ → Plane → ℝ},
      (∀ n, AEStronglyMeasurable (f n) volume) →
      Tendsto (fun n => eLpNorm (f n) p volume) atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ x in K, ‖f n x‖ₑ) atTop (𝓝 0) := by
    intro K hKc p hp f hf ht
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    set c : ℝ≥0∞ := (volume.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) with hc
    have hcfin : c ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
      rcases eq_or_ne p ⊤ with h | h
      · simp [h]
      have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
      simp only [ENNReal.toReal_one, sub_nonneg]
      exact one_div_le_one_div_of_le one_pos this
    have h2 : Tendsto (fun n => eLpNorm (f n) p volume * c) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ht (Or.inr hcfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm (hf n).restrict]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hf n).restrict).trans ?_
    gcongr
    exact Measure.restrict_le_self
  refine HasWeakDeriv.of_forall_isCompact_tendsto (locallyIntegrableOn_univ.2 (hCl k))
    (locallyIntegrableOn_univ.2 ((hg j k).locallyIntegrable one_le_two)) fun K hKc _ => ?_
  refine ⟨fun n => moll n (C k), fun n => d n j k, fun n => hw n j k, ?_, ?_⟩
  · exact h1p K hKc h4 (fun n => (hsm n k).continuous.aestronglyMeasurable.sub
      (hC k).aestronglyMeasurable) (tendsto_eLpNorm_moll_sub h4 ENNReal.ofNat_ne_top (hC k))
  · exact h1p K hKc one_le_two (fun n => (hdm n j k).aestronglyMeasurable.sub
      (hg j k).aestronglyMeasurable) (hlim j k)

/-- Every finite-energy configuration is a gauge transform of one in Coulomb gauge. -/
theorem exists_coulomb_gauge (X : FEConfig) :
    ∃ (g : Gauge) (Y : FEConfig), Y.IsCoulomb ∧ IsGaugeTransform g Y X := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  obtain ⟨K, hK⟩ := exists_isHelmholtz (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨B, C, hH, -⟩ := hK X.a X.memLp_a
  have hal : ∀ k, LocallyIntegrable (X.a k) := fun k => (X.memLp_a k).locallyIntegrable h4
  have hBl : ∀ k, LocallyIntegrable (B k) := fun k => (hH.memLp_df k).locallyIntegrable h4
  have hCl : ∀ k, LocallyIntegrable (C k) := fun k => (hH.memLp_cf k).locallyIntegrable h4
  set D : Plane → ℝ := fun x => X.da 0 0 x + X.da 1 1 x with hDdef
  have hD : MemLp D 2 volume := (X.memLp_da 0 0).add (X.memLp_da 1 1)
  have hdal : ∀ j k, LocallyIntegrable (X.da j k) := fun j k =>
    (X.memLp_da j k).locallyIntegrable one_le_two
  have hint : ∀ {f η : Plane → ℝ}, LocallyIntegrable f → ContDiff ℝ ∞ η →
      HasCompactSupport η → ∀ v, Integrable (fun x => fderiv ℝ η x v * f x) := by
    intro f η hf hη hc v
    simpa using hf.integrable_smul_left_of_hasCompactSupport
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have hdivX : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * X.a 0 x + fderiv ℝ η x (e 1) * X.a 1 x) =
        -∫ x, η x * D x := by
    intro η hη hc
    have h1 := (X.weak_da 0 0).2.2 η hη hc (subset_univ _)
    have h2 := (X.weak_da 1 1).2.2 η hη hc (subset_univ _)
    simp only [smul_eq_mul] at h1 h2
    have i : ∀ k, Integrable (fun x => η x * X.da k k x) := fun k => by
      simpa using (hdal k k).integrable_smul_left_of_hasCompactSupport hη.continuous hc
    have h3 : (fun x => η x * D x) = fun x => η x * X.da 0 0 x + η x * X.da 1 1 x := by
      funext x; simp only [hDdef]; ring
    rw [integral_add (hint (hal 0) hη hc _) (hint (hal 1) hη hc _), h1, h2, h3,
      integral_add (i 0) (i 1)]
    ring
  have hdiv : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * C 0 x + fderiv ℝ η x (e 1) * C 1 x) = -∫ x, η x * D x := by
    intro η hη hc
    have i := fun k v => hint (hCl k) hη hc v
    have j := fun k v => hint (hBl k) hη hc v
    have h1 : (∫ x, (fderiv ℝ η x (e 0) * X.a 0 x + fderiv ℝ η x (e 1) * X.a 1 x)) =
        (∫ x, (fderiv ℝ η x (e 0) * B 0 x + fderiv ℝ η x (e 1) * B 1 x)) +
          ∫ x, (fderiv ℝ η x (e 0) * C 0 x + fderiv ℝ η x (e 1) * C 1 x) := by
      rw [← integral_add (f := fun x => fderiv ℝ η x (e 0) * B 0 x + fderiv ℝ η x (e 1) * B 1 x)
        (g := fun x => fderiv ℝ η x (e 0) * C 0 x + fderiv ℝ η x (e 1) * C 1 x)
        ((j 0 (e 0)).add (j 1 (e 1))) ((i 0 (e 0)).add (i 1 (e 1)))]
      refine integral_congr_ae ?_
      filter_upwards [hH.add 0, hH.add 1] with x h0 h1
      rw [h0, h1]
      ring
    rw [hH.div_free η hη hc, zero_add, hdivX η hη hc] at h1
    exact h1.symm
  obtain ⟨dC, hdC, hwC⟩ := exists_weakGrad_of_curl_free hH.memLp_cf hD hdiv hH.curl_free
  obtain ⟨χ, _, -, -, hχ, -⟩ := hH.exists_potentials h4
  set g : Gauge := ⟨χ, C, dC, hχ, hwC, hH.memLp_cf, hdC⟩ with hg
  set a : Fin 2 → Plane → ℝ := fun k x => X.a k x - C k x with ha
  set da : Fin 2 → Fin 2 → Plane → ℝ := fun j k x => X.da j k x - dC j k x with hda
  have haB : ∀ k, a k =ᵐ[volume] B k := fun k => by
    filter_upwards [hH.add k] with x hx
    simp only [ha, hx]
    ring
  have ham : ∀ k, MemLp (a k) 4 volume := fun k => (X.memLp_a k).sub (hH.memLp_cf k)
  have hdam : ∀ j k, MemLp (da j k) 2 volume := fun j k => (X.memLp_da j k).sub (hdC j k)
  have hwa : ∀ j k, HasWeakDeriv univ (e j) (a k) (da j k) := fun j k =>
    (X.weak_da j k).sub (hwC j k)
  set φ : Plane → ℂ := fun x => g.neg.phase x * X.φ x with hφ
  set Dφ : Fin 2 → Plane → ℂ := fun j x => g.neg.phase x * X.Dφ j x with hDφ
  have hnorm : ∀ x, ‖φ x‖ = ‖X.φ x‖ := fun x => by
    simp only [hφ, norm_mul, g.neg.norm_phase, one_mul]
  have hF : (fun x => da 0 1 x - da 1 0 x) =ᵐ[volume] X.F := by
    filter_upwards [g.ae_ddχ_symm 0 1] with x hx
    simp only [hda, FEConfig.F]
    have : dC 0 1 x = dC 1 0 x := hx
    rw [this]
    ring
  have hG : gaussTension φ (fun x => da 0 1 x - da 1 0 x) =ᵐ[volume] X.G := by
    filter_upwards [hF] with x hx
    simp only [FEConfig.G, gaussTension, hx, hnorm]
  have hcov : ∀ j, HasWeakCovD univ (conn a) (e j) φ (Dφ j) := fun j => by
    have h := g.neg.hasWeakCovD_phase (X.memLp_a j) X.memLp_restrict_φ (X.weak_Dφ j)
    have e1 : (fun (k : Fin 2) x => X.a k x + g.neg.dχ k x) = a := by
      funext k x
      simp only [hg, ha, Gauge.neg, sub_eq_add_neg]
    rw [e1] at h
    exact h
  have hwG : ∀ j, HasWeakDeriv univ (e j)
      (gaussTension φ (fun x => da 0 1 x - da 1 0 x)) (X.dG j) := fun j =>
    (show HasWeakDeriv univ (e j) X.G (X.dG j) from X.weak_dG j).congr_ae
      (by rw [Measure.restrict_univ]; exact hG.symm) EventuallyEq.rfl
  have hcharge : (fun x => 1 - ‖φ x‖ ^ 2) = fun x => 1 - ‖X.φ x‖ ^ 2 := by
    funext x; rw [hnorm]
  refine ⟨g, ⟨a, φ, da, Dφ, X.dG, hwa, hcov, hwG, ham, hdam, fun j => ?_,
    by rw [hcharge]; exact X.memLp_charge, ?_, X.memLp_dG⟩, ?_, ?_, ?_⟩
  · refine (X.memLp_Dφ j).norm.mono' (g.neg.aestronglyMeasurable_phase.mul
      (X.memLp_Dφ j).aestronglyMeasurable) (Eventually.of_forall fun x => le_of_eq ?_)
    simp only [hDφ, norm_mul, g.neg.norm_phase, one_mul]
  · exact X.memLp_G.ae_eq hG.symm
  · -- Coulomb gauge
    have hdal' : ∀ j k, LocallyIntegrable (da j k) := fun j k =>
      (hdam j k).locallyIntegrable one_le_two
    have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => da 0 0 x + da 1 1 x) (μ := volume) ((hdal' 0 0).add (hdal' 1 1))
      fun η hη hc => by
        have h1 := (hwa 0 0).2.2 η hη hc (subset_univ _)
        have h2 := (hwa 1 1).2.2 η hη hc (subset_univ _)
        simp only [smul_eq_mul] at h1 h2 ⊢
        have i : ∀ k, Integrable (fun x => η x * da k k x) := fun k => by
          simpa using (hdal' k k).integrable_smul_left_of_hasCompactSupport hη.continuous hc
        have h3 := hH.div_free η hη hc
        have hB : ∀ k v, (∫ x, fderiv ℝ η x v * a k x) = ∫ x, fderiv ℝ η x v * B k x :=
          fun k v => integral_congr_ae (by
            filter_upwards [haB k] with x hx
            rw [hx])
        rw [integral_add (hint (hBl 0) hη hc _) (hint (hBl 1) hη hc _)] at h3
        simp only [mul_add]
        rw [integral_add (i 0) (i 1)]
        linarith [hB 0 (e 0), hB 1 (e 1)]
    exact h0
  · intro k
    exact Eventually.of_forall fun x => by
      change X.a k x = (X.a k x - C k x) + C k x
      ring
  · exact Eventually.of_forall fun x => by
      change X.φ x = g.phase x * (g.neg.phase x * X.φ x)
      rw [← mul_assoc, g.phase_mul_neg_phase, one_mul]

end Magnetic
