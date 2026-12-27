module

public import css_gwp.Caloric.ExtDefs
public import css_gwp.Caloric.CoulombGauge
import css_gwp.Caloric.Slices
import css_gwp.Caloric.Regularisation
import css_gwp.Caloric.SmoothExt
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.HelmholtzTransport.Basic
import css_gwp.Magnetic.Analysis.WeakDeriv

/-!
# Regularisation of general finite-energy configurations

The time slices of the caloric extension of a general configuration in `𝔈(S)` are gauge transforms,
by the fixed gauge `e^{iχ}`, of the slices of the smooth representative. All norms and distances are
gauge invariant, so the results of Section 3.5 pass to general data.

## Main statements

* `CaloricExt.memE`: the data of a caloric extension belong to `𝔈(S)`.
* `CaloricExt.exists_isSlice`: the time slices are smooth finite-energy configurations.
* `CaloricExt.uniform_continuous`, `CaloricExt.tendsto_data`: `prop:cts-s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open HelmholtzTransport

/-! ### The phase -/

/-- Multiplication by the phase does not change `L^p` norms. -/
private lemma Gauge.eLpNorm_phase_mul (g : Gauge) (f : Plane → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => g.phase x * f x) p volume = eLpNorm f p volume := by
  have hP := g.aestronglyMeasurable_phase
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_congr_norm_ae (hP.mul hf) hf
      (Eventually.of_forall fun x => by rw [norm_mul, g.norm_phase, one_mul])
  · have h : ¬ AEStronglyMeasurable (fun x => g.phase x * f x) volume := by
      intro h
      refine hf ((((Complex.continuous_conj.comp_aestronglyMeasurable hP).mul h)).congr
        (Eventually.of_forall fun x => ?_))
      simp only [Pi.mul_apply]
      rw [← mul_assoc, Complex.conj_mul', g.norm_phase]
      simp
    rw [eLpNorm_of_not_aestronglyMeasurable h, eLpNorm_of_not_aestronglyMeasurable hf]

/-- Multiplication by the phase preserves `L^p`. -/
private lemma Gauge.memLp_phase_mul (g : Gauge) {f : Plane → ℂ} {p : ℝ≥0∞} (hf : MemLp f p volume) :
    MemLp (fun x => g.phase x * f x) p volume := by
  exact hf.congr_norm (g.aestronglyMeasurable_phase.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, g.norm_phase, one_mul])

/-- The `L² + L^∞` norm does not increase under multiplication by the phase. -/
lemma Gauge.normL2Linf_phase_mul_le (g : Gauge) (f : Plane → ℂ) :
    normL2Linf (fun x => g.phase x * f x) ≤ normL2Linf f := by
  refine le_iInf fun b => (iInf_le _ (fun x => g.phase x * b x)).trans (le_of_eq ?_)
  have e : (fun x => g.phase x * f x - g.phase x * b x) =
      fun x => g.phase x * (f x - b x) := by
    funext x
    rw [mul_sub]
  rw [e, g.eLpNorm_phase_mul, g.eLpNorm_phase_mul]

private lemma normL2Linf_congr_ae {f f' : Plane → ℂ} (h : f =ᵐ[volume] f') :
    normL2Linf f = normL2Linf f' := by
  refine iInf_congr fun b => ?_
  congr 1
  exact eLpNorm_congr_ae (h.sub EventuallyEq.rfl)

/-! ### Gauge invariance of the metrics -/

/-- `𝔈(S)` is gauge invariant. -/
theorem IsGaugeTransform.memE_transform {g : Gauge} {Y X : FEConfig} (h : IsGaugeTransform g Y X)
    {ε lam S : ℝ} (hY : MemE ε lam S Y) : MemE ε lam S X := by
  obtain ⟨-, hF, -, hdG, hDφ⟩ := h.fields
  have h1 : ∀ j, eLpNorm (X.Dφ j) 2 volume = eLpNorm (Y.Dφ j) 2 volume := fun j =>
    (eLpNorm_congr_ae (hDφ j)).trans (g.eLpNorm_phase_mul _ _)
  have h2 : eLpNorm X.F 2 volume = eLpNorm Y.F 2 volume := eLpNorm_congr_ae hF
  have h3 : eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume =
      eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [h.scalar] with x hx
    rw [hx, norm_mul, g.norm_phase, one_mul]
  have h4 : ∀ j, eLpNorm (X.dG j) 2 volume = eLpNorm (Y.dG j) 2 volume := fun j =>
    eLpNorm_congr_ae (hdG j)
  unfold MemE FEConfig.higgsEnergy at *
  simpa only [h1, h2, h3, h4] using hY

/-- The distance of two configurations does not increase under a common gauge transformation. -/
theorem IsGaugeTransform.distE_le {g : Gauge} {Y Y' X X' : FEConfig} (h : IsGaugeTransform g Y X)
    (h' : IsGaugeTransform g Y' X') : distE X X' ≤ distE Y Y' := by
  obtain ⟨hda, -, hG, hdG, hDφ⟩ := h.fields
  obtain ⟨hda', -, hG', hdG', hDφ'⟩ := h'.fields
  have h1 : distDφ X X' = distDφ Y Y' := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← g.eLpNorm_phase_mul (fun x => Y.Dφ j x - Y'.Dφ j x)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hDφ j, hDφ' j] with x hx hx'
    rw [hx, hx', mul_sub]
  have h2 : distG X X' = distG Y Y' := by
    unfold distG
    congr 1
    · exact eLpNorm_congr_ae (hG.sub hG')
    · exact Finset.sum_congr rfl fun j _ => eLpNorm_congr_ae ((hdG j).sub (hdG' j))
  have h3 : distA X X' = distA Y Y' := by
    unfold distA
    congr 1
    · refine Finset.sum_congr rfl fun k _ => eLpNorm_congr_ae ?_
      filter_upwards [h.a k, h'.a k] with x hx hx'
      rw [hx, hx', add_sub_add_right_eq_sub]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => eLpNorm_congr_ae ?_
      filter_upwards [hda j k, hda' j k] with x hx hx'
      rw [hx, hx', add_sub_add_right_eq_sub]
  have h4 : normL2Linf (fun x => X.φ x - X'.φ x) ≤ normL2Linf (fun x => Y.φ x - Y'.φ x) := by
    refine le_trans (le_of_eq (normL2Linf_congr_ae ?_)) (g.normL2Linf_phase_mul_le _)
    filter_upwards [h.scalar, h'.scalar] with x hx hx'
    rw [hx, hx', mul_sub]
  unfold distE
  rw [h1, h2, h3]
  exact add_le_add le_rfl h4

/-! ### The slices -/

/-- A time slice of a caloric extension is the gauge transform of the time slice of its smooth
representative. -/
theorem CaloricExt.IsSlice.isGaugeTransform {lam S : ℝ} {E : CaloricExt lam S} {s : ℝ}
    {Y Z : FEConfig} (hY : Magnetic.IsSlice E.B E.ψ s Y) (hZ : E.IsSlice s Z) :
    IsGaugeTransform E.g Y Z := by
  refine ⟨fun k => Eventually.of_forall fun x => ?_, Eventually.of_forall fun x => ?_⟩
  · rw [hZ.a, hY.a]
    rfl
  · rw [hZ.scalar, hY.scalar]
    rfl

/-! ### Main results -/

/-- The data of a caloric extension belong to `𝔈(S)`. -/
theorem CaloricExt.memE {lam S : ℝ} (E : CaloricExt lam S) : MemE (1 / 2) lam S E.X :=
  E.gauge.memE_transform E.smoothExt.mem

/-- The time slices are finite-energy configurations, and they are smooth configurations
(paper, `cor:smooth-data`). -/
theorem CaloricExt.exists_isSlice {lam S : ℝ} (hlam : 0 < lam) (E : CaloricExt lam S) {s : ℝ}
    (hs : s ∈ Ioc 0 S) : ∃ Z, E.IsSlice s Z ∧ IsSmoothConfig Z := by
  obtain ⟨Y, hY⟩ := Magnetic.exists_isSlice hlam E.smoothExt hs
  obtain ⟨T, -, hsT, hf⟩ := E.smoothExt.exists_flow_mem hs
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hddχ : ∀ᵐ x, E.g.ddχ 0 1 x = E.g.ddχ 1 0 x := E.g.ae_ddχ_symm 0 1
  -- the smooth slices of the covariant derivatives
  have hcov : ∀ J, ContDiffOn ℝ ∞ (iterCovD E.B ex J E.ψ) (slab T) := fun J =>
    contDiffOn_iterCovD (isOpen_slab T) hf.ym.smooth hf.smooth ex J
  have hU : ∀ J, ContDiff ℝ ∞ (fun x : Plane => iterCovD E.B ex J E.ψ (s, x)) := fun J =>
    contDiffOn_univ.1 ((hcov J).comp (contDiff_prodMk_right s).contDiffOn fun y _ =>
      mem_slab_mk hsT y)
  have hstep : ∀ j J (x : Plane), iterCovD E.B ex (j :: J) E.ψ (s, x) =
      fderiv ℝ (fun y => iterCovD E.B ex J E.ψ (s, y)) x (e j) -
        Complex.I * (E.B (s, x) (ex j) : ℂ) * iterCovD E.B ex J E.ψ (s, x) := by
    intro j J x
    have hd : DifferentiableAt ℝ (iterCovD E.B ex J E.ψ) (s, x) := ((hcov J).contDiffAt
      ((isOpen_slab T).mem_nhds (mem_slab_mk hsT x))).differentiableAt h1
    have h2 : HasFDerivAt (fun y => iterCovD E.B ex J E.ψ (s, y))
        ((fderiv ℝ (iterCovD E.B ex J E.ψ) (s, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
    rw [h2.fderiv]
    rfl
  have hb : ∀ k, ContDiff ℝ ∞ (fun x : Plane => Y.a k x) := by
    intro k
    rw [hY.a]
    exact contDiff_slice_of_slab hsT (contDiffOn_comp_A hf.ym (ex k))
  have hconn : ContDiff ℝ ∞ (Magnetic.conn Y.a) := by
    unfold Magnetic.conn
    exact ContDiff.sum fun k _ => (hb k).smul contDiff_const
  have hcomp : ∀ (j : Fin 2) (x : Plane), Magnetic.conn Y.a x (e j) = E.B (s, x) (ex j) := by
    intro j x
    fin_cases j <;> simp [Magnetic.conn, e, hY.a]
  have hjet : ∀ j J, HasWeakCovD univ (Magnetic.conn (E.conn s)) (e j) (E.jet J s)
      (E.jet (j :: J) s) := by
    intro j J
    have hc := (isCovJet_of_contDiff hconn (hU J) 1).cons j [] (by simp)
    have he : iterCovD (Magnetic.conn Y.a) e [j] (fun x => iterCovD E.B ex J E.ψ (s, x)) =
        fun x => iterCovD E.B ex (j :: J) E.ψ (s, x) := by
      funext x
      change covD (Magnetic.conn Y.a) (e j) (fun x => iterCovD E.B ex J E.ψ (s, x)) x = _
      unfold covD
      rw [hcomp, hstep]
    rw [he] at hc
    have key := E.g.hasWeakCovD_phase (a := Y.a) (j := j) (Y.memLp_a j)
      (fun K hK => ?_) hc
    · have e1 : (fun k x => Y.a k x + E.g.dχ k x) = E.conn s := by
        funext k x
        rw [hY.a]
        rfl
      rw [e1] at key
      exact key
    · have : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hU J).continuous.continuousOn
      exact MemLp.of_bound (hU J).continuous.aestronglyMeasurable M
        ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hM))
  -- the potential
  set a : Fin 2 → Plane → ℝ := fun k x => Y.a k x + E.g.dχ k x with ha
  set da : Fin 2 → Fin 2 → Plane → ℝ := fun j k x => Y.da j k x + E.g.ddχ j k x with hda
  set φ : Plane → ℂ := fun x => E.g.phase x * Y.φ x with hφ
  have haconn : a = E.conn s := by
    funext k x
    simp only [ha, hY.a]
    rfl
  have hφs : φ = E.scalar s := by
    funext x
    simp only [hφ, hY.scalar]
    rfl
  have hF : (fun x => da 0 1 x - da 1 0 x) =ᵐ[volume] Y.F := by
    filter_upwards [hddχ] with x hx
    simp only [hda, FEConfig.F, hx]
    ring
  have hG : gaussTension φ (fun x => da 0 1 x - da 1 0 x) =ᵐ[volume] Y.G := by
    filter_upwards [hF] with x hx
    simp only [FEConfig.G, gaussTension, hx, hφ, norm_mul, E.g.norm_phase, one_mul]
  have hwa : ∀ j k, HasWeakDeriv univ (e j) (a k) (da j k) := fun j k =>
    (Y.weak_da j k).add (E.g.weak_dd j k)
  have hwφ : ∀ j, HasWeakCovD univ (Magnetic.conn a) (e j) φ (E.jet [j] s) := by
    intro j
    rw [haconn, hφs]
    exact hjet j []
  have hwG : ∀ j, HasWeakDeriv univ (e j)
      (gaussTension φ (fun x => da 0 1 x - da 1 0 x)) (Y.dG j) := fun j =>
    (Y.weak_dG j).congr_ae (by rw [Measure.restrict_univ]; exact hG.symm) EventuallyEq.rfl
  have hma : ∀ k, MemLp (a k) 4 volume := fun k => (Y.memLp_a k).add (E.g.memLp_d k)
  have hmda : ∀ j k, MemLp (da j k) 2 volume := fun j k => (Y.memLp_da j k).add (E.g.memLp_dd j k)
  have hmD : ∀ J, J ≠ [] → MemLp (E.jet J s) 2 volume := fun J hJ =>
    E.g.memLp_phase_mul ((slice_smooth hlam E.smoothExt hs J).1 hJ)
  have hmc : MemLp (fun x => 1 - ‖φ x‖ ^ 2) 2 volume := by
    have e1 : (fun x => 1 - ‖φ x‖ ^ 2) = fun x => 1 - ‖Y.φ x‖ ^ 2 := by
      funext x
      rw [hφ, norm_mul, E.g.norm_phase, one_mul]
    rw [e1]
    exact Y.memLp_charge
  have hmG : MemLp (gaussTension φ (fun x => da 0 1 x - da 1 0 x)) ⊤ volume :=
    (memLp_congr_ae hG).2 Y.memLp_G
  set Z : FEConfig :=
    { a := a, φ := φ, da := da, Dφ := fun j => E.jet [j] s, dG := Y.dG
      weak_da := hwa, weak_Dφ := hwφ, weak_dG := hwG, memLp_a := hma, memLp_da := hmda
      memLp_Dφ := fun j => hmD [j] (by simp), memLp_charge := hmc, memLp_G := hmG
      memLp_dG := Y.memLp_dG } with hZ
  refine ⟨Z, ⟨fun k => congrFun haconn k, hφs, fun j k => ?_, fun _ => rfl, fun j => hY.dG j⟩,
    ?_, ?_⟩
  · funext x
    change Y.da j k x + E.g.ddχ j k x = _
    rw [hY.da]
  · refine ⟨fun J => E.jet J s, fun N => ⟨?_, fun j J _ => ?_⟩, hmD⟩
    · exact hφs.symm
    · change HasWeakCovD univ (Magnetic.conn a) _ _ _
      rw [haconn]
      exact hjet j J
  -- the magnetic field
  set M : List (Fin 2) → Plane → ℝ := fun J x => iterD ex J (magField E.B) (s, x) with hM
  have hmag : ContDiffOn ℝ ∞ (magField E.B) (slab T) :=
    contDiffOn_magField (isOpen_slab T) hf.ym.smooth
  have hMs : ∀ J, ContDiff ℝ ∞ (M J) := fun J =>
    contDiff_slice_of_slab hsT (contDiffOn_iterD (isOpen_slab T) hmag ex J)
  have hMw : ∀ j J, HasWeakDeriv univ (e j) (M J) (M (j :: J)) := fun j J =>
    (hasWeakDeriv_of_contDiffOn isOpen_univ
      ((hMs J).of_le (by exact_mod_cast le_top)).contDiffOn (e j)).congr_right
      MeasurableSet.univ fun x _ =>
      slice_fderiv (((contDiffOn_iterD (isOpen_slab T) hmag ex J).contDiffAt
        ((isOpen_slab T).mem_nhds (mem_slab_mk hsT x))).differentiableAt h1) j
  have hZF : Z.F =ᵐ[volume] M [] := by
    refine hF.trans (Eventually.of_forall fun x => ?_)
    rw [hY.F_eq]
    rfl
  set V : List (Fin 2) → Plane → ℝ := fun J => if J = [] then Z.F else M J with hV
  have hVM : ∀ J, V J =ᵐ[volume] M J := by
    intro J
    by_cases hJ : J = []
    · subst hJ
      simpa [hV] using hZF
    · simp [hV, hJ]
  refine ⟨V, by simp [hV], fun j J => ?_, fun J => ?_⟩
  · refine (hMw j J).congr_ae ?_ ?_ <;> rw [Measure.restrict_univ]
    · exact (hVM J).symm
    · exact (hVM _).symm
  · exact (memLp_congr_ae (hVM J)).2 (slice_smooth hlam E.smoothExt hs J).2

/-- Continuity of the covariant heat flow in `𝔈`, uniformly on `(0, S]` (paper,
`prop:cts-s`). -/
theorem CaloricExt.uniform_continuous {lam S : ℝ} (hlam : 0 < lam) (E : CaloricExt lam S)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ > 0, ∀ s₁ ∈ Ioc 0 S, ∀ s₂ ∈ Ioc 0 S, |s₁ - s₂| < δ →
      ∀ Z₁ Z₂, E.IsSlice s₁ Z₁ → E.IsSlice s₂ Z₂ → distE Z₁ Z₂ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := flow_uniform_continuous hlam E.smoothExt hε
  refine ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hd Z₁ Z₂ hZ₁ hZ₂ => ?_⟩
  obtain ⟨Y₁, hY₁⟩ := Magnetic.exists_isSlice hlam E.smoothExt hs₁
  obtain ⟨Y₂, hY₂⟩ := Magnetic.exists_isSlice hlam E.smoothExt hs₂
  exact ((CaloricExt.IsSlice.isGaugeTransform hY₁ hZ₁).distE_le
    (CaloricExt.IsSlice.isGaugeTransform hY₂ hZ₂)).trans (h s₁ hs₁ s₂ hs₂ hd Y₁ Y₂ hY₁ hY₂)

/-- The data are attained in `𝔈` (paper, `prop:cts-s`). -/
theorem CaloricExt.tendsto_data {lam S : ℝ} (hlam : 0 < lam) (E : CaloricExt lam S)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ > 0, ∀ s ∈ Ioc 0 S, s < δ → ∀ Z, E.IsSlice s Z →
      distE Z E.X ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := flow_tendsto_data hlam E.smoothExt hε
  refine ⟨δ, hδ, fun s hs hd Z hZ => ?_⟩
  obtain ⟨Y, hY⟩ := Magnetic.exists_isSlice hlam E.smoothExt hs
  exact ((CaloricExt.IsSlice.isGaugeTransform hY hZ).distE_le E.gauge).trans (h s hs hd Y hY)

end Magnetic
