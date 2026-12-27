module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.CoulombGauge
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The equations of a caloric extension in the sense of distributions

## Main statements

* `CaloricExt.weak_equations`: the covariant derivatives and the equations of a caloric extension.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The equations in the sense of distributions -/

/-- The integral of the `s`-derivative of a test function vanishes. -/
private lemma integral_fderiv_es_eq_zero {θ : HPlane → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (x : Plane) : ∫ s : ℝ, fderiv ℝ θ (s, x) es = 0 := by
  have hdθ : Continuous fun z => fderiv ℝ θ z es :=
    (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => θ (t, x)) (fderiv ℝ θ (s, x) es) s := by
    intro s
    have h1 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact (hθ.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s h1
  have hsupp : ∀ f : HPlane → ℝ, HasCompactSupport f →
      HasCompactSupport (fun t : ℝ => f (t, x)) := fun f hf =>
    HasCompactSupport.intro (hf.image continuous_fst) fun t ht =>
      image_eq_zero_of_notMem_tsupport (f := f) fun h => ht ⟨_, h, rfl⟩
  refine integral_eq_zero_of_hasDerivAt_of_integrable hd ?_ ?_
  · exact (hdθ.comp (Continuous.prodMk_left x)).integrable_of_hasCompactSupport
      (hsupp (fun z => fderiv ℝ θ z es) (hc.fderiv_apply ℝ es))
  · exact (hθ.continuous.comp (Continuous.prodMk_left x)).integrable_of_hasCompactSupport
      (hsupp _ hc)

/-- A bounded function of `x` alone has vanishing weak `s`-derivative. -/
private lemma hasWeakDeriv_es_snd {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (Ω : Set HPlane) :
    HasWeakDeriv Ω es (fun z => f z.2) (fun _ => 0) := by
  have hm : AEStronglyMeasurable (fun z : HPlane => f z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact hf.comp_snd
  have hli : LocallyIntegrable (fun z : HPlane => f z.2) := by
    refine (locallyIntegrable_const C).mono hm (Eventually.of_forall fun z => ?_)
    exact (hC z.2).trans (Real.le_norm_self C)
  refine ⟨hli.locallyIntegrableOn _, locallyIntegrableOn_zero, fun θ hθ hc _ => ?_⟩
  have hdθ : Continuous fun z => fderiv ℝ θ z es :=
    (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : Integrable (fun z : HPlane => fderiv ℝ θ z es • f z.2) :=
    hli.integrable_smul_left_of_hasCompactSupport hdθ (hc.fderiv_apply ℝ es)
  simp only [smul_zero, integral_zero, neg_zero]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply]
  rw [integral_smul_const]
  rw [integral_fderiv_es_eq_zero hθ hc x, zero_smul]

/-- The covariant derivatives and the equations of a caloric extension, in the sense of
distributions. -/
theorem CaloricExt.weak_equations {lam S : ℝ} (E : CaloricExt lam S) :
    (∀ s ∈ Ioc 0 S, ∀ N, IsCovJet (Magnetic.conn (E.conn s)) N (E.scalar s) (fun J => E.jet J s)) ∧
    (∀ s ∈ Ioc 0 S, HasWeakCurl (E.conn s) (E.mag s)) ∧
    HasWeakDeriv (slab S) es (fun z => E.scalar z.1 z.2) (fun z => ∑ j, E.jet [j, j] z.1 z.2) ∧
    ∀ k, HasWeakDeriv (slab S) es (fun z => E.conn z.1 k z.2)
      (fun z => ∑ l, fderiv ℝ (curv E.B (ex l) (ex k)) z (ex l)) := by
  obtain ⟨T, hT, f⟩ := E.smoothExt.flow
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hopenS : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab S ⊆ slab T := prod_mono (Ioo_subset_Ioo_right hT.le) Subset.rfl
  have hz : ∀ s ∈ Ioc 0 S, ∀ x : Plane, ((s, x) : HPlane) ∈ slab T := fun s hs x =>
    ⟨⟨hs.1, hs.2.trans_lt hT⟩, mem_univ _⟩
  have hslice : ∀ (u : HPlane → ℂ), ContDiffOn ℝ ∞ u (slab T) → ∀ s ∈ Ioc 0 S,
      ContDiff ℝ ∞ (fun x : Plane => u (s, x)) := by
    intro u hu s hs
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact (hu.contDiffAt (hopen.mem_nhds (hz s hs x))).comp x
      (contDiff_prodMk_right s).contDiffAt
  have hslicer : ∀ (u : HPlane → ℝ), ContDiffOn ℝ ∞ u (slab T) → ∀ s ∈ Ioc 0 S,
      ContDiff ℝ ∞ (fun x : Plane => u (s, x)) := by
    intro u hu s hs
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact (hu.contDiffAt (hopen.mem_nhds (hz s hs x))).comp x
      (contDiff_prodMk_right s).contDiffAt
  have hBk : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun z => E.B z (ex k)) (slab T) := fun k =>
    f.ym.smooth.clm_apply contDiffOn_const
  have hfd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : HPlane → F),
      ContDiffOn ℝ ∞ u (slab T) → ∀ s ∈ Ioc 0 S, ∀ (x : Plane) (j : Fin 2),
      fderiv ℝ (fun y : Plane => u (s, y)) x (e j) = fderiv ℝ u (s, x) (ex j) := by
    intro F _ _ u hu s hs x j
    have h1 := ((hu.contDiffAt (hopen.mem_nhds (hz s hs x))).differentiableAt
      (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
    rw [show (fun y : Plane => u (s, y)) = u ∘ (Prod.mk s) from rfl, h1.fderiv]
    rfl
  have hconn : ∀ (b : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2),
      Magnetic.conn b x (e j) = b j x := by
    intro b x j
    simp [Magnetic.conn, e, Fin.sum_univ_two, PiLp.single_apply]
    fin_cases j <;> simp
  have hdχl : ∀ k, LocallyIntegrable (E.g.dχ k) := fun k =>
    (E.g.memLp_d k).locallyIntegrable (by norm_num)
  refine ⟨fun s hs N => ?_, fun s hs => ?_, ?_, fun k => ?_⟩
  · -- the covariant derivatives
    refine ⟨rfl, fun j J _ => ?_⟩
    set u : Plane → ℂ := fun x => iterCovD E.B ex J E.ψ (s, x) with hu
    have hus : ContDiff ℝ ∞ u :=
      hslice _ (contDiffOn_iterCovD hopen f.ym.smooth f.smooth ex J) s hs
    have hBc : Continuous fun x : Plane => E.B (s, x) (ex j) :=
      (hslicer _ (hBk j) s hs).continuous
    have hjet : E.jet J s = fun x => E.g.phase x * u x := rfl
    have hjetli : LocallyIntegrable (fun x => E.g.phase x * u x) := by
      refine (hus.continuous.norm.locallyIntegrable).mono
        (E.g.aestronglyMeasurable_phase.mul hus.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, E.g.norm_phase, one_mul, norm_norm]
    have hcl : LocallyIntegrable
        (fun x => ((E.conn s j x : ℝ) : ℂ) * (E.g.phase x * u x)) := by
      have h1 : LocallyIntegrable
          (fun x => ((E.B (s, x) (ex j) : ℝ) : ℂ) * (E.g.phase x * u x)) := by
        rw [← locallyIntegrableOn_univ]
        exact (locallyIntegrableOn_univ.2 hjetli).continuousOn_smul isClosed_univ.isLocallyClosed
          (Complex.continuous_ofReal.comp hBc).continuousOn
      have h2 : LocallyIntegrable
          (fun x => ((E.g.dχ j x : ℝ) : ℂ) * (E.g.phase x * u x)) := by
        refine locallyIntegrable_iff.2 fun K hK => ?_
        have hi : IntegrableOn (fun x => ((E.g.dχ j x : ℝ) : ℂ)) K :=
          ((hdχl j).integrableOn_isCompact hK).ofReal
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hus.continuous.continuousOn
        refine hi.mul_bdd (c := M)
          (E.g.aestronglyMeasurable_phase.mul hus.continuous.aestronglyMeasurable).restrict
          (ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_)
        rw [norm_mul, E.g.norm_phase, one_mul]
        exact hM x hx
      have e1 : (fun x => ((E.conn s j x : ℝ) : ℂ) * (E.g.phase x * u x)) =
          (fun x => ((E.B (s, x) (ex j) : ℝ) : ℂ) * (E.g.phase x * u x)) +
            fun x => ((E.g.dχ j x : ℝ) : ℂ) * (E.g.phase x * u x) := by
        funext x
        simp only [CaloricExt.conn, Pi.add_apply]
        push_cast
        ring
      rw [e1]
      exact h1.add h2
    have hprod := HasWeakDeriv.smul_smooth (𝕜 := ℂ) isOpen_univ hus.contDiffOn
      (E.g.hasWeakDeriv_phase j)
    simp only [smul_eq_mul] at hprod
    have e2 : (fun x => u x * E.g.phase x) = fun x => E.g.phase x * u x :=
      funext fun x => mul_comm _ _
    rw [e2] at hprod
    refine ⟨?_, ?_⟩
    · simp only [hconn, hjet]
      exact locallyIntegrableOn_univ.2 hcl
    · simp only [hconn, hjet]
      refine hprod.congr_right MeasurableSet.univ fun x _ => ?_
      have h1 : fderiv ℝ u x (e j) = fderiv ℝ (iterCovD E.B ex J E.ψ) (s, x) (ex j) :=
        hfd _ (contDiffOn_iterCovD hopen f.ym.smooth f.smooth ex J) s hs x j
      have h2 : E.jet (j :: J) s x = E.g.phase x *
          (fderiv ℝ u x (e j) - Complex.I * ((E.B (s, x) (ex j) : ℝ) : ℂ) * u x) := by
        rw [h1]
        rfl
      simp only [h2, CaloricExt.conn]
      push_cast
      ring
  · -- the magnetic field
    have hB : ∀ k : Fin 2, ContDiff ℝ ∞ (fun x : Plane => E.B (s, x) (ex k)) := fun k =>
      hslicer _ (hBk k) s hs
    have hmag : E.mag s = fun x => fderiv ℝ (fun y : Plane => E.B (s, y) (ex 1)) x (e 0) -
        fderiv ℝ (fun y : Plane => E.B (s, y) (ex 0)) x (e 1) := by
      funext x
      rw [hfd _ (hBk 1) s hs, hfd _ (hBk 0) s hs]
      rfl
    have hmagc : Continuous (E.mag s) := by
      rw [hmag]
      exact (((hB 1).continuous_fderiv (by simp)).clm_apply continuous_const).sub
        (((hB 0).continuous_fderiv (by simp)).clm_apply continuous_const)
    refine ⟨hmagc.locallyIntegrable, fun θ hθ hc => ?_⟩
    have hBw : ∀ k i : Fin 2, ∫ x, fderiv ℝ θ x (e i) * E.B (s, x) (ex k) =
        -∫ x, θ x * fderiv ℝ (fun y : Plane => E.B (s, y) (ex k)) x (e i) := by
      intro k i
      have h1 := hasWeakDeriv_of_contDiffOn isOpen_univ
        ((hB k).of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn (e i)
      simpa only [smul_eq_mul] using h1.2.2 θ hθ hc (subset_univ _)
    have hχw : ∀ k i : Fin 2, ∫ x, fderiv ℝ θ x (e i) * E.g.dχ k x =
        -∫ x, θ x * E.g.ddχ i k x := by
      intro k i
      simpa only [smul_eq_mul] using (E.g.weak_dd i k).2.2 θ hθ hc (subset_univ _)
    have hdθ : ∀ i : Fin 2, Continuous fun x => fderiv ℝ θ x (e i) := fun i =>
      (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hI1 : ∀ k i : Fin 2, Integrable fun x => fderiv ℝ θ x (e i) * E.B (s, x) (ex k) :=
      fun k i => ((hdθ i).mul (hB k).continuous).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (e i)).mul_right
    have hI2 : ∀ k i : Fin 2, Integrable fun x => fderiv ℝ θ x (e i) * E.g.dχ k x :=
      fun k i => by
        simpa using (hdχl k).integrable_smul_left_of_hasCompactSupport (hdθ i)
          (hc.fderiv_apply ℝ (e i))
    have hsymm : ∫ x, θ x * E.g.ddχ 0 1 x = ∫ x, θ x * E.g.ddχ 1 0 x := by
      refine integral_congr_ae ?_
      filter_upwards [E.g.ae_ddχ_symm 0 1] with x hx
      rw [hx]
    have hBd : ∀ k i : Fin 2, Integrable fun x =>
        θ x * fderiv ℝ (fun y : Plane => E.B (s, y) (ex k)) x (e i) := fun k i =>
      (hθ.continuous.mul (((hB k).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hc.mul_right
    have hm : ∫ x, θ x * E.mag s x =
        (∫ x, θ x * fderiv ℝ (fun y : Plane => E.B (s, y) (ex 1)) x (e 0)) -
          ∫ x, θ x * fderiv ℝ (fun y : Plane => E.B (s, y) (ex 0)) x (e 1) := by
      rw [← integral_sub (hBd 1 0) (hBd 0 1), hmag]
      simp only [mul_sub]
    have e1 : (fun x => fderiv ℝ θ x (e 0) * E.conn s 1 x - fderiv ℝ θ x (e 1) * E.conn s 0 x) =
        fun x => (fderiv ℝ θ x (e 0) * E.B (s, x) (ex 1) + fderiv ℝ θ x (e 0) * E.g.dχ 1 x) -
          (fderiv ℝ θ x (e 1) * E.B (s, x) (ex 0) + fderiv ℝ θ x (e 1) * E.g.dχ 0 x) := by
      funext x
      simp only [CaloricExt.conn]
      ring
    rw [e1]
    refine (integral_sub ((hI1 1 0).add (hI2 1 0)) ((hI1 0 1).add (hI2 0 1))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hI1 1 0) (hI2 1 0), integral_add (hI1 0 1) (hI2 0 1), hBw, hBw, hχw, hχw, hm,
      hsymm]
    ring
  · -- the equation for the scalar field
    have hphase := hasWeakDeriv_es_snd E.g.aestronglyMeasurable_phase
      (C := 1) (fun x => (E.g.norm_phase x).le) (slab S)
    have hprod := HasWeakDeriv.smul_smooth (𝕜 := ℂ) hopenS (f.smooth.mono hsub) hphase
    simp only [smul_eq_mul, mul_zero, add_zero] at hprod
    have e1 : (fun z : HPlane => E.ψ z * E.g.phase z.2) = fun z => E.scalar z.1 z.2 :=
      funext fun z => mul_comm _ _
    rw [e1] at hprod
    refine hprod.congr_right hopenS.measurableSet fun z hzS => ?_
    have hzT := hsub hzS
    have h1 := f.eq z hzT
    rw [parOp, covD_apply, f.caloric z hzT] at h1
    have h2 : fderiv ℝ E.ψ z es = covLap E.B ex E.ψ z := by
      simpa [sub_eq_zero] using h1
    have h3 : (∑ j, E.jet [j, j] z.1 z.2) = E.g.phase z.2 * covLap E.B ex E.ψ z := by
      rw [covLap, Finset.mul_sum]
      rfl
    change fderiv ℝ E.ψ z es * E.g.phase z.2 = ∑ j, E.jet [j, j] z.1 z.2
    rw [h3, h2, mul_comm]
  · -- the equation for the connection
    have h1 := hasWeakDeriv_of_contDiffOn hopenS
      (((hBk k).mono hsub).of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) es
    have h2 : HasWeakDeriv (slab S) es (fun z : HPlane => E.g.dχ k z.2) (fun _ => 0) := by
      have hli : LocallyIntegrable (fun z : HPlane => E.g.dχ k z.2) := by
        have h4 : LocallyIntegrable (fun z : HPlane => E.g.dχ k z.2)
            ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
          refine locallyIntegrable_iff.2 fun K hK => ?_
          have h5 : IntegrableOn (fun z : ℝ × Plane => (1 : ℝ) * E.g.dχ k z.2)
              ((Prod.fst '' K) ×ˢ (Prod.snd '' K))
              ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
            unfold IntegrableOn
            rw [← Measure.prod_restrict]
            have : IsFiniteMeasure (volume.restrict (Prod.fst '' K)) := ⟨by
              rw [Measure.restrict_apply_univ]
              exact (hK.image continuous_fst).measure_lt_top⟩
            exact (integrable_const (1 : ℝ)).mul_prod
              ((hdχl k).integrableOn_isCompact (hK.image continuous_snd))
          simp only [one_mul] at h5
          exact h5.mono_set fun z hz => ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
        rwa [← Measure.volume_eq_prod] at h4
      refine ⟨hli.locallyIntegrableOn _, locallyIntegrableOn_zero, fun θ hθ hc _ => ?_⟩
      have hdθ : Continuous fun z => fderiv ℝ θ z es :=
        (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hint : Integrable (fun z : HPlane => fderiv ℝ θ z es • E.g.dχ k z.2) :=
        hli.integrable_smul_left_of_hasCompactSupport hdθ (hc.fderiv_apply ℝ es)
      simp only [smul_zero, integral_zero, neg_zero]
      rw [Measure.volume_eq_prod] at hint ⊢
      rw [integral_prod_symm _ hint]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.zero_apply]
      rw [integral_smul_const, integral_fderiv_es_eq_zero hθ hc x, zero_smul]
    have h3 := h1.add h2
    simp only [add_zero] at h3
    refine h3.congr_right hopenS.measurableSet fun z hzS => ?_
    have hzT := hsub hzS
    have h4 := f.ym.eq z hzT k
    have h0 : (fun y => E.B y es) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hzT] with y hy using f.caloric y hy
    rw [curv_apply, h0.fderiv_eq] at h4
    simpa using h4

end Magnetic
