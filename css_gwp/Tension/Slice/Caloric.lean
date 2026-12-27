module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
public import css_gwp.Tension.Slice.Data
public import css_gwp.Tension.Slice.Gauge
import css_gwp.Caloric.Extension
import css_gwp.Caloric.Energy
import css_gwp.Caloric.GeneralMetric.Transform
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The caloric extension of the data at a fixed time

At a time `t ∈ [0, T]` the gauge transformation with `θ = -∫₀^s A_s` puts the restriction of a
smooth solution of (dP-CSS) in caloric gauge on `(0, S)`. By uniqueness it agrees there with a
gauge transform of the global caloric flow of `X t 0`, which gives the extension beyond `S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A trace only depends on the values on a slab. -/
private theorem hasTrace_of_eqOn_slab {F : Type*} [NormedAddCommGroup F] {S : ℝ} (hS : 0 < S)
    {p : ℝ≥0∞} {U V : HPlane → F} {U₀ : Plane → F} (h : HasTrace p U U₀) (he : EqOn V U (slab S)) :
    HasTrace p V U₀ := by
  intro K hK
  refine (h K hK).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have : (fun x => V (s, x) - U₀ x) = fun x => U (s, x) - U₀ x := by
    funext x
    rw [he (show (s, x) ∈ slab S from ⟨hs, mem_univ _⟩)]
  rw [this]

/-- A caloric flow which agrees near `s = 0` with a flow with data `X` has data `X`. -/
private theorem isCaloricFlow_congr_data {S T : ℝ} (hS : 0 < S)
    {X X' : FEConfig} {A B : HConn} {φ ψ : HPlane → ℂ} (h : IsCaloricFlow T X' B ψ)
    (h₀ : IsCaloricFlow S X A φ) (hA : EqOn B A (slab S)) (hφ : EqOn ψ φ (slab S)) :
    IsCaloricFlow T X B ψ := by
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hevA : ∀ z ∈ slab S, B =ᶠ[𝓝 z] A := fun z hz => hA.eventuallyEq_of_mem (hopen.mem_nhds hz)
  have hcov : ∀ v, EqOn (covD B v ψ) (covD A v φ) (slab S) := by
    intro v z hz
    rw [covD_apply, covD_apply, (hφ.eventuallyEq_of_mem (hopen.mem_nhds hz)).fderiv_eq, hA hz,
      hφ hz]
  have hmag : EqOn (magField B) (magField A) (slab S) := by
    intro z hz
    have h1 : ∀ v : HPlane, (fun y => B y v) =ᶠ[𝓝 z] fun y => A y v := fun v =>
      (hevA z hz).fun_comp fun L => L v
    rw [magField, magField, curv_apply, curv_apply, (h1 _).fderiv_eq, (h1 _).fderiv_eq]
  exact
    { ym := h.ym
      caloric := h.caloric
      smooth := h.smooth
      eq := h.eq
      mag := ⟨h.mag.memLp, hasTrace_of_eqOn_slab hS h₀.mag.trace hmag⟩
      trace_a := fun k => hasTrace_of_eqOn_slab hS (h₀.trace_a k)
        fun z hz => by rw [hA hz]
      trace_φ := hasTrace_of_eqOn_slab hS h₀.trace_φ hφ
      trace_Dφ := fun j => hasTrace_of_eqOn_slab hS (h₀.trace_Dφ j) (hcov _)
      bound_Dφ := h.bound_Dφ }

private theorem hconn_ext_slice {L M : HPlane →L[ℝ] ℝ} (h0 : L es = M es)
    (h : ∀ k, L (ex k) = M (ex k)) : L = M := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • es + (v.2 0 • ex 0 + v.2 1 • ex 1) := by
    refine Prod.ext (by simp [es, ex]) ?_
    ext i
    fin_cases i <;> simp [es, ex, e]
  rw [hv]
  simp only [map_add, map_smul, h0, h]

/-- The restriction of a smooth solution of (dP-CSS) to a time `t ∈ [0, T]` is, after the gauge
transformation `e^{iθ}`, a caloric extension of `X t 0`, on the closed slab and, as connections and
scalar fields on heat-time × space, on the open slab. -/
theorem IsSmoothDP.exists_caloricSlice_full {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∃ (B : HConn) (ψ : HPlane → ℂ) (θ : HPlane → ℝ), IsSmoothExt lam S (X t 0) B ψ ∧
      ContDiffOn ℝ ∞ θ (slab S) ∧ (∀ s ∈ Ioc 0 S, ContDiff ℝ ∞ fun x : Plane => θ (s, x)) ∧
      (∀ s ∈ Ioc 0 S, sliceA B s = gaugeA (fun x => θ (s, x)) (A.slice t s) ∧
        (fun x => ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (dslice φ t s)) ∧
      ((∀ z ∈ dboxClosed T S, A z ds = 0) → θ = 0) ∧
      ∀ z ∈ slab S, B z = gaugeA θ (A.atT t) z ∧ ψ z = gaugeΦ θ (atTime φ t) z := by
  classical
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have h0I : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  -- the gauge function
  set f : HPlane → ℝ := fun w => if w.1 ∈ Icc 0 S then A (atPt t w) ds else 0 with hf
  have hfc : ContDiffOn ℝ ∞ f (clSlab S) :=
    (contDiffOn_comp_atPt (h.smooth_A.clm_apply contDiffOn_const (g := fun _ => ds)) ht).congr
      fun w hw => ite_eq_left hw.1
  set θ : HPlane → ℝ := fun z => -heatPrim f z with hθ
  have hθc : ContDiffOn ℝ ∞ θ (clSlab S) := (contDiffOn_heatPrim hS hfc).neg
  have hθs : ContDiffOn ℝ ∞ θ (slab S) := hθc.mono slab_subset_clSlab
  have hθd : ∀ z ∈ clSlab S, HasFDerivWithinAt θ (-dHeatPrim S f z) (clSlab S) z := fun z hz =>
    (hasFDerivWithinAt_heatPrim hS hfc hz).neg
  have hθn : ∀ z ∈ slab S, fderivWithin ℝ θ (clSlab S) z = fderiv ℝ θ z := fun z hz =>
    fderivWithin_of_mem_nhds (mem_of_superset (hopen.mem_nhds hz) slab_subset_clSlab)
  have hθ0 : ∀ x : Plane, θ (0, x) = 0 := fun x => by simp [hθ, heatPrim]
  have hθ0d : ∀ (x : Plane) k, fderivWithin ℝ θ (clSlab S) (0, x) (ex k) = 0 := by
    intro x k
    have hm : ((0, x) : HPlane) ∈ clSlab S := ⟨h0I, mem_univ _⟩
    rw [(hθd _ hm).fderivWithin (uniqueDiffOn_clSlab hS _ hm)]
    simp [dHeatPrim, heatPrim, ex]
  have hθes : ∀ z ∈ slab S, fderiv ℝ θ z es = -A (atPt t z) ds := by
    intro z hz
    have hm := slab_subset_clSlab hz
    rw [← hθn z hz, (hθd z hm).fderivWithin (uniqueDiffOn_clSlab hS z hm)]
    have h1 : f z = A (atPt t z) ds := ite_eq_left hm.1
    simp [dHeatPrim, es, h1]
  -- the gauge transform of the restriction
  set A' : HConn := A.atT t with hA'
  set u : HPlane → ℂ := atTime φ t with hu
  have hA's : ContDiffOn ℝ ∞ A' (slab S) :=
    ((contDiffOn_comp_atPt h.smooth_A ht).clm_comp
      (contDiffOn_const (c := inST))).mono slab_subset_clSlab
  have hus : ContDiffOn ℝ ∞ u (slab S) :=
    (contDiffOn_comp_atPt h.smooth_φ ht).mono slab_subset_clSlab
  set B₀ : HConn := gaugeA θ A' with hB₀
  set ψ₀ : HPlane → ℂ := gaugeΦ θ u with hψ₀
  have hB₀s : ContDiffOn ℝ ∞ B₀ (slab S) := hA's.add (hθs.fderiv_of_isOpen hopen (by simp))
  have hψ₀s : ContDiffOn ℝ ∞ ψ₀ (slab S) := contDiffOn_gaugePhi hθs hus
  have hB₀es : ∀ z ∈ slab S, B₀ z es = 0 := by
    intro z hz
    change A (atPt t z) ds + fderiv ℝ θ z es = 0
    rw [hθes z hz, add_neg_cancel]
  have hcov : ∀ j, ∀ z ∈ slab S, covD B₀ (ex j) ψ₀ z =
      Complex.exp (Complex.I * (θ z : ℂ)) * boxCovD T S A (ex j) φ (atPt t z) := by
    intro j z hz
    rw [hB₀, hψ₀, covD_gaugeSlab hθs hus hz, gaugeΦ, hA', hu, covD_atT h.smooth_φ ht hz]
  have hmag : ∀ z ∈ slab S, magField B₀ z = boxCurv T S A (ex 0) (ex 1) (atPt t z) := by
    intro z hz
    rw [magField, hB₀, curv_gaugeSlab hA's hθs hz, hA', curv_atT h.smooth_A ht hz]
  -- the data and the bounds
  obtain ⟨hDd, hFd⟩ := h.data_ae hS ht
  obtain ⟨M, hM, hbd⟩ := h.slice_bounds ht
  have hbDc : ∀ j, ContinuousOn (fun z => boxCovD T S A (ex j) φ (atPt t z)) (clSlab S) := fun j =>
    (contDiffOn_comp_atPt (contDiffOn_boxCovD hT hS h.smooth_A h.smooth_φ (ex j)) ht).continuousOn
  have hbCc : ContinuousOn (fun z => boxCurv T S A (ex 0) (ex 1) (atPt t z)) (clSlab S) :=
    (contDiffOn_comp_atPt (contDiffOn_boxCurv hT hS h.smooth_A (ex 0) (ex 1)) ht).continuousOn
  have hphc : ContinuousOn (fun z => Complex.exp (Complex.I * (θ z : ℂ))) (clSlab S) :=
    (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hθc.continuousOn)).cexp
  have hslc : ∀ {G : Type} [TopologicalSpace G] {g : HPlane → G}, ContinuousOn g (slab S) →
      ∀ s ∈ Ioo 0 S, Continuous fun x : Plane => g (s, x) := fun hg s hs =>
    hg.comp_continuous (Continuous.prodMk_right s) fun _ => ⟨hs, mem_univ _⟩
  have hmags : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => magField B₀ (s, x)) 2 volume ≤ M := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have : (fun x : Plane => magField B₀ (s, x)) =
        fun x => curv (sliceA (A.atS s) t) (e 0) (e 1) x := by
      funext x
      rw [hmag (s, x) ⟨hs, mem_univ _⟩, curv_slice h.smooth_A ht hsI]
    rw [this]
    exact (hbd s hsI).2
  have hraw : IsCaloricFlow S (X t 0) B₀ ψ₀ := by
    refine
      { ym := ⟨hB₀s, fun z hz j => ?_⟩
        caloric := hB₀es
        smooth := hψ₀s
        eq := fun z hz => ?_
        mag := ⟨?_, ?_⟩
        trace_a := fun k => ?_
        trace_φ := ?_
        trace_Dφ := fun j => ?_
        bound_Dφ := ⟨M, hM, fun s hs j => ?_⟩ }
    · rw [hB₀]
      simp only [curv_gaugeSlab hA's hθs hz, fderiv_curv_gaugeSlab hA's hθs hz]
      exact h.ym_atT hT hS ht z hz j
    · rw [hB₀, hψ₀, parOp_gaugeSlab hA's hθs hus hz, gaugeΦ, hA', hu, h.parOp_atT hT hS ht z hz,
        mul_zero]
    · exact memLp_slab_of_slices ((hbCc.mono slab_subset_clSlab).congr hmag) hM hmags
    · exact hasTrace_of_eqOn_continuousOn hS hbCc hmag hFd.symm 2
    · refine hasTrace_of_eqOn_continuousOn hS
        (g := fun z => A (atPt t z) (dx k) + fderivWithin ℝ θ (clSlab S) z (ex k)) ?_ ?_ ?_ 1
      · exact ((contDiffOn_comp_atPt (h.smooth_A.clm_apply contDiffOn_const
          (g := fun _ => dx k)) ht).continuousOn).add
          (((hθc.fderivWithin (m := ∞) (uniqueDiffOn_clSlab hS) (by simp)).continuousOn).clm_apply
            continuousOn_const)
      · intro z hz
        change _ = A (atPt t z) (dx k) + fderivWithin ℝ θ (clSlab S) z (ex k)
        rw [hθn z hz]
        rfl
      · refine Eventually.of_forall fun x => ?_
        simp only [hθ0d, add_zero, h.slice_a t ht 0 h0I k]
        rfl
    · refine hasTrace_of_eqOn_continuousOn hS
        (g := fun z => Complex.exp (Complex.I * (θ z : ℂ)) * φ (atPt t z))
        (hphc.mul (contDiffOn_comp_atPt h.smooth_φ ht).continuousOn) (fun z _ => rfl) ?_ 2
      refine Eventually.of_forall fun x => ?_
      simp only [hθ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        h.slice_φ t ht 0 h0I]
      rfl
    · refine hasTrace_of_eqOn_continuousOn hS (hphc.mul (hbDc j)) (hcov j) ?_ 2
      filter_upwards [hDd j] with x hx
      simp only [Pi.mul_apply, hθ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hx]
    · have hsI := Ioo_subset_Icc_self hs
      have hc1 := hslc (contDiffOn_covD hopen hB₀s hψ₀s (ex j)).continuousOn s hs
      have hc2 := hslc ((hbDc j).mono slab_subset_clSlab) s hs
      have he : (fun x => covD (sliceA (A.atS s) t) (e j) (dslice φ t s) x) =
          fun x => boxCovD T S A (ex j) φ (atPt t (s, x)) :=
        funext fun x => covD_dslice h.smooth_φ ht hsI j x
      refine le_trans (le_of_eq (eLpNorm_congr_norm_ae hc1.aestronglyMeasurable
        hc2.aestronglyMeasurable (Eventually.of_forall fun x => ?_))) (he ▸ (hbd s hsI).1 j)
      rw [hcov j (s, x) ⟨hs, mem_univ _⟩, norm_mul, norm_phase_gauge, one_mul]
  -- the global flow
  obtain ⟨g, Y, φg, -, hg, hfl⟩ := exists_global_extension (X t 0)
  let g0 : Gauge :=
    { χ := fun _ => 0
      dχ := fun _ _ => 0
      ddχ := fun _ _ _ => 0
      weak_d := fun _ => HasWeakDeriv.zero
      weak_dd := fun _ _ => HasWeakDeriv.zero
      memLp_d := fun _ => MemLp.zero
      memLp_dd := fun _ _ => MemLp.zero }
  have hg0 : IsGaugeTransform g0 (X t 0) (X t 0) :=
    ⟨fun _ => Eventually.of_forall fun _ => by simp [g0],
      Eventually.of_forall fun _ => by simp [g0, Gauge.phase]⟩
  obtain ⟨η, hη, -, hdχ, hηA, hηφ, -⟩ := hg0.flow_gauge hS hg
    (show (X t 0).Equiv (X t 0) from ⟨fun _ => .rfl, .rfl⟩) hraw (hfl S hS)
  have hηg : IsSmoothGauge η := by
    have h1 : ∀ k, (fun x => fderiv ℝ η x (e k)) =ᵐ[volume] g.dχ k := fun k => by
      filter_upwards [hdχ k] with x hx
      simpa [g0] using hx
    have hηk : ∀ k, ContDiff ℝ ∞ fun x => fderiv ℝ η x (e k) := fun k =>
      (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    refine ⟨hη, fun k => (g.memLp_d k).ae_eq (h1 k).symm, fun j k => ?_⟩
    have h2 := hasWeakDeriv_of_contDiffOn isOpen_univ
      ((hηk k).of_le (by exact_mod_cast le_top :
        (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn (e j)
    have h3 := h2.congr_ae (f' := g.dχ k) (by rw [Measure.restrict_univ]; exact h1 k)
      EventuallyEq.rfl
    have h4 := h3.ae_unique isOpen_univ (g.weak_dd j k)
    rw [Measure.restrict_univ] at h4
    exact (g.memLp_dd j k).ae_eq h4.symm
  set B : HConn := gaugeA (lift η) (heatConn Y.a) with hB
  set ψ : HPlane → ℂ := gaugeΦ (lift η) φg with hψ
  have hflow : IsCaloricFlow (S + 1) (gaugeConfig Y η hηg) B ψ :=
    isCaloricFlow_gauge hηg (by linarith) (hfl (S + 1) (by linarith))
  have hsub : slab S ⊆ slab (S + 1) := prod_mono (Ioo_subset_Ioo_right (by linarith)) Subset.rfl
  have hBe : EqOn B B₀ (slab S) := by
    intro z hz
    refine hconn_ext_slice ?_ fun k => ?_
    · rw [hflow.caloric z (hsub hz), hB₀es z hz]
    · rw [hB, gaugeA_lift_ex hη, hηA z hz k]
  have hψe : EqOn ψ ψ₀ (slab S) := fun z hz => (hηφ z hz).symm
  have hfinal : IsCaloricFlow (S + 1) (X t 0) B ψ :=
    isCaloricFlow_congr_data hS hflow hraw hBe hψe
  -- the slices, up to `s = S`
  have hθslice : ∀ s ∈ Icc 0 S, ContDiff ℝ ∞ fun x : Plane => θ (s, x) := fun s hs =>
    contDiffOn_univ.1 (hθc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ _ => ⟨hs, mem_univ _⟩)
  have hθx : ∀ s ∈ Icc 0 S, ∀ x v : Plane, fderiv ℝ (fun y : Plane => θ (s, y)) x v =
      fderivWithin ℝ θ (clSlab S) (s, x) (0, v) := by
    intro s hs x v
    have hm : MapsTo (fun y : Plane => ((s, y) : HPlane)) univ (clSlab S) := fun _ _ =>
      ⟨hs, mem_univ _⟩
    have h1 := (hθc.differentiableOn (by simp) _ (hm (mem_univ x))).hasFDerivWithinAt
    have h2 := h1.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x).hasFDerivWithinAt hm
    have h3 : HasFDerivAt (fun y : Plane => θ (s, y))
        ((fderivWithin ℝ θ (clSlab S) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
      hasFDerivWithinAt_univ.1 h2
    rw [h3.fderiv]
    rfl
  have hIoc : ∀ {G : Type} [TopologicalSpace G] [T2Space G] {p q : ℝ → G},
      ContinuousOn p (Ioc 0 S) → ContinuousOn q (Ioc 0 S) → EqOn p q (Ioo 0 S) →
      EqOn p q (Ioc 0 S) := by
    intro G _ _ p q hp hq hpq
    refine hpq.of_subset_closure hp hq Ioo_subset_Ioc_self ?_
    rw [closure_Ioo hS.ne]
    exact Ioc_subset_Icc_self
  have hline : ∀ x : Plane, MapsTo (fun s : ℝ => ((s, x) : HPlane)) (Ioc 0 S) (clSlab S) :=
    fun x s hs => ⟨Ioc_subset_Icc_self hs, mem_univ _⟩
  have hline' : ∀ x : Plane, MapsTo (fun s : ℝ => ((s, x) : HPlane)) (Ioc 0 S) (slab (S + 1)) :=
    fun x s hs => ⟨⟨hs.1, hs.2.trans_lt (by linarith)⟩, mem_univ _⟩
  have hslice : ∀ s ∈ Ioc 0 S, sliceA B s = gaugeA (fun x => θ (s, x)) (A.slice t s) ∧
      (fun x => ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (dslice φ t s) := by
    intro s hs
    have hsI := Ioc_subset_Icc_self hs
    refine ⟨funext fun x => ContinuousLinearMap.ext fun v => ?_, funext fun x => ?_⟩
    · rw [sliceA_apply, gaugeA, add_apply, hθx s hsI]
      refine hIoc (p := fun r => B (r, x) (0, v))
        (q := fun r => A (atPt t (r, x)) (inST (0, v)) + fderivWithin ℝ θ (clSlab S) (r, x) (0, v))
        ?_ ?_ ?_ hs
      · exact (hflow.ym.smooth.continuousOn.comp (Continuous.prodMk_left x).continuousOn
          (hline' x)).clm_apply continuousOn_const
      · refine ContinuousOn.add ?_ ?_
        · exact ((contDiffOn_comp_atPt h.smooth_A ht).continuousOn.comp
            (Continuous.prodMk_left x).continuousOn (hline x)).clm_apply continuousOn_const
        · exact ((hθc.fderivWithin (m := ∞) (uniqueDiffOn_clSlab hS) (by simp)).continuousOn.comp
            (Continuous.prodMk_left x).continuousOn (hline x)).clm_apply continuousOn_const
      · intro r hr
        have hz : ((r, x) : HPlane) ∈ slab S := ⟨hr, mem_univ _⟩
        change B (r, x) (0, v) = A (atPt t (r, x)) (inST (0, v)) +
          fderivWithin ℝ θ (clSlab S) (r, x) (0, v)
        rw [hBe hz, hθn _ hz]
        rfl
    · refine hIoc (p := fun r => ψ (r, x))
        (q := fun r => Complex.exp (Complex.I * (θ (r, x) : ℂ)) * φ (atPt t (r, x)))
        ?_ ?_ ?_ hs
      · exact hflow.smooth.continuousOn.comp (Continuous.prodMk_left x).continuousOn (hline' x)
      · exact (hphc.mul (contDiffOn_comp_atPt h.smooth_φ ht).continuousOn).comp
          (Continuous.prodMk_left x).continuousOn (hline x)
      · intro r hr
        exact hψe (show (r, x) ∈ slab S from ⟨hr, mem_univ _⟩)
  refine ⟨B, ψ, θ, ⟨h.mem t ht, S + 1, by linarith, hfinal⟩, hθs,
    fun s hs => hθslice s (Ioc_subset_Icc_self hs), hslice, fun h0 => ?_,
    fun z hz => ⟨hBe hz, hψe hz⟩⟩
  have hf0 : ∀ w, f w = 0 := by
    intro w
    by_cases hw : w.1 ∈ Icc 0 S
    · exact (ite_eq_left hw).trans (h0 _ ⟨hw, ht, mem_univ _⟩)
    · exact ite_eq_right hw
  funext z
  simp [hθ, heatPrim, hf0]

end Magnetic
