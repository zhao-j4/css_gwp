module

public import css_gwp.Caloric.ExtDefs
public import css_gwp.Caloric.CoulombGauge
public import css_gwp.Caloric.Uniqueness.Energy
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.MagneticFieldSmoothing

/-!
# Uniqueness for the covariant heat equation in caloric gauge

The magnetic field of a caloric flow is the heat flow of its initial datum, so the difference of the
connections of two flows with the same magnetic data does not depend on `s`. For a common
connection, uniqueness of the scalar field follows from a localised `L²` energy estimate, which
uses only the `L^∞_s L²_x` bound for `𝐃φ`.

## Main statements

* `IsCaloricFlow.conn_diff`: the difference of the connections of two caloric flows with the same
  magnetic data is a curl free field which does not depend on `s`.
* `eq_of_parOp_eq_zero` (in `css_gwp.Caloric.Uniqueness.Energy`): uniqueness for the scalar field.
* `IsCaloricFlow.unique`: uniqueness for the covariant heat equation in caloric gauge.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A `1`-form on heat-time × space is determined by its components. -/
theorem hconn_ext {B B' : HPlane →L[ℝ] ℝ} (h0 : B es = B' es) (h1 : ∀ k, B (ex k) = B' (ex k)) :
    B = B' := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • es + ∑ k, v.2 k • ex k := by
    refine Prod.ext ?_ ?_
    · simp [es, ex, Fin.sum_univ_two]
    · have h : v.2 = v.2 0 • e 0 + v.2 1 • e 1 := by
        ext i
        fin_cases i <;> simp [e]
      simpa [es, ex, Fin.sum_univ_two] using h
  rw [hv]
  simp only [map_add, map_sum, map_smul, h0, h1]

/-- The trivial gauge transformation. -/
@[expose] noncomputable def Gauge.zero : Gauge where
  χ _ := 0
  dχ _ _ := 0
  ddχ _ _ _ := 0
  weak_d _ := HasWeakDeriv.zero
  weak_dd _ _ := HasWeakDeriv.zero
  memLp_d _ := MemLp.zero
  memLp_dd _ _ := MemLp.zero

/-- Equal configurations are related by the trivial gauge transformation. -/
theorem FEConfig.Equiv.isGaugeTransform {X X' : FEConfig} (h : X.Equiv X') :
    IsGaugeTransform Gauge.zero X X' := by
  refine ⟨fun k => ?_, ?_⟩
  · filter_upwards [h.1 k] with x hx
    simp [Gauge.zero, hx]
  · filter_upwards [h.2] with x hx
    simp [Gauge.phase, Gauge.zero, hx]

/-! ### The connection -/

/-- Two caloric flows with the same magnetic data have connections which differ by a curl free
field that does not depend on `s`, and have the same magnetic field. -/
theorem IsCaloricFlow.conn_diff {S : ℝ} (hS : 0 < S) {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ')
    (hF : X.F =ᵐ[volume] X'.F) :
    ∃ c : Fin 2 → Plane → ℝ, (∀ k, ContDiff ℝ ∞ (c k)) ∧
      (∀ z ∈ slab S, ∀ k, A z (ex k) = A' z (ex k) + c k z.2) ∧
      (∀ k, c k =ᵐ[volume] fun x => X.a k x - X'.a k x) ∧
      (∀ x, fderiv ℝ (c 1) x (e 0) = fderiv ℝ (c 0) x (e 1)) ∧
      ∀ z ∈ slab S, magField A z = magField A' z := by
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hmag : ∀ z ∈ slab S, magField A z = magField A' z := by
    rintro ⟨s, x⟩ ⟨hs, -⟩
    rw [magField_eq_heat h.ym h.mag X.memLp_F hs, magField_eq_heat h'.ym h'.mag X'.memLp_F hs]
    simp only [heat]
    refine integral_congr_ae ?_
    filter_upwards [hF] with y hy
    rw [hy]
  have hcomp : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab S) → ∀ v : HPlane,
      ContDiffOn ℝ ∞ (fun z => B z v) (slab S) := fun B hB v => hB.clm_apply contDiffOn_const
  have hslice : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab S) → ∀ v : HPlane, ∀ s ∈ Ioo 0 S,
      ContDiff ℝ ∞ (fun x : Plane => B (s, x) v) := by
    intro B hB v s hs
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact ((hcomp B hB v).contDiffAt (hopen.mem_nhds ⟨hs, mem_univ x⟩)).comp x
      (contDiff_prodMk_right s).contDiffAt
  have hdiffat : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab S) → ∀ v : HPlane, ∀ z ∈ slab S,
      DifferentiableAt ℝ (fun z => B z v) z := fun B hB v z hz =>
    ((hcomp B hB v).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  -- the `s`-derivative of the components
  have hds : ∀ z ∈ slab S, ∀ k, fderiv ℝ (fun y => A y (ex k)) z es =
      fderiv ℝ (fun y => A' y (ex k)) z es := by
    intro z hz k
    have key : ∀ (B : HConn), IsCaloric S B → curv B es (ex k) z =
        fderiv ℝ (fun y => B y (ex k)) z es := by
      intro B hB
      have h0 : (fun y => B y es) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hz] with y hy using hB y hy
      rw [curv_apply, h0.fderiv_eq]
      simp
    have hcurv : ∀ l, curv A (ex l) (ex k) =ᶠ[𝓝 z] curv A' (ex l) (ex k) := by
      intro l
      filter_upwards [hopen.mem_nhds hz] with y hy
      have h01 : curv A (ex 0) (ex 1) y = curv A' (ex 0) (ex 1) y := hmag y hy
      simp only [curv_apply] at h01 ⊢
      fin_cases l <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, sub_self] <;> linarith
    rw [← key A h.caloric, ← key A' h'.caloric, h.ym.eq z hz k, h'.ym.eq z hz k]
    exact Finset.sum_congr rfl fun l _ => by rw [(hcurv l).fderiv_eq]
  have hS2 : S / 2 ∈ Ioo 0 S := ⟨by positivity, by linarith⟩
  set c : Fin 2 → Plane → ℝ := fun k x => A (S / 2, x) (ex k) - A' (S / 2, x) (ex k) with hc
  have hcs : ∀ k, ContDiff ℝ ∞ (c k) := fun k =>
    (hslice A h.ym.smooth (ex k) _ hS2).sub (hslice A' h'.ym.smooth (ex k) _ hS2)
  have hconst : ∀ z ∈ slab S, ∀ k, A z (ex k) = A' z (ex k) + c k z.2 := by
    rintro ⟨s, x⟩ ⟨hs, -⟩ k
    set f : ℝ → ℝ := fun t => A (t, x) (ex k) - A' (t, x) (ex k) with hf
    have hfd : ∀ t ∈ Ioo 0 S, HasDerivAt f 0 t := by
      intro t ht
      have hz : ((t, x) : HPlane) ∈ slab S := ⟨ht, mem_univ _⟩
      have h0 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have h1 := (hdiffat A h.ym.smooth (ex k) _ hz).hasFDerivAt.comp_hasDerivAt t h0
      have h2 := (hdiffat A' h'.ym.smooth (ex k) _ hz).hasFDerivAt.comp_hasDerivAt t h0
      have h3 := h1.sub h2
      rwa [hds _ hz, sub_self] at h3
    have heq : f s = f (S / 2) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hfd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hfd t ht).deriv) hs hS2
    simp only [hf] at heq
    simp only [hc]
    linarith
  refine ⟨c, hcs, hconst, fun k => ?_, fun x => ?_, hmag⟩
  · have hcm : AEStronglyMeasurable (fun x => c k x - (X.a k x - X'.a k x)) volume :=
      (hcs k).continuous.aestronglyMeasurable.sub
        ((X.memLp_a k).aestronglyMeasurable.sub (X'.memLp_a k).aestronglyMeasurable)
    have hball : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (closedBall (0 : Plane) n),
        c k x - (X.a k x - X'.a k x) = 0 := by
      intro n
      set K := closedBall (0 : Plane) n with hK
      have hKc : IsCompact K := isCompact_closedBall _ _
      have h0 : eLpNorm (fun x => c k x - (X.a k x - X'.a k x)) 1 (volume.restrict K) = 0 := by
        have hlim := (h.trace_a k K hKc).add (h'.trace_a k K hKc)
        rw [add_zero] at hlim
        refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
        filter_upwards [Ioo_mem_nhdsGT hS] with s hs
        have e1 : (fun x => c k x - (X.a k x - X'.a k x)) =
            (fun x => A (s, x) (ex k) - X.a k x) - fun x => A' (s, x) (ex k) - X'.a k x := by
          funext x
          have := hconst (s, x) ⟨hs, mem_univ _⟩ k
          simp only [Pi.sub_apply, this]
          ring
        rw [e1]
        exact eLpNorm_sub_le le_rfl
      exact (eLpNorm_eq_zero_iff one_ne_zero).1 h0
    have h1 : ∀ᵐ x ∂volume.restrict (⋃ n : ℕ, closedBall (0 : Plane) n),
        c k x - (X.a k x - X'.a k x) = 0 := (ae_restrict_iUnion_iff _ _).2 hball
    rw [iUnion_closedBall_nat, Measure.restrict_univ] at h1
    filter_upwards [h1] with x hx
    exact sub_eq_zero.1 hx
  · have hd : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab S) → ∀ i k : Fin 2,
        fderiv ℝ (fun y : Plane => B (S / 2, y) (ex k)) x (e i) =
          fderiv ℝ (fun z => B z (ex k)) (S / 2, x) (ex i) := by
      intro B hB i k
      have hz : ((S / 2, x) : HPlane) ∈ slab S := ⟨hS2, mem_univ _⟩
      have h1 := (hdiffat B hB (ex k) _ hz).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (S / 2) x)
      rw [show (fun y : Plane => B (S / 2, y) (ex k)) =
        (fun z => B z (ex k)) ∘ (Prod.mk (S / 2)) from rfl, h1.fderiv]
      rfl
    have hsub : ∀ i k : Fin 2, fderiv ℝ (c k) x (e i) =
        fderiv ℝ (fun z => A z (ex k)) (S / 2, x) (ex i) -
          fderiv ℝ (fun z => A' z (ex k)) (S / 2, x) (ex i) := by
      intro i k
      rw [← hd A h.ym.smooth, ← hd A' h'.ym.smooth]
      have h1 := (hslice A h.ym.smooth (ex k) _ hS2).differentiable (by simp) x
      have h2 := (hslice A' h'.ym.smooth (ex k) _ hS2).differentiable (by simp) x
      rw [show c k = fun y => A (S / 2, y) (ex k) - A' (S / 2, y) (ex k) from rfl,
        fderiv_fun_sub h1 h2]
      rfl
    have h01 := hmag (S / 2, x) ⟨hS2, mem_univ _⟩
    simp only [magField, curv_apply] at h01
    rw [hsub, hsub]
    linarith

/-! ### Uniqueness -/

/-- Uniqueness for the covariant heat equation in caloric gauge. -/
theorem IsCaloricFlow.unique {S : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ') (hX : X.Equiv X') :
    ∀ z ∈ slab S, A z = A' z ∧ φ z = φ' z := by
  intro z hz
  have hS : 0 < S := hz.1.1.trans hz.1.2
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨c, hcs, hc, hcae, -, -⟩ := h.conn_diff hS h' hX.isGaugeTransform.fields.2.1.symm
  have hc0 : ∀ k, c k = fun _ => 0 := by
    intro k
    refine Measure.eq_of_ae_eq (μ := (volume : Measure Plane)) ?_ (hcs k).continuous continuous_const
    filter_upwards [hcae k, hX.1 k] with x h1 h2
    rw [h1, h2, sub_self]
  have hAA : ∀ y ∈ slab S, A y = A' y := by
    intro y hy
    refine hconn_ext (by rw [h.caloric y hy, h'.caloric y hy]) fun k => ?_
    rw [hc y hy k, hc0]
    simp
  have hcov : ∀ (v : HPlane) (f : HPlane → ℂ), ∀ y ∈ slab S, covD A v f y = covD A' v f y := by
    intro v f y hy
    simp only [covD, hAA y hy]
  have hpar : ∀ y ∈ slab S, parOp A φ' y = 0 := by
    intro y hy
    rw [← h'.eq y hy]
    have h2 : ∀ j : Fin 2, covD A (ex j) (covD A (ex j) φ') y =
        covD A' (ex j) (covD A' (ex j) φ') y := by
      intro j
      have hev : covD A (ex j) φ' =ᶠ[𝓝 y] covD A' (ex j) φ' := by
        filter_upwards [hopen.mem_nhds hy] with w hw using hcov _ _ w hw
      rw [covD_apply A, covD_apply A', hAA y hy, hev.fderiv_eq, hev.eq_of_nhds]
    simp only [parOp, covLap, h2, hcov es φ' y hy]
  have hb' : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => covD A (ex j) φ' (s, x)) 2 volume ≤ M := by
    obtain ⟨M, hM, hb⟩ := h'.bound_Dφ
    refine ⟨M, hM, fun s hs j => ?_⟩
    have e1 : (fun x : Plane => covD A (ex j) φ' (s, x)) =
        fun x : Plane => covD A' (ex j) φ' (s, x) :=
      funext fun x => hcov _ _ _ ⟨hs, mem_univ _⟩
    rw [e1]
    exact hb s hs j
  refine ⟨hAA z hz, eq_of_parOp_eq_zero h.ym.smooth h.caloric h.smooth h'.smooth h.eq hpar
    h.bound_Dφ hb' (fun K hK => ?_) z hz⟩
  have hlim := (h.trace_φ K hK).add (h'.trace_φ K hK)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have hae : (fun x => φ (s, x) - φ' (s, x)) =ᵐ[volume.restrict K]
      (fun x => φ (s, x) - X.φ x) - fun x => φ' (s, x) - X'.φ x := by
    filter_upwards [ae_restrict_of_ae hX.2] with x hx
    simp only [Pi.sub_apply, hx]
    ring
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_sub_le one_le_two

end Magnetic
