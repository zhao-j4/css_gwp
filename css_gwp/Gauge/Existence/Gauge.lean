module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Defs
import css_gwp.Gauge.Primitive
import css_gwp.Gauge.PathConst
import css_gwp.Gauge.Helmholtz.Classes
import css_gwp.Paradifferential.Box.Slices
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import css_gwp.Gauge.GaugeTransform.Regular

/-!
# Section 7: the gauge transformation to caloric-temporal-Coulomb gauge

The properties of `ctcGauge S A θ` for a smooth solution of (dP-CSS), where `∇θ = ℙ^cf A_x(0, S)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {T S : ℝ}

/-! ### General facts -/

/-- Two continuous functions on the closed box which agree on the open box agree. -/
private theorem eqOn_dboxClosed (hT : 0 < T) (hS : 0 < S) {f g : DSpace → ℝ}
    (hf : ContinuousOn f (dboxClosed T S)) (hg : ContinuousOn g (dboxClosed T S))
    (h : EqOn f g (dbox T S)) : EqOn f g (dboxClosed T S) := by
  refine h.of_subset_closure hf hg (dbox_subset_closed T S) ?_
  simp only [dbox, slab, dboxClosed, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne,
    closure_univ]
  exact Subset.rfl

/-- The condition `C^∞_{t,s} H^∞_x` only involves the values on the open box. -/
private theorem BoundedHinfDP.of_eqOn {f g : DSpace → ℝ} (hg : HinfBox T S g)
    (h : EqOn f g (dbox T S)) : BoundedHinfDP T S f := by
  intro J
  obtain ⟨M, hM, hgM⟩ := hg.2 J
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have heq : (fun x : Plane => iterD dstx J f (s, (t, x))) =
      fun x => iterD dstx J g (s, (t, x)) := by
    funext x
    exact iterD_congr (isOpen_dbox T S) h J ⟨hs, ht, mem_univ x⟩
  rw [heq]
  exact hgM s hs t ht

/-! ### The potential at `(t, s)` -/

/-- The derivatives of the magnetic potential at fixed `(t, s)` are in `H^∞`. -/
theorem hinf_fderiv_pot (hT : 0 < T) (hS : 0 < S) {A : DConn}
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    (hpx : ∀ j k, BoundedHinfDP T S fun z => fderiv ℝ (fun w => A w (dx k)) z (dx j))
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 S) (j k : Fin 2) :
    Hinf fun x => fderiv ℝ (A.pot t s k) x (e j) := by
  have hk : ContDiffOn ℝ ∞ (fun w => A w (dx k)) (dboxClosed T S) :=
    hA.clm_apply contDiffOn_const
  have hg : HinfBox T S (dBox T S (some (some j)) fun w => A w (dx k)) := by
    refine ⟨contDiffOn_dBox hT hS hk _, fun J => ?_⟩
    obtain ⟨M, hM, hb⟩ := hpx j k J
    refine ⟨M, hM, fun s hs t ht => ?_⟩
    have heq : (fun x : Plane => iterD dstx J (dBox T S (some (some j)) fun w => A w (dx k))
        (s, (t, x))) = fun x => iterD dstx J
          (fun z => fderiv ℝ (fun w => A w (dx k)) z (dx j)) (s, (t, x)) := by
      funext x
      refine iterD_congr (isOpen_dbox T S) (fun z hz => ?_) J ⟨hs, ht, mem_univ x⟩
      exact dBox_eq _ hz
    rw [heq]
    exact hb s hs t ht
  have heq : (fun x => fderiv ℝ (A.pot t s k) x (e j)) =
      fun x => dBox T S (some (some j)) (fun w => A w (dx k)) (s, (t, x)) :=
    funext fun x => fderiv_slice_box hk hs ht x j
  rw [heq]
  exact (hg.slice hT hS).1 s hs t ht

/-! ### The gauge transformation -/

/-- The derivative of `ctcGauge` on the open box, in the direction `v`. -/
private theorem fderiv_ctcGauge (hT : 0 < T) (hS : 0 < S) {A : DConn} {θ : Plane → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiffOn ℝ ∞ (fun z => A z ds) (dboxClosed T S))
    (hq : HinfPath T fun w : HPlane => ∫ r in (0 : ℝ)..w.1, A (S, (r, w.2)) dt) {z : DSpace}
    (hz : z ∈ dbox T S) (v : DSpace) :
    fderiv ℝ (ctcGauge S A θ) z v =
      fderiv ℝ (fun w : DSpace => ∫ r in w.1..S, A (r, w.2) ds) z v -
        fderiv ℝ (fun w : HPlane => ∫ r in (0 : ℝ)..w.1, A (S, (r, w.2)) dt) z.2 v.2 -
        fderiv ℝ θ z.2.2 v.2.2 := by
  have hP : DifferentiableAt ℝ (fun w : DSpace => ∫ r in w.1..S, A (r, w.2) ds) z :=
    ((contDiffOn_primitive_s hT hS ha).contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt
      (by simp)
  have hQ : DifferentiableAt ℝ (fun w : HPlane => ∫ r in (0 : ℝ)..w.1, A (S, (r, w.2)) dt)
      z.2 :=
    ((hq.1.mono (slab_subset_closed T)).contDiffAt
      ((isOpen_slab_path T).mem_nhds hz.2)).differentiableAt (by simp)
  have hQ' := hQ.hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
  have hθ' := (hθ.differentiable (by simp) z.2.2).hasFDerivAt.comp z
    ((hasFDerivAt_snd (p := z.2)).comp z (hasFDerivAt_snd (p := z)))
  have h := (hP.hasFDerivAt.sub hQ').sub hθ'
  have h' : HasFDerivAt (ctcGauge S A θ) _ z := h
  rw [h'.fderiv]
  rfl

/-- The properties of the gauge transformation `χ = ctcGauge S A θ`, where `c = ∇θ`, the derivatives
of `c` are in `H^∞`, `c ∈ L⁴` and `A_x(0, S) - c` is divergence free. -/
theorem ctcGauge_spec (hT : 0 < T) (hS : 0 < S) {A : DConn}
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    (hpt : BoundedHinfDP T S fun z => A z dt) (hps : BoundedHinfDP T S fun z => A z ds)
    {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) {c : Fin 2 → Plane → ℝ}
    (hcθ : ∀ k x, fderiv ℝ θ x (e k) = c k x)
    (hcd : ∀ j k, Hinf fun x => fderiv ℝ (c k) x (e j)) (hc4 : ∀ k, MemLp (c k) 4 volume)
    (hdiv : ∀ x, ∑ j, fderiv ℝ (fun y => A.pot 0 S j y - c j y) x (e j) = 0) :
    IsRegularGauge T S (ctcGauge S A θ) ∧
      IsCaloricTemporal T S (A.gaugeBox T S (ctcGauge S A θ)) ∧
      ∀ x, (A.gaugeBox T S (ctcGauge S A θ)).divX 0 S x = 0 := by
  have hAv : ∀ v, ContDiffOn ℝ ∞ (fun z => A z v) (dboxClosed T S) := fun v =>
    hA.clm_apply contDiffOn_const
  have has : HinfBox T S fun z => A z ds := ⟨hAv ds, hps⟩
  have hat : HinfBox T S fun z => A z dt := ⟨hAv dt, hpt⟩
  have hSm : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  -- the two primitives
  set P : DSpace → ℝ := fun z => ∫ r in z.1..S, A (r, z.2) ds with hPdef
  set q : HPlane → ℝ := fun w => ∫ r in (0 : ℝ)..w.1, A (S, (r, w.2)) dt with hqdef
  have hatS : HinfPath T fun w : HPlane => A (S, w) dt := hat.slice_s hT hS hSm
  obtain ⟨hq, hqt⟩ := HinfPath.primitive hT hatS
  have hP : ContDiffOn ℝ ∞ P (dboxClosed T S) := contDiffOn_primitive_s hT hS has.1
  have hχ : ContDiffOn ℝ ∞ (ctcGauge S A θ) (dboxClosed T S) :=
    (hP.sub (hq.1.comp contDiff_snd.contDiffOn fun z hz => hz.2)).sub
      (hθ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hfd := fun z (hz : z ∈ dbox T S) v =>
    fderiv_ctcGauge (θ := θ) hT hS hθ has.1 hq (z := z) hz v
  -- `∂_s χ = -A_s`
  have hds : EqOn (fun z => fderiv ℝ (ctcGauge S A θ) z ds) (fun z => -A z ds) (dbox T S) := by
    intro z hz
    have h1 : (ds : DSpace).2 = 0 := rfl
    have h2 : (ds : DSpace).2.2 = 0 := rfl
    change fderiv ℝ (ctcGauge S A θ) z ds = -A z ds
    rw [hfd z hz ds, h2, h1, map_zero, map_zero, sub_zero, sub_zero]
    exact (fderiv_primitive_s hT hS has.1 hz).1
  -- `∂_t χ`
  set Gt : DSpace → ℝ := fun z =>
    (∫ r in z.1..S, dBox T S (some none) (fun w => A w ds) (r, z.2)) - A (S, z.2) dt with hGt
  have hGtb : HinfBox T S Gt :=
    ((has.dBox hT hS (some none)).primitive_s hT hS).sub (hatS.box S)
  have hdt : EqOn (fun z => fderiv ℝ (ctcGauge S A θ) z dt) Gt (dbox T S) := by
    intro z hz
    have h1 : (dt : DSpace).2 = es := rfl
    have h2 : (dt : DSpace).2.2 = 0 := rfl
    change fderiv ℝ (ctcGauge S A θ) z dt = Gt z
    rw [hfd z hz dt, h2, h1, map_zero, sub_zero, hqt z.2 hz.2]
    exact congrArg (· - A (S, z.2) dt) ((fderiv_primitive_s hT hS has.1 hz).2 none)
  -- `∂_k χ`
  set G : Fin 2 → DSpace → ℝ := fun k z =>
    (∫ r in z.1..S, dBox T S (some (some k)) (fun w => A w ds) (r, z.2)) -
      Magnetic.sderiv k q z.2 with hG
  have hGb : ∀ k, HinfBox T S (G k) := fun k =>
    ((has.dBox hT hS (some (some k))).primitive_s hT hS).sub ((hq.sderiv hT k).box S)
  have hdk : ∀ k, EqOn (fun z => fderiv ℝ (ctcGauge S A θ) z (dx k))
      (fun z => G k z - c k z.2.2) (dbox T S) := by
    intro k z hz
    have h1 : (dx k).2 = ex k := rfl
    have h2 : (dx k).2.2 = e k := rfl
    change fderiv ℝ (ctcGauge S A θ) z (dx k) = G k z - c k z.2.2
    rw [hfd z hz (dx k), h2, h1, hcθ, ← sderiv_eq hq.1 k z.2 hz.2]
    exact congrArg (fun a => a - Magnetic.sderiv k q z.2 - c k z.2.2)
      ((fderiv_primitive_s hT hS has.1 hz).2 (some k))
  -- the same identities on the closed box
  have hχd : ∀ i, ContinuousOn (dBox T S i (ctcGauge S A θ)) (dboxClosed T S) := fun i =>
    (contDiffOn_dBox hT hS hχ i).continuousOn
  have hds' : EqOn (dBox T S none (ctcGauge S A θ)) (fun z => -A z ds) (dboxClosed T S) := by
    refine eqOn_dboxClosed hT hS (hχd _) has.1.continuousOn.neg fun z hz => ?_
    rw [dBox_eq _ hz]
    exact hds hz
  have hdt' : EqOn (dBox T S (some none) (ctcGauge S A θ)) Gt (dboxClosed T S) := by
    refine eqOn_dboxClosed hT hS (hχd _) hGtb.1.continuousOn fun z hz => ?_
    rw [dBox_eq _ hz]
    exact hdt hz
  have hck : ∀ k, ContDiff ℝ ∞ (c k) := by
    intro k
    have : c k = fun x => fderiv ℝ θ x (e k) := funext fun x => (hcθ k x).symm
    rw [this]
    exact (hθ.fderiv_right le_rfl).clm_apply contDiff_const
  have hdk' : ∀ k, EqOn (dBox T S (some (some k)) (ctcGauge S A θ))
      (fun z => G k z - c k z.2.2) (dboxClosed T S) := by
    intro k
    refine eqOn_dboxClosed hT hS (hχd _) ((hGb k).1.continuousOn.sub
      ((hck k).continuous.comp (continuous_snd.comp continuous_snd)).continuousOn) fun z hz => ?_
    rw [dBox_eq _ hz]
    exact hdk k hz
  refine ⟨⟨hχ, BoundedHinfDP.of_eqOn hGtb hdt,
    BoundedHinfDP.of_eqOn (has.clm (-ContinuousLinearMap.id ℝ ℝ)) hds, fun j k => ?_,
    fun t ht s hs k => ?_⟩, ⟨fun z hz => ?_, fun t ht x => ?_⟩, fun x => ?_⟩
  · have hcj : HinfBox T S fun z : DSpace => fderiv ℝ (c k) z.2.2 (e j) :=
      (hinfPath_const hT (hcd j k)).box S
    refine BoundedHinfDP.of_eqOn (((hGb k).dBox hT hS (some (some j))).sub hcj) fun z hz => ?_
    have hGd : DifferentiableAt ℝ (G k) z :=
      ((hGb k).1.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
    have hcd' := ((hck k).differentiable (by simp) z.2.2).hasFDerivAt.comp z
      ((hasFDerivAt_snd (p := z.2)).comp z (hasFDerivAt_snd (p := z)))
    have h := hGd.hasFDerivAt.sub hcd'
    change fderiv ℝ (fun w => fderiv ℝ (ctcGauge S A θ) w (dx k)) z (dx j) =
      dBox T S (some (some j)) (G k) z - fderiv ℝ (c k) z.2.2 (e j)
    rw [((hdk k).eventuallyEq_of_mem ((isOpen_dbox T S).mem_nhds hz)).fderiv_eq,
      dBox_eq _ hz]
    have h' : HasFDerivAt (fun z : DSpace => G k z - c k z.2.2) _ z := h
    rw [h'.fderiv]
    rfl
  · have heq : (fun x : Plane => fderiv ℝ (fun y : Plane => ctcGauge S A θ (s, (t, y))) x (e k)) =
        fun x => G k (s, (t, x)) - c k x := by
      funext x
      rw [fderiv_slice_box hχ hs ht]
      exact hdk' k ⟨hs, ht, mem_univ x⟩
    rw [heq]
    exact (((hGb k).slice hT hS).1 s hs t ht).memLp_four_of_sobolev.sub (hc4 k)
  · have h := hds' hz
    change A z ds + dBox T S none (ctcGauge S A θ) z = 0
    rw [h, add_neg_cancel]
  · have h := hdt' (show ((S, (t, x)) : DSpace) ∈ dboxClosed T S from ⟨hSm, ht, mem_univ x⟩)
    change A (S, (t, x)) dt + dBox T S (some none) (ctcGauge S A θ) (S, (t, x)) = 0
    rw [h]
    simp [hGt]
  · have hpot : ∀ k, (A.gaugeBox T S (ctcGauge S A θ)).pot 0 S k =
        fun y => A.pot 0 S k y - c k y := by
      intro k
      funext y
      have h := hdk' k (show ((S, (0, y)) : DSpace) ∈ dboxClosed T S from ⟨hSm, h0T, mem_univ y⟩)
      have hq0 : Magnetic.sderiv k q (0, y) = 0 := by
        have h1 : (fun y : Plane => q (0, y)) = fun _ => 0 := by
          funext y
          exact intervalIntegral.integral_same
        have h2 := fderiv_slice_box (T := T) (S := S) (f := fun z => q z.2)
          (hq.box S).1 hSm h0T y k
        simp only [h1, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply] at h2
        have h3 : ∀ z ∈ dbox T S, dBox T S (some (some k)) (fun z : DSpace => q z.2) z =
            Magnetic.sderiv k q z.2 := by
          intro z hz
          have hqd : DifferentiableAt ℝ q z.2 :=
            ((hq.1.mono (slab_subset_closed T)).contDiffAt
              ((isOpen_slab_path T).mem_nhds hz.2)).differentiableAt (by simp)
          have h4 := hqd.hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
          have h5 : HasFDerivAt (fun z : DSpace => q z.2) _ z := h4
          rw [dBox_eq _ hz, h5.fderiv]
          exact (sderiv_eq hq.1 k z.2 hz.2).symm
        have h6 := eqOn_dboxClosed hT hS
          (contDiffOn_dBox hT hS (hq.box S).1 (some (some k))).continuousOn
          ((hq.sderiv hT k).box S).1.continuousOn h3
          (show ((S, (0, y)) : DSpace) ∈ dboxClosed T S from ⟨hSm, h0T, mem_univ y⟩)
        exact h6.symm.trans h2.symm
      change A (S, (0, y)) (dx k) + dBox T S (some (some k)) (ctcGauge S A θ) (S, (0, y)) =
        A (S, (0, y)) (dx k) - c k y
      rw [h]
      simp only [hG, intervalIntegral.integral_same, hq0]
      ring
    simp only [DConn.divX, hpot]
    exact hdiv x

end Magnetic
