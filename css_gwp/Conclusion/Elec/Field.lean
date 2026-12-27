module

public import css_gwp.Gauge.GaugeTransform.Regular
import css_gwp.Gauge.Defs
import css_gwp.Gauge.PathConst
public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Picard.Path.Family
import css_gwp.Picard.Path.Basic
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import css_gwp.Magnetic.Heat.Smoothing

/-!
# The electric field in caloric gauge, as a solution of the heat equation

For a smooth solution of (dP-CSS) in caloric gauge `A_s = 0` the electric field `F_{tj}` solves
`∂_sF_{tj} = ΔF_{tj}`, and at fixed time it belongs to `C^∞([0, S]; H^∞)`. Also
`∂_sA_t = -∂^ℓF_{tℓ}` and, since `A_t = 0` at `s = S`,
`ΔA_t(0) = ∂^j(F_{tj}(S) - F_{tj}(0))`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace ElecAux

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-! ### Derivatives on the open box -/

private theorem differentiableAt_box {f : DSpace → ℝ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    {z : DSpace} (hz : z ∈ dbox T S) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)

private theorem dBox_add {f g : DSpace → ℝ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) (i : Option (Option (Fin 2))) {z : DSpace}
    (hz : z ∈ dbox T S) :
    dBox T S i (fun w => f w + g w) z = dBox T S i f z + dBox T S i g z := by
  rw [dBox_eq i hz, dBox_eq i hz, dBox_eq i hz,
    fderiv_fun_add (differentiableAt_box hf hz) (differentiableAt_box hg hz), add_apply]

private theorem dBox_sub {f g : DSpace → ℝ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) (i : Option (Option (Fin 2))) {z : DSpace}
    (hz : z ∈ dbox T S) :
    dBox T S i (fun w => f w - g w) z = dBox T S i f z - dBox T S i g z := by
  rw [dBox_eq i hz, dBox_eq i hz, dBox_eq i hz,
    fderiv_fun_sub (differentiableAt_box hf hz) (differentiableAt_box hg hz), sub_apply]

private theorem dBox_neg (f : DSpace → ℝ) (i : Option (Option (Fin 2))) {z : DSpace}
    (hz : z ∈ dbox T S) : dBox T S i (fun w => -f w) z = -dBox T S i f z := by
  rw [dBox_eq i hz, dBox_eq i hz, fderiv_fun_neg, neg_apply]

private theorem dBox_congr {f g : DSpace → ℝ} (h : EqOn f g (dbox T S))
    (i : Option (Option (Fin 2))) : EqOn (dBox T S i f) (dBox T S i g) (dbox T S) := by
  intro z hz
  rw [dBox_eq i hz, dBox_eq i hz,
    (h.eventuallyEq_of_mem ((isOpen_dbox T S).mem_nhds hz)).fderiv_eq]

private theorem dBox_zero {f : DSpace → ℝ} (h : EqOn f (fun _ => 0) (dbox T S))
    (i : Option (Option (Fin 2))) {z : DSpace} (hz : z ∈ dbox T S) : dBox T S i f z = 0 := by
  rw [dBox_congr h i hz, dBox_eq i hz, fderiv_fun_const]
  rfl

/-- The electric field in the direction `j`, differentiated in `x_k`, is in `H^∞` on the box. -/
private theorem hinfBox_dx_elecBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (k j : Fin 2) : HinfBox T S (dBox T S (some (some k)) (elecBox T S A j)) := by
  have hg : HinfBox T S fun z => dBox T S (some none) (dConn T S A k j) z -
      dBox T S (some (some j)) (dBox T S (some (some k)) (connT A)) z :=
    ((h.hinf_dConn hT hS k j).dBox hT hS _).sub ((h.hinf_connT.dBox hT hS _).dBox hT hS _)
  have h1 := contDiffOn_dBox hT hS (h.smooth_connX j) (some none)
  have h2 := contDiffOn_dBox hT hS h.hinf_connT.1 (some (some j))
  refine hg.congr (EqOn.of_subset_closure (s := dbox T S) (fun z hz => ?_)
    (contDiffOn_dBox hT hS (h.smooth_elecBox hT hS j) _).continuousOn hg.1.continuousOn
    (dbox_subset_closed T S) ?_)
  · unfold elecBox
    rw [dBox_sub h1 h2 _ hz, dBox_comm (h.smooth_connX j) _ _ hz,
      dBox_comm h.hinf_connT.1 (some (some k)) (some (some j)) hz]
    rfl
  · unfold dboxClosed dbox slab
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]

/-! ### The slices of the electric field -/

private theorem memLp_elecBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (j : Fin 2) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) :
    MemLp (fun x : Plane => elecBox T S A j (s, (t, x))) 2 volume := by
  obtain ⟨M, hM, hb⟩ := h.exists_eLpNorm_elecBox_le hT hS j
  have hsm := h.smooth_elecBox hT hS j
  have ht' := Ioo_subset_Icc_self ht
  have hc : ∀ r ∈ Icc 0 S, Continuous fun x : Plane => elecBox T S A j (r, (t, x)) :=
    fun r hr => (contDiff_slice_box hsm hr ht').continuous
  have hcl : s ∈ closure (Ioo 0 S) := by rwa [closure_Ioo hS.ne]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have huI : ∀ n, u n ∈ Icc 0 S := fun n => Ioo_subset_Icc_self (hu n)
  have hpt : ∀ x : Plane, Tendsto (fun n => elecBox T S A j (u n, (t, x))) atTop
      (𝓝 (elecBox T S A j (s, (t, x)))) := by
    intro x
    have hcont : ContinuousOn (fun r => elecBox T S A j (r, (t, x))) (Icc 0 S) :=
      hsm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨hr, ht', mem_univ x⟩
    exact (hcont s hs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall huI⟩)
  unfold MemLp
  rw [inhmgELpNorm_eq_eLpNorm one_le_two]
  refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (C := M)
    (Eventually.of_forall fun n => hb t ht (u n) (hu n))
    (fun n => (hc (u n) (huI n)).aestronglyMeasurable) (hc s hs).aestronglyMeasurable
    (Eventually.of_forall hpt)) hM.lt_top

/-- The electric field at a fixed `(t, s)` belongs to `H^∞`. -/
theorem hinf_elecSlice (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) (j : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) :
    Hinf fun x : Plane => elecBox T S A j (s, (t, x)) := by
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨contDiff_slice_box (h.smooth_elecBox hT hS j) hs ht', fun J => ?_⟩
  rcases J.eq_nil_or_concat with rfl | ⟨K, k, rfl⟩
  · exact memLp_elecBox h hT hS j hs ht
  · have e1 : iterD e [k] (fun x : Plane => elecBox T S A j (s, (t, x))) =
        fun x => dBox T S (some (some k)) (elecBox T S A j) (s, (t, x)) :=
      funext fun x => fderiv_slice_box (h.smooth_elecBox hT hS j) hs
        (Ioo_subset_Icc_self ht) x k
    rw [List.concat_eq_append, iterD_append, e1]
    exact (((hinfBox_dx_elecBox h hT hS k j).slice hT hS).1 s hs t ht').2 K

/-- At a fixed time the electric field belongs to `C^∞([0, S]; H^∞)`. -/
theorem hinfPath_elec (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) (j : Fin 2)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HinfPath S fun w : HPlane => elecBox T S A j (w.1, (t, w.2)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hg := (h.hinf_elecSrc hT hS j).slice_t hT hS (Ioo_subset_Icc_self ht)
  refine ((hinfPath_const hS (hinf_elecSlice h hT hS j h0 ht)).add
    (HinfPath.primitive hS hg).1).congr fun w hw => ?_
  have := h.elecBox_sub hT hS hw.1 ht j w.2
  change _ = _ + ∫ r in (0 : ℝ)..w.1, elecSrc T S A j (r, (t, w.2))
  rw [← this]
  ring

/-! ### The equations -/

/-- `∂_sA_t = -∂^ℓF_{tℓ}` on the open box, in caloric gauge. -/
theorem dBox_s_connT (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    {z : DSpace} (hz : z ∈ dbox T S) :
    dBox T S none (connT A) z = -∑ l, dBox T S (some (some l)) (elecBox T S A l) z := by
  have hO := (isOpen_dbox T S).mem_nhds hz
  have hg := (h.heat z hz).gauge none
  have hds : (fun w : DSpace => A w ds) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hO] with y hy using hA.caloric y (dbox_subset_closed T S hy)
  have h3 : curv A ds (dtx none) z = dBox T S none (connT A) z := by
    rw [curv_apply, hds.fderiv_eq, fderiv_fun_const, dBox_eq _ hz]
    change _ - 0 = _
    rw [sub_zero]
    rfl
  have h4 : ∀ l : Fin 2, fderiv ℝ (curv A (dx l) (dtx none)) z (dx l) =
      -dBox T S (some (some l)) (elecBox T S A l) z := by
    intro l
    have he : curv A (dx l) (dtx none) =ᶠ[𝓝 z] fun w => -elecBox T S A l w := by
      filter_upwards [hO] with y hy
      rw [curv_apply, elecBox, dBox_eq (some none) hy, dBox_eq (some (some l)) hy, neg_sub]
      rfl
    rw [he.fderiv_eq, fderiv_fun_neg, neg_apply, dBox_eq _ hz]
    rfl
  rw [h3] at hg
  simpa only [h4, Finset.sum_neg_distrib] using hg

/-- `∂_sF_{tj} = ΔF_{tj}` on the open box, in caloric gauge. -/
private theorem dBox_s_elecBox_lap (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    (hT : 0 < T) (hS : 0 < S) (j : Fin 2) {z : DSpace} (hz : z ∈ dbox T S) :
    dBox T S none (elecBox T S A j) z =
      ∑ l, dBox T S (some (some l)) (dBox T S (some (some l)) (elecBox T S A j)) z := by
  have ha : ∀ k, ContDiffOn ℝ ∞ (connX A k) (dboxClosed T S) := h.smooth_connX
  have hb : ContDiffOn ℝ ∞ (connT A) (dboxClosed T S) := h.hinf_connT.1
  have hd : ∀ {f : DSpace → ℝ}, ContDiffOn ℝ ∞ f (dboxClosed T S) → ∀ i,
      ContDiffOn ℝ ∞ (dBox T S i f) (dboxClosed T S) := fun hf i => contDiffOn_dBox hT hS hf i
  have hE : ∀ k, ContDiffOn ℝ ∞ (elecBox T S A k) (dboxClosed T S) := h.smooth_elecBox hT hS
  have hC : ∀ l, ContDiffOn ℝ ∞ (dCurv T S A l j) (dboxClosed T S) := fun l =>
    (h.hinf_dCurv hT hS l j).1
  rw [h.dBox_s_elecBox hT hS j hz, elecSrc]
  have e1 : EqOn (heatX T S A j) (fun w => dCurv T S A 0 j w + dCurv T S A 1 j w)
      (dbox T S) := by
    intro w hw
    have : dBox T S (some (some j)) (fun w => A w ds) w = 0 :=
      dBox_zero (fun y hy => hA.caloric y (dbox_subset_closed T S hy)) _ hw
    rw [heatX, this, zero_add]
  have e2 : EqOn (dBox T S none (connT A))
      (fun w => -(dBox T S (some (some 0)) (elecBox T S A 0) w +
        dBox T S (some (some 1)) (elecBox T S A 1) w)) (dbox T S) := by
    intro w hw
    rw [dBox_s_connT h hA hw, Fin.sum_univ_two]
  rw [dBox_congr e1 _ hz, dBox_add (hC 0) (hC 1) _ hz, dBox_congr e2 _ hz, dBox_neg _ _ hz,
    dBox_add (hd (hE 0) _) (hd (hE 1) _) _ hz, Fin.sum_univ_two]
  have key : ∀ l, dBox T S (some none) (dCurv T S A l j) z +
      dBox T S (some (some j)) (dBox T S (some (some l)) (elecBox T S A l)) z =
      dBox T S (some (some l)) (dBox T S (some (some l)) (elecBox T S A j)) z := by
    intro l
    have hc : ContDiffOn ℝ ∞ (fun w => dConn T S A l j w - dConn T S A j l w)
        (dboxClosed T S) := ContDiffOn.sub (hd (ha j) _) (hd (ha l) _)
    have h1 : dBox T S (some none) (dCurv T S A l j) z =
        dBox T S (some (some l))
          (dBox T S (some none) fun w => dConn T S A l j w - dConn T S A j l w) z :=
      dBox_comm hc _ _ hz
    have h2 : dBox T S (some (some j)) (dBox T S (some (some l)) (elecBox T S A l)) z =
        dBox T S (some (some l)) (dBox T S (some (some j)) (elecBox T S A l)) z :=
      dBox_comm (hE l) _ _ hz
    have h3 : EqOn (fun w =>
        dBox T S (some none) (fun w => dConn T S A l j w - dConn T S A j l w) w +
          dBox T S (some (some j)) (elecBox T S A l) w)
        (dBox T S (some (some l)) (elecBox T S A j)) (dbox T S) := by
      intro w hw
      have f1 : dBox T S (some none) (fun w => dConn T S A l j w - dConn T S A j l w) w =
          dBox T S (some (some l)) (dBox T S (some none) (connX A j)) w -
            dBox T S (some (some j)) (dBox T S (some none) (connX A l)) w := by
        unfold dConn
        rw [dBox_sub (hd (ha j) (some (some l))) (hd (ha l) (some (some j))) _ hw]
        exact congrArg₂ (· - ·) (dBox_comm (ha j) _ _ hw) (dBox_comm (ha l) _ _ hw)
      have f2 : dBox T S (some (some j)) (elecBox T S A l) w =
          dBox T S (some (some j)) (dBox T S (some none) (connX A l)) w -
            dBox T S (some (some l)) (dBox T S (some (some j)) (connT A)) w := by
        unfold elecBox
        rw [dBox_sub (hd (ha l) _) (hd hb _) _ hw, dBox_comm hb (some (some j)) _ hw]
      have f3 : dBox T S (some (some l)) (elecBox T S A j) w =
          dBox T S (some (some l)) (dBox T S (some none) (connX A j)) w -
            dBox T S (some (some l)) (dBox T S (some (some j)) (connT A)) w := by
        unfold elecBox
        rw [dBox_sub (hd (ha j) _) (hd hb _) _ hw]
      change _ + _ = _
      rw [f1, f2, f3]
      ring
    rw [h1, h2, ← dBox_add (hd hc _) (hd (hE l) _) _ hz, dBox_congr h3 _ hz]
  have k0 := key 0
  have k1 := key 1
  linear_combination k0 + k1

/-- The electric field at a fixed time solves the heat equation, in caloric gauge. -/
theorem heat_elec (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    (hT : 0 < T) (hS : 0 < S) (j : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 T) {w : HPlane}
    (hw : w ∈ slab S) :
    fderiv ℝ (fun w : HPlane => elecBox T S A j (w.1, (t, w.2))) w es -
      lap ex (fun w : HPlane => elecBox T S A j (w.1, (t, w.2))) w = 0 := by
  have hmem : ∀ y ∈ slab S, ((y.1, (t, y.2)) : DSpace) ∈ dbox T S := fun y hy =>
    ⟨hy.1, ht, mem_univ _⟩
  have key : ∀ {f : DSpace → ℝ}, ContDiffOn ℝ ∞ f (dboxClosed T S) → ∀ y ∈ slab S,
      ∀ v : HPlane, fderiv ℝ (fun w : HPlane => f (w.1, (t, w.2))) y v =
        fderiv ℝ f (y.1, (t, y.2)) (v.1, (0, v.2)) := fun hf y hy v =>
    fderiv_atTime hf ht hy v
  have hE := h.smooth_elecBox hT hS j
  have h1 : fderiv ℝ (fun w : HPlane => elecBox T S A j (w.1, (t, w.2))) w es =
      dBox T S none (elecBox T S A j) (w.1, (t, w.2)) := by
    rw [key hE w hw es, dBox_eq _ (hmem w hw)]
    rfl
  have hsp : ∀ {f : DSpace → ℝ}, ContDiffOn ℝ ∞ f (dboxClosed T S) → ∀ y ∈ slab S, ∀ l,
      fderiv ℝ (fun w : HPlane => f (w.1, (t, w.2))) y (ex l) =
        dBox T S (some (some l)) f (y.1, (t, y.2)) := by
    intro f hf y hy l
    rw [key hf y hy, dBox_eq _ (hmem y hy)]
    rfl
  have h2 : ∀ l, fderiv ℝ (fun y => fderiv ℝ
      (fun w : HPlane => elecBox T S A j (w.1, (t, w.2))) y (ex l)) w (ex l) =
      dBox T S (some (some l)) (dBox T S (some (some l)) (elecBox T S A j))
        (w.1, (t, w.2)) := by
    intro l
    have he : (fun y => fderiv ℝ (fun w : HPlane => elecBox T S A j (w.1, (t, w.2))) y (ex l))
        =ᶠ[𝓝 w] fun y => dBox T S (some (some l)) (elecBox T S A j) (y.1, (t, y.2)) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab S)).mem_nhds hw] with y hy
      exact hsp hE y hy l
    rw [he.fderiv_eq, hsp (contDiffOn_dBox hT hS hE _) w hw l]
  rw [h1, lap, dBox_s_elecBox_lap h hA hT hS j (hmem w hw)]
  simp only [h2, sub_self]

/-- `ΔA_t(0) = ∂^j(F_{tj}(S) - F_{tj}(0))` in caloric-temporal gauge. -/
theorem lap_connT (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    (hT : 0 < T) (hS : 0 < S) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) :
    ∑ l, dBox T S (some (some l)) (dBox T S (some (some l)) (connT A)) (0, (t, x)) =
      ∑ l, (dBox T S (some (some l)) (elecBox T S A l) (S, (t, x)) -
        dBox T S (some (some l)) (elecBox T S A l) (0, (t, x))) := by
  have ha : ∀ k, ContDiffOn ℝ ∞ (connX A k) (dboxClosed T S) := h.smooth_connX
  have hb : ContDiffOn ℝ ∞ (connT A) (dboxClosed T S) := h.hinf_connT.1
  have hd : ∀ {f : DSpace → ℝ}, ContDiffOn ℝ ∞ f (dboxClosed T S) → ∀ i,
      ContDiffOn ℝ ∞ (dBox T S i f) (dboxClosed T S) := fun hf i => contDiffOn_dBox hT hS hf i
  have hE : ∀ k, ContDiffOn ℝ ∞ (elecBox T S A k) (dboxClosed T S) := h.smooth_elecBox hT hS
  set D : DSpace → ℝ := fun z => dBox T S (some (some 0)) (connX A 0) z +
    dBox T S (some (some 1)) (connX A 1) z with hD
  have hDs : ContDiffOn ℝ ∞ D (dboxClosed T S) := ContDiffOn.add (hd (ha 0) _) (hd (ha 1) _)
  have hD0 : ∀ z ∈ dbox T S, dBox T S none D z = 0 := by
    intro z hz
    have e1 : ∀ k, dBox T S none (dBox T S (some (some k)) (connX A k)) z =
        dBox T S (some (some k)) (dCurv T S A 0 k) z +
          dBox T S (some (some k)) (dCurv T S A 1 k) z := by
      intro k
      rw [dBox_comm (ha k) _ _ hz, ← dBox_add (h.hinf_dCurv hT hS 0 k).1
        (h.hinf_dCurv hT hS 1 k).1 _ hz]
      refine dBox_congr (fun w hw => ?_) _ hz
      have : dBox T S (some (some k)) (fun w => A w ds) w = 0 :=
        dBox_zero (fun y hy => hA.caloric y (dbox_subset_closed T S hy)) _ hw
      rw [h.dBox_s_connX k hw, heatX, this, zero_add]
    have hc : ∀ l k : Fin 2, ∀ w ∈ dbox T S, dBox T S (some (some k)) (dCurv T S A l k) w =
        dBox T S (some (some l))
            (dBox T S (some (some k)) (dBox T S (some (some l)) (connX A k))) w -
          dBox T S (some (some l))
            (dBox T S (some (some k)) (dBox T S (some (some k)) (connX A l))) w := by
      intro l k w hw
      have hf : ContDiffOn ℝ ∞ (fun w => dConn T S A l k w - dConn T S A k l w)
          (dboxClosed T S) := ContDiffOn.sub (hd (ha k) _) (hd (ha l) _)
      unfold dCurv
      unfold dConn at hf ⊢
      rw [dBox_comm hf _ _ hw, dBox_congr (g := fun w =>
          dBox T S (some (some k)) (dBox T S (some (some l)) (connX A k)) w -
            dBox T S (some (some k)) (dBox T S (some (some k)) (connX A l)) w)
        (fun y hy => dBox_sub (hd (ha k) _) (hd (ha l) _) _ hy) _ hw,
        dBox_sub (hd (hd (ha k) _) _) (hd (hd (ha l) _) _) _ hw]
    have hsym : dBox T S (some (some 0))
          (dBox T S (some (some 1)) (dBox T S (some (some 0)) (connX A 1))) z =
        dBox T S (some (some 1))
          (dBox T S (some (some 0)) (dBox T S (some (some 0)) (connX A 1))) z := by
      rw [dBox_comm (hd (ha 1) _) (some (some 0)) (some (some 1)) hz]
    have hsym' : dBox T S (some (some 1))
          (dBox T S (some (some 0)) (dBox T S (some (some 1)) (connX A 0))) z =
        dBox T S (some (some 0))
          (dBox T S (some (some 1)) (dBox T S (some (some 1)) (connX A 0))) z := by
      rw [dBox_comm (hd (ha 0) _) (some (some 1)) (some (some 0)) hz]
    rw [hD, dBox_add (hd (ha 0) _) (hd (ha 1) _) _ hz, e1 0, e1 1, hc 0 0 z hz, hc 1 0 z hz,
      hc 0 1 z hz, hc 1 1 z hz]
    linear_combination hsym + hsym'
  -- the divergence does not depend on the heat-time
  have hconst : ∀ t' ∈ Ioo 0 T, ∀ y : Plane, D (S, (t', y)) = D (0, (t', y)) := by
    intro t' ht' y
    have hmaps : MapsTo (fun r : ℝ => ((r, (t', y)) : DSpace)) (Icc 0 S) (dboxClosed T S) :=
      fun r hr => ⟨hr, Ioo_subset_Icc_self ht', mem_univ y⟩
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r => D (r, (t', y))) (f' := fun _ => (0 : ℝ)) hS.le
      (hDs.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
      (fun r hr => by
        have hz : ((r, (t', y)) : DSpace) ∈ dbox T S := ⟨hr, ht', mem_univ y⟩
        have h1 : HasDerivAt (fun r : ℝ => ((r, (t', y)) : DSpace)) ds r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r (t', y))
        have h2 := (differentiableAt_box hDs hz).hasFDerivAt.comp_hasDerivAt r h1
        refine h2.congr_deriv ?_
        rw [← hD0 _ hz, dBox_eq _ hz]
        rfl)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at key
    exact sub_eq_zero.1 key.symm
  have h0I : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have htime : dBox T S (some none) D (S, (t, x)) = dBox T S (some none) D (0, (t, x)) := by
    refine (hasDerivAt_time hDs hSI ht x).unique ?_
    refine (hasDerivAt_time hDs h0I ht x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using hconst r hr x
  -- the identity `∂^lF_{tl} = ∂_t ∂^lA_l - ΔA_t`, up to the boundary
  set Q : DSpace → ℝ := fun z => dBox T S (some (some 0)) (elecBox T S A 0) z +
    dBox T S (some (some 1)) (elecBox T S A 1) z with hQ
  set R : DSpace → ℝ := fun z => dBox T S (some none) D z -
    (dBox T S (some (some 0)) (dBox T S (some (some 0)) (connT A)) z +
      dBox T S (some (some 1)) (dBox T S (some (some 1)) (connT A)) z) with hR
  have hQR : EqOn Q R (dboxClosed T S) := by
    refine EqOn.of_subset_closure (s := dbox T S) (fun z hz => ?_)
      ((ContDiffOn.add (hd (hE 0) _) (hd (hE 1) _))).continuousOn
      (ContDiffOn.sub (hd hDs _) (ContDiffOn.add (hd (hd hb _) _) (hd (hd hb _) _))).continuousOn
      (dbox_subset_closed T S) ?_
    · have e : ∀ k, dBox T S (some (some k)) (elecBox T S A k) z =
          dBox T S (some none) (dBox T S (some (some k)) (connX A k)) z -
            dBox T S (some (some k)) (dBox T S (some (some k)) (connT A)) z := by
        intro k
        unfold elecBox
        rw [dBox_sub (hd (ha k) _) (hd hb _) _ hz, dBox_comm (ha k) (some (some k)) _ hz]
      simp only [hQ, hR]
      rw [e 0, e 1, hD, dBox_add (hd (ha 0) _) (hd (ha 1) _) _ hz]
      ring
    · unfold dboxClosed dbox slab
      rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]
  have htop : ∀ k : Fin 2,
      dBox T S (some (some k)) (dBox T S (some (some k)) (connT A)) (S, (t, x)) = 0 := by
    intro k
    have h1 : ∀ y : Plane, dBox T S (some (some k)) (connT A) (S, (t, y)) = 0 := by
      intro y
      rw [← fderiv_slice_box hb hSI (Ioo_subset_Icc_self ht)]
      have : (fun y => connT A (S, (t, y))) = fun _ => (0 : ℝ) :=
        funext fun y => hA.temporal t (Ioo_subset_Icc_self ht) y
      rw [this, fderiv_fun_const]
      rfl
    rw [← fderiv_slice_box (hd hb _) hSI
      (Ioo_subset_Icc_self ht)]
    simp only [h1, fderiv_fun_const]
    rfl
  have hz : ∀ s ∈ Icc 0 S, ((s, (t, x)) : DSpace) ∈ dboxClosed T S := fun s hs =>
    ⟨hs, Ioo_subset_Icc_self ht, mem_univ x⟩
  have q0 := hQR (hz 0 h0I)
  have q1 := hQR (hz S hSI)
  simp only [hQ, hR, htop] at q0 q1
  simp only [Fin.sum_univ_two]
  linear_combination q0 - q1 - htime

/-- The spatial derivative of a slice of a function smooth on the closed box. -/
theorem fderiv_slice_dbox {f : DSpace → ℝ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (l : Fin 2) (x : Plane) :
    fderiv ℝ (fun y => f (s, (t, y))) x (e l) = dBox T S (some (some l)) f (s, (t, x)) :=
  fderiv_slice_box hf hs (Ioo_subset_Icc_self ht) x l

end ElecAux

end Magnetic
