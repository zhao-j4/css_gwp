module

public import css_gwp.Paradifferential.Existence.Conn
public import css_gwp.Picard.Path
public import css_gwp.Conservation.Defs
import css_gwp.Paradifferential.HeatBox
import css_gwp.Paradifferential.HeatParam
import css_gwp.Paradifferential.SolutionFields
import css_gwp.Picard.ExistsIterate.Basic

/-!
# The fields of Proposition 5.2

Given a smooth solution `(B, ψ)` of (CSS), the potentials `A_μ = B_μ + w_μ` solve the heat equation
with data `B_μ`, and `φ = ψ + u`, where `u` solves the covariant heat equation with zero data
(`DPExistence.exists_fields`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace DPExistence
end DPExistence

open DPExistence

/-! ### The fields -/

variable {T S : ℝ}

/-- A real coefficient times a complex one, as complex valued functions in `CbBox`. -/
private lemma cbBox_ofReal_mul {f : DSpace → ℝ} (hf : CbBox T S f) (c : ℂ) :
    CbBox T S fun p => c * (f p : ℂ) :=
  hf.clm ((ContinuousLinearMap.mul ℝ ℂ c).comp Complex.ofRealCLM)

/-- A bounded real coefficient times a function of `HinfBox`. -/
theorem DPExistence.hinfBox_ofReal_mul (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ} {g : DSpace → ℂ}
    (hf : CbBox T S f) (hg : HinfBox T S g) : HinfBox T S fun p => (f p : ℂ) * g p :=
  (CbBox.bilin_hinf (ContinuousLinearMap.lsmul ℝ ℝ) hT hS hf hg).congr
    fun p _ => by simp [Complex.real_smul]

private lemma hinfBox_mul_ofReal (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℂ} {g : DSpace → ℝ}
    (hf : CbBox T S f) (hg : HinfBox T S g) : HinfBox T S fun p => (g p : ℂ) * f p :=
  (CbBox.bilin_hinf (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip hT hS hf hg).congr
    fun p _ => by simp [Complex.real_smul]

/-- `HinfBox` is stable under multiplication by complex constants. -/
theorem DPExistence.hinfBox_const_mul {f : DSpace → ℂ} (hf : HinfBox T S f) (c : ℂ) :
    HinfBox T S fun p => c * f p :=
  hf.clm (ContinuousLinearMap.mul ℝ ℂ c)

private lemma cbBox_cmul (hT : 0 < T) (hS : 0 < S) {f g : DSpace → ℂ} (hf : CbBox T S f)
    (hg : CbBox T S g) : CbBox T S fun p => f p * g p :=
  CbBox.bilin (ContinuousLinearMap.mul ℝ ℂ) hT hS hf hg

/-- The spatial Laplacian of a path, computed on the time slices. -/
private lemma hinfPath_sliceLap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hT : 0 < T) {f : HPlane → F} (hf : ∀ j, HinfPath T (sderiv j f)) :
    HinfPath T fun z => sderiv 0 (sderiv 0 f) z + sderiv 1 (sderiv 1 f) z :=
  ((hf 0).sderiv hT 0).add ((hf 1).sderiv hT 1)

/-- A solution of `∂_s w = Δ (w + B)`, `w(0) = 0`, for `B` independent of `s`. -/
private lemma exists_potential (hT : 0 < T) (hS : 0 < S) {B : HPlane → ℝ}
    (hB : ContDiffOn ℝ ∞ B (Icc 0 T ×ˢ univ)) (hdB : ∀ j, HinfPath T (sderiv j B)) :
    ∃ w : DSpace → ℝ, HinfBox T S w ∧ (∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), w (0, y) = 0) ∧
      ∀ z ∈ dbox T S, fderiv ℝ (fun p => B p.2 + w p) z ds =
        lap dx (fun p => B p.2 + w p) z := by
  have hf := (hinfPath_sliceLap hT hdB).box S
  obtain ⟨w, hw, hw0, heq⟩ := exists_heat_box_real hT hS hf
  refine ⟨w, hw, hw0, fun z hz => ?_⟩
  have hBs : ContDiffOn ℝ ∞ (fun p : DSpace => B p.2) (dboxClosed T S) :=
    hB.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hsum : ContDiffOn ℝ ∞ (fun p => B p.2 + w p) (dboxClosed T S) := hBs.add hw.1
  have h1 := differentiableAt_of_dbox hBs hz
  have h2 := differentiableAt_of_dbox hw.1 hz
  have h0 : fderiv ℝ (fun p : DSpace => B p.2) z ds = 0 := by
    have hz2 : DifferentiableAt ℝ B z.2 :=
      (hB.contDiffAt (mem_of_superset ((isOpen_slab_path T).mem_nhds ⟨hz.2.1, mem_univ _⟩)
        (slab_subset_closed T))).differentiableAt (by simp)
    have h := hz2.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := HPlane) (p := z))
    change fderiv ℝ (B ∘ Prod.snd) z ds = 0
    rw [h.fderiv]
    change fderiv ℝ B z.2 0 = 0
    exact map_zero _
  have hsm : ∀ l : Fin 2, ContDiff ℝ ∞ (fun y : Plane => B (z.2.1, y)) := fun _ =>
    contDiff_slice_closed hB (Ioo_subset_Icc_self hz.2.1)
  have hlap : lap dx (fun p => B p.2 + w p) z =
      (sderiv 0 (sderiv 0 B) z.2 + sderiv 1 (sderiv 1 B) z.2) + lap dx w z := by
    rw [lap_dx_eq hT hS hsum hz, lap_dx_eq hT hS hw.1 hz]
    have hsplit : ∀ l : Fin 2, spaceD l (spaceD l fun p => B p.2 + w p) z =
        sderiv l (sderiv l B) z.2 + spaceD l (spaceD l w) z := by
      intro l
      have ht : z.2.1 ∈ Icc 0 T := Ioo_subset_Icc_self hz.2.1
      have hs : z.1 ∈ Icc 0 S := Ioo_subset_Icc_self hz.1
      have hb := hsm l
      have hws := contDiff_boxSlice hw.1 hs ht
      have e1 : (fun y : Plane => spaceD l (fun p => B p.2 + w p) (z.1, (z.2.1, y))) =
          fun y => fderiv ℝ (fun y => B (z.2.1, y)) y (e l) +
            fderiv ℝ (fun y => w (z.1, (z.2.1, y))) y (e l) := by
        funext y
        change fderiv ℝ (fun y => B (z.2.1, y) + w (z.1, (z.2.1, y))) y (e l) = _
        rw [fderiv_fun_add (hb.differentiable (by simp) y) (hws.differentiable (by simp) y),
          _root_.add_apply]
      have d1 : Differentiable ℝ fun y => fderiv ℝ (fun y => B (z.2.1, y)) y (e l) :=
        ((hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
      have d2 : Differentiable ℝ fun y => fderiv ℝ (fun y => w (z.1, (z.2.1, y))) y (e l) :=
        ((hws.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
          (by simp)
      change fderiv ℝ (fun y => spaceD l (fun p => B p.2 + w p) (z.1, (z.2.1, y))) z.2.2 (e l) = _
      rw [e1, fderiv_fun_add (d1 _) (d2 _), _root_.add_apply]
      rfl
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hsplit, hsplit]
    ring
  rw [hlap, fderiv_fun_add h1 h2, _root_.add_apply, h0, zero_add, heq z hz, add_comm]

/-- The data of the construction: the connection and the scalar field on the box. -/
structure DPExistence.Fields (T S : ℝ) (B : HConn) (ψ : HPlane → ℂ) where
  /-- `A_t`. -/
  at' : DSpace → ℝ
  /-- `A_1`, `A_2`. -/
  a : Fin 2 → DSpace → ℝ
  /-- `φ`. -/
  φ : DSpace → ℂ
  at_cb : ContDiffOn ℝ ∞ at' (dboxClosed T S)
  a_cb : ∀ k, CbBox T S (a k)
  φ_smooth : ContDiffOn ℝ ∞ φ (dboxClosed T S)
  at_zero : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), at' (0, y) = B y es
  a_zero : ∀ k, ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), a k (0, y) = B y (ex k)
  φ_zero : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), φ (0, y) = ψ y
  at_heat : ∀ z ∈ dbox T S, fderiv ℝ at' z ds = lap dx at' z
  a_heat : ∀ k, ∀ z ∈ dbox T S, fderiv ℝ (a k) z ds = lap dx (a k) z
  φ_heat : ∀ z ∈ dbox T S, fderiv ℝ φ z ds = (∑ l, spaceD l (spaceD l φ) z) -
    2 * Complex.I * (∑ l, (a l z : ℂ) * spaceD l φ z) - (∑ l, (a l z : ℂ) ^ 2) * φ z
  at_hinf : HinfBox T S at'
  da_hinf : ∀ l k, HinfBox T S (spaceD l (a k))
  a_four : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ k, MemLp (fun x : Plane => a k (s, (t, x))) 4 volume
  D_hinf : ∀ l, HinfBox T S fun p => spaceD l φ p - Complex.I * (a l p : ℂ) * φ p
  charge_hinf : HinfBox T S fun p => (1 - ‖φ p‖ ^ 2) / 2

/-- The connection and the scalar field of Proposition 5.2, with the properties used to verify
Definition 5.1. -/
theorem DPExistence.exists_fields {lam : ℝ} (hT : 0 < T) (hS : 0 < S) {B : HConn} {ψ : HPlane → ℂ}
    {Y : ℝ → FEConfig} (h : IsSmoothSolution lam T B ψ Y) : 
    Nonempty (DPExistence.Fields T S B ψ) := by
  obtain ⟨hBx, hψ, hBt, hdB, hDψ, hch⟩ := h.fields_of_solution hT
  have hBsm : ∀ v : HPlane, ContDiffOn ℝ ∞ (fun z => B z v) (Icc 0 T ×ˢ univ) := fun v =>
    h.smooth_A.clm_apply contDiffOn_const
  obtain ⟨wt, hwt, hwt0, hat⟩ := exists_potential hT hS (hBsm es) fun j => hBt.sderiv hT j
  have hex : ∀ k : Fin 2, ∃ w : DSpace → ℝ, HinfBox T S w ∧
      (∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), w (0, y) = 0) ∧
      ∀ z ∈ dbox T S, fderiv ℝ (fun p => B p.2 (ex k) + w p) z ds =
        lap dx (fun p => B p.2 (ex k) + w p) z := fun k =>
    exists_potential hT hS (hBsm (ex k)) fun j => hdB j k
  choose w hw hw0 hax using hex
  -- the potential
  set a : Fin 2 → DSpace → ℝ := fun k p => B p.2 (ex k) + w k p with ha
  have hacb : ∀ k, CbBox T S (a k) := fun k => ((hBx k).box S).add ((hw k).cb hT hS)
  -- space derivatives of the potential
  have hsplit : ∀ l k, EqOn (spaceD l (a k))
      (fun p => sderiv l (fun z => B z (ex k)) p.2 + spaceD l (w k) p) (dboxClosed T S) := by
    rintro l k ⟨s, t, x⟩ ⟨hs, ht, -⟩
    have h1 : DifferentiableAt ℝ (fun y : Plane => B (t, y) (ex k)) x :=
      (contDiff_slice_closed (hBsm (ex k)) ht).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : Plane => w k (s, (t, y))) x :=
      (contDiff_boxSlice (hw k).1 hs ht).differentiable (by simp) x
    change fderiv ℝ (fun y => B (t, y) (ex k) + w k (s, (t, y))) x (e l) = _
    rw [fderiv_fun_add h1 h2]
    rfl
  have hda : ∀ l k, HinfBox T S (spaceD l (a k)) := fun l k =>
    (((hdB l k).box S).add ((hw k).spaceD hT hS l)).congr (hsplit l k)
  -- the coefficients and the source of the scalar equation
  set b : Fin 2 → DSpace → ℂ := fun k p => -(2 * Complex.I) * (a k p : ℂ) with hb
  set c : DSpace → ℂ := fun p => -(∑ l, (a l p : ℂ) ^ 2) with hc
  have hbcb : ∀ k, CbBox T S (b k) := fun k => cbBox_ofReal_mul (hacb k) _
  have hccb : CbBox T S c := by
    have h1 : ∀ l : Fin 2, CbBox T S fun p => (a l p : ℂ) ^ 2 := fun l =>
      (cbBox_cmul hT hS (cbBox_ofReal_mul (hacb l) 1) (cbBox_ofReal_mul (hacb l) 1)).congr
        fun p _ => by simp [sq]
    refine (((h1 0).add (h1 1)).clm (-ContinuousLinearMap.id ℝ ℂ)).congr fun p _ => ?_
    simp [hc, Fin.sum_univ_two]
  set f : DSpace → ℂ := fun p => (sderiv 0 (sderiv 0 ψ) p.2 + sderiv 1 (sderiv 1 ψ) p.2) -
    2 * Complex.I * (∑ l, (a l p : ℂ) * sderiv l ψ p.2) - (∑ l, (a l p : ℂ) ^ 2) * ψ p.2 with hfdef
  -- `𝐃_{B,l} ψ` and its derivative
  set D : Fin 2 → HPlane → ℂ := fun l z => covD (sliceA B z.1) (e l) (sl ψ z.1) z.2 with hDdef
  have hDeq : ∀ l z, D l z = sderiv l ψ z - Complex.I * (B z (ex l) : ℂ) * ψ z := by
    intro l z
    have h1 : sliceA B z.1 z.2 (e l) = B z (ex l) := rfl
    simp only [hDdef, covD, h1]
    rfl
  have hψbox : CbBox T S fun p => ψ p.2 := hψ.box S
  have hDbox : ∀ l, HinfBox T S fun p => D l p.2 := fun l => (hDψ l).box S
  have hBbox : ∀ l, CbBox T S fun p => B p.2 (ex l) := fun l => (hBx l).box S
  have hwcb : ∀ l, CbBox T S (w l) := fun l => (hw l).cb hT hS
  have hf : HinfBox T S f := by
    have hD2 : ∀ l, HinfBox T S fun p => sderiv l (D l) p.2 -
        Complex.I * ((B p.2 (ex l) : ℂ) * D l p.2) := fun l =>
      (((hDψ l).sderiv hT l).box S).sub
        (hinfBox_const_mul (hinfBox_ofReal_mul hT hS (hBbox l) (hDbox l)) _)
    have hdivψ : ∀ l, HinfBox T S fun p =>
        ((sderiv l (fun z => B z (ex l)) p.2 : ℝ) : ℂ) * ψ p.2 := fun l =>
      hinfBox_mul_ofReal hT hS hψbox ((hdB l l).box S)
    have hwD : ∀ l, HinfBox T S fun p => (w l p : ℂ) * D l p.2 := fun l =>
      hinfBox_ofReal_mul hT hS (hwcb l) (hDbox l)
    have hww : ∀ l, HinfBox T S fun p => (w l p : ℂ) * ((w l p : ℂ) * ψ p.2) := fun l =>
      hinfBox_ofReal_mul hT hS (hwcb l) (hinfBox_mul_ofReal hT hS hψbox (hw l))
    have hsum : ∀ l, HinfBox T S fun p => (sderiv l (D l) p.2 -
        Complex.I * ((B p.2 (ex l) : ℂ) * D l p.2)) +
        Complex.I * (((sderiv l (fun z => B z (ex l)) p.2 : ℝ) : ℂ) * ψ p.2) -
        2 * Complex.I * ((w l p : ℂ) * D l p.2) - (w l p : ℂ) * ((w l p : ℂ) * ψ p.2) :=
      fun l => (((hD2 l).add (hinfBox_const_mul (hdivψ l) _)).sub
        (hinfBox_const_mul (hwD l) _)).sub (hww l)
    refine ((hsum 0).add (hsum 1)).congr ?_
    rintro ⟨s, t, x⟩ ⟨_, ht, -⟩
    have hψs : ContDiff ℝ ∞ fun y : Plane => ψ (t, y) := contDiff_slice_closed h.smooth_φ ht
    have key : ∀ l : Fin 2, sderiv l (D l) (t, x) = sderiv l (sderiv l ψ) (t, x) -
        Complex.I * (((sderiv l (fun z => B z (ex l)) (t, x) : ℝ) : ℂ) * ψ (t, x) +
          (B (t, x) (ex l) : ℂ) * sderiv l ψ (t, x)) := by
      intro l
      have h1 : HasFDerivAt (fun y : Plane => sderiv l ψ (t, y))
          (fderiv ℝ (fun y : Plane => sderiv l ψ (t, y)) x) x :=
        ((((hψs.fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const).differentiable (by simp)) x).hasFDerivAt
      have h2 := (((contDiff_slice_closed (hBsm (ex l)) ht).differentiable
        (by simp)) x).hasFDerivAt
      have h3 := ((hψs.differentiable (by simp)) x).hasFDerivAt
      have h4 := h1.sub
        (((Complex.ofRealCLM.hasFDerivAt.comp x h2).const_mul Complex.I).mul h3)
      have e1 : (fun y : Plane => D l (t, y)) = fun y =>
          sderiv l ψ (t, y) - Complex.I * (B (t, y) (ex l) : ℂ) * ψ (t, y) :=
        funext fun y => hDeq l (t, y)
      change fderiv ℝ (fun y : Plane => D l (t, y)) x (e l) = _
      rw [e1]
      erw [h4.fderiv]
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      change sderiv l (sderiv l ψ) (t, x) -
        (Complex.I * (B (t, x) (ex l) : ℂ) * sderiv l ψ (t, x) +
          ψ (t, x) * (Complex.I * ((sderiv l (fun z => B z (ex l)) (t, x) : ℝ) : ℂ))) = _
      ring
    simp only [hfdef, ha, Fin.sum_univ_two, key, hDeq, Complex.ofReal_add]
    linear_combination (-(((B (t, x) (ex 0) : ℂ) ^ 2 + (B (t, x) (ex 1) : ℂ) ^ 2) * ψ (t, x)) -
      2 * ((w 0 (s, (t, x)) : ℂ) * (B (t, x) (ex 0) : ℂ) +
        (w 1 (s, (t, x)) : ℂ) * (B (t, x) (ex 1) : ℂ)) * ψ (t, x)) * Complex.I_sq
  obtain ⟨u, hu, hu0, hueq⟩ := exists_heat_param hT hS hbcb hccb hf
  set φ : DSpace → ℂ := fun p => ψ p.2 + u p with hφ
  have hφsm : ContDiffOn ℝ ∞ φ (dboxClosed T S) := hψbox.1.add hu.1
  have hdφ : ∀ l, EqOn (spaceD l φ) (fun p => sderiv l ψ p.2 + spaceD l u p)
      (dboxClosed T S) := by
    rintro l ⟨s, t, x⟩ ⟨hs, ht, -⟩
    have h1 : DifferentiableAt ℝ (fun y : Plane => ψ (t, y)) x :=
      (contDiff_slice_closed h.smooth_φ ht).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : Plane => u (s, (t, y))) x :=
      (contDiff_boxSlice hu.1 hs ht).differentiable (by simp) x
    change fderiv ℝ (fun y => ψ (t, y) + u (s, (t, y))) x (e l) = _
    rw [fderiv_fun_add h1 h2]
    rfl
  refine ⟨{
    at' := fun p => B p.2 es + wt p
    a := a
    φ := φ
    at_cb := (hBt.box S).1.add hwt.1
    a_cb := hacb
    φ_smooth := hφsm
    at_zero := fun y hy => by rw [hwt0 y hy, add_zero]
    a_zero := fun k y hy => by simp only [ha, hw0 k y hy, add_zero]
    φ_zero := fun y hy => by simp only [hφ, hu0 y hy, add_zero]
    at_heat := hat
    a_heat := hax
    φ_heat := ?_
    at_hinf := (hBt.box S).add hwt
    da_hinf := hda
    a_four := ?_
    D_hinf := ?_
    charge_hinf := ?_ }⟩
  · intro z hz
    have hψt : z.2.1 ∈ Icc 0 T := Ioo_subset_Icc_self hz.2.1
    have hzc := dbox_subset_closed T S hz
    have h1 := differentiableAt_of_dbox hψbox.1 hz
    have h2 := differentiableAt_of_dbox hu.1 hz
    have h0 : fderiv ℝ (fun p : DSpace => ψ p.2) z ds = 0 := by
      have hz2 : DifferentiableAt ℝ ψ z.2 :=
        (h.smooth_φ.contDiffAt (mem_of_superset
          ((isOpen_slab_path T).mem_nhds ⟨hz.2.1, mem_univ _⟩)
          (slab_subset_closed T))).differentiableAt (by simp)
      have h := hz2.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := HPlane) (p := z))
      change fderiv ℝ (ψ ∘ Prod.snd) z ds = 0
      rw [h.fderiv]
      change fderiv ℝ ψ z.2 0 = 0
      exact map_zero _
    have hds : fderiv ℝ φ z ds = fderiv ℝ u z ds := by
      rw [hφ, fderiv_fun_add h1 h2, _root_.add_apply, h0, zero_add]
    have hux : ∀ l, fderiv ℝ u z (dx l) = spaceD l u z := fun l =>
      (spaceD_eq_fderiv h2 l).symm
    have hlap : ∀ l, spaceD l (spaceD l φ) z =
        sderiv l (sderiv l ψ) z.2 + spaceD l (spaceD l u) z := by
      intro l
      have hs : z.1 ∈ Icc 0 S := Ioo_subset_Icc_self hz.1
      have hψs : ContDiff ℝ ∞ fun y : Plane => ψ (z.2.1, y) :=
        contDiff_slice_closed h.smooth_φ hψt
      have hus := contDiff_boxSlice hu.1 hs hψt
      have e1 : (fun y : Plane => spaceD l φ (z.1, (z.2.1, y))) =
          fun y => sderiv l ψ (z.2.1, y) + spaceD l u (z.1, (z.2.1, y)) :=
        funext fun y => hdφ l ⟨hs, hψt, mem_univ y⟩
      have d1 : Differentiable ℝ fun y : Plane => sderiv l ψ (z.2.1, y) :=
        ((hψs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
      have d2 : Differentiable ℝ fun y : Plane => spaceD l u (z.1, (z.2.1, y)) :=
        ((hus.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
      change fderiv ℝ (fun y : Plane => spaceD l φ (z.1, (z.2.1, y))) z.2.2 (e l) = _
      rw [e1, fderiv_fun_add (d1 _) (d2 _), _root_.add_apply]
      rfl
    rw [hds, hueq z hz, lap_dx_eq hT hS hu.1 hz]
    simp only [hux, hlap, hdφ _ hzc, hfdef, hb, hc, Fin.sum_univ_two]
    rw [show φ z = ψ z.2 + u z from rfl]
    ring
  · intro s hs t ht k
    have h1 : MemLp (fun x : Plane => B (t, x) (ex k)) 4 volume := by
      rw [← h.slice_a t ht k]
      exact (Y t).memLp_a k
    have h2 : Hinf fun x : Plane => w k (s, (t, x)) :=
      ⟨(((hw k).slice hT hS).1 s hs t ht).1, (((hw k).slice hT hS).1 s hs t ht).2⟩
    exact h1.add (Hinf.memLp_four h2)
  · intro l
    have h1 : HinfBox T S fun p => D l p.2 - Complex.I * ((w l p : ℂ) * ψ p.2) +
        spaceD l u p - Complex.I * ((a l p : ℂ) * u p) :=
      (((hDbox l).sub (hinfBox_const_mul (hinfBox_mul_ofReal hT hS hψbox (hw l)) _)).add
        (hu.spaceD hT hS l)).sub
        (hinfBox_const_mul (hinfBox_ofReal_mul hT hS (hacb l) hu) _)
    refine h1.congr fun p hp => ?_
    rw [hdφ l hp]
    simp only [hDeq, hφ, ha, Complex.ofReal_add]
    ring
  · have h1 : HinfBox T S fun p => chargeField ψ p.2 - innerSL ℝ (ψ p.2) (u p) -
        (1 / 2 : ℝ) * innerSL ℝ (u p) (u p) :=
      ((hch.box S).sub (CbBox.bilin_hinf (innerSL ℝ) hT hS hψbox hu)).sub
        ((CbBox.bilin_hinf (innerSL ℝ) hT hS (hu.cb hT hS) hu).clm
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
    refine h1.congr fun p _ => ?_
    simp only [hφ, chargeField, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      norm_add_sq_real]
    ring

end Magnetic
