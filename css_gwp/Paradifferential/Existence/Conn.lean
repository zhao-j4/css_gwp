module

public import css_gwp.Paradifferential.Existence.Calc

/-!
# The connection in DeTurck gauge

`deturckConn` is the connection with `A_s = ∂^ℓ A_ℓ`. If `∂_s A_μ = Δ A_μ` for `μ = t, 1, 2` then it
satisfies (dP-A), and the covariant heat operator has no term in `div A_x`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### The connection in DeTurck gauge -/

/-- The connection on heat-time × time × space with `A_t = a_t`, `A_k = a_k` and, in DeTurck gauge,
`A_s = ∂^ℓ A_ℓ`. -/
@[expose] noncomputable def deturckConn (at' : DSpace → ℝ) (a : Fin 2 → DSpace → ℝ) : DConn :=
  fun p =>
  (∑ l, spaceD l (a l) p) • ContinuousLinearMap.fst ℝ ℝ HPlane +
    at' p • (ContinuousLinearMap.fst ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ HPlane) +
    ∑ k, a k p • (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ HPlane))

section Conn

variable {at' : DSpace → ℝ} {a : Fin 2 → DSpace → ℝ} {T S : ℝ}

/-- `A_s = ∂^ℓ A_ℓ`. -/
theorem deturckConn_ds (p : DSpace) : deturckConn at' a p ds = ∑ l, spaceD l (a l) p := by
  simp [deturckConn, ds, Fin.sum_univ_two]

/-- The time component of `deturckConn`. -/
theorem deturckConn_dt (p : DSpace) : deturckConn at' a p dt = at' p := by
  simp [deturckConn, dt, es, Fin.sum_univ_two]

/-- The space components of `deturckConn`. -/
theorem deturckConn_dx (p : DSpace) (k : Fin 2) : deturckConn at' a p (dx k) = a k p := by
  fin_cases k <;> simp [deturckConn, dx, ex, e, Fin.sum_univ_two]

/-- The space part of the connection at heat-time `s` and time `t`. -/
theorem sliceA_deturckConn (s t : ℝ) :
    sliceA ((deturckConn at' a).atS s) t = conn fun k x => a k (s, (t, x)) := by
  funext x
  ext v
  simp [sliceA, DConn.atS, deturckConn, conn, Fin.sum_univ_two]

/-- The connection is smooth on the closed box if its components are. -/
theorem contDiffOn_deturckConn (hT : 0 < T) (hS : 0 < S)
    (ht : ContDiffOn ℝ ∞ at' (dboxClosed T S)) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (dboxClosed T S)) :
    ContDiffOn ℝ ∞ (deturckConn at' a) (dboxClosed T S) := by
  refine (((ContDiffOn.sum fun l _ => contDiffOn_spaceD hT hS (ha l) l).smul
    contDiffOn_const).add (ht.smul contDiffOn_const)).add ?_
  exact ContDiffOn.sum fun k _ => (ha k).smul contDiffOn_const

/-- In DeTurck gauge the equation `∂_s A_μ = Δ A_μ` is (dP-A), `F_{sμ} = ∂^ℓ F_{ℓμ}`. -/
theorem deturckConn_gauge (hT : 0 < T) (hS : 0 < S)
    (ht : ContDiffOn ℝ ∞ at' (dboxClosed T S)) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (dboxClosed T S))
    {z : DSpace} (hz : z ∈ dbox T S)
    (hheat_t : fderiv ℝ at' z ds = lap dx at' z)
    (hheat : ∀ k, fderiv ℝ (a k) z ds = lap dx (a k) z) (μ : Option (Fin 2)) :
    curv (deturckConn at' a) ds (dtx μ) z =
      ∑ l, fderiv ℝ (curv (deturckConn at' a) (dx l) (dtx μ)) z (dx l) := by
  set A := deturckConn at' a with hA
  set m : DSpace → ℝ := fun y => A y (dtx μ) with hm
  have hms : ContDiffOn ℝ ∞ m (dboxClosed T S) :=
    (contDiffOn_deturckConn hT hS ht ha).clm_apply contDiffOn_const
  have hheatm : fderiv ℝ m z ds = lap dx m z := by
    cases μ with
    | none =>
      have he : m = at' := funext fun y => deturckConn_dt y
      rw [he]
      exact hheat_t
    | some k =>
      have he : m = a k := funext fun y => deturckConn_dx y k
      rw [he]
      exact hheat k
  have hz' : dboxClosed T S ∈ 𝓝 z :=
    mem_of_superset ((isOpen_dbox T S).mem_nhds hz) (dbox_subset_closed T S)
  have hm2 : ContDiffAt ℝ ∞ m z := hms.contDiffAt hz'
  have hd1 : ∀ v : DSpace, DifferentiableAt ℝ (fun w => fderiv ℝ m w v) z := fun v =>
    ((hm2.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hal : ∀ l : Fin 2, ContDiffAt ℝ ∞ (a l) z := fun l => (ha l).contDiffAt hz'
  have hd2 : ∀ (l : Fin 2) (v : DSpace), DifferentiableAt ℝ (fun w => fderiv ℝ (a l) w v) z :=
    fun l v => (((hal l).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hsymm : ∀ {f : DSpace → ℝ}, ContDiffAt ℝ ∞ f z → ∀ v w : DSpace,
      fderiv ℝ (fun y => fderiv ℝ f y v) z w = fderiv ℝ (fun y => fderiv ℝ f y w) z v := by
    intro f hf v w
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h2 : IsSymmSndFDerivAt ℝ f z :=
      hf.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [fderiv_clm_apply h1 (differentiableAt_const _),
      fderiv_clm_apply h1 (differentiableAt_const _)]
    simpa using h2 w v
  -- the heat-time component near `z`
  have hAs : (fun y => A y ds) =ᶠ[𝓝 z] fun y => ∑ l, fderiv ℝ (a l) y (dx l) := by
    filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
    rw [hA, deturckConn_ds]
    exact Finset.sum_congr rfl fun l _ =>
      spaceD_eq_fderiv (differentiableAt_of_dbox (ha l) hw) l
  have hdAs : fderiv ℝ (fun y => A y ds) z (dtx μ) =
      ∑ l, fderiv ℝ (fun w => fderiv ℝ (a l) w (dtx μ)) z (dx l) := by
    rw [hAs.fderiv_eq, fderiv_fun_sum fun l _ => hd2 l (dx l), sum_apply]
    exact Finset.sum_congr rfl fun l _ => hsymm (hal l) _ _
  have hrhs : ∀ l : Fin 2, fderiv ℝ (curv A (dx l) (dtx μ)) z (dx l) =
      fderiv ℝ (fun w => fderiv ℝ m w (dx l)) z (dx l) -
        fderiv ℝ (fun w => fderiv ℝ (a l) w (dtx μ)) z (dx l) := by
    intro l
    have he : curv A (dx l) (dtx μ) =
        fun w => fderiv ℝ m w (dx l) - fderiv ℝ (a l) w (dtx μ) := by
      funext w
      have h1 : (fun y => A y (dx l)) = a l := funext fun y => deturckConn_dx y l
      rw [curv, h1]
    rw [he, fderiv_fun_sub (hd1 _) (hd2 l _), _root_.sub_apply]
  rw [curv, hdAs, Finset.sum_congr rfl fun l _ => hrhs l, Finset.sum_sub_distrib,
    show fderiv ℝ (fun y => A y (dtx μ)) z ds = lap dx m z from hheatm]
  rfl

/-- In DeTurck gauge the covariant heat operator is
`∂_s - Δ + 2i A^ℓ ∂_ℓ + |A_x|²`, without zeroth order term in `div A`. -/
theorem deturckConn_scalar (hT : 0 < T) (hS : 0 < S)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (dboxClosed T S)) {φ : DSpace → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (dboxClosed T S)) {z : DSpace} (hz : z ∈ dbox T S) :
    covD (deturckConn at' a) ds φ z - covLap (deturckConn at' a) dx φ z =
      fderiv ℝ φ z ds - (∑ l, spaceD l (spaceD l φ) z) +
        2 * Complex.I * (∑ l, (a l z : ℂ) * spaceD l φ z) + (∑ l, (a l z : ℂ) ^ 2) * φ z := by
  set A := deturckConn at' a with hA
  have hz' : dboxClosed T S ∈ 𝓝 z :=
    mem_of_superset ((isOpen_dbox T S).mem_nhds hz) (dbox_subset_closed T S)
  have key : ∀ l : Fin 2, covD A (dx l) (covD A (dx l) φ) z =
      spaceD l (spaceD l φ) z - Complex.I * ((spaceD l (a l) z : ℝ) : ℂ) * φ z -
        2 * Complex.I * ((a l z : ℂ) * spaceD l φ z) - (a l z : ℂ) ^ 2 * φ z := by
    intro l
    have he : covD A (dx l) φ =
        fun w => fderiv ℝ φ w (dx l) - Complex.I * (a l w : ℂ) * φ w := by
      funext w
      rw [covD, hA, deturckConn_dx]
    have h1 : DifferentiableAt ℝ (fun w => fderiv ℝ φ w (dx l)) z :=
      (((hφ.contDiffAt hz').fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).differentiableAt (by simp)
    have h2 := (differentiableAt_of_dbox (ha l) hz).hasFDerivAt
    have h3 := (differentiableAt_of_dbox hφ hz).hasFDerivAt
    have h4 := h1.hasFDerivAt.sub
      (((Complex.ofRealCLM.hasFDerivAt.comp z h2).const_mul Complex.I).mul h3)
    have h5 : fderiv ℝ (covD A (dx l) φ) z (dx l) =
        spaceD l (spaceD l φ) z - (Complex.I * (a l z : ℂ) * spaceD l φ z +
          Complex.I * ((spaceD l (a l) z : ℝ) : ℂ) * φ z) := by
      rw [he]
      erw [h4.fderiv]
      simp only [_root_.sub_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      rw [fderiv_dx_dx hT hS hφ hz, ← spaceD_eq_fderiv (differentiableAt_of_dbox (ha l) hz),
        ← spaceD_eq_fderiv (differentiableAt_of_dbox hφ hz)]
      ring
    have h7 : covD A (dx l) φ z = spaceD l φ z - Complex.I * (a l z : ℂ) * φ z := by
      rw [he, spaceD_eq_fderiv (differentiableAt_of_dbox hφ hz)]
    rw [covD, h5, h7, hA, deturckConn_dx]
    linear_combination ((a l z : ℂ) ^ 2 * φ z) * Complex.I_sq
  rw [covD, hA, deturckConn_ds, ← hA, covLap, Finset.sum_congr rfl fun l _ => key l]
  simp only [Fin.sum_univ_two, Complex.ofReal_add]
  ring

end Conn

end Magnetic
