module

public import css_gwp.Magnetic.HelmholtzTransport.Basic
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The adjoint heat operator and the Yang–Mills heat flow

Identities for `(-∂_s - Δ)` on test functions: it commutes with derivatives and translations, the
magnetic field is orthogonal to its range, and `∫ ℙ^df A_x Δθ` only sees the magnetic field.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Pointwise

namespace Magnetic.HelmholtzTransport

/-! ### The adjoint heat operator on test functions -/

/-- `(-∂_s - Δ) ψ`. -/
@[expose] noncomputable def adjHeat (ψ : HPlane → ℝ) (z : HPlane) : ℝ :=
  -fderiv ℝ ψ z es - lap ex ψ z

section Test

variable {ψ : HPlane → ℝ}

lemma contDiff_dir (hψ : ContDiff ℝ ∞ ψ) (v : HPlane) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z v) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dir_comm (hψ : ContDiff ℝ ∞ ψ) (z v w : HPlane) :
    fderiv ℝ (fun y => fderiv ℝ ψ y v) z w = fderiv ℝ (fun y => fderiv ℝ ψ y w) z v :=
  fderiv_apply_comm (hψ.contDiffAt.of_le (by norm_cast)) w v

lemma contDiff_adjHeat (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (adjHeat ψ) := by
  unfold adjHeat lap
  exact (contDiff_dir hψ es).neg.sub
    (ContDiff.sum fun j _ => contDiff_dir (contDiff_dir hψ (ex j)) (ex j))

lemma adjHeat_eq_zero {z : HPlane} (hz : z ∉ tsupport ψ) : adjHeat ψ z = 0 := by
  have h1 : fderiv ℝ ψ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have h2 : ∀ j : Fin 2, fderiv ℝ (fun y => fderiv ℝ ψ y (ex j)) z = 0 := fun j =>
    fderiv_of_notMem_tsupport ℝ fun h => hz (tsupport_fderiv_apply_subset ℝ (ex j) h)
  simp [adjHeat, lap, h1, h2]

lemma tsupport_adjHeat_subset : tsupport (adjHeat ψ) ⊆ tsupport ψ :=
  closure_minimal (fun _ hz => by_contra fun h => hz (adjHeat_eq_zero h)) (isClosed_tsupport ψ)

/-- `∂_v` commutes with `-∂_s - Δ` on test functions. -/
lemma fderiv_adjHeat (hψ : ContDiff ℝ ∞ ψ) (v z : HPlane) :
    fderiv ℝ (adjHeat ψ) z v = adjHeat (fun y => fderiv ℝ ψ y v) z := by
  have hd : ∀ {f : HPlane → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f z := fun hf =>
    (hf.differentiable (by simp)).differentiableAt
  have h2 : ∀ j : Fin 2,
      fderiv ℝ (fun y => fderiv ℝ (fun a => fderiv ℝ ψ a (ex j)) y (ex j)) z v
      = fderiv ℝ (fun y => fderiv ℝ (fun a => fderiv ℝ ψ a v) y (ex j)) z (ex j) := by
    intro j
    rw [dir_comm (contDiff_dir hψ (ex j)) z (ex j) v]
    have : (fun y => fderiv ℝ (fun a => fderiv ℝ ψ a (ex j)) y v)
        = fun y => fderiv ℝ (fun a => fderiv ℝ ψ a v) y (ex j) :=
      funext fun y => dir_comm hψ y (ex j) v
    rw [this]
  have e1 : adjHeat ψ = fun y => -fderiv ℝ ψ y es
      - (fderiv ℝ (fun a => fderiv ℝ ψ a (ex 0)) y (ex 0)
        + fderiv ℝ (fun a => fderiv ℝ ψ a (ex 1)) y (ex 1)) := by
    funext y; simp [adjHeat, lap, Fin.sum_univ_two]
  have d0 := hd (contDiff_dir (contDiff_dir hψ (ex 0)) (ex 0))
  have d1 := hd (contDiff_dir (contDiff_dir hψ (ex 1)) (ex 1))
  rw [e1, fderiv_fun_sub (hd (contDiff_dir hψ es)).fun_neg (d0.fun_add d1), fderiv_fun_neg,
    fderiv_fun_add d0 d1]
  simp only [sub_apply, neg_apply, add_apply, h2, dir_comm hψ z es v]
  simp [adjHeat, lap, Fin.sum_univ_two]

lemma adjHeat_comp_add (ψ : HPlane → ℝ) (c z : HPlane) :
    adjHeat (fun y => ψ (y + c)) z = adjHeat ψ (z + c) := by
  have h1 : ∀ (f : HPlane → ℝ) (v : HPlane),
      (fun y => fderiv ℝ (fun a => f (a + c)) y v) = fun y => fderiv ℝ f (y + c) v :=
    fun f v => funext fun y => congrArg (fun L : HPlane →L[ℝ] ℝ => L v)
      (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := y) c)
  unfold adjHeat lap
  congr 1
  · exact congrArg Neg.neg (congrFun (h1 ψ es) z)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 ψ (ex j)]
    exact congrFun (h1 (fun a => fderiv ℝ ψ a (ex j)) (ex j)) z

end Test

/-- `∫∫ F₁₂ (-∂_s - Δ) η = 0` for every test function `η` on the slab. -/
lemma integral_magField_adjHeat {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {η : HPlane → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hS : tsupport η ⊆ slab S) : ∫ z, magField A z * adjHeat η z = 0 := by
  set F := magField A with hFdef
  have hF : ContDiffOn ℝ ∞ F (slab S) :=
    contDiffOn_curv (isOpen_slab S) hA.smooth (ex 0) (ex 1)
  have hFd : ∀ v : HPlane, ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z v) (slab S) := fun v =>
    (hF.fderiv_of_isOpen (isOpen_slab S) (m := ∞) (by simp)).clm_apply contDiffOn_const
  have ibp : ∀ (G : HPlane → ℝ), ContDiffOn ℝ ∞ G (slab S) → ∀ (θ : HPlane → ℝ),
      ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ slab S → ∀ v : HPlane,
      ∫ z, fderiv ℝ θ z v * G z = -∫ z, θ z * fderiv ℝ G z v := by
    intro G hG θ hθ hθc hθS v
    have h := hasWeakDeriv_of_contDiffOn (isOpen_slab S)
      (hG.of_le (by simp)) v
    simpa only [smul_eq_mul] using h.2.2 θ hθ hθc hθS
  have hint : ∀ (G : HPlane → ℝ), ContDiffOn ℝ ∞ G (slab S) → ∀ (θ : HPlane → ℝ),
      ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ slab S →
      Integrable (fun z => θ z * G z) := by
    intro G hG θ hθ hθc hθS
    have h := integrable_smul_of_tsupport_subset (Ω := slab S)
      (hG.continuousOn.locallyIntegrableOn (measurableSet_slab S)) hθ.continuous hθc hθS
    simpa only [smul_eq_mul] using h
  have hdc : ∀ (θ : HPlane → ℝ), HasCompactSupport θ → ∀ v : HPlane,
      HasCompactSupport (fun z => fderiv ℝ θ z v) := fun θ hθ v => hθ.fderiv_apply ℝ v
  have hds : ∀ (θ : HPlane → ℝ), tsupport θ ⊆ slab S → ∀ v : HPlane,
      tsupport (fun z => fderiv ℝ θ z v) ⊆ slab S := fun θ hθ v =>
    (tsupport_fderiv_apply_subset ℝ v).trans hθ
  -- first order term
  have h1 : ∫ z, fderiv ℝ η z es * F z = -∫ z, η z * fderiv ℝ F z es := ibp F hF η hη hc hS es
  -- second order terms
  have h2 : ∀ j : Fin 2, ∫ z, fderiv ℝ (fun y => fderiv ℝ η y (ex j)) z (ex j) * F z
      = ∫ z, η z * fderiv ℝ (fun y => fderiv ℝ F y (ex j)) z (ex j) := by
    intro j
    rw [ibp F hF _ (contDiff_dir hη _) (hdc η hc _) (hds η hS _),
      ibp _ (hFd (ex j)) η hη hc hS, neg_neg]
  have i1 : Integrable (fun z => fderiv ℝ η z es * F z) :=
    hint F hF _ (contDiff_dir hη _) (hdc η hc _) (hds η hS _)
  have i2 : ∀ j : Fin 2,
      Integrable (fun z => fderiv ℝ (fun y => fderiv ℝ η y (ex j)) z (ex j) * F z) := fun j =>
    hint F hF _ (contDiff_dir (contDiff_dir hη _) _) (hdc _ (hdc η hc _) _)
      (hds _ (hds η hS _) _)
  have j1 : Integrable (fun z => η z * fderiv ℝ F z es) := hint _ (hFd es) η hη hc hS
  have j2 : ∀ j : Fin 2,
      Integrable (fun z => η z * fderiv ℝ (fun y => fderiv ℝ F y (ex j)) z (ex j)) := by
    intro j
    refine hint _ ?_ η hη hc hS
    exact ((hFd (ex j)).fderiv_of_isOpen (isOpen_slab S) (m := ∞) (by simp)).clm_apply
      contDiffOn_const
  have e1 : (fun z => F z * adjHeat η z) = fun z => -(fderiv ℝ η z es * F z)
      - (fderiv ℝ (fun y => fderiv ℝ η y (ex 0)) z (ex 0) * F z
        + fderiv ℝ (fun y => fderiv ℝ η y (ex 1)) z (ex 1) * F z) := by
    funext z; simp only [adjHeat, lap, Fin.sum_univ_two]; ring
  have e2 : (fun z => η z * fderiv ℝ F z es
      - (η z * fderiv ℝ (fun y => fderiv ℝ F y (ex 0)) z (ex 0)
        + η z * fderiv ℝ (fun y => fderiv ℝ F y (ex 1)) z (ex 1))) = fun _ => 0 := by
    funext z
    by_cases hz : z ∈ slab S
    · have h := magField_heat hA hz
      rw [← hFdef] at h
      simp only [lap, Fin.sum_univ_two] at h
      rw [← mul_add, ← mul_sub, h, mul_zero]
    · have : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hS h)
      simp [this]
  have k := congrArg (fun f : HPlane → ℝ => ∫ z, f z) e2
  simp only [integral_zero] at k
  have j12 : Integrable (fun z => η z * fderiv ℝ (fun y => fderiv ℝ F y (ex 0)) z (ex 0)
      + η z * fderiv ℝ (fun y => fderiv ℝ F y (ex 1)) z (ex 1)) := (j2 0).add (j2 1)
  have i12 : Integrable (fun z => fderiv ℝ (fun y => fderiv ℝ η y (ex 0)) z (ex 0) * F z
      + fderiv ℝ (fun y => fderiv ℝ η y (ex 1)) z (ex 1) * F z) := (i2 0).add (i2 1)
  have i1n : Integrable (fun z => -(fderiv ℝ η z es * F z)) := i1.neg
  rw [integral_sub j1 j12, integral_add (j2 0) (j2 1)] at k
  rw [e1, integral_sub i1n i12, integral_neg, integral_add (i2 0) (i2 1), h1, h2, h2, neg_neg]
  exact k

/-! ### The divergence-free part against `Δ (-∂_s - Δ) χ` -/

/-- At a fixed heat time, `∫ B_j Δθ` only sees the magnetic field. -/
lemma integral_df_lap {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    (hs : s ∈ Ioo 0 S) {p : ℝ≥0∞} (hp1 : 1 ≤ p) {B C : Fin 2 → Plane → ℝ}
    (hH : IsHelmholtz p (fun j x => A (s, x) (ex j)) B C) {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (j : Fin 2) :
    ∫ y, B j y * lap e θ y
      = ![∫ y, magField A (s, y) * fderiv ℝ θ y (e 1),
          -∫ y, magField A (s, y) * fderiv ℝ θ y (e 0)] j := by
  have hBl : ∀ k, LocallyIntegrable (B k) volume := fun k => (hH.memLp_df k).locallyIntegrable hp1
  have hCl : ∀ k, LocallyIntegrable (C k) volume := fun k => (hH.memLp_cf k).locallyIntegrable hp1
  set a : Fin 2 → Plane → ℝ := fun k y => A (s, y) (ex k) with ha
  have hac : ∀ k, ContDiff ℝ ∞ (a k) := fun k =>
    contDiff_slice_of_slab hs (contDiffOn_comp_A hA (ex k))
  have hF : ∀ y, magField A (s, y)
      = fderiv ℝ (a 1) y (e 0) - fderiv ℝ (a 0) y (e 1) := by
    intro y
    have hd : ∀ k : Fin 2, DifferentiableAt ℝ (fun z => A z (ex k)) (s, y) := fun k =>
      ((contDiffOn_comp_A hA (ex k)).contDiffAt
        ((isOpen_slab S).mem_nhds (mem_slab_mk hs y))).differentiableAt (by simp)
    rw [magField, curv, ← slice_fderiv (hd 1) 0, ← slice_fderiv (hd 0) 1]
  have h0 := contDiff_dirD hθ (e 0)
  have h1 := contDiff_dirD hθ (e 1)
  have c0 : HasCompactSupport (fun y => fderiv ℝ θ y (e 0)) := hc.fderiv_apply ℝ (e 0)
  have c1 : HasCompactSupport (fun y => fderiv ℝ θ y (e 1)) := hc.fderiv_apply ℝ (e 1)
  have i00 := fun k => integrable_dirD_mul h0 c0 (hBl k) (e 0)
  have i01 := fun k => integrable_dirD_mul h0 c0 (hBl k) (e 1)
  have i11 := fun k => integrable_dirD_mul h1 c1 (hBl k) (e 1)
  have hsym : ∀ x, fderiv ℝ (fun y => fderiv ℝ θ y (e 1)) x (e 0)
      = fderiv ℝ (fun y => fderiv ℝ θ y (e 0)) x (e 1) := fun x => dirD_comm hθ x _ _
  have hlap : ∀ y, B j y * lap e θ y
      = fderiv ℝ (fun y => fderiv ℝ θ y (e 0)) y (e 0) * B j y
        + fderiv ℝ (fun y => fderiv ℝ θ y (e 1)) y (e 1) * B j y := by
    intro y
    simp only [lap, Fin.sum_univ_two]
    ring
  -- the curl of `B` is the magnetic field
  have curlB : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ y, fderiv ℝ η y (e 1) * B 0 y) - (∫ y, fderiv ℝ η y (e 0) * B 1 y)
        = ∫ y, magField A (s, y) * η y := by
    intro η hη hηc
    have iB := fun k l => integrable_dirD_mul hη hηc (hBl k) (e l)
    have iC := fun k l => integrable_dirD_mul hη hηc (hCl k) (e l)
    have ia := fun k l => integrable_dirD_mul hη hηc ((hac k).continuous.locallyIntegrable) (e l)
    have ib : ∀ k l : Fin 2, Integrable (fun y => η y * fderiv ℝ (a k) y (e l)) := fun k l =>
      (hη.continuous.mul (contDiff_dirD (hac k) (e l)).continuous).integrable_of_hasCompactSupport
        hηc.mul_right
    have e0 : ∫ y, fderiv ℝ η y (e 1) * B 0 y
        = (∫ y, fderiv ℝ η y (e 1) * a 0 y) - ∫ y, fderiv ℝ η y (e 1) * C 0 y := by
      rw [← integral_sub (ia 0 1) (iC 0 1)]
      refine integral_congr_ae ?_
      filter_upwards [hH.add 0] with y hy
      simp only [ha] at hy ⊢
      rw [hy]; ring
    have e1 : ∫ y, fderiv ℝ η y (e 0) * B 1 y
        = (∫ y, fderiv ℝ η y (e 0) * a 1 y) - ∫ y, fderiv ℝ η y (e 0) * C 1 y := by
      rw [← integral_sub (ia 1 0) (iC 1 0)]
      refine integral_congr_ae ?_
      filter_upwards [hH.add 1] with y hy
      simp only [ha] at hy ⊢
      rw [hy]; ring
    have hcurl := hH.curl_free η hη hηc
    rw [integral_sub (iC 1 0) (iC 0 1)] at hcurl
    have e2 : ∫ y, magField A (s, y) * η y
        = (∫ y, η y * fderiv ℝ (a 1) y (e 0)) - ∫ y, η y * fderiv ℝ (a 0) y (e 1) := by
      rw [← integral_sub (ib 1 0) (ib 0 1)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hF]; ring
    rw [e0, e1, e2, integral_fderiv_mul_eq hη hηc (hac 0), integral_fderiv_mul_eq hη hηc (hac 1)]
    linear_combination hcurl
  simp only [hlap]
  rw [integral_add (i00 j) (i11 j)]
  fin_cases j
  · have d := hH.div_free _ h0 c0
    have cu := curlB _ h1 c1
    simp only [hsym] at cu
    rw [integral_add (i00 0) (i01 1)] at d
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linarith
  · have d := hH.div_free _ h1 c1
    have cu := curlB _ h0 c0
    simp only [hsym] at d
    rw [integral_add (by simpa only [hsym] using i01 0) (i11 1)] at d
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith

end Magnetic.HelmholtzTransport
