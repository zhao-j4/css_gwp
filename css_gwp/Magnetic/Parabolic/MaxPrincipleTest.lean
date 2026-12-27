module

public import css_gwp.Magnetic.Heat.HeatKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The test function of the parabolic maximum principle

`heatTest s x χ θ (t, y) = θ(t) G_{s-t}(x - y) χ(y)`, with `θ ∈ C_c^∞((0, s))` and `χ ∈ C_c^∞(ℝ²)`.
Since `(t, y) ↦ G_{s-t}(x - y)` solves the backward heat equation,

`(-∂_t - Δ) heatTest = -θ' G χ + θ Σ_j (2 (∂_jG)(x - y) ∂_jχ - G ∂_j∂_jχ)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic

open Heat

/-- `θ(t) G_{s-t}(x - y) χ(y)`. -/
@[expose] noncomputable def heatTest (s : ℝ) (x : Plane) (χ : Plane → ℝ) (θ : ℝ → ℝ)
    (z : HPlane) : ℝ :=
  θ z.1 * (heatKernel (s - z.1) (x - z.2) * χ z.2)

/-- The part of `(-∂_t - Δ) heatTest` that involves derivatives of `χ`. -/
@[expose] noncomputable def heatTestErr (s : ℝ) (x : Plane) (χ : Plane → ℝ) (z : HPlane) : ℝ :=
  ∑ j, (2 * dHeatKernel j (s - z.1) (x - z.2) * fderiv ℝ χ z.2 (e j) -
    heatKernel (s - z.1) (x - z.2) * fderiv ℝ (fun y => fderiv ℝ χ y (e j)) z.2 (e j))

variable {s : ℝ} {x : Plane} {χ : Plane → ℝ} {θ : ℝ → ℝ}

/-- `(t, y) ↦ P(∂G)_{s-t}(x - y)`. -/
private noncomputable def bk (s : ℝ) (x : Plane) (P : MvPolynomial (Fin 3) ℝ) (z : HPlane) : ℝ :=
  kern P (s - z.1) (x - z.2)

private lemma exists_hasFDerivAt_bk (P : MvPolynomial (Fin 3) ℝ) {z : HPlane} (hz : z.1 < s) :
    ∃ L : HPlane →L[ℝ] ℝ, HasFDerivAt (bk s x P) L z ∧ L es = -bk s x (kernDt P) z ∧
      ∀ j, L (ex j) = -bk s x (kernDx j P) z := by
  have h1 : HasFDerivAt (fun z : HPlane => ((s - z.1, x - z.2) : ℝ × Plane))
      (-ContinuousLinearMap.id ℝ HPlane) z := by
    have := (hasFDerivAt_id (𝕜 := ℝ) z).const_sub ((s, x) : HPlane)
    exact this
  have h2 := (hasFDerivAt_kern P (q := (s - z.1, x - z.2)) (sub_pos.2 hz)).comp z h1
  refine ⟨_, h2, ?_, fun j => ?_⟩
  · simp [es, bk]
  · simp only [ex, bk]
    fin_cases j <;> simp [e, Fin.sum_univ_two]

private lemma differentiableAt_bk (P : MvPolynomial (Fin 3) ℝ) {z : HPlane} (hz : z.1 < s) :
    DifferentiableAt ℝ (bk s x P) z :=
  let ⟨_, h, _⟩ := exists_hasFDerivAt_bk P hz
  h.differentiableAt

private lemma fderiv_bk_es (P : MvPolynomial (Fin 3) ℝ) {z : HPlane} (hz : z.1 < s) :
    fderiv ℝ (bk s x P) z es = -bk s x (kernDt P) z := by
  obtain ⟨L, h, h1, -⟩ := exists_hasFDerivAt_bk (x := x) P hz
  rw [h.fderiv, h1]

private lemma fderiv_bk_ex (P : MvPolynomial (Fin 3) ℝ) {z : HPlane} (hz : z.1 < s) (j : Fin 2) :
    fderiv ℝ (bk s x P) z (ex j) = -bk s x (kernDx j P) z := by
  obtain ⟨L, h, -, h1⟩ := exists_hasFDerivAt_bk (x := x) P hz
  rw [h.fderiv, h1]

/-- Derivatives of a product `θ(t) k(t, y) ψ(y)`. -/
private lemma fderiv_prod3 {k : HPlane → ℝ} {ψ : Plane → ℝ} {z : HPlane}
    (hθ : DifferentiableAt ℝ θ z.1) (hk : DifferentiableAt ℝ k z)
    (hψ : DifferentiableAt ℝ ψ z.2) :
    DifferentiableAt ℝ (fun z : HPlane => θ z.1 * (k z * ψ z.2)) z ∧
    fderiv ℝ (fun z : HPlane => θ z.1 * (k z * ψ z.2)) z es =
      deriv θ z.1 * (k z * ψ z.2) + θ z.1 * (fderiv ℝ k z es * ψ z.2) ∧
    ∀ j, fderiv ℝ (fun z : HPlane => θ z.1 * (k z * ψ z.2)) z (ex j) =
      θ z.1 * (fderiv ℝ k z (ex j) * ψ z.2 + k z * fderiv ℝ ψ z.2 (e j)) := by
  have h1 : HasFDerivAt (fun z : HPlane => θ z.1)
      ((fderiv ℝ θ z.1).comp (ContinuousLinearMap.fst ℝ ℝ Plane)) z :=
    hθ.hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : HPlane => ψ z.2)
      ((fderiv ℝ ψ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) z :=
    hψ.hasFDerivAt.comp z hasFDerivAt_snd
  have h3 := h1.mul (hk.hasFDerivAt.mul h2)
  refine ⟨h3.differentiableAt, ?_, fun j => ?_⟩
  · rw [show (fun z : HPlane => θ z.1 * (k z * ψ z.2)) =
      (fun z : HPlane => θ z.1) * (k * fun z => ψ z.2) from rfl, h3.fderiv]
    simp [es]
    ring
  · rw [show (fun z : HPlane => θ z.1 * (k z * ψ z.2)) =
      (fun z : HPlane => θ z.1) * (k * fun z => ψ z.2) from rfl, h3.fderiv]
    simp [ex]
    ring

private lemma heatTest_eq : heatTest s x χ θ = fun z => θ z.1 * (bk s x 1 z * χ z.2) := by
  funext z; simp [heatTest, bk, kern_one]

theorem tsupport_heatTest_subset (s : ℝ) (x : Plane) (χ : Plane → ℝ) (θ : ℝ → ℝ) :
    tsupport (heatTest s x χ θ) ⊆ tsupport θ ×ˢ tsupport χ := by
  refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport θ).prod (isClosed_tsupport χ))
  have h : θ z.1 ≠ 0 ∧ χ z.2 ≠ 0 := by
    constructor <;> intro h0 <;> exact hz (by simp [heatTest, h0])
  exact ⟨subset_tsupport θ h.1, subset_tsupport χ h.2⟩

theorem hasCompactSupport_heatTest (hθ : HasCompactSupport θ) (hχ : HasCompactSupport χ) :
    HasCompactSupport (heatTest s x χ θ) :=
  (hθ.isCompact.prod hχ.isCompact).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_heatTest_subset s x χ θ)

/-- `heatTest` is smooth when `θ` is supported in `(-∞, s)`. -/
theorem contDiff_heatTest (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Iio s) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (heatTest s x χ θ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport (heatTest s x χ θ)
  · have hz1 : z.1 < s := hs (tsupport_heatTest_subset s x χ θ hz).1
    have hq : ((s - z.1, x - z.2) : ℝ × Plane) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) :=
      ⟨sub_pos.2 hz1, mem_univ _⟩
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Plane => heatKernel q.1 q.2) (s - z.1, x - z.2) :=
      contDiffOn_heatKernel.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq)
    have h2 : ContDiffAt ℝ ∞ (fun z : HPlane => ((s - z.1, x - z.2) : ℝ × Plane)) z :=
      ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun z : HPlane => heatKernel (s - z.1) (x - z.2)) z :=
      ContDiffAt.comp (g := fun q : ℝ × Plane => heatKernel q.1 q.2) z h1 h2
    have h4 : ContDiffAt ℝ ∞ (fun z : HPlane => χ z.2) z := (hχ.comp contDiff_snd).contDiffAt
    have h5 : ContDiffAt ℝ ∞ (fun z : HPlane => θ z.1) z := (hθ.comp contDiff_fst).contDiffAt
    exact h5.mul (h3.mul h4)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz)

/-- `(-∂_t - Δ)(θ G χ) = -θ' G χ + θ Σ_j (2 ∂_jG ∂_jχ - G ∂_j∂_jχ)`. -/
theorem backwardHeat_heatTest (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Iio s)
    (hχ : ContDiff ℝ ∞ χ) (z : HPlane) :
    -fderiv ℝ (heatTest s x χ θ) z es - lap ex (heatTest s x χ θ) z =
      -deriv θ z.1 * (heatKernel (s - z.1) (x - z.2) * χ z.2) +
        θ z.1 * heatTestErr s x χ z := by
  have hχ2 : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.1 hχ 2
  have hχd : Differentiable ℝ χ := hχ2.differentiable two_ne_zero
  have hχd' : ∀ j, Differentiable ℝ fun y => fderiv ℝ χ y (e j) := fun j =>
    ((hχ2.fderiv_right one_add_one_eq_two.le).clm_apply contDiff_const).differentiable one_ne_zero
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  rw [heatTest_eq]
  by_cases hz : z.1 < s
  · have hE : ∀ j, fderiv ℝ (fun y => fderiv ℝ
        (fun z : HPlane => θ z.1 * (bk s x 1 z * χ z.2)) y (ex j)) z (ex j) =
        θ z.1 * (bk s x (kernDx j (kernDx j 1)) z * χ z.2
          - 2 * bk s x (kernDx j 1) z * fderiv ℝ χ z.2 (e j)
          + bk s x 1 z * fderiv ℝ (fun y => fderiv ℝ χ y (e j)) z.2 (e j)) := by
      intro j
      have h1 : (fun y => fderiv ℝ (fun z : HPlane => θ z.1 * (bk s x 1 z * χ z.2)) y (ex j))
          =ᶠ[𝓝 z] (fun y : HPlane => θ y.1 * ((-bk s x (kernDx j 1) y) * χ y.2)) +
            fun y : HPlane => θ y.1 * (bk s x 1 y * fderiv ℝ χ y.2 (e j)) := by
        filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
          (show z ∈ Prod.fst ⁻¹' Iio s from hz)] with y hy
        rw [(fderiv_prod3 (hθd _) (differentiableAt_bk 1 hy) (hχd _)).2.2 j, fderiv_bk_ex 1 hy,
          Pi.add_apply]
        ring
      have hd1 := fderiv_prod3 (z := z) (hθd _) (differentiableAt_bk (x := x) (kernDx j 1) hz).neg
        (hχd _)
      have hd2 := fderiv_prod3 (z := z) (hθd _) (differentiableAt_bk (x := x) 1 hz) (hχd' j _)
      rw [h1.fderiv_eq]
      have h3 := fderiv_add (𝕜 := ℝ) (x := z)
        (f := fun y : HPlane => θ y.1 * ((-bk s x (kernDx j 1) y) * χ y.2))
        (g := fun y : HPlane => θ y.1 * (bk s x 1 y * fderiv ℝ χ y.2 (e j))) hd1.1 hd2.1
      rw [h3, add_apply, show (fun y : HPlane => θ y.1 * ((-bk s x (kernDx j 1) y) * χ y.2)) =
        fun y : HPlane => θ y.1 * ((-bk s x (kernDx j 1)) y * χ y.2) from rfl, hd1.2.2 j, hd2.2.2 j,
        fderiv_neg, neg_apply, fderiv_bk_ex _ hz, fderiv_bk_ex _ hz, Pi.neg_apply]
      ring
    have hT : bk s x (kernDt 1) z = ∑ j, bk s x (kernDx j (kernDx j 1)) z := by
      simp only [bk, kern, kernDt_one, map_sum, Finset.sum_mul]
    rw [(fderiv_prod3 (hθd _) (differentiableAt_bk 1 hz) (hχd _)).2.1, fderiv_bk_es 1 hz, hT, lap]
    simp only [hE, heatTestErr, Fin.sum_univ_two, ← kern_kernDx_one, ← kern_one]
    simp only [bk]
    ring
  · have h0 : z.1 ∉ tsupport θ := fun h => hz (hs h)
    have h1 : (fun z : HPlane => θ z.1 * (bk s x 1 z * χ z.2)) =ᶠ[𝓝 z] fun _ => 0 := by
      have := ((continuous_fst (X := ℝ) (Y := Plane)).tendsto z).eventually
        (notMem_tsupport_iff_eventuallyEq.1 h0)
      filter_upwards [this] with y hy
      simp [hy]
    have h2 : ∀ j, (fun y => fderiv ℝ (fun z : HPlane => θ z.1 * (bk s x 1 z * χ z.2)) y (ex j))
        =ᶠ[𝓝 z] fun _ => 0 := fun j => by
      filter_upwards [h1.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]; simp
    have h3 : θ z.1 = 0 := image_eq_zero_of_notMem_tsupport h0
    have h4 : deriv θ z.1 = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.1 h0).deriv_eq]; simp
    simp [lap, h1.fderiv_eq, (h2 _).fderiv_eq, h3, h4]

end Magnetic
