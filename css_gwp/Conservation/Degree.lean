module

public import css_gwp.Conservation.Conservation
public import css_gwp.Conservation.Vorticity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.TangentCone.Prod
import css_gwp.Caloric.Energy

/-!
# Conservation of the topological degree (Appendix A, Proposition A.4)

The topological degree is the same at both ends of every path of configurations with bounded
`L²` norms of `𝐃φ`, `F₁₂`, `1 - |φ|²` and finite `L²`-length, in particular along smooth solutions
of the Chern–Simons–Schrödinger equation.

## Main statements

* `degree_conservation` (A.9), `degree_eq_of_length` (the remark after Proposition A.4).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-- The spatial derivative of a time slice is a derivative within `[0, T] × ℝ²`. -/
private theorem fderiv_timeSlice_eq_fderivWithin {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : HPlane → F} (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x v : Plane) :
    fderiv ℝ (fun y => f (t, y)) x v =
      fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x) (0, v) := by
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x))
      (Icc 0 T ×ˢ univ) (t, x) :=
    (hf.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : Plane => ((t, y) : HPlane))
      (ContinuousLinearMap.inr ℝ ℝ Plane) univ x :=
    (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  have h3 := hasFDerivWithinAt_univ.1 (h1.comp x h2 fun y _ => ⟨ht, mem_univ y⟩)
  rw [show (fun y => f (t, y)) = f ∘ fun y : Plane => ((t, y) : HPlane) from rfl, h3.fderiv]
  rfl

/-- The vorticity density `(1 - |φ|²) F₁₂ + 2 Im(conj(𝐃₁φ) 𝐃₂φ)` of the time slices. -/
private noncomputable def sliceVort (A : HConn) (φ : HPlane → ℂ) (z : HPlane) : ℝ :=
  (1 - ‖φ z‖ ^ 2) * curv (sliceA A z.1) (e 0) (e 1) z.2 +
    2 * (conj (covD (sliceA A z.1) (e 0) (fun y => φ (z.1, y)) z.2) *
      covD (sliceA A z.1) (e 1) (fun y => φ (z.1, y)) z.2).im

private theorem continuousOn_sliceVort (hT : 0 < T) (hA : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ))
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T ×ˢ univ)) :
    ContinuousOn (sliceVort A φ) (Icc 0 T ×ˢ univ) := by
  set K : Set HPlane := Icc 0 T ×ˢ univ with hK
  have hu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hAk : ∀ k : Fin 2, ContDiffOn ℝ 1 (fun z => A z (ex k)) K := fun k =>
    hA.clm_apply contDiffOn_const
  have hdA : ∀ (k : Fin 2) (v : HPlane),
      ContinuousOn (fun z => fderivWithin ℝ (fun z => A z (ex k)) K z v) K := fun k v =>
    ((hAk k).continuousOn_fderivWithin hu le_rfl).clm_apply continuousOn_const
  set D : Fin 2 → HPlane → ℂ := fun k z =>
    fderivWithin ℝ φ K z (ex k) - Complex.I * (A z (ex k) : ℂ) * φ z with hD
  have hDc : ∀ k, ContinuousOn (D k) K := fun k =>
    ((hφ.continuousOn_fderivWithin hu le_rfl).clm_apply continuousOn_const).sub
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hAk k).continuousOn)).mul hφ.continuousOn)
  have h : ContinuousOn (fun z => (1 - ‖φ z‖ ^ 2) *
      (fderivWithin ℝ (fun z => A z (ex 1)) K z (ex 0) -
        fderivWithin ℝ (fun z => A z (ex 0)) K z (ex 1)) +
      2 * (conj (D 0 z) * D 1 z).im) K :=
    ((continuousOn_const.sub (hφ.continuousOn.norm.pow 2)).mul
      ((hdA 1 (ex 0)).sub (hdA 0 (ex 1)))).add (continuousOn_const.mul
      (Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn (hDc 0)).mul (hDc 1))))
  refine h.congr fun z hz => ?_
  have hs : ∀ k : Fin 2, (fun y => sliceA A z.1 y (e k)) = fun y => A (z.1, y) (ex k) :=
    fun k => by
      funext y
      rw [sliceA_apply]
      rfl
  have hc : ∀ k : Fin 2, covD (sliceA A z.1) (e k) (fun y => φ (z.1, y)) z.2 = D k z := by
    intro k
    rw [covD_apply, fderiv_timeSlice_eq_fderivWithin hφ hz.1, sliceA_apply]
    rfl
  rw [sliceVort, hc, hc, curv_apply, hs, hs,
    fderiv_timeSlice_eq_fderivWithin (hAk 1) hz.1,
    fderiv_timeSlice_eq_fderivWithin (hAk 0) hz.1]
  rfl

/-- The degree of a configuration which is a slice of `(A, φ)`. -/
private theorem degree_eq_integral_sliceVort {Z : FEConfig} {t : ℝ}
    (hA : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ)) (hφ : ContDiffOn ℝ 1 φ (Icc 0 T ×ˢ univ))
    (ht : t ∈ Icc 0 T) (ha : ∀ k, Z.a k = fun x => A (t, x) (ex k))
    (hs : Z.φ = fun x => φ (t, x)) :
    Integrable (fun x => sliceVort A φ (t, x)) ∧
      Z.degree = (2 * Real.pi)⁻¹ * ∫ x, sliceVort A φ (t, x) := by
  have hae : Z.vort =ᵐ[volume] fun x => sliceVort A φ (t, x) := by
    filter_upwards [FEConfig.ae_eq_F_slice hA ht ha,
      FEConfig.ae_eq_Dφ_slice hφ ht ha hs 0,
      FEConfig.ae_eq_Dφ_slice hφ ht ha hs 1] with x h1 h2 h3
    rw [FEConfig.vort, sliceVort, h1, h2, h3, hs]
  have hi : Integrable Z.vort := by
    have h1 : Integrable fun x => (1 - ‖Z.φ x‖ ^ 2) * Z.F x :=
      Z.memLp_charge.integrable_mul Z.memLp_F
    have h2 : Integrable fun x => conj (Z.Dφ 0 x) * Z.Dφ 1 x :=
      MemLp.integrable_mul (p := 2) (q := 2)
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Z.memLp_Dφ 0)) (Z.memLp_Dφ 1)
    exact h1.add (h2.im.const_mul 2)
  exact ⟨hi.congr hae, by rw [FEConfig.degree, integral_congr_ae hae]⟩

/-- The degree does not change along a path of slices with bounded norms and finite `L²`-length. -/
private theorem degree_eq_of_bounds (hA : ContDiffOn ℝ 2 A (Icc 0 T ×ˢ univ))
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 T ×ˢ univ))
    (hXa : ∀ t ∈ Icc 0 T, ∀ k, (X t).a k = fun x => A (t, x) (ex k))
    (hXφ : ∀ t ∈ Icc 0 T, (X t).φ = fun x => φ (t, x))
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hD : ∀ t ∈ Ioo 0 T, ∀ j, eLpNorm (fun x : Plane => covD A (ex j) φ (t, x)) 2 volume ≤ M)
    (hC : ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2) 2 volume ≤ M)
    (hL : ∫⁻ t in Ioo 0 T, (eLpNorm (fun x : Plane => covD A es φ (t, x)) 2 volume +
      ∑ j, eLpNorm (fun x : Plane => curv A es (ex j) (t, x)) 2 volume) < ⊤) :
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (X t₁).degree = (X t₂).degree := by
  intro t₁ h₁ t₂ h₂
  rcases (h₁.1.trans h₁.2).eq_or_lt with hT | hT
  · have h0 : ∀ t ∈ Icc 0 T, t = 0 := fun t ht => le_antisymm (ht.2.trans hT.ge) ht.1
    rw [h0 t₁ h₁, h0 t₂ h₂]
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have h1A : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ) := hA.of_le one_le_two
  have h1φ : ContDiffOn ℝ 1 φ (Icc 0 T ×ˢ univ) := hφ.of_le one_le_two
  have hAz : ∀ z ∈ slab T, ContDiffAt ℝ 2 A z := fun z hz =>
    (hA.mono hK).contDiffAt (hopen.mem_nhds hz)
  have hφz : ∀ z ∈ slab T, ContDiffAt ℝ 2 φ z := fun z hz =>
    (hφ.mono hK).contDiffAt (hopen.mem_nhds hz)
  have hDs : ∀ v, ContDiffOn ℝ 1 (covD A v φ) (slab T) := fun v z hz =>
    (contDiffAt_covD (m := 2) ((hAz z hz).of_le one_le_two) (hφz z hz) (by norm_num)
      v).contDiffWithinAt
  have hEs : ∀ v w, ContDiffOn ℝ 1 (curv A v w) (slab T) := fun v w z hz =>
    (contDiffAt_curv (m := 2) (hAz z hz) (by norm_num) v w).contDiffWithinAt
  have hcs : ContDiffOn ℝ 1 (fun z => 1 - ‖φ z‖ ^ 2) (slab T) :=
    contDiffOn_const.sub (((hφ.mono hK).of_le one_le_two).norm_sq ℝ)
  have him : ∀ v w, ContDiffOn ℝ 1
      (fun z => (conj (covD A v φ z) * covD A w φ z).im) (slab T) := fun v w =>
    Complex.imCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.contDiff.comp_contDiffOn (hDs v)).mul (hDs w))
  set H : Fin 2 → HPlane → ℝ := fun k z => (1 - ‖φ z‖ ^ 2) * curv A es (ex k) z +
    2 * (conj (covD A es φ z) * covD A (ex k) φ z).im with hH
  have hH1 : ∀ k, ContDiffOn ℝ 1 (H k) (slab T) := fun k =>
    (hcs.mul (hEs _ _)).add (contDiffOn_const.mul (him _ _))
  set g : Fin 2 → HPlane → ℝ := fun j z => ∑ k, eps j k * H k z with hg
  have hg1 : ∀ j, ContDiffOn ℝ 1 (g j) (slab T) := fun j =>
    ContDiffOn.sum fun k _ => contDiffOn_const.mul (hH1 k)
  -- at interior times the density is the vorticity
  have hr : ∀ z ∈ slab T, sliceVort A φ z =
      (1 - ‖φ z‖ ^ 2) * magField A z + 2 * (conj (covD A (ex 0) φ z) * covD A (ex 1) φ z).im := by
    intro z hz
    have hAd : DifferentiableAt ℝ A z := (hAz z hz).differentiableAt two_ne_zero
    have hφd : DifferentiableAt ℝ φ z := (hφz z hz).differentiableAt two_ne_zero
    have hc : ∀ k : Fin 2, covD (sliceA A z.1) (e k) (fun y => φ (z.1, y)) z.2 =
        covD A (ex k) φ z := fun k => (covD_slice (s := z.1) (x := z.2) hφd (e k)).symm
    rw [sliceVort, hc, hc, curv_sliceA_eq_magField hAd]
  have hvort : ∀ z ∈ slab T, sliceVort A φ z = vorticity A ex φ z := by
    intro z hz
    rw [hr z hz, vorticity_eq ((hAz z hz).of_le one_le_two) (hφz z hz) ex]
    rfl
  have hf1 : ContDiffOn ℝ 1 (sliceVort A φ) (slab T) :=
    ((hcs.mul (hEs _ _)).add (contDiffOn_const.mul (him _ _))).congr hr
  have heq : ∀ z ∈ slab T,
      fderiv ℝ (sliceVort A φ) z es = ∑ j, fderiv ℝ (g j) z (ex j) := by
    intro z hz
    have hev : sliceVort A φ =ᶠ[𝓝 z] vorticity A ex φ :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) hvort
    rw [hev.fderiv_eq, vorticity_flux hopen
      (fun z hz => (hAz z hz).contDiffWithinAt) (fun z hz => (hφz z hz).contDiffWithinAt) z hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hHd : ∀ k, DifferentiableAt ℝ (H k) z := fun k =>
      ((hH1 k).contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ)
      fun (k : Fin 2) _ => (hHd k).hasFDerivAt.const_mul (eps j k)
    rw [show g j = fun z => ∑ k, eps j k * H k z from rfl, h2.fderiv]
    simp [Fin.sum_univ_two, hH]
  have hint : ∀ t ∈ Icc 0 T, Integrable (fun x : Plane => sliceVort A φ (t, x)) := fun t ht =>
    (degree_eq_integral_sliceVort h1A h1φ ht (hXa t ht) (hXφ t ht)).1
  set S : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x : Plane => covD A es φ (t, x)) 2 volume +
    ∑ j, eLpNorm (fun x : Plane => curv A es (ex j) (t, x)) 2 volume with hS
  have hflux : ∀ t ∈ Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume ≤
      (M + (M + M) + (M + (M + M))) * S t + (M + (M + M) + (M + (M + M))) * S t := by
    intro t ht
    have hcont : ∀ {F : Type} [NormedAddCommGroup F] {u : HPlane → F}, ContinuousOn u (slab T) →
        Continuous fun x : Plane => u (t, x) := fun hu =>
      hu.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
    have hHb : ∀ k, eLpNorm (fun x : Plane => H k (t, x)) 1 volume ≤ (M + (M + M)) * S t := by
      intro k
      set u : Plane → ℝ := fun x => (1 - ‖φ (t, x)‖ ^ 2) * curv A es (ex k) (t, x) with hu
      set v : Plane → ℝ := fun x =>
        (conj (covD A es φ (t, x)) * covD A (ex k) φ (t, x)).im with hv
      have hsplit : (fun x : Plane => H k (t, x)) = u + (v + v) := by
        funext x
        simp only [hH, hu, hv, Pi.add_apply]
        ring
      have huc : Continuous u := (hcont hcs.continuousOn).mul (hcont (hEs _ _).continuousOn)
      have hvc : Continuous v := hcont (him _ _).continuousOn
      have h3 : eLpNorm u 1 volume ≤ M * S t := by
        refine (eLpNorm_one_le_of_norm_le_mul (f := fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2)
          (g := fun x : Plane => curv A es (ex k) (t, x)) huc.aestronglyMeasurable
          (hcont hcs.continuousOn).aestronglyMeasurable
          (hcont (hEs _ _).continuousOn).aestronglyMeasurable fun x => ?_).trans
          (mul_le_mul' (hC t ht) ?_)
        · rw [hu, norm_mul]
        · exact (Finset.single_le_sum
            (f := fun j => eLpNorm (fun x : Plane => curv A es (ex j) (t, x)) 2 volume)
            (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self
      have h4 : eLpNorm v 1 volume ≤ M * S t := by
        rw [mul_comm]
        refine (eLpNorm_one_le_of_norm_le_mul (f := fun x : Plane => covD A es φ (t, x))
          (g := fun x : Plane => covD A (ex k) φ (t, x)) hvc.aestronglyMeasurable
          (hcont (hDs _).continuousOn).aestronglyMeasurable
          (hcont (hDs _).continuousOn).aestronglyMeasurable fun x => ?_).trans
          (mul_le_mul' le_self_add (hD t ht k))
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
      rw [hsplit, add_mul, add_mul]
      exact (eLpNorm_add_le le_rfl).trans (add_le_add h3
        ((eLpNorm_add_le le_rfl).trans (add_le_add h4 h4)))
    have hgb : ∀ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume ≤
        (M + (M + M) + (M + (M + M))) * S t := by
      intro j
      have hsplit : (fun x : Plane => g j (t, x)) =
          (fun x : Plane => eps j 0 * H 0 (t, x)) + fun x : Plane => eps j 1 * H 1 (t, x) := by
        funext x
        simp [hg, Fin.sum_univ_two]
      have h5 : ∀ k, eLpNorm (fun x : Plane => eps j k * H k (t, x)) 1 volume ≤
          (M + (M + M)) * S t := by
        intro k
        refine le_trans (eLpNorm_mono (continuous_const.mul
          (hcont (hH1 k).continuousOn)).aestronglyMeasurable fun x => ?_) (hHb k)
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        unfold eps
        split_ifs <;> simp
      rw [hsplit, add_mul]
      exact (eLpNorm_add_le le_rfl).trans (add_le_add (h5 0) (h5 1))
    rw [Fin.sum_univ_two]
    exact add_le_add (hgb 0) (hgb 1)
  have hflux' : ∫⁻ t in Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => g j (t, x)) 1 volume < ⊤ := by
    set B : ℝ≥0∞ := M + (M + M) + (M + (M + M)) with hB
    have h3 : M + (M + M) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hM, ENNReal.add_ne_top.2 ⟨hM, hM⟩⟩
    have hBt : B + B ≠ ⊤ := by
      have : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨h3, h3⟩
      exact ENNReal.add_ne_top.2 ⟨this, this⟩
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo (g := fun t => (B + B) * S t)
      fun t ht => (hflux t ht).trans_eq (add_mul _ _ _).symm) ?_
    rw [lintegral_const_mul' _ _ hBt]
    exact ENNReal.mul_lt_top hBt.lt_top hL
  have hcons := integral_slice_eq_of_flux_Icc hT (continuousOn_sliceVort hT h1A h1φ) hf1 hg1 heq
    hint hflux' t₁ h₁ t₂ h₂
  rw [(degree_eq_integral_sliceVort h1A h1φ h₁ (hXa t₁ h₁) (hXφ t₁ h₁)).2,
    (degree_eq_integral_sliceVort h1A h1φ h₂ (hXa t₂ h₂) (hXφ t₂ h₂)).2, hcons]

/-- (A.9). -/
theorem degree_conservation {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}
    (h : IsSmoothSolution lam T A φ X) :
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (X t₁).degree = (X t₂).degree := by
  obtain ⟨M, hM, hb⟩ := h.exists_bounds
  refine degree_eq_of_bounds (h.smooth_A.of_le (WithTop.coe_le_coe.2 le_top))
    (h.smooth_φ.of_le (WithTop.coe_le_coe.2 le_top)) h.slice_a h.slice_φ hM
    (fun t ht => (hb t ht).2.1) (fun t ht => (hb t ht).2.2.2.2) ?_
  have h3 : M + (M + M) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hM, ENNReal.add_ne_top.2 ⟨hM, hM⟩⟩
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo (g := fun _ => M + (M + M))
    fun t ht => add_le_add (hb t ht).1 ?_) ?_
  · rw [Fin.sum_univ_two]
    exact add_le_add ((hb t ht).2.2.2.1 0) ((hb t ht).2.2.2.1 1)
  · rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top h3.lt_top ENNReal.ofReal_lt_top

/-- The remark after Proposition A.4: the degree is the same at both ends of every path of
configurations in `𝔈` with bounded abelian Higgs energy and finite `L²`-length. No equation is
assumed. -/
theorem degree_eq_of_length {lam T : ℝ} (hlam : 0 < lam) {A : HConn} {φ : HPlane → ℂ}
    {X : ℝ → FEConfig} (hA : ContDiffOn ℝ 2 A (Icc 0 T ×ˢ univ))
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 T ×ˢ univ))
    (hXa : ∀ t ∈ Icc 0 T, ∀ k, (X t).a k = fun x => A (t, x) (ex k))
    (hXφ : ∀ t ∈ Icc 0 T, (X t).φ = fun x => φ (t, x))
    (hE : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T, (X t).higgsEnergy lam ≤ M)
    (hL : ∫⁻ t in Ioo 0 T, (eLpNorm (fun x : Plane => covD A es φ (t, x)) 2 volume +
      ∑ j, eLpNorm (fun x : Plane => curv A es (ex j) (t, x)) 2 volume) < ⊤) :
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (X t₁).degree = (X t₂).degree := by
  obtain ⟨E, hE, hEb⟩ := hE
  set c : ℝ≥0∞ := ENNReal.ofReal (lam / 4) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set M : ℝ≥0∞ := E * 2 + E * 2 / c + 1 with hM
  have hE2 : E * 2 ≠ ⊤ := ENNReal.mul_ne_top hE ENNReal.ofNat_ne_top
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨hE2, ENNReal.div_ne_top hE2 hc0⟩, ENNReal.one_ne_top⟩
  have hsq : ∀ {a : ℝ≥0∞}, a ^ 2 ≤ E * 2 + E * 2 / c → a ≤ M := by
    intro a ha
    rcases le_total a 1 with h1 | h1
    · exact h1.trans le_add_self
    · exact (le_self_pow h1 two_ne_zero).trans (ha.trans le_self_add)
  have h2 : ∀ t ∈ Ioo 0 T, ∑ j, eLpNorm ((X t).Dφ j) 2 volume ^ 2 +
      eLpNorm (X t).F 2 volume ^ 2 +
      c * eLpNorm (fun x => 1 - ‖(X t).φ x‖ ^ 2) 2 volume ^ 2 ≤ E * 2 := by
    intro t ht
    have := hEb t ht
    rwa [FEConfig.higgsEnergy, ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top] at this
  have h1A : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ) := hA.of_le one_le_two
  have h1φ : ContDiffOn ℝ 1 φ (Icc 0 T ×ˢ univ) := hφ.of_le one_le_two
  refine degree_eq_of_bounds hA hφ hXa hXφ hMt (fun t ht j => hsq ?_) (fun t ht => hsq ?_) hL
  · have htc := Ioo_subset_Icc_self ht
    have hae : (X t).Dφ j =ᵐ[volume] fun x => covD A (ex j) φ (t, x) := by
      filter_upwards [FEConfig.ae_eq_Dφ_slice h1φ htc (hXa t htc) (hXφ t htc) j] with x hx
      have hz : slab T ∈ 𝓝 ((t, x) : HPlane) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
      have hφd : DifferentiableAt ℝ φ (t, x) :=
        ((h1φ.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt hz).differentiableAt
          one_ne_zero
      rw [hx]
      exact (covD_slice hφd (e j)).symm
    rw [← eLpNorm_congr_ae hae]
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (h2 t ht)
    exact (Finset.single_le_sum (f := fun j => eLpNorm ((X t).Dφ j) 2 volume ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans (le_self_add.trans le_self_add)
  · have htc := Ioo_subset_Icc_self ht
    have heq : (fun x => 1 - ‖(X t).φ x‖ ^ 2) = fun x => 1 - ‖φ (t, x)‖ ^ 2 := by
      rw [hXφ t htc]
    refine le_trans ?_ le_add_self
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← heq]
    exact le_add_self.trans (h2 t ht)

end Magnetic
