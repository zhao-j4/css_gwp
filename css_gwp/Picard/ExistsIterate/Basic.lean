module

public import css_gwp.Picard.Path
public import css_gwp.Picard.Algebra
public import css_gwp.Picard.Fields.Calc
public import css_gwp.Conservation.Transport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Calculus for the existence of the iterates

Auxiliary facts for Proposition C.6: operations in `C_b^∞`, the commutation of the time derivative
with the spatial derivatives up to the boundary, the expansion of the magnetic Laplacian, and the
transport of the charge density for a magnetic Schrödinger equation with any real potential.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {T : ℝ}

/-! ### The class `C_b^∞` -/

section Cb

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- `C_b^∞` is stable under continuous linear maps. -/
theorem CbPath.clm_comp {f : HPlane → F} (hf : CbPath T f) (L : F →L[ℝ] G) :
    CbPath T fun z => L (f z) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 J
  refine ⟨‖L‖ * M, fun z hz => ?_⟩
  rw [iterD_clm_eqOn (isOpen_slab_path T) (hf.1.mono (slab_subset_closed T)) L J hz]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))

/-- The product of a bounded smooth complex function and a path is a path. -/
theorem HinfPath.cb_mul {f g : HPlane → ℂ} (hf : CbPath T f) (hg : HinfPath T g) :
    HinfPath T fun z => f z * g z :=
  CbPath.bilin_hinf (ContinuousLinearMap.mul ℝ ℂ) hf hg

end Cb

/-! ### Functions in `H^∞` -/

/-- A function in `H^∞(ℝ²)` belongs to `L⁴`. -/
theorem Hinf.memLp_four {g : Plane → ℝ} (hg : Hinf g) : MemLp g 4 volume := by
  have hp : HinfPath 1 fun z : HPlane => g z.2 := hinfPath_space hg
  obtain ⟨M, hM⟩ := HinfPath.exists_norm_le one_pos hp
  have h2 : MemLp g 2 volume := by simpa using hg.2 []
  have hm : AEStronglyMeasurable g volume := hg.1.continuous.aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1 ?_
  have h4 : (4 : ℝ≥0∞).toReal = (4 : ℕ) := by norm_num
  simp only [h4, Real.rpow_natCast]
  refine ((h2.integrable_norm_pow two_ne_zero).const_mul (M ^ 2)).mono'
    (hm.norm.pow 4) (Eventually.of_forall fun x => ?_)
  have hx : ‖g x‖ ≤ M := hM (0, x) ⟨⟨le_rfl, zero_le_one⟩, mem_univ x⟩
  rw [Real.norm_of_nonneg (by positivity), show ‖g x‖ ^ 4 = ‖g x‖ ^ 2 * ‖g x‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity)

/-! ### Time derivatives and spatial derivatives -/

section Comm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function which is smooth on the closed slab is smooth on the open slab. -/
theorem contDiffOn_slab_of_closed {f : HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) : ContDiffOn ℝ ∞ f (slab T) :=
  hf.mono (slab_subset_closed T)

/-- The derivative in `t` along a line `x = const`, at a point of the open slab. -/
theorem hasDerivAt_time_of_closed {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    {z : HPlane} (hz : z ∈ slab T) :
    HasDerivAt (fun s => f (s, z.2)) (fderiv ℝ f z es) z.1 := by
  have h1 : HasFDerivAt f (fderiv ℝ f z) (z.1, z.2) :=
    (differentiableAt_of_isOpen (isOpen_slab_path T)
      (contDiffOn_slab_of_closed hf) hz).hasFDerivAt
  exact h1.comp_hasDerivAt z.1
    (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))

/-- `∂_t ∂_j f = ∂_j g` if `∂_t f = g` on the open slab. -/
theorem hasDerivAt_sderiv {f g : HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ)) (h : ∀ z ∈ slab T, fderiv ℝ f z es = g z)
    (j : Fin 2) {z : HPlane} (hz : z ∈ slab T) :
    HasDerivAt (fun s => sderiv j f (s, z.2)) (sderiv j g z) z.1 := by
  have hO := isOpen_slab_path T
  have hf' := contDiffOn_slab_of_closed hf
  have hD : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (ex j)) (slab T) :=
    contDiffOn_fderiv_apply hO hf' (ex j)
  have h1 : HasDerivAt (fun s => fderiv ℝ f (s, z.2) (ex j))
      (fderiv ℝ (fun y => fderiv ℝ f y (ex j)) z es) z.1 := by
    have h2 : HasFDerivAt (fun y => fderiv ℝ f y (ex j))
        (fderiv ℝ (fun y => fderiv ℝ f y (ex j)) z) (z.1, z.2) :=
      (differentiableAt_of_isOpen hO hD hz).hasFDerivAt
    exact h2.comp_hasDerivAt z.1
      (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))
  have h3 : fderiv ℝ (fun y => fderiv ℝ f y (ex j)) z es = sderiv j g z := by
    rw [fderiv_comm_of_isOpen hO hf' hz es (ex j), sderiv_eq hg j z hz]
    have he : (fun y => fderiv ℝ f y es) =ᶠ[𝓝 z] g := by
      filter_upwards [hO.mem_nhds hz] with y hy using h y hy
    rw [he.fderiv_eq]
  rw [h3] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1.1 hz.1.2] with s hs
  exact sderiv_eq hf j (s, z.2) ⟨hs, mem_univ _⟩

/-- A function on `[0, T]` which is continuous and has derivative zero inside is constant. -/
theorem eq_of_hasDerivAt_zero_Ioo {g : ℝ → F} (hc : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g 0 t) {t : ℝ} (ht : t ∈ Icc 0 T) : g t = g 0 := by
  have hsub : Ioo (0 : ℝ) T ⊆ Ioo 0 T := Subset.rfl
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
  have hT : 0 < T := h0.trans_le ht.2
  have key : ∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, g a = g b := by
    intro a ha b hb
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 T).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ha hb
  have hm : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have he : EqOn g (fun _ => g (T / 2)) (Ioo 0 T) := fun s hs => key s hs _ hm
  have hcl : EqOn g (fun _ => g (T / 2)) (Icc 0 T) :=
    he.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hT.ne).ge
  rw [hcl ht, hcl (left_mem_Icc.2 hT.le)]

/-- The lines `x = const` in the closed slab. -/
theorem continuousOn_time {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (x : Plane) : ContinuousOn (fun s => f (s, x)) (Icc 0 T) :=
  hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hs => ⟨hs, mem_univ x⟩

/-- Spatial derivatives of a sum, up to the boundary. -/
theorem sderiv_add_apply {f g : HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ)) (j : Fin 2) {z : HPlane}
    (hz : z ∈ Icc 0 T ×ˢ (univ : Set Plane)) :
    sderiv j (fun y => f y + g y) z = sderiv j f z + sderiv j g z := by
  have h1 := (contDiff_slice_closed hf hz.1).differentiable (by simp) z.2
  have h2 := (contDiff_slice_closed hg hz.1).differentiable (by simp) z.2
  unfold sderiv
  rw [fderiv_fun_add h1 h2, add_apply]

end Comm

/-! ### The magnetic Laplacian -/

/-- `𝐃^j 𝐃_j ψ = Δψ - i (div a) ψ - 2i a^j ∂_j ψ - |a|² ψ`. -/
theorem covLap_spConn_eq {a : Pot} {ψ : HPlane → ℂ} {Ω : Set HPlane} (hΩ : IsOpen Ω)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {z : HPlane} (hz : z ∈ Ω) :
    covLap (spConn a) ex ψ z = lap ex ψ z -
      ∑ j, (Complex.I * (fderiv ℝ (a j) z (ex j) : ℂ) * ψ z +
        2 * Complex.I * (a j z : ℂ) * fderiv ℝ ψ z (ex j) + (a j z : ℂ) ^ 2 * ψ z) := by
  unfold covLap lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : covD (spConn a) (ex j) ψ =
      fun y => fderiv ℝ ψ y (ex j) - Complex.I * (a j y : ℂ) * ψ y := by
    funext y
    rw [covD, spConn_ex]
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y (ex j)) z :=
    differentiableAt_of_isOpen hΩ (contDiffOn_fderiv_apply hΩ hψ (ex j)) hz
  have h2 : HasFDerivAt (fun y => (a j y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (a j) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      (differentiableAt_of_isOpen hΩ (ha j) hz).hasFDerivAt
  have h3 := (differentiableAt_of_isOpen hΩ hψ hz).hasFDerivAt
  have h4 := h1.hasFDerivAt.sub ((h2.const_mul Complex.I).mul h3)
  have h5 : HasFDerivAt (fun y => fderiv ℝ ψ y (ex j) - Complex.I * (a j y : ℂ) * ψ y)
      (fderiv ℝ (fun y => fderiv ℝ ψ y (ex j)) z -
        ((Complex.I * (a j z : ℂ)) • fderiv ℝ ψ z +
          ψ z • (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ (a j) z)))) z := h4
  rw [covD, hD, spConn_ex, h5.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Transport of the charge density -/

/-- `∂_t ½(1 - |φ|²) = ∂^j J_j` for a solution of a magnetic Schrödinger equation with any real
potential `V`. -/
theorem charge_transport_of_real_potential {a : Pot} {φ : HPlane → ℂ} {V : HPlane → ℝ}
    {Ω : Set HPlane} (hΩ : IsOpen Ω) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    (hφ : ContDiffOn ℝ ∞ φ Ω)
    (h : ∀ z ∈ Ω, Complex.I * fderiv ℝ φ z es + covLap (spConn a) ex φ z +
      ((V z : ℝ) : ℂ) * φ z = 0) :
    ∀ z ∈ Ω, fderiv ℝ (chargeField φ) z es =
      ∑ j, fderiv ℝ (current (spConn a) φ (ex j)) z (ex j) := by
  intro z hz
  have hsp : ContDiffOn ℝ ∞ (spConn a) Ω := by
    unfold spConn
    exact ContDiffOn.sum fun k _ => (ha k).smul contDiffOn_const
  have hA1 : DifferentiableAt ℝ (spConn a) z := differentiableAt_of_isOpen hΩ hsp hz
  have hφ2 : ContDiffAt ℝ 2 φ z := contDiffAt_of_isOpen hΩ hφ hz
  have heq := h z hz
  have hD : covD (spConn a) es φ z = Complex.I * (covLap (spConn a) ex φ z +
      ((V z : ℝ) : ℂ) * φ z) := by
    have h0 : covD (spConn a) es φ z = fderiv ℝ φ z es := by simp [covD]
    rw [h0]
    linear_combination (-Complex.I) * heq + (fderiv ℝ φ z es) * Complex.I_mul_I
  rw [show chargeField φ = fun y => (1 - ‖φ y‖ ^ 2) / 2 from rfl,
    fderiv_half_one_sub_normSq (spConn a) (hφ2.differentiableAt (by norm_num)), hD]
  simp only [fderiv_current hA1 hφ2, covLap, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `curl K = div J`, where `K` is the flux `φ · 𝐃φ`. -/
theorem curl_fluxK {a : Pot} {φ : HPlane → ℂ} {Ω : Set HPlane} (hΩ : IsOpen Ω)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) {z : HPlane} (hz : z ∈ Ω) :
    fderiv ℝ (fluxK a φ 1) z (ex 0) - fderiv ℝ (fluxK a φ 0) z (ex 1) =
      ∑ j, fderiv ℝ (current (spConn a) φ (ex j)) z (ex j) := by
  have hsp : ContDiffOn ℝ ∞ (spConn a) Ω := by
    unfold spConn
    exact ContDiffOn.sum fun k _ => (ha k).smul contDiffOn_const
  have hcur : ∀ v, ContDiffOn ℝ ∞ (current (spConn a) φ v) Ω := fun v => by
    have hD : ContDiffOn ℝ ∞ (covD (spConn a) v φ) Ω := by
      unfold covD
      exact (contDiffOn_fderiv_apply hΩ hφ v).sub
        ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
          (hsp.clm_apply contDiffOn_const))).mul hφ)
    exact Complex.imCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.contDiff.comp_contDiffOn hφ).mul hD)
  have hρ : ContDiffOn ℝ ∞ (fun y => (1 - ‖φ y‖ ^ 2) / 2) Ω :=
    (contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2
  have hm : ∀ j, ∀ y ∈ Ω, moment a φ j y =
      -fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) y (ex j) := by
    intro j y hy
    rw [fderiv_half_one_sub_normSq (spConn a)
      (differentiableAt_of_isOpen hΩ hφ hy), neg_neg, moment]
  have e0 : fluxK a φ 0 =ᶠ[𝓝 z] fun y => -current (spConn a) φ (ex 1) y -
      fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) y (ex 0) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    simp [fluxK, hm 0 y hy, Fin.sum_univ_two, eps, sub_eq_add_neg]
  have e1 : fluxK a φ 1 =ᶠ[𝓝 z] fun y => current (spConn a) φ (ex 0) y -
      fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) y (ex 1) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    simp [fluxK, hm 1 y hy, Fin.sum_univ_two, eps, sub_eq_add_neg]
  have dc : ∀ v, DifferentiableAt ℝ (current (spConn a) φ v) z := fun v =>
    differentiableAt_of_isOpen hΩ (hcur v) hz
  have dρ : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) y v) z :=
    fun v => differentiableAt_of_isOpen hΩ (contDiffOn_fderiv_apply hΩ hρ v) hz
  rw [e0.fderiv_eq, e1.fderiv_eq, fderiv_fun_sub (dc _) (dρ _),
    fderiv_fun_sub (dc _).fun_neg (dρ _), fderiv_fun_neg, Fin.sum_univ_two]
  simp only [sub_apply, neg_apply]
  rw [fderiv_comm_of_isOpen hΩ hρ hz (ex 0) (ex 1)]
  ring

end Magnetic
