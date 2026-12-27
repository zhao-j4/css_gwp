module

public import css_gwp.Caloric.Existence.Tools
public import css_gwp.Caloric.ExtDefs
public import css_gwp.Magnetic.Heat.Smoothing
public import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The connection `A(s) = e^{sΔ} a` for divergence free data
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

variable {X : FEConfig} {S : ℝ}

/-- The data `a_k` are admissible for the heat flow. -/
theorem heatAdm_a (X : FEConfig) (k : Fin 2) : HeatAdm (X.a k) :=
  heatAdm_of_memLp (by norm_num) (X.memLp_a k)

/-- The weak derivatives `∂_j a_k` are admissible for the heat flow. -/
theorem heatAdm_da (X : FEConfig) (j k : Fin 2) : HeatAdm (X.da j k) :=
  heatAdm_of_memLp one_le_two (X.memLp_da j k)

/-- The component `(s, x) ↦ (e^{sΔ} a_k)(x)`. -/
@[expose] noncomputable def hc (X : FEConfig) (k : Fin 2) (z : HPlane) : ℝ := heat z.1 (X.a k) z.2

/-- The slab is open. -/
theorem isOpen_slab' (S : ℝ) : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ

/-- `(s, x) ↦ (e^{sΔ} a_k)(x)` is smooth on the slab. -/
theorem hc_smooth (X : FEConfig) (k : Fin 2) (S : ℝ) : ContDiffOn ℝ ∞ (hc X k) (slab S) :=
  (contDiffOn_heat (heatAdm_a X k)).mono (prod_mono (fun _ h => h.1) Subset.rfl)

/-- The connection `heatConn a` applied to a vector. -/
theorem heatConn_apply (X : FEConfig) (z v : HPlane) :
    heatConn X.a z v = ∑ k, hc X k z * v.2 k := by
  simp [heatConn, hc]

/-- The spatial components of `heatConn a` are `e^{sΔ} a_k`. -/
theorem heatConn_ex (X : FEConfig) (k : Fin 2) :
    (fun z => heatConn X.a z (ex k)) = hc X k := by
  funext z
  rw [heatConn_apply, Fin.sum_univ_two]
  fin_cases k <;> simp [ex, e]

/-- The heat-time component of `heatConn a` vanishes. -/
theorem heatConn_es (X : FEConfig) : (fun z => heatConn X.a z es) = fun _ => 0 := by
  funext z
  simp [heatConn_apply, es]

/-- `heatConn a` is smooth on the slab. -/
theorem heatConn_smooth (X : FEConfig) (S : ℝ) : ContDiffOn ℝ ∞ (heatConn X.a) (slab S) := by
  change ContDiffOn ℝ ∞ (fun z : HPlane => ∑ k, hc X k z •
    ((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))) (slab S)
  exact ContDiffOn.sum fun k _ => (hc_smooth X k S).smul contDiffOn_const

/-- The spatial derivative of a smooth function on the slab is that of its slice. -/
theorem fderiv_ex_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HPlane → E}
    {z : HPlane} (hf : DifferentiableAt ℝ f z) (j : Fin 2) :
    fderiv ℝ f z (ex j) = fderiv ℝ (fun y => f (z.1, y)) z.2 (e j) := by
  have h := hf.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  rw [show (fun y => f (z.1, y)) = f ∘ Prod.mk z.1 from rfl, h.fderiv]
  rfl

/-- `e^{sΔ} a_k` is differentiable at the points of the slab. -/
theorem hc_diff (X : FEConfig) (k : Fin 2) {z : HPlane} (hz : z ∈ slab S) :
    DifferentiableAt ℝ (hc X k) z :=
  ((hc_smooth X k S).contDiffAt ((isOpen_slab' S).mem_nhds hz)).differentiableAt (by simp)

/-- `∂_j e^{sΔ} a_k = e^{sΔ} ∂_j a_k`. -/
theorem fderiv_hc_ex (X : FEConfig) (j k : Fin 2) {z : HPlane} (hz : z ∈ slab S) :
    fderiv ℝ (hc X k) z (ex j) = heat z.1 (X.da j k) z.2 := by
  rw [fderiv_ex_slice (hc_diff X k hz)]
  exact fderiv_heat_of_hasWeakPartial (heatAdm_a X k) (heatAdm_da X j k)
    (hasWeakPartial_iff.2 (X.weak_da j k)) hz.1.1 z.2

/-- Data in Coulomb gauge have vanishing weak divergence. -/
theorem hasWeakDiv_of_coulomb (hX : X.IsCoulomb) : HasWeakDiv X.a 0 := by
  refine ⟨locallyIntegrable_zero, fun η hη hηc => ?_⟩
  have hw : ∀ m : Fin 2, ∫ x, fderiv ℝ η x (e m) * X.a m x = -∫ x, η x * X.da m m x :=
    fun m => (X.weak_da m m).2.2 η hη hηc (subset_univ _)
  have hi : ∀ m : Fin 2, Integrable fun x => η x * X.da m m x := fun m =>
    (hη.continuous.memLp_of_hasCompactSupport (p := 2) hηc).integrable_mul (q := 2) (p := 2)
      (X.memLp_da m m)
  have hi' : ∀ m : Fin 2, Integrable fun x => fderiv ℝ η x (e m) * X.a m x := by
    intro m
    have hd : Continuous fun x => fderiv ℝ η x (e m) :=
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 : LocallyIntegrable (X.a m) := (X.memLp_a m).locallyIntegrable (by norm_num)
    have := h1.integrable_smul_left_of_hasCompactSupport hd (hηc.fderiv_apply ℝ (e m))
    simpa only [smul_eq_mul] using this
  have h1 : ∑ m, ∫ x, fderiv ℝ η x (e m) * X.a m x = 0 := by
    simp only [hw, Finset.sum_neg_distrib, neg_eq_zero]
    rw [← integral_finsetSum _ fun m _ => hi m]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hX] with x hx
    simp [Fin.sum_univ_two, ← mul_add, hx]
  rw [Fin.sum_univ_two, ← integral_add (hi' 0) (hi' 1)] at h1
  simpa using h1

/-- `∂^ℓ A_ℓ(s) = 0` for data in Coulomb gauge. -/
theorem sum_fderiv_hc (hX : X.IsCoulomb) {z : HPlane} (hz : z ∈ slab S) :
    ∑ l, fderiv ℝ (hc X l) z (ex l) = 0 := by
  have hs : 0 < z.1 := hz.1.1
  rw [Fin.sum_univ_two, fderiv_hc_ex X 0 0 hz, fderiv_hc_ex X 1 1 hz,
    ← heat_add (heatAdm_da X 0 0) (heatAdm_da X 1 1) hs]
  have h : heat z.1 (X.da 0 0 + X.da 1 1) z.2 = heat z.1 (0 : Plane → ℝ) z.2 := by
    refine integral_congr_ae ?_
    filter_upwards [hX] with y hy
    simp [hy]
  rw [h]
  simp [heat]

/-- The heat equation for the components of the connection. -/
theorem fderiv_hc_es (X : FEConfig) (k : Fin 2) {z : HPlane} (hz : z ∈ slab S) :
    fderiv ℝ (hc X k) z es =
      ∑ l, fderiv ℝ (fun y => fderiv ℝ (hc X k) y (ex l)) z (ex l) := by
  have hs : 0 < z.1 := hz.1.1
  have hsm : ∀ l : Fin 2, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (hc X k) y (ex l)) (slab S) :=
    fun l => ((hc_smooth X k S).fderiv_of_isOpen (isOpen_slab' S) (by simp)).clm_apply
      contDiffOn_const
  have h1 : HasDerivAt (fun τ => heat τ (X.a k) z.2) (fderiv ℝ (hc X k) z es) z.1 := by
    have h0 : HasDerivAt (fun τ : ℝ => ((τ, z.2) : HPlane)) es z.1 :=
      HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2)
    exact (hc_diff X k hz).hasFDerivAt.comp_hasDerivAt z.1 h0
  rw [h1.unique (hasDerivAt_heat_time (heatAdm_a X k) hs z.2)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ (hc X k) y (ex l)) z :=
    ((hsm l).contDiffAt ((isOpen_slab' S).mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_ex_slice hd]
  congr 2
  funext y
  have hz' : ((z.1, y) : HPlane) ∈ slab S := ⟨hz.1, mem_univ _⟩
  rw [fderiv_ex_slice (hc_diff X k hz')]
  rfl

/-- `heatConn a` solves the Yang–Mills heat flow if `a` is in Coulomb gauge. -/
theorem isYM_heatConn (hX : X.IsCoulomb) (S : ℝ) : IsYMHeatFlow S (heatConn X.a) := by
  refine ⟨heatConn_smooth X S, fun z hz j => ?_⟩
  have hsm : ∀ (k l : Fin 2), DifferentiableAt ℝ (fun y => fderiv ℝ (hc X k) y (ex l)) z := by
    intro k l
    have h : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (hc X k) y (ex l)) (slab S) :=
      ((hc_smooth X k S).fderiv_of_isOpen (isOpen_slab' S) (by simp)).clm_apply contDiffOn_const
    exact (h.contDiffAt ((isOpen_slab' S).mem_nhds hz)).differentiableAt (by simp)
  have hsymm : ∀ (k : Fin 2) (v w : HPlane),
      fderiv ℝ (fun y => fderiv ℝ (hc X k) y v) z w =
        fderiv ℝ (fun y => fderiv ℝ (hc X k) y w) z v := by
    intro k v w
    have h2 : ContDiffAt ℝ 2 (hc X k) z :=
      (contDiffOn_infty.1 (hc_smooth X k S) 2).contDiffAt ((isOpen_slab' S).mem_nhds hz)
    have hd : DifferentiableAt ℝ (fderiv ℝ (hc X k)) z :=
      (h2.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt one_ne_zero
    have e : ∀ u u' : HPlane, fderiv ℝ (fun y => fderiv ℝ (hc X k) y u) z u' =
        fderiv ℝ (fderiv ℝ (hc X k)) z u' u := by
      intro u u'
      rw [fderiv_clm_apply hd (differentiableAt_const u)]
      simp
    rw [e, e]
    exact h2.isSymmSndFDerivAt (by simp) w v
  have hdiv : ∑ l, fderiv ℝ (fun y => fderiv ℝ (hc X l) y (ex l)) z (ex j) = 0 := by
    have h : (fun y => ∑ l, fderiv ℝ (hc X l) y (ex l)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_slab' S).mem_nhds hz] with y hy using sum_fderiv_hc hX hy
    have h2 := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum fun l _ => hsm l l] at h2
    have h3 := congrArg (fun L => L (ex j)) h2
    simpa using h3
  have hcurv : ∀ l : Fin 2, curv (heatConn X.a) (ex l) (ex j) =
      fun y => fderiv ℝ (hc X j) y (ex l) - fderiv ℝ (hc X l) y (ex j) := by
    intro l
    funext y
    rw [curv_apply, heatConn_ex, heatConn_ex]
  have h0 : curv (heatConn X.a) es (ex j) z = fderiv ℝ (hc X j) z es := by
    rw [curv_apply, heatConn_ex, heatConn_es]
    simp
  have h1 : ∀ l : Fin 2, fderiv ℝ (curv (heatConn X.a) (ex l) (ex j)) z (ex l) =
      fderiv ℝ (fun y => fderiv ℝ (hc X j) y (ex l)) z (ex l) -
        fderiv ℝ (fun y => fderiv ℝ (hc X l) y (ex l)) z (ex j) := by
    intro l
    rw [hcurv, fderiv_fun_sub (hsm j l) (hsm l j), sub_apply, hsymm l (ex j) (ex l)]
  rw [h0, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_sub_distrib, hdiv, sub_zero]
  exact fderiv_hc_es X j hz

/-- `heatConn a` is in caloric gauge. -/
theorem isCaloric_heatConn (X : FEConfig) (S : ℝ) : IsCaloric S (heatConn X.a) :=
  fun z _ => congrFun (heatConn_es X) z

/-- `F₁₂(s) = e^{sΔ} F₁₂`. -/
theorem magField_heatConn (X : FEConfig) {z : HPlane} (hz : z ∈ slab S) :
    magField (heatConn X.a) z = heat z.1 X.F z.2 := by
  have h : X.F = X.da 0 1 - X.da 1 0 := rfl
  rw [magField, curv_apply, heatConn_ex, heatConn_ex, fderiv_hc_ex X 0 1 hz,
    fderiv_hc_ex X 1 0 hz, h, heat_sub (heatAdm_da X 0 1) (heatAdm_da X 1 0) hz.1.1]

end Magnetic.Existence
