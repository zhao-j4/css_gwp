module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Magnetic.Helmholtz
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Group.Measure
import css_gwp.Magnetic.HelmholtzTransport.Basic

/-!
# Calculus used for the fields of an iterate

Commutation of derivatives with the heat operator on space-time, the identity
`Δ A_j = ∂_j div A + ε_{ℓj} ∂^ℓ curl A`, and the passage between weak and classical
divergence and curl on `ℝ²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The heat operator on space-time -/

/-- The heat operator `∂_t - Δ` on space-time. -/
@[expose] noncomputable def slabHeat (f : HPlane → ℝ) (z : HPlane) : ℝ :=
  fderiv ℝ f z es - lap ex f z

section Comm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set HPlane}
  {f g : HPlane → F}

/-- Smooth functions on an open set are smooth at its points. -/
theorem contDiffAt_of_isOpen (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {z : HPlane}
    (hz : z ∈ Ω) : ContDiffAt ℝ 2 f z :=
  (hf.contDiffAt (hΩ.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)

/-- Smooth functions on an open set are differentiable at its points. -/
theorem differentiableAt_of_isOpen (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {z : HPlane}
    (hz : z ∈ Ω) : DifferentiableAt ℝ f z :=
  (contDiffAt_of_isOpen hΩ hf hz).differentiableAt (by norm_num)

/-- Two derivatives commute. -/
theorem fderiv_comm_of_isOpen (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) {z : HPlane}
    (hz : z ∈ Ω) (v w : HPlane) :
    fderiv ℝ (fun y => fderiv ℝ f y w) z v = fderiv ℝ (fun y => fderiv ℝ f y v) z w :=
  fderiv_apply_comm (contDiffAt_of_isOpen hΩ hf hz) v w

/-- A derivative commutes with a word of spatial derivatives. -/
theorem fderiv_iterD_eqOn (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (w : HPlane)
    (J : List (Fin 2)) :
    EqOn (fun z => fderiv ℝ (iterD ex J f) z w) (iterD ex J fun y => fderiv ℝ f y w) Ω := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    change fderiv ℝ (fun y => fderiv ℝ (iterD ex J f) y (ex j)) z w =
      fderiv ℝ (iterD ex J fun y => fderiv ℝ f y w) z (ex j)
    rw [fderiv_comm_of_isOpen hΩ (contDiffOn_iterD hΩ hf ex J) hz]
    exact congrArg (fun L : HPlane →L[ℝ] F => L (ex j))
      ((ih.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq)

/-- `∂_J` is additive under subtraction. -/
theorem iterD_sub_eqOn (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (J : List (Fin 2)) :
    EqOn (iterD ex J fun z => f z - g z) (fun z => iterD ex J f z - iterD ex J g z) Ω := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    change fderiv ℝ (iterD ex J fun z => f z - g z) z (ex j) =
      fderiv ℝ (iterD ex J f) z (ex j) - fderiv ℝ (iterD ex J g) z (ex j)
    rw [(ih.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq,
      fderiv_fun_sub (differentiableAt_of_isOpen hΩ (contDiffOn_iterD hΩ hf ex J) hz)
        (differentiableAt_of_isOpen hΩ (contDiffOn_iterD hΩ hg ex J) hz)]
    rfl

end Comm

section Heat

variable {Ω : Set HPlane} {f g : HPlane → ℝ}

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiffOn_lap_ex (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (lap ex f) Ω :=
  ContDiffOn.sum fun j _ => contDiffOn_fderiv_apply hΩ (contDiffOn_fderiv_apply hΩ hf (ex j)) (ex j)

/-- `∂_t - Δ` preserves smoothness. -/
theorem contDiffOn_slabHeat (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (slabHeat f) Ω :=
  (contDiffOn_fderiv_apply hΩ hf es).sub (contDiffOn_lap_ex hΩ hf)

/-- `∂_w (∂_t - Δ) = (∂_t - Δ) ∂_w`. -/
theorem fderiv_slabHeat (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (w : HPlane) {z : HPlane}
    (hz : z ∈ Ω) : fderiv ℝ (slabHeat f) z w = slabHeat (fun y => fderiv ℝ f y w) z := by
  have h1 : ∀ v : HPlane, ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) Ω := fun v =>
    contDiffOn_fderiv_apply hΩ hf v
  have h2 : ∀ v : HPlane, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun x => fderiv ℝ f x v) y v) Ω :=
    fun v => contDiffOn_fderiv_apply hΩ (h1 v) v
  have hlap : DifferentiableAt ℝ (lap ex f) z :=
    differentiableAt_of_isOpen hΩ (contDiffOn_lap_ex hΩ hf) hz
  unfold slabHeat
  rw [fderiv_fun_sub (differentiableAt_of_isOpen hΩ (h1 es) hz) hlap, sub_apply,
    fderiv_comm_of_isOpen hΩ hf hz]
  congr 1
  unfold lap
  rw [fderiv_fun_sum fun j _ => differentiableAt_of_isOpen hΩ (h2 (ex j)) hz,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_comm_of_isOpen hΩ (h1 (ex j)) hz]
  have h3 : EqOn (fun y => fderiv ℝ (fun x => fderiv ℝ f x (ex j)) y w)
      (fun y => fderiv ℝ (fun x => fderiv ℝ f x w) y (ex j)) Ω := fun y hy =>
    fderiv_comm_of_isOpen hΩ hf hy w (ex j)
  exact congrArg (fun L : HPlane →L[ℝ] ℝ => L (ex j))
    ((h3.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq)

/-- `∂_J (∂_t - Δ) = (∂_t - Δ) ∂_J`. -/
theorem iterD_slabHeat_eqOn (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (J : List (Fin 2)) :
    EqOn (iterD ex J (slabHeat f)) (slabHeat (iterD ex J f)) Ω := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    change fderiv ℝ (iterD ex J (slabHeat f)) z (ex j) = _
    rw [(ih.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq]
    exact fderiv_slabHeat hΩ (contDiffOn_iterD hΩ hf ex J) (ex j) hz

/-- `∂_t - Δ` is additive under subtraction. -/
theorem slabHeat_sub (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {z : HPlane} (hz : z ∈ Ω) : slabHeat (fun y => f y - g y) z = slabHeat f z - slabHeat g z := by
  have hd : ∀ j : Fin 2, EqOn (fun y => fderiv ℝ (fun x => f x - g x) y (ex j))
      (fun y => fderiv ℝ f y (ex j) - fderiv ℝ g y (ex j)) Ω := fun j y hy => by
    simp only
    rw [fderiv_fun_sub (differentiableAt_of_isOpen hΩ hf hy)
      (differentiableAt_of_isOpen hΩ hg hy)]
    rfl
  have hl : lap ex (fun y => f y - g y) z = lap ex f z - lap ex g z := by
    unfold lap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hd j).eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq,
      fderiv_fun_sub
        (differentiableAt_of_isOpen hΩ (contDiffOn_fderiv_apply hΩ hf (ex j)) hz)
        (differentiableAt_of_isOpen hΩ (contDiffOn_fderiv_apply hΩ hg (ex j)) hz)]
    rfl
  unfold slabHeat
  rw [hl, fderiv_fun_sub (differentiableAt_of_isOpen hΩ hf hz)
    (differentiableAt_of_isOpen hΩ hg hz), sub_apply]
  ring

/-- `∂_t - Δ` is local. -/
theorem slabHeat_congr (hΩ : IsOpen Ω) (h : EqOn f g Ω) {z : HPlane} (hz : z ∈ Ω) :
    slabHeat f z = slabHeat g z := by
  have h1 : ∀ j : Fin 2, EqOn (fun y => fderiv ℝ f y (ex j)) (fun y => fderiv ℝ g y (ex j)) Ω :=
    fun j y hy => congrArg (fun L : HPlane →L[ℝ] ℝ => L (ex j))
      ((h.eventuallyEq_of_mem (hΩ.mem_nhds hy)).fderiv_eq)
  unfold slabHeat lap
  rw [(h.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((h1 j).eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq]

/-- `Δ A_j = ∂_j (div A) + ε_{ℓj} ∂^ℓ (curl A)` on `ℝ²`, on time slices of space-time. -/
theorem lap_eq_grad_div_add_rot_curl {A : Fin 2 → HPlane → ℝ} (hΩ : IsOpen Ω)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) Ω) {z : HPlane} (hz : z ∈ Ω) (j : Fin 2) :
    lap ex (A j) z =
      fderiv ℝ (fun y => fderiv ℝ (A 0) y (ex 0) + fderiv ℝ (A 1) y (ex 1)) z (ex j) +
      ∑ l, eps l j *
        fderiv ℝ (fun y => fderiv ℝ (A 1) y (ex 0) - fderiv ℝ (A 0) y (ex 1)) z (ex l) := by
  have d : ∀ k l : Fin 2, DifferentiableAt ℝ (fun y => fderiv ℝ (A k) y (ex l)) z := fun k l =>
    differentiableAt_of_isOpen hΩ (contDiffOn_fderiv_apply hΩ (hA k) (ex l)) hz
  have c : ∀ k : Fin 2, fderiv ℝ (fun y => fderiv ℝ (A k) y (ex 1)) z (ex 0) =
      fderiv ℝ (fun y => fderiv ℝ (A k) y (ex 0)) z (ex 1) := fun k =>
    fderiv_comm_of_isOpen hΩ (hA k) hz _ _
  unfold lap
  rw [fderiv_fun_add (d 0 0) (d 1 1)]
  simp only [fderiv_fun_sub (d 1 0) (d 0 1), add_apply, sub_apply, Fin.sum_univ_two]
  fin_cases j <;> simp [eps, c]; ring

end Heat

/-! ### Weak and classical identities on `ℝ²` -/

/-- A function on `ℝ²` with vanishing gradient which is square integrable vanishes. -/
theorem eq_zero_of_fderiv_e_eq_zero {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (h2 : MemLp u 2 volume) (hd : ∀ x j, fderiv ℝ u x (e j) = 0) : u = 0 := by
  have h0 : ∀ x, fderiv ℝ u x = 0 := by
    intro x
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • e 0 + v 1 • e 1 := by
      ext i; fin_cases i <;> simp [e]
    rw [hv, map_add, map_smul, map_smul, hd, hd]
    simp
  have hc : u = fun _ => u 0 := funext fun x => is_const_of_fderiv_eq_zero hu h0 x 0
  rw [hc] at h2
  have h3 := (memLp_const_iff (p := 2) (μ := (volume : Measure Plane))
    ENNReal.ofNat_ne_top).1 h2
  rcases h3 with h3 | h3
  · rw [hc, h3]; rfl
  · exact absurd h3 (by simp [measure_univ_of_isAddLeftInvariant])

/-- Integration by parts against a test function. -/
theorem integral_fderiv_test_mul {ψ f : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ∫ x, fderiv ℝ ψ x v * f x = -∫ x, ψ x * fderiv ℝ f x v :=
  HelmholtzTransport.integral_fderiv_mul_eq hψ hc hf v

private lemma integral_test_pair {ψ f g : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v w : Plane)
    (s : ℝ) : ∫ x, (fderiv ℝ ψ x v * f x + s * (fderiv ℝ ψ x w * g x)) =
      -∫ x, ψ x * (fderiv ℝ f x v + s * fderiv ℝ g x w) := by
  have I1 : ∀ {h : Plane → ℝ}, ContDiff ℝ ∞ h → ∀ u : Plane,
      Integrable (fun x => fderiv ℝ ψ x u * h x) := fun hh u =>
    (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hh.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ u).mul_right
  have I2 : ∀ {h : Plane → ℝ}, ContDiff ℝ ∞ h → ∀ u : Plane,
      Integrable (fun x => ψ x * fderiv ℝ h x u) := fun hh u =>
    (hψ.continuous.mul ((hh.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have e1 : ∫ x, ψ x * (fderiv ℝ f x v + s * fderiv ℝ g x w) =
      (∫ x, ψ x * fderiv ℝ f x v) + s * ∫ x, ψ x * fderiv ℝ g x w := by
    rw [← integral_const_mul, ← integral_add (I2 hf v) ((I2 hg w).const_mul s)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [integral_add (I1 hf v) ((I1 hg w).const_mul s), integral_const_mul,
    integral_fderiv_test_mul hψ hc hf v, integral_fderiv_test_mul hψ hc hg w, e1]
  ring

/-- A classical first order identity `∂_v f + s ∂_w g = 0` holds weakly. -/
theorem weak_of_classical {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {v w : Plane} {s : ℝ} (h : ∀ x, fderiv ℝ f x v + s * fderiv ℝ g x w = 0)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, (fderiv ℝ ψ x v * f x + s * (fderiv ℝ ψ x w * g x)) = 0 := by
  rw [integral_test_pair hψ hc hf hg]
  simp [h]

/-- A weak first order identity `∂_v f + s ∂_w g = 0` between smooth functions is classical. -/
theorem classical_of_weak {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {v w : Plane} {s : ℝ}
    (h : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x v * f x + s * (fderiv ℝ ψ x w * g x)) = 0) (x : Plane) :
    fderiv ℝ f x v + s * fderiv ℝ g x w = 0 := by
  set k : Plane → ℝ := fun x => fderiv ℝ f x v + s * fderiv ℝ g x w with hk
  have hkc : Continuous k :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (continuous_const.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hae : ∀ᵐ x : Plane, k x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hkc.locallyIntegrable fun ψ hψ hc => ?_
    have h1 := h ψ hψ hc
    rw [integral_test_pair hψ hc hf hg, neg_eq_zero] at h1
    simpa only [smul_eq_mul] using h1
  have h2 : k = fun _ => 0 := (hkc.ae_eq_iff_eq volume continuous_const).1 hae
  exact congrFun h2 x

/-- A smooth square integrable field on `ℝ²` with `div = 0` and `curl = 0` vanishes. -/
theorem eq_zero_of_div_curl_eq_zero {B : Fin 2 → Plane → ℝ} (hB : ∀ k, ContDiff ℝ ∞ (B k))
    (h2 : ∀ k, MemLp (B k) 2 volume)
    (hdiv : ∀ x, fderiv ℝ (B 0) x (e 0) + fderiv ℝ (B 1) x (e 1) = 0)
    (hcurl : ∀ x, fderiv ℝ (B 1) x (e 0) - fderiv ℝ (B 0) x (e 1) = 0) (j : Fin 2) :
    B j = 0 := by
  have h := ae_eq_zero_of_div_curl_free (p := 2) one_le_two ENNReal.ofNat_ne_top h2
    (fun ψ hψ hc => by
      simpa only [one_mul] using weak_of_classical (s := 1) (hB 0) (hB 1)
        (fun x => by simpa only [one_mul] using hdiv x) hψ hc)
    (fun ψ hψ hc => by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using weak_of_classical (s := -1) (hB 1) (hB 0)
        (fun x => by simpa only [neg_one_mul, ← sub_eq_add_neg] using hcurl x) hψ hc) j
  exact ((hB j).continuous.ae_eq_iff_eq volume continuous_const).1 h

end Magnetic
