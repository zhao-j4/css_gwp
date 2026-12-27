module

public import css_gwp.Caloric.Existence.Assembly

/-!
Bounds in `L⁴` for the lower order terms `-2i A·∇U - |A|² U`, for the two linear solutions.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

variable {X : FEConfig} {S : ℝ}

/-- The slices of `e^{sΔ} a_k` are measurable. -/
theorem aestronglyMeasurable_hc (k : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    AEStronglyMeasurable (fun x => (hc X k (r, x) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp
    (continuous_heat (heatAdm_a X k) hr.1)).aestronglyMeasurable

/-- `‖e^{rΔ} a_k‖₄ ≤ ‖a_k‖₄`. -/
theorem eLpNorm_hc_le (k : Fin 2) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => (hc X k (r, x) : ℂ)) 4 volume ≤ eLpNorm (X.a k) 4 volume := by
  have hm : AEStronglyMeasurable (heat r (X.a k)) volume :=
    (continuous_heat (heatAdm_a X k) hr).aestronglyMeasurable
  change eLpNorm (fun x => ((heat r (X.a k) x : ℝ) : ℂ)) 4 volume ≤ _
  rw [eLpNorm_ofReal_comp hm]
  exact eLpNorm_heat_le_self (X.memLp_a k).aestronglyMeasurable hr (by norm_num)

/-- `‖e^{rΔ} a_k‖_∞ ≤ r^{-1/4} ‖a_k‖₄`. -/
theorem enorm_hc_le (k : Fin 2) {r : ℝ} (hr : 0 < r) (x : Plane) :
    ‖(hc X k (r, x) : ℂ)‖ₑ ≤ ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * eLpNorm (X.a k) 4 volume := by
  have h := enorm_heat_le_eLpNorm hr (q := 4) (by norm_num)
    (X.memLp_a k).aestronglyMeasurable x
  have e : -((4 : ℝ≥0∞)⁻¹).toReal = -(1 / 4) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [e] at h
  have e' : ‖(hc X k (r, x) : ℂ)‖ₑ = ‖heat r (X.a k) x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]; simp [hc]
  rwa [e']

variable {u₀ : Plane → ℂ} {u : HPlane → ℂ} {B : ℝ≥0∞}

/-- `1 ≤ max {1, S}`, the constant absorbing differences of powers of `r ∈ (0, S)`. -/
lemma one_le_ofReal_max_one (S : ℝ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 S) := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- `‖e^{rΔ} a_k‖₄ ≤ B` if `‖a_k‖₄ ≤ B`. -/
lemma eLpNorm_hc_le_of_bound (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B) (k : Fin 2) {r : ℝ}
    (hr : 0 < r) : eLpNorm (fun x => (hc X k (r, x) : ℂ)) 4 volume ≤ B :=
  (eLpNorm_hc_le k hr).trans (hA k)

/-- `‖e^{rΔ} a_k‖_∞ ≤ r^{-1/4} B` if `‖a_k‖₄ ≤ B`. -/
lemma enorm_hc_le_of_bound (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B) (k : Fin 2) {r : ℝ}
    (hr : 0 < r) (x : Plane) :
    ‖(hc X k (r, x) : ℂ)‖ₑ ≤ ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B :=
  (enorm_hc_le k hr x).trans (mul_le_mul_right (hA k) _)

/-- The derivative `∂_k` of a linear solution is continuous on the slab. -/
lemma LinSol.continuousOn_dir {p : ℝ≥0∞} (hu : LinSol X.a S p u₀ B u) (k : Fin 2) :
    ContinuousOn (fun z => fderiv ℝ u z (ex k)) (slab S) :=
  (hu.smooth.continuousOn_fderiv_of_isOpen (isOpen_slab' S) (by simp)).clm_apply
    continuousOn_const

lemma LinSol.aestronglyMeasurable_slice {p : ℝ≥0∞} (hu : LinSol X.a S p u₀ B u) {r : ℝ}
    (hr : r ∈ Ioo 0 S) : AEStronglyMeasurable (fun x => u (r, x)) volume :=
  (continuous_slice_of_continuousOn_slab hu.smooth.continuousOn hr).aestronglyMeasurable

lemma LinSol.aestronglyMeasurable_dir_slice {p : ℝ≥0∞} (hu : LinSol X.a S p u₀ B u)
    (k : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    AEStronglyMeasurable (fun x => fderiv ℝ u (r, x) (ex k)) volume :=
  (continuous_slice_of_continuousOn_slab (hu.continuousOn_dir k) hr).aestronglyMeasurable

/-- A solution with bounded data is bounded by `B`. -/
lemma LinSol.enorm_le (hu : LinSol X.a S ⊤ u₀ B u) {r : ℝ} (hr : r ∈ Ioo 0 S) (x : Plane) :
    ‖u (r, x)‖ₑ ≤ B :=
  (eNorm_le_eLpNorm_top (continuous_slice_of_continuousOn_slab hu.smooth.continuousOn hr)
    x).trans (hu.bound r hr)

/-- `|∂_k u(r)| ≤ B r^{-1/2}` for a solution with bounded data. -/
lemma LinSol.enorm_dir_le (hu : LinSol X.a S ⊤ u₀ B u) (k : Fin 2) {r : ℝ}
    (hr : r ∈ Ioo 0 S) (x : Plane) :
    ‖fderiv ℝ u (r, x) (ex k)‖ₑ ≤ B * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) :=
  (eNorm_le_eLpNorm_top (continuous_slice_of_continuousOn_slab (hu.continuousOn_dir k) hr)
    x).trans (hu.grad r hr k)

/-- The `L⁴` bound for the lower order terms of the solution with bounded data. -/
theorem eLpNorm_source_top_le (hB1 : 1 ≤ B) (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B)
    (hu : LinSol X.a S ⊤ u₀ B u) : ∀ r ∈ Ioo 0 S,
    eLpNorm (fun x => picardSource (heatConn X.a) u (r, x)) 4 volume ≤
      (6 * (ENNReal.ofReal (max 1 S) * B * B * B)) * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  set c : ℝ≥0∞ := ENNReal.ofReal (max 1 S) with hcdef
  have hc1 : 1 ≤ c := one_le_ofReal_max_one S
  set a : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) with ha
  have ham : ∀ k, ∀ r ∈ Ioo 0 S, AEStronglyMeasurable (fun x => a k (r, x)) volume :=
    fun k r hr => aestronglyMeasurable_hc k hr
  have ha4 : ∀ k, ∀ r ∈ Ioo 0 S, eLpNorm (fun x => a k (r, x)) 4 volume ≤ B :=
    fun k r hr => eLpNorm_hc_le_of_bound hA k hr.1
  have hai : ∀ k, ∀ r ∈ Ioo 0 S, ∀ x, ‖a k (r, x)‖ₑ ≤
      ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B :=
    fun k r hr x => enorm_hc_le_of_bound hA k hr.1 x
  set M4 : ℝ≥0∞ := c * B * B * B with hM4
  set P : ℝ → ℝ → ℝ≥0∞ := fun r α => ENNReal.ofReal (r ^ (-α)) with hP
  have hpow : ∀ r ∈ Ioo 0 S, ∀ α β : ℝ, α ≤ β → β - α ≤ 1 → P r α ≤ c * P r β :=
    fun r hr α β h h' => rpow_le_max hr h h'
  intro r hr
  have hk : ∀ k : Fin 2,
      eLpNorm (fun x => a k (r, x) * fderiv ℝ u (r, x) (ex k)) 4 volume ≤ M4 * P r (3 / 4) ∧
      eLpNorm (fun x => a k (r, x) * a k (r, x) * u (r, x)) 4 volume ≤ M4 * P r (3 / 4) := by
    intro k
    constructor
    · have h1 := eLpNorm_mul_bdd (p := 4) (hu.aestronglyMeasurable_dir_slice k hr)
        (ham k r hr) (Eventually.of_forall (hu.enorm_dir_le k hr))
      rw [eLpNorm_congr_ae (Eventually.of_forall fun x => mul_comm _ _)]
      refine h1.trans ((mul_le_mul_right (ha4 k r hr) _).trans ?_)
      calc B * P r (1 / 2) * B ≤ B * (c * P r (3 / 4)) * B := by
            gcongr; exact hpow r hr _ _ (by norm_num) (by norm_num)
        _ = (c * B * B * 1) * P r (3 / 4) := by ring
        _ ≤ M4 * P r (3 / 4) := by rw [hM4]; gcongr
    · have h1 : eLpNorm (fun x => u (r, x) * a k (r, x)) 4 volume ≤ B * B :=
        (eLpNorm_mul_bdd (p := 4) (hu.aestronglyMeasurable_slice hr) (ham k r hr)
          (Eventually.of_forall (hu.enorm_le hr))).trans (mul_le_mul_right (ha4 k r hr) _)
      have h3 := eLpNorm_mul_bdd (p := 4) (ham k r hr)
        ((hu.aestronglyMeasurable_slice hr).mul (ham k r hr))
        (Eventually.of_forall (hai k r hr))
      rw [eLpNorm_congr_ae (g := fun x => a k (r, x) * (u (r, x) * a k (r, x)))
        (Eventually.of_forall fun x => by ring)]
      refine h3.trans ((mul_le_mul_right h1 _).trans ?_)
      calc P r (1 / 4) * B * (B * B) ≤ (c * P r (3 / 4)) * B * (B * B) := by
            gcongr; exact hpow r hr _ _ (by norm_num) (by norm_num)
        _ = M4 * P r (3 / 4) := by rw [hM4]; ring
  refine (eLpNorm_picardSource_le X hu.smooth hr h14).trans ?_
  refine (Finset.sum_le_sum fun k _ => add_le_add (add_le_add (hk k).1 (hk k).1) (hk k).2).trans_eq
    ?_
  rw [Fin.sum_univ_two]
  simp only [hP]
  ring

/-- The `L⁴` bound for the lower order terms of the solution with data in `L⁴`. -/
theorem eLpNorm_source_four_le (hB1 : 1 ≤ B) (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B)
    (hv : LinSol X.a S 4 u₀ B u) : ∀ r ∈ Ioo 0 S,
    eLpNorm (fun x => picardSource (heatConn X.a) u (r, x)) 4 volume ≤
      (6 * (ENNReal.ofReal (max 1 S) * B * B * B)) * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  set c : ℝ≥0∞ := ENNReal.ofReal (max 1 S) with hcdef
  have hc1 : 1 ≤ c := one_le_ofReal_max_one S
  set a : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) with ha
  have ham : ∀ k, ∀ r ∈ Ioo 0 S, AEStronglyMeasurable (fun x => a k (r, x)) volume :=
    fun k r hr => aestronglyMeasurable_hc k hr
  have ha4 : ∀ k, ∀ r ∈ Ioo 0 S, eLpNorm (fun x => a k (r, x)) 4 volume ≤ B :=
    fun k r hr => eLpNorm_hc_le_of_bound hA k hr.1
  have hai : ∀ k, ∀ r ∈ Ioo 0 S, ∀ x, ‖a k (r, x)‖ₑ ≤
      ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B :=
    fun k r hr x => enorm_hc_le_of_bound hA k hr.1 x
  set M4 : ℝ≥0∞ := c * B * B * B with hM4
  set P : ℝ → ℝ → ℝ≥0∞ := fun r α => ENNReal.ofReal (r ^ (-α)) with hP
  have hpow : ∀ r ∈ Ioo 0 S, ∀ α β : ℝ, α ≤ β → β - α ≤ 1 → P r α ≤ c * P r β :=
    fun r hr α β h h' => rpow_le_max hr h h'
  have hsplitP : ∀ r ∈ Ioo 0 S, P r (1 / 4) * P r (1 / 2) = P r (3 / 4) := by
    intro r hr
    simp only [hP]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1]
    norm_num
  intro r hr
  have hk : ∀ k : Fin 2,
      eLpNorm (fun x => a k (r, x) * fderiv ℝ u (r, x) (ex k)) 4 volume ≤ M4 * P r (3 / 4) ∧
      eLpNorm (fun x => a k (r, x) * a k (r, x) * u (r, x)) 4 volume ≤ M4 * P r (3 / 4) := by
    intro k
    constructor
    · have h1 := eLpNorm_mul_bdd (p := 4) (ham k r hr)
        (hv.aestronglyMeasurable_dir_slice k hr)
        (Eventually.of_forall (hai k r hr))
      refine h1.trans ((mul_le_mul_right (hv.grad r hr k) _).trans ?_)
      change P r (1 / 4) * B * (B * P r (1 / 2)) ≤ _
      calc P r (1 / 4) * B * (B * P r (1 / 2))
          = (1 * B * B * 1) * (P r (1 / 4) * P r (1 / 2)) := by ring
        _ ≤ M4 * P r (3 / 4) := by rw [hM4, hsplitP r hr]; gcongr
    · have h1 : eLpNorm (fun x => a k (r, x) * u (r, x)) 4 volume ≤ P r (1 / 4) * B * B :=
        (eLpNorm_mul_bdd (p := 4) (ham k r hr) (hv.aestronglyMeasurable_slice hr)
          (Eventually.of_forall (hai k r hr))).trans (mul_le_mul_right (hv.bound r hr) _)
      have h3 := eLpNorm_mul_bdd (p := 4) (ham k r hr)
        ((ham k r hr).mul (hv.aestronglyMeasurable_slice hr))
        (Eventually.of_forall (hai k r hr))
      rw [eLpNorm_congr_ae (g := fun x => a k (r, x) * (a k (r, x) * u (r, x)))
        (Eventually.of_forall fun x => by ring)]
      refine h3.trans ((mul_le_mul_right h1 _).trans ?_)
      have e : P r (1 / 4) * P r (1 / 4) = P r (1 / 2) := by
        simp only [hP]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1]
        norm_num
      calc P r (1 / 4) * B * (P r (1 / 4) * B * B)
          = (P r (1 / 4) * P r (1 / 4)) * (B * B * B) := by ring
        _ ≤ (c * P r (3 / 4)) * (B * B * B) := by
            rw [e]; gcongr; exact hpow r hr _ _ (by norm_num) (by norm_num)
        _ = M4 * P r (3 / 4) := by rw [hM4]; ring
  refine (eLpNorm_picardSource_le X hv.smooth hr h14).trans ?_
  refine (Finset.sum_le_sum fun k _ => add_le_add (add_le_add (hk k).1 (hk k).1) (hk k).2).trans_eq
    ?_
  rw [Fin.sum_univ_two]
  simp only [hP]
  ring

end Magnetic.Existence
