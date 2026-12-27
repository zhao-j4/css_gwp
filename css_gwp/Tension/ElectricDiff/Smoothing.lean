module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Tension.HeatTools.Uniqueness
import css_gwp.Magnetic.HeatPropagator
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.MagneticPotential.Linfty

/-!
# Section 6: smoothing for bounded solutions of the heat equation in scale norms

A finite family `G_j` of smooth solutions of the heat equation on `(0, S) × ℝ²`, bounded in `L²_x`,
satisfies `G_j(s) = e^{(s-r)Δ} G_j(r)`. Consequently the norms with `n` derivatives are controlled
by the norm `‖s^{1/2} G‖_{L²_{ds/s} L²_x}` without derivatives, both in `L²_{ds/s}(0, S)` and in
`L^∞` on `[3S/4, S)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A smooth solution of the heat equation on `(0, S) × ℝ²` that is bounded in `L²_x`. -/
structure IsBoundedHeat (S : ℝ) (u : HPlane → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ u (slab S)
  heat_eq : ∀ z ∈ slab S, fderiv ℝ u z es = lap ex u z
  bound : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => u (s, x)) 2 volume ≤ M

/-- Without derivatives, `parNorm` is a weighted `L^p` norm of the slice. -/
theorem parNorm_zero_order (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (p : ℝ≥0∞) (U : HPlane → ℂ)
    (s : ℝ) :
    parNorm A α 0 p U s =
      ENNReal.ofReal (s ^ α) * eLpNorm (fun x : Plane => U (s, x)) p volume := by
  unfold parNorm
  rw [Fintype.sum_unique]
  simp

/-- With the zero connection, the jets in `x` of a smooth function are those of its slices. -/
theorem eLpNorm_iterCovD_zero_slice {S s : ℝ} {u : HPlane → ℂ} (hu : ContDiffOn ℝ ∞ u (slab S))
    (hs : s ∈ Ioo 0 S) (J : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (fun x : Plane => iterCovD 0 ex J u (s, x)) p volume =
      eLpNorm (iterD e J fun y => u (s, y)) p volume := by
  have h0 : sliceA 0 s = 0 := by
    funext x
    ext v
    simp [sliceA_apply]
  congr 1
  funext x
  have hz : ContDiffOn ℝ ∞ (0 : HPlane → HPlane →L[ℝ] ℝ) (slab S) := contDiffOn_const
  rw [iterCovD_slice hz hu hs J x, ← iterCovD_zero]
  exact congrArg (fun a => iterCovD a e J (fun y => u (s, y)) x) h0

/-- `‖∇^{(n)} u(s)‖₂ ≤ C (s - r)^{-n/2} ‖u(r)‖₂` for bounded solutions of the heat equation. -/
theorem sum_eLpNorm_iterCovD_le_of_heat (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (u : HPlane → ℂ) (r s : ℝ),
    IsBoundedHeat S u → 0 < r → r < s → s < S →
    ENNReal.ofReal ((s - r) ^ ((n : ℝ) / 2)) *
        ∑ J : Fin n → Fin 2, eLpNorm (fun x : Plane => iterCovD 0 ex (List.ofFn J) u (s, x)) 2
          volume ≤
      C * eLpNorm (fun x : Plane => u (r, x)) 2 volume := by
  obtain ⟨C, hC⟩ := heat_smoothing n
  refine ⟨C, fun S u r s h hr hrs hs => ?_⟩
  obtain ⟨M, hM, hb⟩ := h.bound
  have hrI : r ∈ Ioo 0 S := ⟨hr, hrs.trans hs⟩
  have hsI : s ∈ Ioo 0 S := ⟨hr.trans hrs, hs⟩
  have hmem : MemLp (fun x : Plane => u (r, x)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (ne_top_of_le_ne_top hM (hb r hrI)).lt_top
  have hsl : (fun y : Plane => u (s, y)) = heat (s - r) (fun y => u (r, y)) :=
    funext fun x => heat_eq_of_solution h.smooth h.heat_eq hM hb hr hrs hs x
  have hsum : (∑ J : Fin n → Fin 2,
      eLpNorm (fun x : Plane => iterCovD 0 ex (List.ofFn J) u (s, x)) 2 volume) =
      gradNorm n 2 (heat (s - r) fun y => u (r, y)) := by
    unfold gradNorm
    exact Finset.sum_congr rfl fun J _ => by
      rw [eLpNorm_iterCovD_zero_slice h.smooth hsI, hsl]
  have := hC 2 2 _ (s - r) one_le_two le_rfl hmem (sub_pos.2 hrs)
  rwa [sub_self, zero_add, ← hsum] at this

private lemma aemeasurable_sum_parNorm {ι : Type*} [Fintype ι] {S : ℝ} {G : ι → HPlane → ℂ}
    (hG : ∀ j, IsBoundedHeat S (G j)) (α : ℝ) (n : ℕ) :
    AEMeasurable (fun s => ∑ j, parNorm 0 α n 2 (G j) s) (volume.restrict (Ioo 0 S)) :=
  Finset.aemeasurable_fun_sum _ fun j _ =>
    aemeasurable_parNorm contDiffOn_const (hG j).smooth α n 2

/-- Smoothing in `L²_{ds/s}(0, S)`: `n` derivatives are free. -/
theorem scaleNorm_parNorm_le_of_heat (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (G : Fin 2 → HPlane → ℂ),
    (∀ j, IsBoundedHeat S (G j)) →
    scaleNorm (Ioo 0 S) 2 (fun s => ∑ j, parNorm 0 (1 / 2) n 2 (G j) s) ≤
      C * scaleNorm (Ioo 0 S) 2 (fun s => ∑ j, parNorm 0 (1 / 2) 0 2 (G j) s) := by
  obtain ⟨C, hC⟩ := sum_eLpNorm_iterCovD_le_of_heat n
  set K : ℝ≥0 := Real.toNNReal (2 ^ ((n : ℝ) / 2) * √2) * C with hK
  refine ⟨K, fun S G hG => ?_⟩
  set g : ℝ → ℝ≥0∞ := fun s => ∑ j, parNorm 0 (1 / 2) 0 2 (G j) s with hg
  have hpt : ∀ s ∈ Ioo 0 S, ∑ j, parNorm 0 (1 / 2) n 2 (G j) s ≤ K * g (s / 2) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    rw [hg]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := hC S (G j) (s / 2) s (hG j) (half_pos hs0) (half_lt_self hs0) hs.2
    rw [sub_half] at h
    have hw : s ^ (1 / 2 + (n : ℝ) / 2) =
        2 ^ ((n : ℝ) / 2) * √2 * (s / 2) ^ (1 / 2 : ℝ) * (s / 2) ^ ((n : ℝ) / 2) := by
      have h1 : s = 2 * (s / 2) := by ring
      conv_lhs => rw [h1]
      rw [Real.mul_rpow zero_le_two (half_pos hs0).le, Real.rpow_add two_pos,
        Real.rpow_add (half_pos hs0), ← Real.sqrt_eq_rpow 2]
      ring
    rw [parNorm_zero_order, parNorm, hw, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), hK, ENNReal.coe_mul]
    refine (mul_assoc _ _ _).trans_le ((mul_le_mul_right h _).trans_eq ?_)
    rw [ENNReal.ofNNReal_toNNReal]
    ring
  have hg2 : ∫⁻ s in Ioo 0 S, g (s / 2) ^ 2 * ENNReal.ofReal s⁻¹ ≤
      ∫⁻ s in Ioo 0 S, g s ^ 2 * ENNReal.ofReal s⁻¹ := by
    rw [lintegral_half (fun u => g u ^ 2) S]
    rcases le_or_gt S 0 with hS | hS
    · rw [Ioo_eq_empty (by linarith : ¬(0 : ℝ) < S / 2)]
      simp
    · exact lintegral_mono_set (Ioo_subset_Ioo_right (half_le_self hS.le))
  rw [scaleNorm_two_eq (aemeasurable_sum_parNorm hG _ _),
    scaleNorm_two_eq (aemeasurable_sum_parNorm hG _ _)]
  have hK2 : (K : ℝ≥0∞) = ((K : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hK2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine le_trans ?_ (mul_le_mul_right hg2 _)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  rw [← mul_assoc, ← mul_pow]
  gcongr
  exact hpt s hs

/-- Averaging: a bound `a ≤ C ∑_j ‖G_j(r)‖₂` for all `r ∈ (S/4, S/2)` gives
`a ≤ C (4/S)^{1/2} ‖s^{1/2} G‖_{L²_{ds/s} L²}`. -/
private lemma le_scaleNorm_of_le_slices {S : ℝ} (hS : 0 < S) {G : Fin 2 → HPlane → ℂ}
    (hG : ∀ j, IsBoundedHeat S (G j)) {a : ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ r ∈ Ioo (S / 4) (S / 2),
      a ≤ C * ∑ j, eLpNorm (fun x : Plane => G j (r, x)) 2 volume) :
    a ≤ C * ENNReal.ofReal (√(4 / S)) *
      scaleNorm (Ioo 0 S) 2 (fun s => ∑ j, parNorm 0 (1 / 2) 0 2 (G j) s) := by
  set g : ℝ → ℝ≥0∞ := fun s => ∑ j, parNorm 0 (1 / 2) 0 2 (G j) s with hg
  have hsub : Ioo (S / 4) (S / 2) ⊆ Ioo 0 S :=
    Ioo_subset_Ioo (by positivity) (half_le_self hS.le)
  have hpt : ∀ r ∈ Ioo (S / 4) (S / 2),
      a ^ 2 ≤ (C : ℝ≥0∞) ^ 2 * (g r ^ 2 * ENNReal.ofReal r⁻¹) := by
    intro r hr
    have hr0 : 0 < r := (hsub hr).1
    have hgr : g r = ENNReal.ofReal (√r) *
        ∑ j, eLpNorm (fun x : Plane => G j (r, x)) 2 volume := by
      simp only [hg, parNorm_zero_order, Finset.mul_sum, Real.sqrt_eq_rpow]
    have h1 : ENNReal.ofReal (√r) ^ 2 * ENNReal.ofReal r⁻¹ = 1 := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hr0.le,
        ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    refine (pow_le_pow_left₀ zero_le (h r hr) 2).trans_eq ?_
    rw [hgr, mul_pow, mul_pow, mul_right_comm (ENNReal.ofReal (√r) ^ 2), h1, one_mul]
  have hint : a ^ 2 * ENNReal.ofReal (S / 4) ≤
      (C : ℝ≥0∞) ^ 2 * ∫⁻ s in Ioo 0 S, g s ^ 2 * ENNReal.ofReal s⁻¹ := by
    have hvol : volume (Ioo (S / 4) (S / 2)) = ENNReal.ofReal (S / 4) := by
      rw [Real.volume_Ioo]
      ring_nf
    rw [← hvol, ← setLIntegral_const, ← lintegral_const_mul' _ _
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    exact (setLIntegral_mono' measurableSet_Ioo hpt).trans (lintegral_mono_set hsub)
  have h4 : ENNReal.ofReal (√(4 / S)) ^ 2 * ENNReal.ofReal (S / 4) = 1 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      show 4 / S * (S / 4) = 1 by field_simp, ENNReal.ofReal_one]
  have hsq : ∀ b : ℝ≥0∞, b = (b ^ 2) ^ (1 / 2 : ℝ) := fun b => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [scaleNorm_two_eq (aemeasurable_sum_parNorm hG _ _), hsq a,
    hsq (C * ENNReal.ofReal (√(4 / S))), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc a ^ 2 = ENNReal.ofReal (√(4 / S)) ^ 2 * (a ^ 2 * ENNReal.ofReal (S / 4)) := by
        rw [mul_left_comm, h4, mul_one]
    _ ≤ ENNReal.ofReal (√(4 / S)) ^ 2 *
          ((C : ℝ≥0∞) ^ 2 * ∫⁻ s in Ioo 0 S, g s ^ 2 * ENNReal.ofReal s⁻¹) :=
        mul_le_mul_right hint _
    _ = _ := by ring

/-- Smoothing up to the final heat-time: on `[3S/4, S)` the norms with `n` derivatives are
controlled by `‖s^{1/2} G‖_{L²_{ds/s} L²}`. -/
theorem supNorm_parNorm_le_of_heat (n : ℕ) {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (G : Fin 2 → HPlane → ℂ), (∀ j, IsBoundedHeat S (G j)) →
    supNorm (Ico (3 * S / 4) S) (fun s => ∑ j, parNorm 0 0 n 2 (G j) s) ≤
      C * scaleNorm (Ioo 0 S) 2 (fun s => ∑ j, parNorm 0 (1 / 2) 0 2 (G j) s) := by
  obtain ⟨C, hC⟩ := sum_eLpNorm_iterCovD_le_of_heat n
  set K : ℝ≥0 := Real.toNNReal (4 ^ ((n : ℝ) / 2)) * C with hK
  refine ⟨K * Real.toNNReal (√(4 / S)), fun G hG => ?_⟩
  refine iSup₂_le fun s hs => ?_
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  rw [ENNReal.coe_mul]
  refine le_scaleNorm_of_le_slices hS hG fun r hr => ?_
  have hr0 : 0 < r := lt_trans (by positivity) hr.1
  have hrs : r < s := by linarith [hr.2, hs.1]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hC S (G j) r s (hG j) hr0 hrs hs.2
  have hw : s ^ (0 + (n : ℝ) / 2) ≤ 4 ^ ((n : ℝ) / 2) * (s - r) ^ ((n : ℝ) / 2) := by
    rw [zero_add, ← Real.mul_rpow (by norm_num) (sub_pos.2 hrs).le]
    exact Real.rpow_le_rpow hs0.le (by linarith [hr.2, hs.1, hs.2]) (by positivity)
  unfold parNorm
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc, hK, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right h _

end Magnetic
