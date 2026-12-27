module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.CovariantIdentities

/-!
# The abelian Yang–Mills heat flow

For a solution `F_{sj} = ∂^ℓ F_{ℓj}` on `(0, S) × ℝ²` (in any gauge) the magnetic field solves the
heat equation, `F_{sj}` is divergence free, and the spatial covariant derivatives commute with
`𝐃_s - 𝐃^ℓ𝐃_ℓ` up to a term `F · 𝐃`.

## Main statements

* `curv_es_ex_zero`, `curv_es_ex_one`: `F_{s1} = -∂_2 F₁₂` and `F_{s2} = ∂_1 F₁₂`.
* `magField_heat`: `(∂_s - Δ) F₁₂ = 0`.
* `curv_es_div_free`: `∂^j F_{sj} = 0`.
* `parOp_commutator`: `[𝐃_j, 𝐃_s - 𝐃^ℓ𝐃_ℓ] = 2i F_j^ℓ 𝐃_ℓ`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

variable {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}

private theorem slab_mem_nhds {z : HPlane} (hz : z ∈ slab S) : slab S ∈ 𝓝 z :=
  (isOpen_Ioo.prod isOpen_univ).mem_nhds hz

/-- The Yang–Mills heat flow in coordinates: `F_{s1} = -∂_2 F₁₂`. -/
theorem curv_es_ex_zero (hA : IsYMHeatFlow S A) {z : HPlane} (hz : z ∈ slab S) :
    curv A es (ex 0) z = -fderiv ℝ (magField A) z (ex 1) := by
  rw [hA.eq z hz 0, Fin.sum_univ_two, curv_self, curv_antisymm A (ex 1) (ex 0), fderiv_fun_neg]
  simp only [fderiv_zero, Pi.zero_apply, zero_apply, zero_add, neg_apply]
  rfl

/-- The Yang–Mills heat flow in coordinates: `F_{s2} = ∂_1 F₁₂`. -/
theorem curv_es_ex_one (hA : IsYMHeatFlow S A) {z : HPlane} (hz : z ∈ slab S) :
    curv A es (ex 1) z = fderiv ℝ (magField A) z (ex 0) := by
  rw [hA.eq z hz 1, Fin.sum_univ_two, curv_self]
  simp only [fderiv_zero, Pi.zero_apply, zero_apply, add_zero]
  rfl

/-- The magnetic field solves the heat equation, `(∂_s - Δ) F₁₂ = 0` (paper: `eq:F12-heat`). -/
theorem magField_heat {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A) {z : HPlane}
    (hz : z ∈ slab S) : fderiv ℝ (magField A) z es - lap ex (magField A) z = 0 := by
  have hA2 : ContDiffAt ℝ 2 A z := (hA.smooth.contDiffAt (slab_mem_nhds hz)).of_le (by simp)
  have h0 : curv A es (ex 0) =ᶠ[𝓝 z] fun y => -fderiv ℝ (magField A) y (ex 1) := by
    filter_upwards [slab_mem_nhds hz] with y hy using curv_es_ex_zero hA hy
  have h1 : curv A es (ex 1) =ᶠ[𝓝 z] fun y => fderiv ℝ (magField A) y (ex 0) := by
    filter_upwards [slab_mem_nhds hz] with y hy using curv_es_ex_one hA hy
  have hB : fderiv ℝ (magField A) z es =
      fderiv ℝ (curv A es (ex 1)) z (ex 0) - fderiv ℝ (curv A es (ex 0)) z (ex 1) :=
    bianchi hA2 es (ex 0) (ex 1)
  rw [hB, h0.fderiv_eq, h1.fderiv_eq, fderiv_fun_neg, lap, Fin.sum_univ_two, neg_apply]
  ring

/-- `F_{sj}` is divergence free, `∂^j F_{sj} = 0` (paper: `eq:Fsj-transport`). -/
theorem curv_es_div_free {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A) {z : HPlane}
    (hz : z ∈ slab S) : ∑ j, fderiv ℝ (curv A es (ex j)) z (ex j) = 0 := by
  have hF : ContDiffAt ℝ 2 (magField A) z :=
    contDiffAt_curv (hA.smooth.contDiffAt (slab_mem_nhds hz)) (by norm_num) (ex 0) (ex 1)
  have h0 : curv A es (ex 0) =ᶠ[𝓝 z] fun y => -fderiv ℝ (magField A) y (ex 1) := by
    filter_upwards [slab_mem_nhds hz] with y hy using curv_es_ex_zero hA hy
  have h1 : curv A es (ex 1) =ᶠ[𝓝 z] fun y => fderiv ℝ (magField A) y (ex 0) := by
    filter_upwards [slab_mem_nhds hz] with y hy using curv_es_ex_one hA hy
  rw [Fin.sum_univ_two, h0.fderiv_eq, h1.fderiv_eq, fderiv_fun_neg, neg_apply,
    fderiv_apply_comm hF (ex 0) (ex 1)]
  ring

/-- `[𝐃_j, 𝐃_s - 𝐃^ℓ𝐃_ℓ] = 2i F_j^ℓ 𝐃_ℓ` (paper: `eq:parabolic-commute`). -/
theorem parOp_commutator {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    {U : HPlane → ℂ} (hU : ContDiffOn ℝ ∞ U (slab S)) {z : HPlane} (hz : z ∈ slab S) (j : Fin 2) :
    covD A (ex j) (parOp A U) z - parOp A (covD A (ex j) U) z =
      2 * Complex.I * ∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) U z := by
  have hAz := hA.smooth.contDiffAt (slab_mem_nhds hz)
  have hUz := hU.contDiffAt (slab_mem_nhds hz)
  have hA1 : DifferentiableAt ℝ A z := hAz.differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (covD A es U) z :=
    differentiableAt_covD hA1 (hUz.of_le (by simp)) es
  have h2 : DifferentiableAt ℝ (covLap A ex U) z :=
    (contDiffAt_covLap (n := 1) (hAz.of_le (by simp)) hUz (by norm_num) ex).differentiableAt
      (by norm_num)
  have c1 := covD_commutator hA1 (hUz.of_le (by simp)) (ex j) es
  have c2 := covLap_commutator (hAz.of_le (by simp)) (hUz.of_le (by simp)) ex (ex j)
  have c3 : curv A (ex j) es z = ∑ l, fderiv ℝ (curv A (ex j) (ex l)) z (ex l) := by
    rw [curv_antisymm A (ex j) es]
    beta_reduce
    rw [hA.eq z hz j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [curv_antisymm A (ex j) (ex l), fderiv_fun_neg, neg_apply]
  have h3 : covD A (ex j) (parOp A U) z =
      covD A (ex j) (covD A es U) z - covD A (ex j) (covLap A ex U) z := covD_sub h1 h2 (ex j)
  rw [h3, parOp_apply]
  rw [c3] at c1
  linear_combination c1 - c2

end Magnetic
