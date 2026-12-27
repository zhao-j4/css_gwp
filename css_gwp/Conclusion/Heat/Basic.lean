module

public import css_gwp.Picard.Path.Basic
public import css_gwp.Picard.Energy.Basic
import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import css_gwp.Picard.Energy

/-!
# Energy estimate for the heat equation with a source in divergence form

Helpers for Lemma 11.4: `L²` norms on the slices of a path, and the energy inequality for
`(∂_s - Δ) w = ∂_j f` with `w(0) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The slices of a path in `C^∞([0, T]; H^∞)` are in `L²`. -/
theorem HinfPath.memLp_slice {T : ℝ} (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : MemLp (fun x => f (t, x)) 2 volume :=
  (hf.slice hT t ht).2 []

/-- Energy inequality for `(∂_s - Δ) w = ∂_j f` with `w(0) = 0`:
`‖w(t)‖² + ∫_0^t ‖∇w‖² ≤ ∫_0^t ‖f‖²`. -/
theorem heat_div_energy {T : ℝ} (hT : 0 < T) {w f : HPlane → ℝ} (hw : HinfPath T w)
    (hf : HinfPath T f) (j : Fin 2)
    (h : ∀ z ∈ slab T, fderiv ℝ w z es - lap ex w z = fderiv ℝ f z (ex j))
    (h0 : ∀ x : Plane, w (0, x) = 0) : ∀ t ∈ Icc 0 T,
    (l2N fun x => w (t, x)) ^ 2 +
        ∫ r in (0 : ℝ)..t, ∑ l, (l2N fun x => sderiv l w (r, x)) ^ 2 ≤
      ∫ r in (0 : ℝ)..t, (l2N fun x => f (r, x)) ^ 2 := by
  intro t ht
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hws : ContDiffOn ℝ ∞ w (slab T) := hw.1.mono hsub
  have htT : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have htT' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hwj : ∀ l, HinfPath T (sderiv l w) := fun l => hw.sderiv hT l
  have hfj : HinfPath T (sderiv j f) := hf.sderiv hT j
  have cP : ContinuousOn (fun r => ∑ l, (l2N fun x => sderiv l w (r, x)) ^ 2) (Icc 0 t) :=
    continuousOn_finsetSum _ fun l _ => (((hwj l).continuousOn_l2N hT).mono htT).pow 2
  have cQ : ContinuousOn (fun r => (l2N fun x => f (r, x)) ^ 2) (Icc 0 t) :=
    ((hf.continuousOn_l2N hT).mono htT).pow 2
  have hen := energy_dissipation_le ht.1 (y := fun r => (l2N fun x => w (r, x)) ^ 2)
    (P := fun r => ∑ l, (l2N fun x => sderiv l w (r, x)) ^ 2)
    (Q := fun r => (l2N fun x => f (r, x)) ^ 2)
    (D := fun r => 2 * ∫ x : Plane, w (r, x) * fderiv ℝ w (r, x) es)
    (((hw.continuousOn_l2N hT).mono htT).pow 2) cP cQ
    (fun r hr => hasDerivAt_l2N_sq hT hw r (htT' hr)) (fun r hr => by
      have hrT := htT' hr
      have hrI := Ioo_subset_Icc_self hrT
      set W : Plane → ℝ := fun y => w (r, y) with hWdef
      set Γ : Plane → ℝ := fun y => f (r, y) with hΓdef
      have hW : Hinf W := hw.slice hT r hrI
      have hΓ : Hinf Γ := hf.slice hT r hrI
      have hslice : ∀ x : Plane, fderiv ℝ w (r, x) es =
          (∑ l, fderiv ℝ (fun y => fderiv ℝ W y (e l)) x (e l)) + fderiv ℝ Γ x (e j) := by
        intro x
        have hz : ((r, x) : HPlane) ∈ slab T := ⟨hrT, mem_univ x⟩
        have hlap : lap ex w (r, x) = ∑ l, fderiv ℝ (fun y => fderiv ℝ W y (e l)) x (e l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have h1 : ∀ y : Plane, fderiv ℝ w (r, y) (ex l) = fderiv ℝ W y (e l) :=
            fun y => (fderiv_slice ((hws.contDiffAt (hop.mem_nhds
              (show ((r, y) : HPlane) ∈ slab T from ⟨hrT, mem_univ y⟩))).differentiableAt
                (by simp)) (e l)).symm
          have hd : DifferentiableAt ℝ (fun y => fderiv ℝ w y (ex l)) (r, x) :=
            (((hws.contDiffAt (hop.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
              contDiffAt_const).differentiableAt (by simp)
          rw [← funext h1, fderiv_slice hd]
          rfl
        have hfz : fderiv ℝ f (r, x) (ex j) = fderiv ℝ Γ x (e j) :=
          (sderiv_eq hf.1 j _ hz).symm
        have := h _ hz
        rw [hlap, hfz] at this
        linarith
      have i1 : Integrable fun x => W x *
          ∑ l, fderiv ℝ (fun y => fderiv ℝ W y (e l)) x (e l) :=
        (hW.2 []).integrable_mul (memLp_finsetSum _ fun l _ => hW.2 [l, l])
      have i2 : Integrable fun x => W x * fderiv ℝ Γ x (e j) := (hW.2 []).integrable_mul (hΓ.2 [j])
      have hD : ∫ x : Plane, W x * fderiv ℝ w (r, x) es =
          -(∑ l, (l2N fun x => fderiv ℝ W x (e l)) ^ 2) + -∫ x, fderiv ℝ W x (e j) * Γ x := by
        simp only [hslice, mul_add]
        rw [integral_add i1 i2, integral_mul_lap hW.1 (hW.2 []) (fun l => hW.2 [l])
          (fun l => hW.2 [l, l]),
          integral_mul_fderiv_e (u := W) (v := Γ) j (hW.1.differentiable (by simp))
            (hΓ.1.differentiable (by simp)) (hW.2 []) (hΓ.2 []) (hW.2 [j]) (hΓ.2 [j])]
      have hcs : -∫ x, fderiv ℝ W x (e j) * Γ x ≤ (l2N fun x => fderiv ℝ W x (e j)) * l2N Γ := by
        refine (neg_le_abs _).trans ?_
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        simp only [norm_mul]
        exact integral_norm_mul_le_l2N (hW.2 [j]) (hΓ.2 [])
      have hjj : (l2N fun x => fderiv ℝ W x (e j)) ^ 2 ≤
          ∑ l, (l2N fun x => fderiv ℝ W x (e l)) ^ 2 :=
        Finset.single_le_sum (f := fun l => (l2N fun x => fderiv ℝ W x (e l)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      change 2 * (∫ x : Plane, W x * fderiv ℝ w (r, x) es) +
        (∑ l, (l2N fun x => fderiv ℝ W x (e l)) ^ 2) ≤ (l2N Γ) ^ 2
      rw [hD]
      nlinarith only [hcs, hjj, sq_nonneg ((l2N fun x => fderiv ℝ W x (e j)) - l2N Γ)])
  have e0 : (l2N fun x => w (0, x)) = 0 := by
    simp [h0, l2N]
  simp only [e0] at hen
  simpa using hen

end Magnetic
