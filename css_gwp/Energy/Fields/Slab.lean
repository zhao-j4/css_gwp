module

public import css_gwp.Energy.Defs
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# `covPath` on the open slab

On the open slab the slicewise covariant derivatives `covPath A φ s J` are the iterated covariant
derivatives in time × space for the connection at heat-time `s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- On the open slab iterated covariant derivatives in time × space along spatial directions are
computed on the time slices. -/
private theorem iterCovD_slab_eq_slice {B : HConn} {f : HPlane → ℂ}
    (hB : ContDiffOn ℝ ∞ B (slab T)) (hf : ContDiffOn ℝ ∞ f (slab T)) (J : List (Fin 2)) :
    ∀ w ∈ slab T, iterCovD B ex J f w =
      iterCovD (sliceA B w.1) e J (fun x => f (w.1, x)) w.2 := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    rintro ⟨t, x⟩ hw
    have hO : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
    have hg := contDiffOn_iterCovD hO hB hf ex J
    have hd : DifferentiableAt ℝ (iterCovD B ex J f) (t, x) :=
      (hg.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun y : Plane => iterCovD B ex J f (t, y))
        ((fderiv ℝ (iterCovD B ex J f) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    have he : iterCovD (sliceA B t) e J (fun y => f (t, y)) =
        fun y => iterCovD B ex J f (t, y) :=
      funext fun y => (ih (t, y) ⟨hw.1, mem_univ y⟩).symm
    change covD B (ex j) (iterCovD B ex J f) (t, x) =
      covD (sliceA B t) (e j) (iterCovD (sliceA B t) e J (fun y => f (t, y))) x
    rw [he, covD_apply, covD_apply, h1.fderiv]
    rfl

/-- On the open slab `covPath` is the iterated covariant derivative for the connection at `s`. -/
theorem IsSmoothDP.covPath_eqOn (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S)
    (J : List (Fin 2)) :
    EqOn (covPath A φ s J) (iterCovD (A.atS s) ex J fun w => φ (s, w)) (slab T) := by
  have hmaps : MapsTo (fun w : HPlane => ((s, w) : DSpace)) (slab T) (dboxClosed T S) :=
    fun w hw => ⟨hs, Ioo_subset_Icc_self hw.1, hw.2⟩
  have hin : ContDiffOn ℝ ∞ (fun w : HPlane => ((s, w) : DSpace)) (slab T) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hB : ContDiffOn ℝ ∞ (A.atS s) (slab T) :=
    (h.smooth_A.comp hin hmaps).clm_comp contDiffOn_const
  have hf : ContDiffOn ℝ ∞ (fun w => φ (s, w)) (slab T) := h.smooth_φ.comp hin hmaps
  intro w hw
  exact (iterCovD_slab_eq_slice hB hf J w hw).symm

end Magnetic
