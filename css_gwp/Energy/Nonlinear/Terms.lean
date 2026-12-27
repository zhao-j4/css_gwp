module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.BilinearInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Weighted product estimates on a slice

Hölder and bilinear interpolation estimates on the plane for smooth fields, with powers of the
heat-time `s` as weights. They are used for the right side of the covariant Schrödinger equation
(Proposition 9.3).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The weight `s^α` in `ℝ≥0∞`. -/
@[expose] noncomputable def parWeight (s α : ℝ) : ℝ≥0∞ := ENNReal.ofReal (s ^ α)

/-- The weights multiply. -/
theorem parWeight_add {s : ℝ} (hs : 0 < s) (α β : ℝ) :
    parWeight s (α + β) = parWeight s α * parWeight s β := by
  rw [parWeight, Real.rpow_add hs, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  rfl

/-- The weight of order zero is one. -/
theorem parWeight_zero (s : ℝ) : parWeight s 0 = 1 := by
  simp [parWeight]

/-- Hölder's inequality `L^∞ × L²`, with weights. -/
theorem weighted_mul_top_le {s α β γ : ℝ} (hs : 0 < s) (hγ : α + β = γ) {f g : Plane → ℂ}
    (hf : Continuous f) {X Y : ℝ≥0∞} (h1 : parWeight s α * eLpNorm f ⊤ volume ≤ X)
    (h2 : parWeight s β * eLpNorm g 2 volume ≤ Y) :
    parWeight s γ * eLpNorm (fun x => f x * g x) 2 volume ≤ X * Y := by
  have h3 : eLpNorm (fun x => f x * g x) 2 volume ≤
      eLpNorm f ⊤ volume * eLpNorm g 2 volume :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := f) 2 hf.aestronglyMeasurable
  rw [← hγ, parWeight_add hs]
  refine (mul_le_mul_right h3 _).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul' h1 h2

/-- The covariant derivatives of a smooth field are smooth. -/
theorem contDiff_iterCovD_plane {a : Plane → Plane →L[ℝ] ℝ} {u : Plane → ℂ}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterCovD a e J u) :=
  contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hu.contDiffOn e J)

/-- Bilinear interpolation for two covariant derivatives of smooth fields, with two independent
connections. -/
theorem weighted_bilinear_le : ∃ C : ℝ≥0, ∀ (s α β γ : ℝ) (a b : Plane → Plane →L[ℝ] ℝ)
    (u v : Plane → ℂ) (p q : List (Fin 2)) (X0 X1 Y0 Y1 : ℝ≥0∞), 0 < s → α + β + 1 / 2 = γ →
    ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    eLpNorm (iterCovD a e p u) 2 volume ≠ ⊤ → eLpNorm (iterCovD b e q v) 2 volume ≠ ⊤ →
    parWeight s α * eLpNorm (iterCovD a e p u) 2 volume ≤ X0 →
    (∀ j, parWeight s (α + 1 / 2) * eLpNorm (iterCovD a e (j :: p) u) 2 volume ≤ X1) →
    parWeight s β * eLpNorm (iterCovD b e q v) 2 volume ≤ Y0 →
    (∀ j, parWeight s (β + 1 / 2) * eLpNorm (iterCovD b e (j :: q) v) 2 volume ≤ Y1) →
    parWeight s γ * eLpNorm (fun x => iterCovD a e p u x * iterCovD b e q v x) 2 volume ≤
      C * (2 * X1 * Y0 + X0 * (2 * Y1)) := by
  obtain ⟨C, hC⟩ := bilinear_interpolation
  refine ⟨C, fun s α β γ a b u v p q X0 X1 Y0 Y1 hs hγ ha hb hu hv hUf hVf h0 h1 h2 h3 => ?_⟩
  set U := iterCovD a e p u with hU
  set V := iterCovD b e q v with hV
  have hUm : MemLp U 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hUf.lt_top
  have hVm : MemLp V 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hVf.lt_top
  have hw : ∀ (c : Plane → Plane →L[ℝ] ℝ) (w : Plane → ℂ) (r : List (Fin 2)),
      ContDiff ℝ ∞ c → ContDiff ℝ ∞ w → ∀ j,
        HasWeakCovD univ c (e j) (iterCovD c e r w) (iterCovD c e (j :: r) w) :=
    fun c w r hc hw j => (isCovJet_of_contDiff hc hw (r.length + 1)).cons j r (by omega)
  have h := hC 1 a b U V _ _ one_pos hUm hVm (hw a u p ha hu) (hw b v q hb hv)
  simp only [Real.one_rpow, Complex.ofReal_one, one_mul] at h
  have e1 : γ = (α + 1 / 2) + β := by rw [← hγ]; ring
  have e2 : γ = α + (β + 1 / 2) := by rw [← hγ]; ring
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_left_comm, mul_add]
  refine mul_le_mul_right (add_le_add ?_ ?_) _
  · rw [e1, parWeight_add hs, mul_mul_mul_comm, Finset.mul_sum, Fin.sum_univ_two, two_mul X1]
    exact mul_le_mul' (add_le_add (h1 0) (h1 1)) h2
  · rw [e2, parWeight_add hs, mul_mul_mul_comm, Finset.mul_sum, Fin.sum_univ_two, two_mul Y1]
    exact mul_le_mul' h0 (add_le_add (h3 0) (h3 1))

/-- With the zero connection the covariant derivatives of a real function are its derivatives. -/
theorem iterCovD_zero_conn_ofReal {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (J : List (Fin 2)) :
    iterCovD 0 e J (fun x => (f x : ℂ)) = fun x => ((iterD e J f x : ℝ) : ℂ) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have hd : DifferentiableAt ℝ (iterD e J f) x :=
      (contDiffOn_univ.1
        (contDiffOn_iterD isOpen_univ hf.contDiffOn e J)).contDiffAt.differentiableAt
        (by simp)
    have h : HasFDerivAt (fun y => ((iterD e J f y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (iterD e J f) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
    rw [iterCovD_cons, ih, covD_apply, h.fderiv]
    simp [iterD_cons]

end Magnetic
