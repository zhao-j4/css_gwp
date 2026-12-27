module

public import css_gwp.Tension.Main.Slices
public import css_gwp.Tension.Main.Endpoint
public import css_gwp.Tension.MagneticField
public import css_gwp.Tension.Electric
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Proposition 6.1: bounds for the electromagnetic field

The bounds (6.1), (6.2) and (6.3) for a smooth solution of (dP-CSS), from the bounds for the flow at
a fixed time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `‖φ(S)‖_∞ + C log^{1/2}(S/s) D → ‖φ(S)‖_∞` as `s → S⁻`. -/
theorem tendsto_scalar_bound {S : ℝ} (hS : 0 < S) (P D : ℝ≥0∞) (C : ℝ≥0) (hD : D ≠ ⊤) :
    Tendsto (fun s => P + C * ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) * D) (𝓝[<] S)
      (𝓝 P) := by
  have h1 : Tendsto (fun s => Real.log (S / s) ^ (1 / 2 : ℝ)) (𝓝 S) (𝓝 0) := by
    have h2 : Tendsto (fun s => S / s) (𝓝 S) (𝓝 1) := by
      have := ((continuousAt_inv₀ hS.ne').tendsto).const_mul S
      rw [mul_inv_cancel₀ hS.ne'] at this
      simpa only [div_eq_mul_inv] using this
    have h3 := (h2.log one_ne_zero).rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.log_one, Real.zero_rpow (by norm_num)] at h3
  have h4 := ((ENNReal.tendsto_ofReal h1).mono_left (nhdsWithin_le_nhds (s := Iio S)))
  rw [ENNReal.ofReal_zero] at h4
  have h5 := ENNReal.Tendsto.mul_const (b := D)
    (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h4 (Or.inr ENNReal.coe_ne_top)) (Or.inr hD)
  rw [mul_zero, zero_mul] at h5
  simpa using tendsto_const_nhds.add h5

/-- The limit of `C (‖φ(s)‖_∞ D + R)`, with `‖φ(s)‖_∞` replaced by its bound. -/
theorem tendsto_scalar_rhs {S : ℝ} (hS : 0 < S) (P D R : ℝ≥0∞) (C C' : ℝ≥0) (hD : D ≠ ⊤) :
    Tendsto (fun s => (C : ℝ≥0∞) *
        ((P + C' * ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) * D) * D + R)) (𝓝[<] S)
      (𝓝 (C * (P * D + R))) :=
  ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.mul_const (tendsto_scalar_bound hS P D C' hD)
    (Or.inr hD)).add tendsto_const_nhds) (Or.inr ENNReal.coe_ne_top)

/-- **Proposition 6.1, (6.1)** (`eq:F12-Linfty`). -/
theorem magField_uniform (n : ℕ) : ∃ C : ℝ≥0, ∀ (lam T S : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (t s : ℝ), 0 < lam → 0 < T → 0 < S →
    IsSmoothDP lam T S A φ X →
    t ∈ Icc 0 T → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ ((n : ℝ) / 2)) * gradNorm n ⊤ (A.mag t s) ≤
      C * (eLpNorm (dslice φ t s) ⊤ volume ^ 2 +
        min (eLpNorm (gaussTension (dslice φ t s) (A.mag t s)) ⊤ volume)
          (eLpNorm (X t 0).G ⊤ volume) + ENNReal.ofReal S⁻¹) := by
  obtain ⟨C, hC⟩ := core_magField_uniform n
  refine ⟨C, fun lam T S A φ X t s hlam hT hS h ht hs => ?_⟩
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS ht
  obtain ⟨T', hT', hB, -⟩ := hg.flow
  have hsT : s ∈ Ioo 0 T' := ⟨hs.1, hs.2.trans_lt hT'⟩
  have key := hC lam S (X t 0) B ψ s hlam hS hext hs
  have hm : ContDiffOn ℝ ∞ (magField B) (slab T') :=
    contDiffOn_curv (isOpen_Ioo.prod isOpen_univ) hB (ex 0) (ex 1)
  have he : (fun x => magField B (s, x)) = A.mag t s := funext fun x => hg.curv_eq hs 0 1 x
  rw [parNorm_zero_ofReal hm hsT, zero_add, he, hg.eLpNorm_eq hs, hg.gaussField_eq hs] at key
  exact key

/-- **Proposition 6.1, (6.2)** (`eq:nabla-F12-Lp`). -/
theorem magField_Lp (n : ℕ) : ∃ C : ℝ≥0, ∀ (lam T S : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (t s : ℝ) (p : ℝ≥0∞), 0 < lam → 0 < T → 0 < S →
    IsSmoothDP lam T S A φ X →
    t ∈ Icc 0 T → s ∈ Ioc 0 S → 2 ≤ p →
    ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) * gradNorm (n + 1) p (A.mag t s) ≤
      C * (eLpNorm (dslice φ t s) ⊤ volume * ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨C, hC⟩ := core_magField_Lp n
  refine ⟨C, fun lam T S A φ X t s p hlam hT hS h ht hs hp => ?_⟩
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS ht
  obtain ⟨T', hT', hB, -⟩ := hg.flow
  have hsT : s ∈ Ioo 0 T' := ⟨hs.1, hs.2.trans_lt hT'⟩
  have key := hC lam S (X t 0) B ψ s p hlam hS hext hs hp
  have hm : ContDiffOn ℝ ∞ (magField B) (slab T') :=
    contDiffOn_curv (isOpen_Ioo.prod isOpen_univ) hB (ex 0) (ex 1)
  have he : (fun x => magField B (s, x)) = A.mag t s := funext fun x => hg.curv_eq hs 0 1 x
  have hexp : -(p⁻¹).toReal + ((n + 1 : ℕ) : ℝ) / 2 = 1 / 2 - (p⁻¹).toReal + n / 2 := by
    push_cast
    ring
  rwa [parNorm_zero_ofReal hm hsT, he, hexp, hg.eLpNorm_eq hs] at key

/-- **Proposition 6.1, (6.3)** (`eq:Fmunu-Lp`). -/
theorem elec_Lp {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ) (p : ℝ≥0∞), 0 < S →
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S → 2 ≤ p →
    ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) * ∑ j, gradNorm n p (A.elec t s j) ≤
      C * (eLpNorm (dslice φ t s) ⊤ volume * ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) := by
  obtain ⟨C, hC⟩ := core_elec_Lp hlam n
  obtain ⟨C', hC'⟩ := IsSmoothExt.eLpNorm_scalar_top_le
  refine ⟨C, fun T S A φ X t s p hS h ht hs hp => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, E, Ψ, θ, hts, hg, -, -, hE, -⟩ := h.exists_tensionGauge hlam hS ht
  set D := ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume with hD
  have hDtop : D ≠ ⊤ := (X t 0).dNorm_ne_top
  have hint : ∀ r ∈ Ioo 0 S,
      ENNReal.ofReal (r ^ (1 / 2 - (p⁻¹).toReal + n / 2)) * ∑ j, gradNorm n p (A.elec t r j) ≤
        C * (eLpNorm (fun x : Plane => ψ (r, x)) ⊤ volume * D + ENNReal.ofReal S⁻¹) := by
    intro r hr
    have key := hC S (X t 0) B ψ E Ψ r p hS hts hr hp
    have hjet : ∀ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (fun z => (E j z : ℂ)) r =
        ENNReal.ofReal (r ^ (1 / 2 - (p⁻¹).toReal + n / 2)) * gradNorm n p (A.elec t r j) := by
      intro j
      rw [parNorm_zero_ofReal (hts.smooth_E j) hr, (hE r hr).1 j]
    simp only [hjet, ← Finset.mul_sum] at key
    exact key
  rcases hs.2.lt_or_eq with hlt | rfl
  · rw [← hg.eLpNorm_eq hs]
    exact hint s ⟨hs.1, hlt⟩
  · rw [← hg.eLpNorm_eq hs]
    have hel : ∀ r ∈ Icc 0 s, ∀ j, A.elec t r j = fun x => elecBox T s A j (r, (t, x)) :=
      fun r hr j => h.elec_eq_elecBox hr ht j
    simp only [hel s (right_mem_Icc.2 hS.le)]
    refine sum_gradNorm_endpoint hT hS (g := elecBox T s A) (fun j => h.smooth_elecBox hT hS j)
      ht _ n p (tendsto_scalar_rhs hS _ D _ C C' hDtop) ?_
    filter_upwards [Ioo_mem_nhdsLT hS] with r hr
    simp only [← hel r (Ioo_subset_Icc_self hr)]
    refine (hint r hr).trans ?_
    gcongr
    exact hC' lam s (X t 0) B ψ r s hlam hts.ext hr.1 hr.2.le le_rfl

end Magnetic
