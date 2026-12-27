module

public import css_gwp.Configurations.Examples.Polar
public import css_gwp.Configurations.Examples.Calculus
public import css_gwp.Configurations.Examples.Membership
public import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv

/-!
# Appendix B.1: examples of smooth configurations

The configurations `(A^{(n,α,γ)}, φ^{(n,α,γ)})`: polar coordinates, the angular covariant derivative,
membership in `𝔈^∞` (Proposition B.1), the divergence and the Coulomb gauge (Proposition B.2).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The definition of the example in polar coordinates: `A_r = 0`, `A_θ = (1 - ρ)(n + α cos θ)` and
`φ = (1 - ρ) e^{i log^γ(2 + r)} e^{i(nθ + α sin θ)}`. -/
theorem example_polar (ρ : ℝ → ℝ) (n : ℤ) (α γ : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    exConn ρ n α 0 (polar r θ) * Real.cos θ + exConn ρ n α 1 (polar r θ) * Real.sin θ = 0 ∧
      exConn ρ n α 0 (polar r θ) * (-(r * Real.sin θ)) +
        exConn ρ n α 1 (polar r θ) * (r * Real.cos θ) = (1 - ρ r) * (n + α * Real.cos θ) ∧
      exScalar ρ n α γ (polar r θ) =
        ((1 - ρ r : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.log (2 + r) ^ γ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((n * θ + α * Real.sin θ : ℝ) : ℂ)) := by
  have h0 : polar r θ 0 = r * Real.cos θ := by simp [polar]
  have h1 : polar r θ 1 = r * Real.sin θ := by simp [polar]
  have hn : ‖polar r θ‖ = r := by
    have h : ‖polar r θ‖ ^ 2 = r ^ 2 := by
      rw [plane_norm_sq, h0, h1]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 h
  have hr0 : r ≠ 0 := hr.ne'
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hc : r * Real.cos θ / r = Real.cos θ := by field_simp
  have hs : r * Real.sin θ / r = Real.sin θ := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [exConn, one_ne_zero, ite_true, ite_false, h0, h1, hn]
    ring
  · simp only [exConn, one_ne_zero, ite_true, ite_false, h0, h1, hn, hc]
    field_simp
    linear_combination ((1 - ρ r) * (n + α * Real.cos θ)) * Real.cos_sq_add_sin_sq θ
  · have hu : (((r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r * Real.sin θ : ℝ) : ℂ)) / (r : ℂ) =
        Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I]
      push_cast
      field_simp
    have he : Complex.exp (Complex.I * ((n * θ + α * Real.sin θ : ℝ) : ℂ)) =
        Complex.exp (θ * Complex.I) ^ n *
          Complex.exp (Complex.I * ((α * Real.sin θ : ℝ) : ℂ)) := by
      rw [← Complex.exp_intCast_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [exScalar, h0, h1, hn, hs, hu]
    rw [he]
    ring

/-- The angular covariant derivative `𝐃_θ φ = x₁ 𝐃₂φ - x₂ 𝐃₁φ` of the example. It vanishes
where `ρ = 0` or `ρ = 1`, in particular for large `|x|`, but not identically. -/
theorem example_angular {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α γ : ℝ) (x : Plane) :
    (x 0 : ℂ) * covD (conn (exConn ρ n α)) (e 1) (exScalar ρ n α γ) x -
        (x 1 : ℂ) * covD (conn (exConn ρ n α)) (e 0) (exScalar ρ n α γ) x =
      Complex.I * ((ρ ‖x‖ * (n + α * (x 0 / ‖x‖)) : ℝ) : ℂ) * exScalar ρ n α γ x := by
  by_cases hx : x = 0
  · subst hx
    simp [exScalar, hρ.eq_one 0 (by simp)]
  have hτ : x 0 * exTau 1 x - x 1 * exTau 0 x = 1 := by
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp only [exTau, one_ne_zero, ite_true, ite_false]
    field_simp
    linear_combination -plane_norm_sq x
  have hτC : (x 0 : ℂ) * (exTau 1 x : ℂ) - (x 1 : ℂ) * (exTau 0 x : ℂ) = 1 := by
    exact_mod_cast hτ
  rw [covD_exScalar hρ.smooth n α γ hx, covD_exScalar hρ.smooth n α γ hx, exScalar_eq]
  push_cast
  linear_combination (Complex.I * (1 - (ρ ‖x‖ : ℂ)) * (ρ ‖x‖ : ℂ) *
    ((n : ℂ) + (α : ℂ) * ((x 0 : ℂ) / (‖x‖ : ℂ))) * exPhase n α γ x) * hτC

/-- The divergence of the example, `∂^j A_j = -α (1 - ρ) sin θ / r²`. -/
theorem example_div {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α : ℝ) (x : Plane) :
    ∑ j, fderiv ℝ (exConn ρ n α j) x (e j) = -(α * (1 - ρ ‖x‖) * (x 1 / ‖x‖) / ‖x‖ ^ 2) := by
  by_cases hx : x = 0
  · have h : ∀ j : Fin 2, fderiv ℝ (exConn ρ n α j) x = 0 := fun j => by
      have : exConn ρ n α j =ᶠ[𝓝 x] fun _ => 0 := by
        refine ((isOpen_lt continuous_norm continuous_const).eventually_mem
          (show ‖x‖ < 1 by simp [hx])).mono fun y hy => ?_
        simp [exConn, hρ.eq_one ‖y‖ (by rw [abs_norm]; exact le_of_lt hy)]
      rw [this.fderiv_eq, fderiv_const_apply]
    rw [Fin.sum_univ_two, h, h]
    simp [hx]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hsq := plane_norm_sq x
  rw [Fin.sum_univ_two, (hasGrad_exConn hρ.smooth n α 0 hx).fderiv_e,
    (hasGrad_exConn hρ.smooth n α 1 hx).fderiv_e]
  simp only [exTau, one_ne_zero, zero_ne_one, ite_true, ite_false]
  field_simp
  ring

/-- Proposition B.2: the example is in Coulomb gauge if and only if `α = 0`. -/
theorem example_coulomb_iff {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α : ℝ) :
    (∀ x, ∑ j, fderiv ℝ (exConn ρ n α j) x (e j) = 0) ↔ α = 0 := by
  refine ⟨fun h => ?_, fun h x => by rw [example_div hρ, h]; simp⟩
  obtain ⟨R, hR⟩ := hρ.eq_zero
  set r := max R 1 with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn : ‖polar r (Real.pi / 2)‖ = r := by
    have h : ‖polar r (Real.pi / 2)‖ ^ 2 = r ^ 2 := by
      rw [plane_norm_sq]
      simp [polar]
    exact (pow_left_inj₀ (norm_nonneg _) hr0.le two_ne_zero).1 h
  have h1 : polar r (Real.pi / 2) 1 = r := by simp [polar]
  have := h (polar r (Real.pi / 2))
  rw [example_div hρ, hn, h1, hR r (le_max_left _ _), div_self hr0.ne', neg_eq_zero,
    div_eq_zero_iff] at this
  simpa [hr0.ne'] using this

/-- For large `r` the magnetic field of the example vanishes. -/
theorem exConn_curl_eq_zero {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α : ℝ) :
    ∃ R : ℝ, ∀ x : Plane, R < ‖x‖ →
      fderiv ℝ (exConn ρ n α 1) x (e 0) - fderiv ℝ (exConn ρ n α 0) x (e 1) = 0 := by
  obtain ⟨R, hR⟩ := hρ.eq_zero
  refine ⟨max R 0, fun x hx => ?_⟩
  have hRx : R < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hx)
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  have hd : deriv ρ ‖x‖ = 0 := by
    have : ρ =ᶠ[𝓝 ‖x‖] fun _ => 0 :=
      (eventually_gt_nhds hRx).mono fun s hs => hR s hs.le
    rw [this.deriv_eq, deriv_const]
  have hsq := plane_norm_sq x
  rw [(hasGrad_exConn hρ.smooth n α 1 hx0).fderiv_e,
    (hasGrad_exConn hρ.smooth n α 0 hx0).fderiv_e, hR _ hRx.le, hd]
  simp only [exTau, one_ne_zero, zero_ne_one, ite_true, ite_false]
  field_simp
  linear_combination (2 * n * ‖x‖ + 3 * α * x 0) * hsq

/-- Iterated derivatives of a compactly supported function have compact support. -/
theorem hasCompactSupport_iterD {f : Plane → ℝ} (hf : HasCompactSupport f)
    (J : List (Fin 2)) : HasCompactSupport (iterD e J f) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact ih.fderiv_apply ℝ (e j)

/-- Proposition B.1. The restrictions `0 ≤ α ≤ 1/1000` of the paper are not needed. -/
theorem example_smooth {ρ : ℝ → ℝ} (hρ : IsCutoff ρ) (n : ℤ) (α : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 / 2) : ∃ X : FEConfig, X.a = exConn ρ n α ∧ X.φ = exScalar ρ n α γ ∧
      IsSmoothConfig X ∧ (∀ k, ContDiff ℝ ∞ (X.a k)) ∧ ContDiff ℝ ∞ X.φ ∧
      (∃ R, ∀ x, R ≤ ‖x‖ → X.F x = 0 ∧ 1 - ‖X.φ x‖ ^ 2 = 0) := by
  -- `0 ≤ γ` is not needed here
  have _ := hγ0
  set a : Fin 2 → Plane → ℝ := exConn ρ n α with ha_def
  set φ : Plane → ℂ := exScalar ρ n α γ with hφ_def
  have ha : ∀ k, ContDiff ℝ ∞ (a k) := contDiff_exConn hρ n α
  have hφ : ContDiff ℝ ∞ φ := contDiff_exScalar hρ n α γ
  have hA : ContDiff ℝ ∞ (conn a) :=
    ContDiff.sum fun k _ => (ha k).smul contDiff_const
  set da : Fin 2 → Fin 2 → Plane → ℝ := fun j k x => fderiv ℝ (a k) x (e j) with hda_def
  set F : Plane → ℝ := fun x => da 0 1 x - da 1 0 x with hF_def
  have hda : ∀ j k, ContDiff ℝ ∞ (da j k) := fun j k =>
    ((ha k).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hF : ContDiff ℝ ∞ F := (hda 0 1).sub (hda 1 0)
  set G : Plane → ℝ := gaussTension φ F with hG_def
  have hcharge : ContDiff ℝ ∞ fun x => 1 - ‖φ x‖ ^ 2 := contDiff_const.sub (hφ.norm_sq ℝ)
  have hG : ContDiff ℝ ∞ G := (hcharge.div_const 2).sub hF
  -- the region where the cutoff vanishes
  obtain ⟨R₀, hR₀⟩ := hρ.eq_zero
  obtain ⟨R₁, hR₁⟩ := exConn_curl_eq_zero hρ n α
  set R : ℝ := max (max 1 R₀) (R₁ + 1) with hR_def
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRρ : ∀ r, R ≤ r → ρ r = 0 := fun r hr =>
    hR₀ r ((le_max_right _ _).trans ((le_max_left _ _).trans hr))
  have hx0 : ∀ x : Plane, R ≤ ‖x‖ → x ≠ 0 := fun x hx => norm_pos_iff.1 (by linarith)
  have hmod : ∀ x : Plane, R ≤ ‖x‖ → ‖φ x‖ = 1 := fun x hx => by
    rw [hφ_def, exScalar_eq, hRρ _ hx, sub_zero, Complex.ofReal_one, one_mul,
      norm_exPhase n α γ (hx0 x hx)]
  have hfar : ∀ x : Plane, R ≤ ‖x‖ → F x = 0 ∧ 1 - ‖φ x‖ ^ 2 = 0 := fun x hx => by
    refine ⟨hR₁ x ?_, by rw [hmod x hx]; ring⟩
    have : R₁ + 1 ≤ R := le_max_right _ _
    linarith
  have hsupp : ∀ f : Plane → ℝ, (∀ x : Plane, R ≤ ‖x‖ → f x = 0) → HasCompactSupport f :=
    fun f hf => HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R) fun x hx =>
      hf x (le_of_lt (by simpa using hx))
  have hFs : HasCompactSupport F := hsupp F fun x hx => (hfar x hx).1
  have hGs : HasCompactSupport G := hsupp G fun x hx => by
    simp only [hG_def, gaussTension, (hfar x hx).1, (hfar x hx).2]; ring
  have hcs : HasCompactSupport fun x => 1 - ‖φ x‖ ^ 2 := hsupp _ fun x hx => (hfar x hx).2
  -- the covariant derivatives
  set U : List (Fin 2) → Plane → ℂ := fun J => iterCovD (conn a) e J φ with hU_def
  have hUc : ∀ J, Continuous (U J) := fun J =>
    (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ hA.contDiffOn hφ.contDiffOn e J)).continuous
  have hwc : Continuous fun x : Plane => exW γ ‖x‖ := by
    have h2 : ∀ x : Plane, (2 + ‖x‖) ≠ 0 := fun x => by positivity
    exact (((continuous_const.add continuous_norm).log h2).rpow_const fun x =>
      Or.inl (log_two_add_pos (norm_nonneg x)).ne').mul
        ((continuous_const.add continuous_norm).inv₀ h2)
  have hUmem : ∀ J, J ≠ [] → MemLp (U J) 2 volume := by
    rintro (_ | ⟨j, J⟩) hJ
    · exact absurd rfl hJ
    obtain ⟨q, hq, hqe⟩ := iterCovD_exScalar_eq hρ n α (γ := γ) hR1 hRρ j J
    obtain ⟨C, -, hC⟩ := hq.bounded (by linarith)
    refine memLp_of_le_weight (hUc _) hwc (fun x => exW_pos γ (norm_nonneg x))
      (memLp_two_exW hγ) (R := R) (C := C) fun x hx => ?_
    have hw := exW_pos γ (norm_nonneg x)
    simp only [hU_def, ha_def, hφ_def]
    rw [hqe x hx, ← hφ_def, norm_mul, norm_mul, hmod x hx.le, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hw.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x (hR1.trans hx.le)) hw.le
  -- decay of the potential
  have hdecay : ∀ k : Fin 2, MemLp (a k) 4 volume ∧ ∀ j, MemLp (da j k) 2 volume := by
    intro k
    obtain ⟨S, C, hS, h⟩ := exConn_decay hρ n α k
    have hinv : ∀ x : Plane, S < ‖x‖ → 0 ≤ C ∧ ‖x‖⁻¹ ≤ 2 * (1 + ‖x‖)⁻¹ := fun x hx => by
      have h1 : 1 ≤ ‖x‖ := hS.trans hx.le
      have h0 : 0 < ‖x‖ := by linarith
      refine ⟨?_, ?_⟩
      · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h x hx).1) (inv_pos.2 h0)
      · rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h0 (by positivity)]
        linarith
    have hc1 : Continuous fun x : Plane => (1 + ‖x‖)⁻¹ :=
      (continuous_const.add continuous_norm).inv₀ fun x : Plane =>
        (show (0 : ℝ) < 1 + ‖x‖ by positivity).ne'
    have hp : ∀ x : Plane, (0 : ℝ) < (1 + ‖x‖)⁻¹ := fun x => inv_pos.2 (by positivity)
    refine ⟨?_, fun j => ?_⟩
    · refine memLp_of_le_weight (ha k).continuous hc1 hp
        memLp_four_inv_one_add (R := S) (C := 2 * C) fun x hx => ?_
      obtain ⟨hC, h2⟩ := hinv x hx
      refine (h x hx).1.trans ?_
      rw [mul_comm 2 C, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hC
    · refine memLp_of_le_weight (g := fun x : Plane => (1 + ‖x‖)⁻¹ * (1 + ‖x‖)⁻¹)
        (hda j k).continuous (hc1.mul hc1) (fun x => mul_pos (hp x) (hp x))
        memLp_two_inv_one_add_sq (R := S) (C := 4 * C) fun x hx => ?_
      obtain ⟨hC, h2⟩ := hinv x hx
      refine ((h x hx).2 j).trans ?_
      have : ‖x‖⁻¹ * ‖x‖⁻¹ ≤ (2 * (1 + ‖x‖)⁻¹) * (2 * (1 + ‖x‖)⁻¹) :=
        mul_le_mul h2 h2 (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left this hC).trans_eq (by ring)
  have hweak : ∀ {f : Plane → ℝ}, ContDiff ℝ ∞ f → ∀ v : Plane,
      HasWeakDeriv univ v f (fun x => fderiv ℝ f x v) := fun hf v =>
    hasWeakDeriv_of_contDiffOn isOpen_univ (hf.of_le (by exact_mod_cast le_top)).contDiffOn v
  have hjet := isCovJet_of_contDiff hA hφ
  let X : FEConfig :=
    { a := a
      φ := φ
      da := da
      Dφ := fun j => U [j]
      dG := fun j x => fderiv ℝ G x (e j)
      weak_da := fun j k => hweak (ha k) (e j)
      weak_Dφ := fun j => (hjet 1).cons j [] (by simp)
      weak_dG := fun j => hweak hG (e j)
      memLp_a := fun k => (hdecay k).1
      memLp_da := fun j k => (hdecay k).2 j
      memLp_Dφ := fun j => hUmem [j] (by simp)
      memLp_charge := hcharge.continuous.memLp_of_hasCompactSupport hcs
      memLp_G := hG.continuous.memLp_of_hasCompactSupport hGs
      memLp_dG := fun j =>
        (((hG.fderiv_right (m := ∞) le_rfl).clm_apply
          contDiff_const).continuous).memLp_of_hasCompactSupport (hGs.fderiv_apply ℝ (e j)) }
  refine ⟨X, rfl, rfl, ⟨⟨U, hjet, hUmem⟩, ?_⟩, ha, hφ, R, hfar⟩
  have hV : ∀ J, ContDiff ℝ ∞ (iterD e J F) := fun J =>
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hF.contDiffOn e J)
  exact ⟨fun J => iterD e J F, rfl, fun j J => hweak (hV J) (e j), fun J =>
    (hV J).continuous.memLp_of_hasCompactSupport (hasCompactSupport_iterD hFs J)⟩

end Magnetic
