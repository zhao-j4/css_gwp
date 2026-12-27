module

public import css_gwp.Caloric.DyadicSmoothing.Tools
public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GaussTension.Duhamel

/-!
# Section 6: bounds on an `𝔈`-caloric extension up to the endpoint `s = S`

The smoothing estimates of Section 3 are stated on the open interval `(0, S)`. An `𝔈`-caloric
extension on `[0, S]` is an extension on a slightly longer interval
(`IsSmoothExt.exists_longer`), so they hold for every `s ∈ (0, S]`. Here `D₀ = ∑_j ‖𝐃_j φ̄‖₂`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- `D₀² ≤ 4 S⁻¹` on `𝔈(S)`, where `D₀ = ∑_j ‖𝐃_j φ̄‖₂`. -/
theorem IsSmoothExt.dNorm_sq_le {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) :
    (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 ≤ 4 * ENNReal.ofReal S⁻¹ := by
  obtain ⟨hS, -, -, hD, -⟩ := h.basic hlam
  refine (pow_le_pow_left' hD 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, ← Real.rpow_natCast (S ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul hS.le]
  norm_num [Real.rpow_neg_one]

/-- `‖φ(s)‖_∞ < ∞` for every `s ∈ (0, S]`. -/
theorem IsSmoothExt.eLpNorm_scalar_top_ne_top {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig}
    {A : HConn} {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) {s : ℝ} (hs : s ∈ Ioc 0 S) :
    eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≠ ⊤ := by
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨C, hC⟩ := scalar_Linfty hlam
  have hS' := (h'.basic hlam).1
  refine ne_top_of_le_ne_top ?_ (hC (1 / 2) S' X A φ s le_rfl hS' h'.mem h'.toFlow
    ⟨hs.1, hs.2.trans_lt hSS'⟩)
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

/-- Brezis–Gallouët between two heat-times, up to the endpoint: for `0 < r ≤ s ≤ S`,
`‖φ(r)‖_∞ ≤ ‖φ(s)‖_∞ + C log^{1/2}(s/r) D₀`. -/
theorem IsSmoothExt.eLpNorm_scalar_top_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (r s : ℝ), 0 < lam → IsSmoothExt lam S X A φ → 0 < r → r ≤ s → s ≤ S →
    eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume ≤
      eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume +
        C * ENNReal.ofReal (Real.log (s / r) ^ (1 / 2 : ℝ)) *
          ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨C, hC⟩ := brezis_gallouet
  refine ⟨C, fun lam S X A φ r s hlam h hr hrs hsS => ?_⟩
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨hS', -, hF, -, -⟩ := h'.basic hlam
  exact hC S' X A φ r s hS' h'.toFlow hF hr hrs (hsS.trans_lt hSS')

/-- `‖φ(s/2)‖_∞ ≤ ‖φ(s)‖_∞ + C D₀` for every `s ∈ (0, S]`. -/
theorem IsSmoothExt.eLpNorm_scalar_top_half_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ) (s : ℝ), 0 < lam → IsSmoothExt lam S X A φ → s ∈ Ioc 0 S →
    eLpNorm (fun x : Plane => φ (s / 2, x)) ⊤ volume ≤
      eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume + C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨C, hC⟩ := IsSmoothExt.eLpNorm_scalar_top_le
  refine ⟨C * (Real.log 2 ^ (1 / 2 : ℝ)).toNNReal, fun lam S X A φ s hlam h hs => ?_⟩
  have h1 := hC lam S X A φ (s / 2) s hlam h (half_pos hs.1) (half_le_self hs.1.le) hs.2
  rw [show s / (s / 2) = 2 by have := hs.1.ne'; field_simp] at h1
  exact h1

/-- Smoothing for `𝐃φ` up to the endpoint: for `2 ≤ p ≤ ∞` and every `s ∈ (0, S]`,
`‖s^{-1/p} (s^{1/2}𝐃)^{(n+1)} φ(s)‖_p ≤ C D₀`, that is, `‖𝐃^{(n)}𝐃φ(s)‖_p` is bounded by
`C s^{1/p - (n+1)/2} D₀`. -/
theorem IsSmoothExt.parNorm_scalar_le (n : ℕ) : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ) (p : ℝ≥0∞) (s : ℝ), 0 < lam → IsSmoothExt lam S X A φ →
    2 ≤ p → s ∈ Ioc 0 S →
    parNorm A (-(p⁻¹).toReal) (n + 1) p φ s ≤ C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨C, hC⟩ := covD_smoothing n
  refine ⟨C, fun lam S X A φ p s hlam h hp hs => ?_⟩
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨hS', -, hF, -, -⟩ := h'.basic hlam
  refine le_trans ?_ (le_self_add.trans (hC S' X A φ p hS' h'.toFlow hF hp))
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S') => parNorm A (-(p⁻¹).toReal) (n + 1) p φ r)
    s ⟨hs.1, hs.2.trans_lt hSS'⟩

/-- `‖G(s)‖_∞ ≤ ‖Ḡ‖_∞ + C D₀²` for every `s ∈ (0, S]`. -/
theorem IsSmoothExt.eLpNorm_gauss_top_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ) (s : ℝ), 0 < lam → IsSmoothExt lam S X A φ → s ∈ Ioc 0 S →
    eLpNorm (fun x : Plane => gaussField A φ (s, x)) ⊤ volume ≤
      eLpNorm X.G ⊤ volume + C * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 := by
  obtain ⟨C, hC⟩ := gauss_Linfty
  refine ⟨C, fun lam S X A φ s hlam h hs => ?_⟩
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨hS', -, hF, -, -⟩ := h'.basic hlam
  refine le_trans ?_ (hC S' X A φ hS' h'.toFlow hF)
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S') =>
    eLpNorm (fun x : Plane => gaussField A φ (r, x)) ⊤ volume) s ⟨hs.1, hs.2.trans_lt hSS'⟩

end Magnetic
