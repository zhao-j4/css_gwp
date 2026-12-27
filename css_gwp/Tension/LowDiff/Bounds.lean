module

public import css_gwp.Tension.LowDiff.Basic
public import css_gwp.Tension.MagneticField.Basic
public import css_gwp.Caloric.ScalarBounds

/-!
# Bounds for one caloric extension in powers of `r^{-1/16}`

For `0 < r < S₁` and an extension on `[0, S₁]` with `S₁ ≥ S`, the norms of `φ`, `𝐃φ` and `F₁₂`
which enter the lower order source are bounded by powers of `t = r^{-1/16}` with constants that
depend only on `λ` and `S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `t = r^{-1/16}`, as an extended nonnegative number. -/
@[expose] noncomputable def lowWt (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r ^ (-(1 / 16) : ℝ))

/-- `t^n = r^{-n/16}`. -/
theorem lowWt_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    lowWt r ^ n = ENNReal.ofReal (r ^ (-((n : ℝ) / 16))) := by
  rw [lowWt, ← ENNReal.ofReal_pow (Real.rpow_nonneg hr.le _), ← Real.rpow_mul_natCast hr.le]
  congr 2
  ring

/-- `1 ≤ r^{-1/16}` for `r ∈ (0, 1]`. -/
theorem one_le_lowWt {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : 1 ≤ lowWt r :=
  ENNReal.one_le_ofReal.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num))

/-- Solving `r^{n/16} x ≤ y` for `x`. -/
theorem le_lowWt_pow_mul {r : ℝ} (hr : 0 < r) (n : ℕ) {x y : ℝ≥0∞}
    (h : ENNReal.ofReal (r ^ ((n : ℝ) / 16)) * x ≤ y) : x ≤ lowWt r ^ n * y := by
  have h1 : lowWt r ^ n * ENNReal.ofReal (r ^ ((n : ℝ) / 16)) = 1 := by
    rw [lowWt_pow hr, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc x = lowWt r ^ n * ENNReal.ofReal (r ^ ((n : ℝ) / 16)) * x := by rw [h1, one_mul]
    _ ≤ lowWt r ^ n * y := by rw [mul_assoc]; exact mul_le_mul' le_rfl h

/-- The bounds for `φ`, `𝐃φ` and `F₁₂` at a heat-time `r`, with `t = r^{-1/16}`. -/
structure LowBounds (K : ℝ≥0∞) (A : HConn) (φ : HPlane → ℂ) (r : ℝ) : Prop where
  phi : eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume ≤ lowWt r * K
  d4 : ∀ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 4 volume ≤ lowWt r ^ 4 * K
  dTop : ∀ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) ⊤ volume ≤ lowWt r ^ 8 * K
  d2 : ∀ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) 2 volume ≤ K
  mag4 : eLpNorm (fun x : Plane => (magField A (r, x) : ℂ)) 4 volume ≤ lowWt r ^ 4 * K
  mag2 : eLpNorm (fun x : Plane => (magField A (r, x) : ℂ)) 2 volume ≤ K

private lemma sum_word_one (f : List (Fin 2) → ℝ≥0∞) :
    ∑ J : Fin 1 → Fin 2, f (List.ofFn J) = ∑ a : Fin 2, f [a] := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) (fun J => f (List.ofFn J))
    (fun a => f [a]) fun J => by simp]

/-- The bounds `LowBounds` hold uniformly for all extensions on `[0, S₁]` with `S₁ ≥ S`. -/
theorem exists_lowBounds {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0, ∀ (S₁ : ℝ)
    (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (r : ℝ), S ≤ S₁ → IsSmoothExt lam S₁ X A φ →
    r ∈ Ioo 0 S₁ → LowBounds K A φ r := by
  obtain ⟨CD, hD⟩ := IsSmoothExt.parNorm_scalar_le 0
  obtain ⟨Cp, hP⟩ := scalar_weighted_Linfty (γ := 1 / 16) hlam (by norm_num)
  obtain ⟨Ch, hH⟩ := heat_smoothing 0
  set F0 : ℝ≥0 := (S ^ (-(1 / 2) : ℝ)).toNNReal with hF0
  set P0 : ℝ≥0 := (S ^ ((1 / 16 : ℝ) - 1 / 2)).toNNReal with hP0
  set K : ℝ≥0 := CD * (2 * F0) + Cp * P0 + Ch * F0 with hK
  refine ⟨K, fun S₁ X A φ r hSS h hr => ?_⟩
  have hr0 := hr.1
  obtain ⟨hS1, -, hF, hDφ, -⟩ := h.basic hlam
  have hFS : eLpNorm X.F 2 volume ≤ F0 :=
    hF.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hS hSS (by norm_num)))
  have hDS : ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ (2 * F0 : ℝ≥0) := by
    refine hDφ.trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.coe_mul,
      ENNReal.coe_ofNat]
    exact mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hS hSS (by norm_num)))
  have hKD : (CD : ℝ≥0∞) * ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ (K : ℝ≥0∞) := by
    refine (mul_le_mul' le_rfl hDS).trans ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, hK]
    exact le_add_right (le_add_right le_rfl)
  have hrI : r ∈ Ioc 0 S₁ := Ioo_subset_Ioc_self hr
  -- the covariant derivative
  have hcov : ∀ (p : ℝ≥0∞), 2 ≤ p → ∀ l,
      ENNReal.ofReal (r ^ (-(p⁻¹).toReal + 1 / 2)) *
        eLpNorm (fun x : Plane => covD A (ex l) φ (r, x)) p volume ≤ K := by
    intro p hp l
    have h1 := (hD lam S₁ X A φ p r hlam h hp hrI).trans hKD
    unfold parNorm at h1
    rw [sum_word_one (fun L => eLpNorm (fun x : Plane => iterCovD A ex L φ (r, x)) p volume)]
      at h1
    simp only [Nat.zero_add, Nat.cast_one] at h1
    refine le_trans (mul_le_mul' le_rfl ?_) h1
    exact Finset.single_le_sum
      (f := fun a => eLpNorm (fun x : Plane => iterCovD A ex [a] φ (r, x)) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ l)
  -- the magnetic field
  obtain ⟨T, hT, hf⟩ := h.flow
  have hmag : ∀ (p : ℝ≥0∞), 2 ≤ p →
      ENNReal.ofReal (r ^ (((2 : ℝ≥0∞)⁻¹).toReal - (p⁻¹).toReal)) *
        eLpNorm (fun x : Plane => (magField A (r, x) : ℂ)) p volume ≤ K := by
    intro p hp
    have hu : MemLp (fun x => (X.F x : ℂ)) 2 volume := X.memLp_F.ofReal
    have he : (fun x : Plane => (magField A (r, x) : ℂ)) = heat r fun x => (X.F x : ℂ) := by
      funext x
      rw [magField_eq_heat hf.ym hf.mag X.memLp_F (Ioo_subset_Ioo_right hT.le hr)]
      simp only [heat]
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp)
    have h1 := hH p 2 _ r one_le_two hp hu hr0
    have hg : gradNorm 0 p (heat r fun x => (X.F x : ℂ)) =
        eLpNorm (heat r fun x => (X.F x : ℂ)) p volume := by
      simp [gradNorm]
    rw [hg, ← he] at h1
    simp only [Nat.cast_zero, zero_div, add_zero] at h1
    have h2 : eLpNorm (fun x => (X.F x : ℂ)) 2 volume = eLpNorm X.F 2 volume :=
      eLpNorm_congr_norm_ae hu.aestronglyMeasurable X.memLp_F.aestronglyMeasurable
        (Eventually.of_forall fun x => Complex.norm_real _)
    rw [h2] at h1
    refine h1.trans ((mul_le_mul' le_rfl hFS).trans ?_)
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, hK]
    exact le_add_left le_rfl
  refine ⟨?_, fun l => ?_, fun l => ?_, fun l => ?_, ?_, ?_⟩
  · have h1 := hP (1 / 2) S₁ X A φ le_rfl hS1 h.mem (hf.mono hT.le)
    have h2 := le_trans (le_iSup₂ (f := fun s (_ : s ∈ Ioo 0 S₁) => ENNReal.ofReal
      (s ^ (1 / 16 : ℝ)) * eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume) r hr) h1
    have h3 : (Cp : ℝ≥0∞) * ENNReal.ofReal (S₁ ^ ((1 / 16 : ℝ) - 1 / 2)) ≤ K := by
      have h4 : ENNReal.ofReal (S₁ ^ ((1 / 16 : ℝ) - 1 / 2)) ≤ P0 :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hS hSS (by norm_num))
      refine (mul_le_mul' le_rfl h4).trans ?_
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, hK]
      exact le_add_right (le_add_left le_rfl)
    have h5 := le_lowWt_pow_mul hr0 1 (x := eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume)
      (y := K) (by rw [Nat.cast_one]; exact h2.trans h3)
    rwa [pow_one] at h5
  · refine le_lowWt_pow_mul hr0 4 ?_
    have h1 := hcov 4 (by norm_num) l
    have e : -((4 : ℝ≥0∞)⁻¹).toReal + 1 / 2 = ((4 : ℕ) : ℝ) / 16 := by
      simp; norm_num
    rwa [e] at h1
  · refine le_lowWt_pow_mul hr0 8 ?_
    have h1 := hcov ⊤ le_top l
    have e : -((⊤ : ℝ≥0∞)⁻¹).toReal + 1 / 2 = ((8 : ℕ) : ℝ) / 16 := by
      simp; norm_num
    rwa [e] at h1
  · have h1 := hcov 2 le_rfl l
    have e : -((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2 = 0 := by simp
    rwa [e, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h1
  · refine le_lowWt_pow_mul hr0 4 ?_
    have h1 := hmag 4 (by norm_num)
    have e : ((2 : ℝ≥0∞)⁻¹).toReal - ((4 : ℝ≥0∞)⁻¹).toReal = ((4 : ℕ) : ℝ) / 16 := by
      simp; norm_num
    rwa [e] at h1
  · have h1 := hmag 2 le_rfl
    rwa [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h1

end Magnetic
