module

public import css_gwp.Picard.Iterates.Affine
public import css_gwp.Picard.FixedPoint

/-!
# Persistence of regularity for smooth solutions (Appendix C)

`solution_bounds`: a smooth affine solution is a fixed point of the iteration map, so the growth
estimate of the magnetic energy and Grönwall bound its energies of every order, and then its affine
norms.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open Iterates

/-- Persistence of regularity: affine bounds of order `N` in terms of the data of order `N`. The
background enters only through `X₀`. -/
theorem solution_bounds (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (X₀ : FEConfig) (hX₀ : IsBackground X₀)
    (E T : ℝ) (hE : 0 < E) (hT : 0 < T) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0) (aI : Fin 2 → Plane → ℝ)
      (φI : Plane → ℂ) (a : Pot) (φ : HPlane → ℂ), IsAffineDatum X₀ aI φI → IsAffinePath T X₀ a φ →
      (∀ z ∈ slab T, SolvesCSSDT lam a φ z) → (∀ k x, a k (0, x) = aI k x) →
      (∀ x, φ (0, x) = φI x) → covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      covEnergy N (conn aI) φI + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) +
        hNorm N (fun x => φI x - X₀.φ x) ≤ M →
      ∀ t ∈ Icc 0 T, ∑ k, hNorm N (fun x => a.at t k x - X₀.a k x) +
        hNorm N (fun x => sl φ t x - X₀.φ x) ≤ C M := by
  obtain ⟨C1, h1⟩ := affine_of_energy N hN lam T
  obtain ⟨Cg, hg⟩ := magEnergy_growth N hN lam
  set c : ℝ := (Cg E : ℝ) with hc
  set K : ℝ≥0 := (covEnergy (N + 2) (conn X₀.a) X₀.φ).toNNReal with hK
  have hKtop : covEnergy (N + 2) (conn X₀.a) X₀.φ ≠ ⊤ :=
    (covEnergy_lt_top hX₀ datum_self (N + 2)).ne
  set B : ℝ≥0 → ℝ≥0 := fun M =>
    (2 * ((M : ℝ) + 2 * c * M * T) * Real.exp ((4 * (2 * c) + 4) * T)).toNNReal with hB
  refine ⟨fun M => C1 (K + M + B M), fun M aI φI a φ hI hp heq ha0 hφ0 hE3 hen hM t ht => ?_⟩
  have hGM : covEnergy N (conn aI) φI ≤ M := le_trans (le_add_right le_self_add) hM
  have haM : ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M :=
    le_trans (le_add_right le_add_self) hM
  have huM : hNorm N (fun x => φI x - X₀.φ x) ≤ M := le_add_self.trans hM
  -- the solution is its own iterate
  obtain ⟨adf, acf, hsum, hstep, -⟩ :=
    (fixed_point_iff hT hX₀ hI hp).2 ⟨heq, ha0, hφ0⟩
  have hhat : hat adf acf = a := by
    funext k z
    exact (hsum k z).symm
  have henN : ∀ s ∈ Icc 0 T, magEnergy N (a.at s) (sl φ s) ≤ (B M : ℝ≥0∞) := by
    set c0 : ℝ := (covEnergy N (conn aI) φI).toReal with hc0
    have hc00 : 0 ≤ c0 := ENNReal.toReal_nonneg
    have hc0M : c0 ≤ M := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hGM
      simpa using this
    have hc1 : (0 : ℝ) ≤ c := NNReal.coe_nonneg _
    have hg' := hg E T X₀ aI φI a adf acf φ φ hE hT hstep hE3 hen (by rw [hhat]; exact hen)
    have hy := en_growth hT hstep hg'
    rw [hhat] at hy
    have hyc : ContinuousOn (Growth.en a φ N) (Icc 0 T) := Growth.continuousOn_en hT hX₀ hp N
    have hg1 := gronwall_step (T := T) (C := 2 * c) (c := c0)
      (A := 2 * (c0 + 2 * c * c0 * T)) hT.le (by positivity) hc00 le_rfl
      (y := Growth.en a φ N) (w := fun _ => 0) hyc continuousOn_const
      (fun s _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
      (fun s hs => by
        refine (hy s hs).trans (add_le_add le_rfl ?_)
        have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
        have hi1 : IntervalIntegrable (fun r => Growth.en a φ N r + Growth.en a φ N r + c0)
            volume 0 s :=
          (((hyc.add hyc).add continuousOn_const).mono
            (by rw [uIcc_of_le hs.1]; exact hsub)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun r => 2 * (Growth.en a φ N r + 0 + c0)) volume 0 s :=
          ((continuousOn_const.mul ((hyc.add continuousOn_const).add continuousOn_const)).mono
            (by rw [uIcc_of_le hs.1]; exact hsub)).intervalIntegrable
        have h2 : ∫ r in (0 : ℝ)..s, (Growth.en a φ N r + Growth.en a φ N r + c0) ≤
            2 * ∫ r in (0 : ℝ)..s, (Growth.en a φ N r + 0 + c0) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hs.1 hi1 hi2 fun r _ => ?_
          linarith
        refine (mul_le_mul_of_nonneg_left h2 hc1).trans_eq ?_
        ring)
    intro s hs
    rw [Growth.magEnergy_eq hT hX₀ hp N hs, hB]
    refine ENNReal.ofReal_le_ofReal ((hg1 s hs).trans ?_)
    have e1 : 2 * (c0 + 2 * c * c0 * T) ≤ 2 * ((M : ℝ) + 2 * c * M * T) := by
      have : 2 * c * c0 * T ≤ 2 * c * M * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0M (by positivity)) hT.le
      linarith
    have e2 : Real.exp ((4 * (2 * c) + 4) * s) ≤ Real.exp ((4 * (2 * c) + 4) * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    exact mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)
  set M1 : ℝ≥0 := K + M + B M with hM1
  have hMM : M ≤ M1 := le_add_right le_add_self
  have hBM : B M ≤ M1 := le_add_self
  have hdata : covEnergy (N + 2) (conn X₀.a) X₀.φ +
      ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M1 := by
    refine le_trans (add_le_add (ENNReal.coe_toNNReal hKtop).ge haM) ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact le_self_add
  have henM : ∀ s ∈ Icc 0 T, magEnergy N (a.at s) (sl φ s) ≤ (M1 : ℝ≥0∞) := fun s hs =>
    (henN s hs).trans (ENNReal.coe_le_coe.2 hBM)
  have h := h1 M1 T X₀ aI φI a adf acf φ φ hT le_rfl hstep (hGM.trans (ENNReal.coe_le_coe.2 hMM))
    hdata (huM.trans (ENNReal.coe_le_coe.2 hMM)) henM (by rw [hhat]; exact henM) t ht
  rwa [hhat] at h

end Magnetic
