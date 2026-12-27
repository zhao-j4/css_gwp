module

public import css_gwp.Caloric.Defs
import css_gwp.Caloric.Energy
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GaussTension
import css_gwp.Caloric.ScalarData
import css_gwp.Caloric.DuhamelMinkowski
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.HeatEquation
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Norms

/-!
# Charge density bound

Fixed-time bounds for `𝐃φ` read off from `covD_smoothing`, and the bound for the charge density
`1 - |φ(s)|²` in `L²`.

## Main statements

* `covD_slice_le`: `‖𝐃_j φ(r)‖_p ≤ C r^{-(1/2 - 1/p)} Σ_j ‖𝐃_j φ̄‖₂`, `p ≥ 2`.
* `covD_two_le`: `‖𝐃𝐃 φ(r)‖₂ ≤ C r^{-1/2} Σ_j ‖𝐃_j φ̄‖₂`.
* `charge_bound`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic


/-- If `r^e T ≤ B`, then `T ≤ r^{-e} B`. -/
private lemma le_rpow_neg_mul {r e : ℝ} (hr : 0 < r) {T B : ℝ≥0∞}
    (h : ENNReal.ofReal (r ^ e) * T ≤ B) : T ≤ ENNReal.ofReal (r ^ (-e)) * B := by
  have h1 : ENNReal.ofReal (r ^ (-e)) * ENNReal.ofReal (r ^ e) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  calc T = ENNReal.ofReal (r ^ (-e)) * (ENNReal.ofReal (r ^ e) * T) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (r ^ (-e)) * B := by gcongr

/-- `‖𝐃_j φ(r)‖_p ≤ C r^{-(1/2 - 1/p)} Σ_j ‖𝐃_j φ̄‖₂`. -/
theorem covD_slice_le (p : ℝ≥0∞) (hp : 2 ≤ p) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ r ∈ Ioo 0 S, ∀ j,
    eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) p volume ≤
      ENNReal.ofReal (r ^ (-(-(p⁻¹).toReal + 1 / 2))) *
        (C * ∑ j, eLpNorm (X.Dφ j) 2 volume) := by
  obtain ⟨C, hC⟩ := covD_smoothing 0
  refine ⟨C, fun S X A φ hS h hF r hr j => le_rpow_neg_mul hr.1 ?_⟩
  refine le_trans ?_ ((le_self_add.trans (hC S X A φ p hS h hF hp) :
    supNorm (Ioo 0 S) (parNorm A (-(p⁻¹).toReal) (0 + 1) p φ) ≤ _))
  refine le_trans ?_ (le_supNorm hr)
  unfold parNorm
  norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add]
  gcongr
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 =>
    eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) p volume)
    (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ (fun _ => j)))
  simp [iterCovD]

/-- `‖𝐃_j 𝐃_k φ(r)‖₂ ≤ C r^{-1/2} Σ_j ‖𝐃_j φ̄‖₂`, summed over all words. -/
theorem covD_two_le : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ r ∈ Ioo 0 S,
    ∑ J : Fin 2 → Fin 2, eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) 2 volume ≤
      ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (C * ∑ j, eLpNorm (X.Dφ j) 2 volume) := by
  obtain ⟨C, hC⟩ := covD_smoothing 1
  refine ⟨C, fun S X A φ hS h hF r hr => le_rpow_neg_mul hr.1 ?_⟩
  refine le_trans ?_ ((le_self_add.trans (hC S X A φ 2 hS h hF le_rfl) :
    supNorm (Ioo 0 S) (parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) (1 + 1) 2 φ) ≤ _))
  refine le_trans (le_of_eq ?_) (le_supNorm hr)
  unfold parNorm
  norm_num

/-- `‖ |𝐃φ(r)|² ‖₂ ≤ C r^{-1/2} (Σ_j ‖𝐃_j φ̄‖₂)²`. -/
private lemma source_le : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ r ∈ Ioo 0 S,
    eLpNorm (fun x : Plane => ((∑ j, ‖covD A (ex j) φ (r, x)‖ ^ 2 : ℝ) : ℂ)) 2 volume ≤
      C * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 := by
  obtain ⟨C, hC⟩ := covD_slice_le 4 (by norm_num)
  refine ⟨2 * C ^ 2, fun S X A φ hS h hF r hr => ?_⟩
  set D0 := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD0
  have hm : ∀ j : Fin 2, AEStronglyMeasurable (fun x : Plane => covD A (ex j) φ (r, x)) volume :=
    fun j => (continuous_slice_of_continuousOn_slab
      (contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)).continuousOn
      hr).aestronglyMeasurable
  have hsq : ∀ j : Fin 2,
      eLpNorm (fun x : Plane => ‖covD A (ex j) φ (r, x)‖ ^ 2) 2 volume ≤
        (C : ℝ≥0∞) ^ 2 * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * D0 ^ 2 := by
    intro j
    have h1 := eLpNorm_norm_rpow (p := 2) (μ := volume)
      (f := fun x : Plane => covD A (ex j) φ (r, x)) (q := 2) (hm j) two_pos
    simp only [Real.rpow_two, ENNReal.rpow_two] at h1
    rw [h1, show (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 by norm_num]
    have h2 := hC S X A φ hS h hF r hr j
    have he : (-(-((4 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = -(1 / 4) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    rw [he, ← hD0] at h2
    refine (pow_le_pow_left' h2 2).trans_eq ?_
    have h3 : ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) ^ 2 = ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hr.1.le _), ← Real.rpow_mul_natCast hr.1.le]
      norm_num
    rw [mul_pow, mul_pow, h3]
    ring
  have hfun : (fun x : Plane => ((∑ j, ‖covD A (ex j) φ (r, x)‖ ^ 2 : ℝ) : ℂ)) =
      fun x => ∑ j : Fin 2, ((‖covD A (ex j) φ (r, x)‖ ^ 2 : ℝ) : ℂ) := by
    funext x; push_cast; rfl
  rw [hfun]
  have hsum := eLpNorm_sum_le (s := Finset.univ) (p := 2) (μ := volume)
    (f := fun (j : Fin 2) (x : Plane) => ((‖covD A (ex j) φ (r, x)‖ ^ 2 : ℝ) : ℂ)) one_le_two
  rw [Finset.sum_fn] at hsum
  refine hsum.trans ?_
  have hreal : ∀ j : Fin 2,
      eLpNorm (fun x : Plane => ((‖covD A (ex j) φ (r, x)‖ ^ 2 : ℝ) : ℂ)) 2 volume =
        eLpNorm (fun x : Plane => ‖covD A (ex j) φ (r, x)‖ ^ 2) 2 volume := fun j =>
    eLpNorm_congr_eNorm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hm j).norm.pow 2)) ((hm j).norm.pow 2) (Eventually.of_forall fun x => by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real])
  rw [Fin.sum_univ_two, hreal, hreal]
  refine (add_le_add (hsq 0) (hsq 1)).trans_eq ?_
  push_cast
  ring

/-- Charge density bound (paper: the `L^∞_s L²_x` bound for `1 - |φ|²`):
`‖1 - |φ(s)|²‖₂ ≤ C (‖1 - |φ̄|²‖₂ + ‖𝐃φ̄‖₂)` on `𝔈(S)`. -/
theorem charge_bound : ∃ C : ℝ≥0, ∀ (ε lam S : ℝ) (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ)
    (φ : HPlane → ℂ), ε ≤ 1 / 2 → 0 < lam → 0 < S → MemE ε lam S X → IsCaloricFlow S X A φ →
    supNorm (Ioo 0 S) (fun s => eLpNorm (fun x : Plane => 1 - ‖φ (s, x)‖ ^ 2) 2 volume) ≤
      C * (eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume + ∑ j, eLpNorm (X.Dφ j) 2 volume) := by
  obtain ⟨C, hC⟩ := source_le
  refine ⟨1 + 8 * C, fun ε lam S X A φ hε hlam hS hE h => ?_⟩
  obtain ⟨-, hF, hD, -, -⟩ := MemE.bounds hε hlam hS hE
  set D0 := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD0
  set w := eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume with hw
  refine iSup₂_le fun s hs => ?_
  set N : HPlane → ℂ := fun z => ((∑ j, ‖covD A (ex j) φ z‖ ^ 2 : ℝ) : ℂ) with hN
  have hNc : ContinuousOn N (slab S) := by
    refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_finsetSum _ fun j _ => ?_)
    exact ((contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)).continuousOn.norm).pow 2
  set h0 : Plane → ℂ := fun x => (((1 - ‖X.φ x‖ ^ 2) / 2 : ℝ) : ℂ) with hh0
  have hFm : MemLp (fun x => (X.F x : ℂ)) 2 volume := X.memLp_F.ofReal
  have hGm : MemLp (fun x => (X.G x : ℂ)) 2 volume := X.memLp_G_two.ofReal
  have hsum : (fun x => (X.G x : ℂ)) + (fun x => (X.F x : ℂ)) = h0 := by
    funext x
    simp only [Pi.add_apply, hh0, FEConfig.G, gaussTension, ← Complex.ofReal_add]
    congr 1
    ring
  have h0m : MemLp h0 2 volume := hsum ▸ hGm.add hFm
  -- the representation of the charge density
  have hrep : ∀ x : Plane, (((1 - ‖φ (s, x)‖ ^ 2) / 2 : ℝ) : ℂ) =
      heat s h0 x + duhamel N (s, x) := by
    intro x
    have hz : ((s, x) : HPlane) ∈ slab S := mem_slab.2 hs
    have hG := gaussField_eq_duhamel hS h hF hz
    have hFF : ((magField A (s, x) : ℝ) : ℂ) = heat s (fun y => (X.F y : ℂ)) x := by
      rw [magField_eq_heat h.ym h.mag X.memLp_F hs x]
      simp only [heat]
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp
    rw [← hsum, Heat.heat_add (Heat.heatAdm_of_memLp one_le_two hGm)
      (Heat.heatAdm_of_memLp one_le_two hFm) hs.1, ← hFF]
    have hsplit : (((1 - ‖φ (s, x)‖ ^ 2) / 2 : ℝ) : ℂ) =
        (gaussField A φ (s, x) : ℂ) + (magField A (s, x) : ℂ) := by
      rw [← Complex.ofReal_add]
      congr 1
      simp only [gaussField, gaussTension]
      ring
    rw [hsplit, hG]
    ring
  have hφc : Continuous fun x : Plane => φ (s, x) :=
    continuous_slice_of_continuousOn_slab h.smooth.continuousOn hs
  have hcc : Continuous fun x : Plane => 1 - ‖φ (s, x)‖ ^ 2 := continuous_const.sub (hφc.norm.pow 2)
  have hqc : Continuous fun x : Plane => (((1 - ‖φ (s, x)‖ ^ 2) / 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hcc.div_const 2)
  have hhc : Continuous (heat s h0) :=
    Heat.continuous_heat (Heat.heatAdm_of_memLp one_le_two h0m) hs.1
  have hdc : Continuous fun x : Plane => duhamel N (s, x) := by
    have : (fun x : Plane => duhamel N (s, x)) =
        fun x => (((1 - ‖φ (s, x)‖ ^ 2) / 2 : ℝ) : ℂ) - heat s h0 x := by
      funext x
      rw [hrep x]
      ring
    rw [this]
    exact hqc.sub hhc
  have hd : eLpNorm (fun x : Plane => duhamel N (s, x)) 2 volume ≤ 4 * C * D0 := by
    refine (eLpNorm_le_lintegral_of_eq_duhamel hs hNc hdc fun _ => rfl).trans ?_
    have h1 : ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => N (r, x)) 2 volume ≤
        ∫⁻ r in Ioo 0 s, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (C * D0 ^ 2) := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      refine (hC S X A φ hS h hF r ⟨hr.1, hr.2.trans hs.2⟩).trans_eq ?_
      rw [← hD0]
      ring
    refine h1.trans ?_
    rw [lintegral_mul_const _ (by fun_prop), lintegral_rpow_neg_half hs.1.le]
    have h2 : ENNReal.ofReal (2 * s ^ (1 / 2 : ℝ)) * D0 ≤ 4 := by
      have hD0le : D0 ≤ ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
        rw [hD0, Fin.sum_univ_two, two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add (hD 0) (hD 1)
      refine (mul_le_mul' le_rfl hD0le).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg two_pos.le (Real.rpow_nonneg hs.1.le _)), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : s ^ (1 / 2 : ℝ) * S ^ (-(1 / 2) : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hS.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hS _)]
        exact Real.rpow_le_rpow hs.1.le hs.2.le (by norm_num)
      nlinarith only [h3]
    calc ENNReal.ofReal (2 * s ^ (1 / 2 : ℝ)) * (C * D0 ^ 2)
        = (ENNReal.ofReal (2 * s ^ (1 / 2 : ℝ)) * D0) * (C * D0) := by ring
      _ ≤ 4 * (C * D0) := by gcongr
      _ = 4 * C * D0 := by ring
  have hh : eLpNorm (heat s h0) 2 volume ≤ eLpNorm h0 2 volume :=
    Heat.eLpNorm_heat_le_self h0m.aestronglyMeasurable hs.1 one_le_two
  have htwo : ∀ (f : Plane → ℝ) (g : Plane → ℂ), AEStronglyMeasurable f volume →
      (∀ x, g x = ((f x / 2 : ℝ) : ℂ)) → AEStronglyMeasurable g volume →
      eLpNorm f 2 volume = 2 * eLpNorm g 2 volume := by
    intro f g hf hg hgm
    have : eLpNorm f 2 volume = eLpNorm ((2 : ℝ) • g) 2 volume :=
      eLpNorm_congr_eNorm_ae hf (hgm.const_smul _) (Eventually.of_forall fun x => by
        rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, norm_smul, hg, Complex.norm_real,
          norm_div, Real.norm_two]
        congr 1
        ring)
    rw [this, eLpNorm_const_smul, ← ofReal_norm, Real.norm_two, ENNReal.ofReal_ofNat]
  have hqm : AEStronglyMeasurable (fun x : Plane => 1 - ‖φ (s, x)‖ ^ 2) volume :=
    hcc.aestronglyMeasurable
  have h0w : w = 2 * eLpNorm h0 2 volume :=
    htwo _ h0 X.memLp_charge.aestronglyMeasurable (fun _ => rfl) h0m.aestronglyMeasurable
  have hsumfun : (fun x : Plane => (((1 - ‖φ (s, x)‖ ^ 2) / 2 : ℝ) : ℂ)) =
      heat s h0 + fun x => duhamel N (s, x) := funext hrep
  change eLpNorm (fun x : Plane => 1 - ‖φ (s, x)‖ ^ 2) 2 volume ≤ _
  rw [htwo _ _ hqm (fun _ => rfl) hqc.aestronglyMeasurable, hsumfun]
  refine (mul_le_mul' le_rfl (eLpNorm_add_le one_le_two)).trans ?_
  calc 2 * (eLpNorm (heat s h0) 2 volume + eLpNorm (fun x : Plane => duhamel N (s, x)) 2 volume)
      ≤ 2 * (eLpNorm h0 2 volume + 4 * C * D0) := by gcongr
    _ = w + 8 * C * D0 := by rw [h0w]; ring
    _ ≤ (1 + 8 * C : ℝ≥0) * (w + D0) := by
        push_cast
        rw [add_mul, one_mul, mul_add]
        exact add_le_add le_self_add le_add_self

end Magnetic
