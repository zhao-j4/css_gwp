module

public import css_gwp.Conclusion.Distributional.HeatGauge
public import css_gwp.Conclusion.Distributional.GaugeEquation.Source
import css_gwp.Conclusion.Distributional.GaugeEquation.Divergence
import css_gwp.Conclusion.Distributional.HeatDivPot

/-!
# The heat equation for the gauge function of a reduced solution

For a solution of the reduced equations, `div A(t) - A_t(0)` is an admissible right side of the
heat equation for the gauge function.

## Main statement

* `IsReducedCT.exists_isHeatGauge`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open Magnetic.Heat Magnetic.GaugeEquation

/-- **The gauge function of a reduced solution**: the heat equation
`∂_tχ - Δχ = div A - A_t(0)` with `χ(0) = 0` has a solution in `C([0, T]; H²)`. -/
theorem IsReducedCT.exists_isHeatGauge {lam S T : ℝ} (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsReducedCT lam S (Icc 0 T) X) : ∃ g : ℝ → Gauge,
    IsHeatGauge T (fun t x => (X t).da 0 0 x + (X t).da 1 1 x - (X t).elecPot S 0 x) g := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨M, hM⟩ := exists_elecField_bound h.continuousOn
  obtain ⟨B, hBt, W', hW'm, hW'd, hD⟩ := exists_divA_repr hT hS h
  have hfin : ∀ (Y : FEConfig) j, normSum 2 (6 / 5) (Y.elecField j) < ⊤ := fun Y j =>
    Y.normSum_elecField_lt_top j
  set σ : ℝ := S / 2 with hσdef
  have hσ : 0 < σ := by positivity
  have had : ∀ t, HeatAdm (W' t) := fun t => heatAdm_of_memLp one_le_two (hW'm t)
  -- the potential
  set P : ℝ → Plane → ℝ := fun t => (X t).elecPot S 0 with hPdef
  obtain ⟨C₁, hC₁⟩ := heatDivPot_sub_le hS
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hPm : ∀ t, MemLp (P t) 2 volume := fun t =>
    (hC₁ _ _ (hfin (X t)) (hfin (X t)) 0 h0S).1
  have hPd : ∀ r t, eLpNorm (fun x => P r x - P t x) 2 volume ≤ C₁ * elecDist (X r) (X t) :=
    fun r t => (hC₁ _ _ (hfin (X r)) (hfin (X t)) 0 h0S).2
  set f : Plane → ℝ := divA (X 0) with hfdef
  set k : ℝ → Plane → ℝ := fun t x => divA (X t) x - divA (X 0) x - P t x with hkdef
  have hfm : MemLp f 2 volume := memLp_divA _
  have hkm : ∀ t ∈ Icc 0 T, MemLp (k t) 2 volume := fun t _ =>
    ((memLp_divA (X t)).sub (memLp_divA (X 0))).sub (hPm t)
  have hCE : ∀ t, Tendsto (fun r => (C₁ : ℝ≥0∞) * elecDist (X r) (X t)) (𝓝[Icc 0 T] t) (𝓝 0) →
      True := fun _ _ => trivial
  have hE : ∀ t ∈ Icc 0 T, Tendsto (fun r => elecDist (X r) (X t)) (𝓝[Icc 0 T] t) (𝓝 0) :=
    fun t ht => tendsto_elecDist (h.continuousOn t ht)
  have hkc : ∀ t ∈ Icc 0 T, Tendsto (fun r => eLpNorm (fun x => k r x - k t x) 2 volume)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    intro t ht
    have h1 := (tendsto_eLpNorm_divA (h.continuousOn t ht)).add
      (ENNReal.Tendsto.const_mul (a := (C₁ : ℝ≥0∞)) (hE t ht) (Or.inr ENNReal.coe_ne_top))
    rw [mul_zero, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun r => ?_
    have e1 : (fun x => k r x - k t x) =
        (fun x => divA (X r) x - divA (X t) x) - fun x => P r x - P t x := by
      funext x
      simp only [hkdef, Pi.sub_apply]
      ring
    rw [e1]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl (hPd r t))
  -- the second derivatives
  obtain ⟨C₂, hC₂⟩ := gradNorm_two_heat_le
  obtain ⟨C₃, hC₃⟩ := gradNorm_heat_heatDivPot_le hS
  set θ : ℝ := 5 / 6 with hθdef
  set D : ℝ≥0∞ := C₂ * ENNReal.ofReal (σ⁻¹) * ENNReal.ofReal (T ^ θ) with hDdef
  have hDt : D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hsmooth : ∀ (v : Plane → ℝ), MemLp v 2 volume → ∀ τ ∈ Ioc 0 T,
      ContDiff ℝ ∞ (heat τ (heat σ v)) ∧
      gradNorm 2 2 (heat τ (heat σ v)) ≤
        D * eLpNorm v 2 volume * ENNReal.ofReal (τ ^ (-θ)) := by
    intro v hv τ hτ
    have hτσ : 0 < τ + σ := add_pos hτ.1 hσ
    rw [heat_heat (heatAdm_of_memLp one_le_two hv) hτ.1 hσ]
    refine ⟨contDiff_heat (heatAdm_of_memLp one_le_two hv) hτσ, ?_⟩
    refine (hC₂ v hv _ hτσ).trans ?_
    have h1 : ENNReal.ofReal ((τ + σ)⁻¹) ≤
        ENNReal.ofReal (σ⁻¹) * (ENNReal.ofReal (T ^ θ) * ENNReal.ofReal (τ ^ (-θ))) := by
      have h2 : 1 ≤ T ^ θ * τ ^ (-θ) := by
        rw [Real.rpow_neg hτ.1.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hτ.1 _)]
        exact Real.rpow_le_rpow hτ.1.le hτ.2 (by positivity)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
        ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ (le_mul_of_one_le_right (inv_nonneg.2 hσ.le) h2)
      exact inv_anti₀ hσ (le_add_of_nonneg_left hτ.1.le)
    refine (mul_le_mul_left (mul_le_mul_right h1 _) _).trans_eq ?_
    rw [hDdef]
    ring
  have hheat_ae : ∀ (τ : ℝ) (u v : Plane → ℝ), u =ᵐ[volume] v → heat τ u = heat τ v := by
    intro τ u v huv
    funext x
    exact integral_congr_ae (huv.mono fun y hy => by simp only [hy])
  have hPadm : ∀ t, HeatAdm (P t) := fun t => heatAdm_of_memLp one_le_two (hPm t)
  have hzero : ∀ j : Fin 2, normSum 2 (6 / 5) ((fun _ _ => 0 : Fin 2 → Plane → ℝ) j) < ⊤ :=
    fun j => (iInf_le _ (fun _ => 0)).trans_lt (by simp)
  have hP0 : heatDivPot S 0 (fun _ _ => 0 : Fin 2 → Plane → ℝ) = fun _ => 0 := by
    funext x
    have : ∀ r : ℝ, heat r (fun _ : Plane => (0 : ℝ)) = fun _ => 0 := fun r => by
      funext y
      simp [heat]
    simp [heatDivPot, this]
  -- the estimate for `D(t)`
  have hA : ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ τ ∈ Ioc 0 T,
      let d := fun x => (divA (X r) x - divA (X 0) x) - (divA (X t) x - divA (X 0) x)
      HeatAdm d ∧ ContDiff ℝ ∞ (heat τ d) ∧ gradNorm 2 2 (heat τ d) ≤
        D * (B * ENNReal.ofReal |r - t|) * ENNReal.ofReal (τ ^ (-θ)) := by
    intro r hr t ht τ hτ d
    have hv : MemLp (fun x => W' r x - W' t x) 2 volume := (hW'm r).sub (hW'm t)
    have hdae : d =ᵐ[volume] heat σ (fun x => W' r x - W' t x) := by
      filter_upwards [hD r hr, hD t ht] with x h1 h2
      have e1 : heat σ (fun x => W' r x - W' t x) x = heat σ (W' r) x - heat σ (W' t) x :=
        heat_sub (had r) (had t) hσ x
      simp only [d]
      rw [h1, h2, e1]
    have hdm : MemLp d 2 volume :=
      ((memLp_divA (X r)).sub (memLp_divA (X 0))).sub ((memLp_divA (X t)).sub (memLp_divA (X 0)))
    have h1 := hsmooth _ hv τ hτ
    rw [hheat_ae τ _ _ hdae]
    refine ⟨heatAdm_of_memLp one_le_two hdm, h1.1, h1.2.trans ?_⟩
    exact mul_le_mul_left (mul_le_mul_right (hW'd t r) _) _
  -- the bound required by `exists_isHeatGauge`
  have h1 : ∀ t ∈ Icc 0 T, ∀ τ ∈ Ioc 0 T,
      gradNorm 2 2 (heat τ (k t)) ≤
        (D * (B * ENNReal.ofReal T) + C₃ * M).toNNReal * ENNReal.ofReal (τ ^ (-θ)) := by
    intro t ht τ hτ
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    obtain ⟨had1, hsm1, hg1⟩ := hA t ht 0 h0 τ hτ
    have e0 : (fun x => (divA (X t) x - divA (X 0) x) - (divA (X 0) x - divA (X 0) x)) =
        fun x => divA (X t) x - divA (X 0) x := by
      funext x
      ring
    rw [e0] at had1 hsm1 hg1
    have e1 : heat τ (k t) =
        fun x => heat τ (fun x => divA (X t) x - divA (X 0) x) x - heat τ (P t) x := by
      funext x
      exact heat_sub had1 (hPadm t) hτ.1 x
    have hfinite : D * (B * ENNReal.ofReal T) + C₃ * M ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hDt
        (ENNReal.mul_ne_top hBt ENNReal.ofReal_ne_top),
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩
    rw [e1, ENNReal.coe_toNNReal hfinite, add_mul]
    refine (gradNorm_two_sub_le hsm1 (contDiff_heat (hPadm t) hτ.1)).trans
      (add_le_add (hg1.trans ?_) ?_)
    · refine mul_le_mul_left (mul_le_mul_right (mul_le_mul_right
        (ENNReal.ofReal_le_ofReal ?_) _) _) _
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    · have h3 := hC₃ _ _ (hfin (X t)) hzero τ hτ.1
      rw [hP0] at h3
      simp only [sub_zero] at h3
      refine h3.trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_left (mul_le_mul_right (hM t ht) _) _
  obtain ⟨g, hg⟩ := _root_.Magnetic.exists_isHeatGauge hT (θ := θ) (by rw [hθdef]; norm_num)
    hfm hkm hkc h1
  have e2 : (fun t x => f x + k t x) =
      fun t x => (X t).da 0 0 x + (X t).da 1 1 x - (X t).elecPot S 0 x := by
    funext t x
    simp only [hfdef, hkdef, hPdef, divA]
    ring
  rw [e2] at hg
  exact ⟨g, hg⟩

end Magnetic
