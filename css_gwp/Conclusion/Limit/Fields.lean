module

public import css_gwp.Difference.WeakEnergy.Continuity
public import css_gwp.Conclusion.Basic
import css_gwp.Caloric.GeneralMetric.Approx
import css_gwp.Caloric.Energy

/-!
# Convergence of the fields in `dist_𝔈`

Convergence in `dist_𝔈` (without the `L^∞` norm of `G`) implies the convergence of all the fields of
a finite-energy configuration.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace Magnetic

/-- `‖δ𝐃_jφ‖_{L²} ≤ dist_𝔈`. -/
theorem eLpNorm_Dφ_le_distE (X Y : FEConfig) (j : Fin 2) :
    eLpNorm (fun x => X.Dφ j x - Y.Dφ j x) 2 volume ≤ distE X Y := by
  refine (Finset.single_le_sum
    (f := fun j => eLpNorm (fun x => X.Dφ j x - Y.Dφ j x) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans ?_
  exact le_self_add.trans (le_self_add.trans le_self_add)

private theorem limit_distG_le_distE (X Y : FEConfig) : distG X Y ≤ distE X Y :=
  le_add_self.trans (le_self_add.trans le_self_add)

/-- `‖δG‖_{L²} ≤ dist_𝔈`. -/
theorem eLpNorm_G_le_distE (X Y : FEConfig) :
    eLpNorm (fun x => X.G x - Y.G x) 2 volume ≤ distE X Y :=
  le_self_add.trans (limit_distG_le_distE X Y)

/-- `‖δ∂_jG‖_{L²} ≤ dist_𝔈`. -/
theorem eLpNorm_dG_le_distE (X Y : FEConfig) (j : Fin 2) :
    eLpNorm (fun x => X.dG j x - Y.dG j x) 2 volume ≤ distE X Y := by
  refine le_trans ?_ (le_add_self.trans (limit_distG_le_distE X Y))
  exact Finset.single_le_sum
    (f := fun j => eLpNorm (fun x => X.dG j x - Y.dG j x) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem limit_distA_le_distE (X Y : FEConfig) : distA X Y ≤ distE X Y :=
  le_add_self.trans le_self_add

/-- `‖δA_k‖_{L⁴} ≤ dist_𝔈`. -/
theorem eLpNorm_a_le_distE (X Y : FEConfig) (k : Fin 2) :
    eLpNorm (fun x => X.a k x - Y.a k x) 4 volume ≤ distE X Y := by
  refine le_trans ?_ (le_self_add.trans (limit_distA_le_distE X Y))
  exact Finset.single_le_sum
    (f := fun k => eLpNorm (fun x => X.a k x - Y.a k x) 4 volume)
    (fun _ _ => zero_le) (Finset.mem_univ k)

/-- `‖δ∂_jA_k‖_{L²} ≤ dist_𝔈`. -/
theorem eLpNorm_da_le_distE (X Y : FEConfig) (j k : Fin 2) :
    eLpNorm (fun x => X.da j k x - Y.da j k x) 2 volume ≤ distE X Y := by
  refine le_trans ?_ (le_add_self.trans (limit_distA_le_distE X Y))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => ∑ k, eLpNorm (fun x => X.da j k x - Y.da j k x) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ j))
  exact Finset.single_le_sum
    (f := fun k => eLpNorm (fun x => X.da j k x - Y.da j k x) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ k)

/-- `‖δφ‖_{L² + L^∞} ≤ dist_𝔈`. -/
theorem normL2Linf_φ_le_distE (X Y : FEConfig) :
    normL2Linf (fun x => X.φ x - Y.φ x) ≤ distE X Y := le_add_self

/-- On a set of finite measure the `L²` norm is bounded by the `L² + L^∞` norm. -/
theorem eLpNorm_two_restrict_le_normL2Linf (f : Plane → ℂ) {s : Set Plane} (hs : volume s ≠ ⊤) :
    eLpNorm f 2 (volume.restrict s) ≤ (1 + volume s ^ (1 / 2 : ℝ)) * normL2Linf f := by
  set C : ℝ≥0∞ := 1 + volume s ^ (1 / 2 : ℝ) with hC
  have hC0 : C ≠ 0 := by simp [hC]
  have hCt : C ≠ ⊤ := by
    simp [hC, ENNReal.rpow_eq_top_iff, hs]
  rw [mul_comm, ← ENNReal.div_le_iff hC0 hCt]
  refine le_iInf fun g => ?_
  rw [ENNReal.div_le_iff hC0 hCt, mul_comm]
  by_cases hg : AEStronglyMeasurable g volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg, top_add, ENNReal.mul_top hC0]
    exact le_top
  by_cases hfg : AEStronglyMeasurable (fun x => f x - g x) volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hfg, add_top, ENNReal.mul_top hC0]
    exact le_top
  have e : f = g + fun x => f x - g x := by
    funext x; simp
  have h1 : eLpNorm g 2 (volume.restrict s) ≤ eLpNorm g 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have h2 : eLpNorm (fun x => f x - g x) 2 (volume.restrict s) ≤
      eLpNorm (fun x => f x - g x) ⊤ volume * volume s ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) le_top
      hfg.restrict).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero]
    exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  calc eLpNorm f 2 (volume.restrict s)
      = eLpNorm (g + fun x => f x - g x) 2 (volume.restrict s) := by rw [← e]
    _ ≤ eLpNorm g 2 (volume.restrict s) +
          eLpNorm (fun x => f x - g x) 2 (volume.restrict s) := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm g 2 volume +
          eLpNorm (fun x => f x - g x) ⊤ volume * volume s ^ (1 / 2 : ℝ) := add_le_add h1 h2
    _ ≤ C * (eLpNorm g 2 volume + eLpNorm (fun x => f x - g x) ⊤ volume) := by
        rw [hC, add_mul, one_mul, mul_add, mul_comm (volume s ^ (1 / 2 : ℝ))
          (eLpNorm (fun x => f x - g x) ⊤ volume)]
        exact add_le_add le_self_add le_add_self

/-- `1 - |φ|² = 2 (G + F₁₂)`. -/
theorem FEConfig.charge_eq_G_add_F (Z : FEConfig) (x : Plane) :
    1 - ‖Z.φ x‖ ^ 2 = 2 * (Z.G x + Z.F x) := by
  simp only [FEConfig.G, gaussTension]
  ring

/-- The scalar field is in `L²` on every set of finite measure. -/
theorem FEConfig.memLp_φ_two_restrict (Z : FEConfig) {s : Set Plane} (hs : volume s ≠ ⊤) :
    MemLp Z.φ 2 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs.lt_top⟩
  exact (Z.memLp_φ_four hs Z.aestronglyMeasurable_φ).mono_exponent (by norm_num)

section Tendsto

variable {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}

/-- A quantity bounded by `dist_𝔈` tends to zero with it. -/
theorem tendsto_zero_of_le_distE (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) {u : ι → ℝ≥0∞}
    (hu : ∀ i, u i ≤ distE (X i) Y) : Tendsto u l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hu

/-- `F₁₂` converges in `L²` with `dist_𝔈`. -/
theorem tendsto_distE_F (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => (X i).F x - Y.F x) 2 volume) l (𝓝 0) := by
  have h2 := (tendsto_zero_of_le_distE h fun i => eLpNorm_da_le_distE (X i) Y 0 1).add
    (tendsto_zero_of_le_distE h fun i => eLpNorm_da_le_distE (X i) Y 1 0)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => (X i).F x - Y.F x) = (fun x => (X i).da 0 1 x - Y.da 0 1 x) -
      fun x => (X i).da 1 0 x - Y.da 1 0 x := by
    funext x; simp only [FEConfig.F, Pi.sub_apply]; ring
  rw [e]
  exact eLpNorm_sub_le one_le_two

/-- `1 - |φ|²` converges in `L²` with `dist_𝔈`. -/
theorem tendsto_distE_charge (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => (1 - ‖(X i).φ x‖ ^ 2) - (1 - ‖Y.φ x‖ ^ 2)) 2 volume)
      l (𝓝 0) := by
  have h2 := (tendsto_zero_of_le_distE h fun i => eLpNorm_G_le_distE (X i) Y).add
    (tendsto_distE_F h)
  rw [add_zero] at h2
  have h3 := ENNReal.Tendsto.const_mul (a := ‖(2 : ℝ)‖ₑ) h2 (Or.inr (by simp))
  rw [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => (1 - ‖(X i).φ x‖ ^ 2) - (1 - ‖Y.φ x‖ ^ 2)) = (2 : ℝ) •
      ((fun x => (X i).G x - Y.G x) + fun x => (X i).F x - Y.F x) := by
    funext x
    rw [(X i).charge_eq_G_add_F, Y.charge_eq_G_add_F]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e, eLpNorm_const_smul]
  gcongr
  exact eLpNorm_add_le one_le_two

/-- `φ` converges in `L²` on every set of finite measure with `dist_𝔈`. -/
theorem tendsto_distE_φ (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) {s : Set Plane}
    (hs : volume s ≠ ⊤) :
    Tendsto (fun i => eLpNorm (fun x => (X i).φ x - Y.φ x) 2 (volume.restrict s)) l (𝓝 0) := by
  have h0 := tendsto_zero_of_le_distE h fun i => normL2Linf_φ_le_distE (X i) Y
  have hC : 1 + volume s ^ (1 / 2 : ℝ) ≠ ⊤ := by
    simp [ENNReal.rpow_eq_top_iff, hs]
  have h1 := ENNReal.Tendsto.const_mul (a := 1 + volume s ^ (1 / 2 : ℝ)) h0 (Or.inr hC)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun i => eLpNorm_two_restrict_le_normL2Linf _ hs

end Tendsto

end Magnetic
