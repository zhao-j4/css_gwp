module

public import css_gwp.Conservation.Defs
import css_gwp.Caloric.Energy
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuity of the energy and of the degree on `𝔈`

The abelian Higgs energy and the topological degree are continuous with respect to `dist_𝔈`: the
energy is a sum of squares of `L²` norms and the degree a sum of `L²` pairings, of quantities which
depend continuously on the configuration.

## Main statements

* `tendsto_higgsEnergy`, `tendsto_degree`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace

public section

namespace Magnetic

variable {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}

private theorem tendsto_zero_of_le {u v : ι → ℝ≥0∞} (hv : Tendsto v l (𝓝 0)) (h : ∀ i, u i ≤ v i) :
    Tendsto u l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => zero_le) h

/-- The `L²` distance of `𝐃_j φ` tends to zero with `dist_𝔈`. -/
private theorem tendsto_eLpNorm_sub_Dφ (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0))
    (j : Fin 2) : Tendsto (fun i => eLpNorm ((X i).Dφ j - Y.Dφ j) 2 volume) l (𝓝 0) := by
  refine tendsto_zero_of_le h fun i => ?_
  refine (Finset.single_le_sum
    (f := fun j => eLpNorm (fun x => (X i).Dφ j x - Y.Dφ j x) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans ?_
  exact le_self_add.trans (le_self_add.trans le_self_add)

/-- The `L²` distance of `F₁₂` tends to zero with `dist_𝔈`. -/
private theorem tendsto_eLpNorm_sub_F (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((X i).F - Y.F) 2 volume) l (𝓝 0) := by
  have h1 : ∀ j k : Fin 2,
      Tendsto (fun i => eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume) l (𝓝 0) := by
    intro j k
    refine tendsto_zero_of_le h fun i => ?_
    refine (Finset.single_le_sum
      (f := fun k => eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans ?_
    refine (Finset.single_le_sum
      (f := fun j => ∑ k, eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans ?_
    exact (le_add_self.trans le_add_self).trans le_self_add
  have h2 := (h1 0 1).add (h1 1 0)
  rw [add_zero] at h2
  refine tendsto_zero_of_le h2 fun i => ?_
  have h3 : (X i).F - Y.F = (fun x => (X i).da 0 1 x - Y.da 0 1 x) -
      fun x => (X i).da 1 0 x - Y.da 1 0 x := by
    funext x
    simp only [FEConfig.F, Pi.sub_apply]
    ring
  rw [h3]
  exact eLpNorm_sub_le one_le_two

/-- The `L²` distance of `1 - |φ|²` tends to zero with `dist_𝔈`. -/
private theorem tendsto_eLpNorm_sub_charge (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((fun x => 1 - ‖(X i).φ x‖ ^ 2) - fun x => 1 - ‖Y.φ x‖ ^ 2) 2
      volume) l (𝓝 0) := by
  have hG : Tendsto (fun i => eLpNorm ((X i).G - Y.G) 2 volume) l (𝓝 0) :=
    tendsto_zero_of_le h fun i =>
      le_self_add.trans ((le_add_self.trans le_self_add).trans le_self_add)
  have h1 := ENNReal.Tendsto.const_mul (a := ‖(2 : ℝ)‖ₑ) (hG.add (tendsto_eLpNorm_sub_F h))
    (Or.inr eNorm_ne_top)
  rw [add_zero, mul_zero] at h1
  refine tendsto_zero_of_le h1 fun i => ?_
  have h2 : ((fun x => 1 - ‖(X i).φ x‖ ^ 2) - fun x => 1 - ‖Y.φ x‖ ^ 2) =
      (2 : ℝ) • (((X i).G - Y.G) + ((X i).F - Y.F)) := by
    funext x
    simp only [FEConfig.G, gaussTension, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h2, eLpNorm_const_smul]
  gcongr
  exact eLpNorm_add_le one_le_two

/-- Convergence of functions in `L²` in terms of the classes. -/
private theorem tendsto_toLp_two {E : Type*} [NormedAddCommGroup E] {u : ι → Plane → E}
    {v : Plane → E} (hu : ∀ i, MemLp (u i) 2 volume) (hv : MemLp v 2 volume)
    (h : Tendsto (fun i => eLpNorm (u i - v) 2 volume) l (𝓝 0)) :
    Tendsto (fun i => (hu i).toLp (u i)) l (𝓝 (hv.toLp v)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2 h

private theorem tendsto_eLpNorm_two {E : Type*} [NormedAddCommGroup E] {u : ι → Plane → E}
    {v : Plane → E} (hu : ∀ i, MemLp (u i) 2 volume) (hv : MemLp v 2 volume)
    (h : Tendsto (fun i => eLpNorm (u i - v) 2 volume) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i) 2 volume) l (𝓝 (eLpNorm v 2 volume)) := by
  have h1 := (tendsto_toLp_two hu hv h).eNorm
  simpa only [Lp.eNorm_toLp] using h1

/-- The abelian Higgs energy is continuous with respect to `dist_𝔈`. -/
theorem tendsto_higgsEnergy {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig} (lam : ℝ)
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    Tendsto (fun i => (X i).higgsEnergy lam) l (𝓝 (Y.higgsEnergy lam)) := by
  have hD : ∀ j, Tendsto (fun i => eLpNorm ((X i).Dφ j) 2 volume) l
      (𝓝 (eLpNorm (Y.Dφ j) 2 volume)) := fun j =>
    tendsto_eLpNorm_two (fun i => (X i).memLp_Dφ j) (Y.memLp_Dφ j) (tendsto_eLpNorm_sub_Dφ h j)
  have hF := tendsto_eLpNorm_two (fun i => (X i).memLp_F) Y.memLp_F (tendsto_eLpNorm_sub_F h)
  have hC := tendsto_eLpNorm_two (fun i => (X i).memLp_charge) Y.memLp_charge
    (tendsto_eLpNorm_sub_charge h)
  unfold FEConfig.higgsEnergy
  refine ENNReal.Tendsto.div_const ?_ (Or.inr two_ne_zero)
  refine ((tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.pow (hD j)).add
    (ENNReal.Tendsto.pow hF)).add ?_
  exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow hC) (Or.inr ENNReal.ofReal_ne_top)

/-- The degree as a combination of `L²` pairings. -/
private theorem degree_eq_inner (Z : FEConfig) : Z.degree = (2 * Real.pi)⁻¹ *
    (⟪Z.memLp_charge.toLp _, Z.memLp_F.toLp _⟫_ℝ +
      2 * (⟪(Z.memLp_Dφ 0).toLp _, (Z.memLp_Dφ 1).toLp _⟫_ℂ).im) := by
  have h1 : Integrable fun x => (1 - ‖Z.φ x‖ ^ 2) * Z.F x :=
    Z.memLp_charge.integrable_mul Z.memLp_F
  have h2 : Integrable fun x => conj (Z.Dφ 0 x) * Z.Dφ 1 x :=
    MemLp.integrable_mul (p := 2) (q := 2)
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Z.memLp_Dφ 0)) (Z.memLp_Dφ 1)
  have h3 : ⟪Z.memLp_charge.toLp _, Z.memLp_F.toLp _⟫_ℝ =
      ∫ x, (1 - ‖Z.φ x‖ ^ 2) * Z.F x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Z.memLp_charge.coeFn_toLp, Z.memLp_F.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have h4 : ⟪(Z.memLp_Dφ 0).toLp _, (Z.memLp_Dφ 1).toLp _⟫_ℂ =
      ∫ x, conj (Z.Dφ 0 x) * Z.Dφ 1 x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Z.memLp_Dφ 0).coeFn_toLp, (Z.memLp_Dφ 1).coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, mul_comm]
  have h5 : ∫ x, (conj (Z.Dφ 0 x) * Z.Dφ 1 x).im = (∫ x, conj (Z.Dφ 0 x) * Z.Dφ 1 x).im :=
    integral_im h2
  have h6 : Integrable fun x => (conj (Z.Dφ 0 x) * Z.Dφ 1 x).im := h2.im
  rw [h3, h4, ← h5, ← integral_const_mul, ← integral_add h1 (h6.const_mul 2)]
  rfl

/-- The topological degree is continuous with respect to `dist_𝔈`. -/
theorem tendsto_degree {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    Tendsto (fun i => (X i).degree) l (𝓝 Y.degree) := by
  simp only [degree_eq_inner]
  have hC := tendsto_toLp_two (fun i => (X i).memLp_charge) Y.memLp_charge
    (tendsto_eLpNorm_sub_charge h)
  have hF := tendsto_toLp_two (fun i => (X i).memLp_F) Y.memLp_F (tendsto_eLpNorm_sub_F h)
  have hD : ∀ j, Tendsto (fun i => ((X i).memLp_Dφ j).toLp _) l (𝓝 ((Y.memLp_Dφ j).toLp _)) :=
    fun j => tendsto_toLp_two (fun i => (X i).memLp_Dφ j) (Y.memLp_Dφ j)
      (tendsto_eLpNorm_sub_Dφ h j)
  have hi := (Complex.continuous_im.tendsto _).comp ((hD 0).inner (𝕜 := ℂ) (hD 1))
  exact ((hC.inner (𝕜 := ℝ) hF).add (hi.const_mul 2)).const_mul _

end Magnetic
