module

public import css_gwp.Conclusion.Distributional.GaugeEquation.Kernel
public import css_gwp.Conclusion.Distributional.ElecField
import css_gwp.Difference.WeakEnergy.Continuity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The source `∂^j e^{σΔ} F_{tj}` along a path of configurations

The divergence `div A` of a configuration, continuity and bounds for the electric field
along a path, and the integration by parts which moves `∂_j` onto `e^{SΔ}F_{tj}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.GaugeEquation

open Magnetic.Heat

/-! ### The divergence of `A` -/

/-- `div A = ∂_1A_1 + ∂_2A_2`. -/
@[expose] noncomputable def divA (X : FEConfig) (x : Plane) : ℝ := X.da 0 0 x + X.da 1 1 x

/-- `div A ∈ L²`. -/
theorem memLp_divA (X : FEConfig) : MemLp (divA X) 2 volume :=
  (X.memLp_da 0 0).add (X.memLp_da 1 1)

/-- `∫ div A ψ = -∑_j ∫ A_j ∂_jψ`. -/
theorem integral_divA_mul (X : FEConfig) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, divA X x * ψ x = -∑ j, ∫ x, X.a j x * fderiv ℝ ψ x (e j) := by
  have h1 : ∀ j, Integrable fun x => X.da j j x * ψ x := fun j =>
    MemLp.integrable_mul (p := 2) (q := 2) (X.memLp_da j j)
      (hψ.continuous.memLp_of_hasCompactSupport hc)
  have h2 : ∀ j, ∫ x, X.a j x * fderiv ℝ ψ x (e j) = -∫ x, X.da j j x * ψ x := by
    intro j
    have h := (X.weak_da j j).2.2 ψ hψ hc (subset_univ _)
    simpa only [smul_eq_mul, mul_comm] using h
  simp only [Fin.sum_univ_two, h2, divA, add_mul]
  rw [integral_add (h1 0) (h1 1)]
  ring

/-- `‖div A - div B‖₂ → 0` along a family convergent in `𝔈`. -/
theorem tendsto_eLpNorm_divA {ι : Type*} {l : Filter ι} {X : ι → FEConfig}
    {Y : FEConfig} (h : Tendsto X l (𝓝 Y)) :
    Tendsto (fun i => eLpNorm (fun x => divA (X i) x - divA Y x) 2 volume) l (𝓝 0) := by
  have h2 := (FEConfig.tendsto_eLpNorm_da h 0 0).add (FEConfig.tendsto_eLpNorm_da h 1 1)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have e1 : (fun x => divA (X i) x - divA Y x) = (fun x => (X i).da 0 0 x - Y.da 0 0 x) +
      fun x => (X i).da 1 1 x - Y.da 1 1 x := by
    funext x
    simp only [divA, Pi.add_apply]
    ring
  rw [e1]
  exact eLpNorm_add_le one_le_two

/-! ### The norm of the electric field -/

/-- `∑_j ‖F_{tj} - F'_{tj}‖_{L² + L^{6/5}}`. -/
@[expose] noncomputable def elecDist (X Y : FEConfig) : ℝ≥0∞ :=
  ∑ j, normSum 2 (6 / 5) (fun x => X.elecField j x - Y.elecField j x)

/-- The electric field is continuous on `𝔈`, with values in `L² + L^{6/5}`. -/
theorem tendsto_elecDist {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}
    (h : Tendsto X l (𝓝 Y)) : Tendsto (fun i => elecDist (X i) Y) l (𝓝 0) := by
  have hd : Tendsto (fun i => distE (X i) Y) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 h) (fun _ => zero_le) fun i => distE_le_edist _ _
  have := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ =>
    tendsto_distE_elecField hd j
  rw [Finset.sum_const_zero] at this
  exact this

/-- A difference of electric fields is in `L² + L^{6/5}`. -/
theorem normSum_sub_lt_top (X Y : FEConfig) (j : Fin 2) :
    normSum 2 (6 / 5) (fun x => X.elecField j x - Y.elecField j x) < ⊤ := by
  obtain ⟨g, hg, hg'⟩ := exists_split_of_normSum_lt_top (X.normSum_elecField_lt_top j)
  obtain ⟨k, hk, hk'⟩ := exists_split_of_normSum_lt_top (Y.normSum_elecField_lt_top j)
  refine (iInf_le _ (fun x => g x - k x)).trans_lt (ENNReal.add_lt_top.2
    ⟨(hg.sub hk).eLpNorm_lt_top, ?_⟩)
  have e1 : (fun x => X.elecField j x - Y.elecField j x - (g x - k x)) =
      (fun x => X.elecField j x - g x) - fun x => Y.elecField j x - k x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [e1]
  exact (hg'.sub hk').eLpNorm_lt_top

/-- The triangle inequality in `L² + L^{6/5}`. -/
theorem normSum_le_add_sub (u v : Plane → ℝ) :
    normSum 2 (6 / 5) u ≤
      normSum 2 (6 / 5) v + normSum 2 (6 / 5) (fun x => u x - v x) := by
  unfold normSum
  refine ENNReal.le_iInf_add_iInf fun a b => iInf_le_of_le (a + b) ?_
  have e1 : (fun x => u x - (a + b) x) = (fun x => v x - a x) + fun x => u x - v x - b x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [e1]
  exact (add_le_add (eLpNorm_add_le one_le_two)
    (eLpNorm_add_le one_le_six_div_five)).trans_eq (add_add_add_comm _ _ _ _)

/-- The electric field is bounded along a continuous path on a compact interval. -/
theorem exists_elecField_bound {T : ℝ} {X : ℝ → FEConfig}
    (hX : ContinuousOn X (Icc 0 T)) : ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T,
      ∑ j, normSum 2 (6 / 5) ((X t).elecField j) ≤ M := by
  set N : ℝ → ℝ≥0∞ := fun t => ∑ j, normSum 2 (6 / 5) ((X t).elecField j) with hN
  have hfin : ∀ t, N t < ⊤ := fun t =>
    ENNReal.sum_lt_top.2 fun j _ => (X t).normSum_elecField_lt_top j
  have h : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Icc 0 T, N t ≤ M := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ s, N t ≤ M)
      ⟨0, ENNReal.zero_lt_top, by simp⟩ ?_ ?_ ?_
    · rintro s s' hss ⟨M, hM, h⟩
      exact ⟨M, hM, fun t ht => h t (hss ht)⟩
    · rintro s s' ⟨M, hM, h⟩ ⟨M', hM', h'⟩
      refine ⟨M + M', ENNReal.add_lt_top.2 ⟨hM, hM'⟩, fun t ht => ?_⟩
      rcases ht with ht | ht
      · exact (h t ht).trans le_self_add
      · exact (h' t ht).trans le_add_self
    · intro t ht
      have h1 := (tendsto_elecDist (hX t ht)).eventually_le_const (u := 1) one_pos
      refine ⟨_, h1, N t + 1, ENNReal.add_lt_top.2 ⟨hfin t, ENNReal.one_lt_top⟩, fun r hr => ?_⟩
      refine le_trans ?_ (add_le_add le_rfl hr)
      unfold elecDist
      rw [hN]
      dsimp only
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => normSum_le_add_sub _ _
  obtain ⟨M, hM, h⟩ := h
  refine ⟨M.toNNReal, fun t ht => ?_⟩
  rw [ENNReal.coe_toNNReal hM.ne]
  exact h t ht

/-! ### The source `∂^j e^{σΔ} F_{tj}` -/

/-- `(r, x) ↦ ∑_j ∂_j e^{σΔ}F_{tj}(r)(x)` is continuous along a continuous path. -/
theorem continuous_divHeat_path {Z : ℝ → FEConfig} (hZ : Continuous Z) {σ : ℝ}
    (hσ : 0 < σ) : Continuous (Function.uncurry fun r => divHeat (Z r).elecField σ) := by
  obtain ⟨C, hC⟩ := eNorm_dheat_le_normSum hσ
  have hfin : ∀ r j, normSum 2 (6 / 5) ((Z r).elecField j) < ⊤ := fun r j =>
    (Z r).normSum_elecField_lt_top j
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, x₀⟩
  have h1 : Tendsto (fun p : ℝ × Plane =>
      divHeat (Z p.1).elecField σ p.2 - divHeat (Z r₀).elecField σ p.2) (𝓝 (r₀, x₀)) (𝓝 0) := by
    have h2 : Tendsto (fun p : ℝ × Plane => (C : ℝ≥0∞) * elecDist (Z p.1) (Z r₀))
        (𝓝 (r₀, x₀)) (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
        ((tendsto_elecDist (hZ.tendsto r₀)).comp (continuous_fst.tendsto (r₀, x₀)))
        (Or.inr ENNReal.coe_ne_top)
      rwa [mul_zero] at h3
    refine tendsto_zero_iff_eNorm_tendsto_zero.2 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun p => ?_
    have e1 : divHeat (Z p.1).elecField σ p.2 - divHeat (Z r₀).elecField σ p.2 =
        ∑ j, dheat j σ (fun x => (Z p.1).elecField j x - (Z r₀).elecField j x) p.2 := by
      simp only [divHeat, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => dheat_sub_of_normSum (hfin _ j) (hfin _ j) hσ j _
    rw [e1]
    unfold elecDist
    rw [Finset.mul_sum]
    exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      hC _ j _ (normSum_sub_lt_top _ _ j))
  have h4 : ContinuousAt (fun p : ℝ × Plane => divHeat (Z r₀).elecField σ p.2) (r₀, x₀) := by
    have : Continuous (divHeat (Z r₀).elecField σ) :=
      continuous_finsetSum _ fun j _ =>
        continuous_dheat (heatAdm_of_normSum_lt_top (hfin r₀ j)) j hσ
    exact (this.comp continuous_snd).continuousAt
  have h5 := h1.add h4.tendsto
  rw [zero_add] at h5
  exact h5.congr fun p => sub_add_cancel _ _

/-- `∑_j ∂_j e^{σΔ}F_{tj}` is bounded along a path with bounded electric field. -/
theorem exists_norm_divHeat_path_le {Z : ℝ → FEConfig} {M : ℝ≥0}
    (hM : ∀ r, ∑ j, normSum 2 (6 / 5) ((Z r).elecField j) ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    ∃ K : ℝ, ∀ r x, ‖divHeat (Z r).elecField σ x‖ ≤ K := by
  obtain ⟨C, hC⟩ := eNorm_dheat_le_normSum hσ
  refine ⟨(C * M : ℝ≥0), fun r x => ?_⟩
  have h : ‖divHeat (Z r).elecField σ x‖ₑ ≤ (C * M : ℝ≥0) := by
    refine (eNorm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      hC _ j x ((Z r).normSum_elecField_lt_top j)).trans ?_
    rw [← Finset.mul_sum, ENNReal.coe_mul]
    exact mul_le_mul_right (hM r) _
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (C * M).coe_nonneg).1 h

/-- `∫ (∑_j e^{SΔ}F_{tj} ∂_jψ) = -∫ (∑_j ∂_j e^{SΔ}F_{tj}) ψ`. -/
theorem sum_integral_heat_mul_fderiv {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {S : ℝ} (hS : 0 < S) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∑ j, ∫ x, heat S (f j) x * fderiv ℝ ψ x (e j) = -∫ x, divHeat f S x * ψ x := by
  have had := fun j => heatAdm_of_normSum_lt_top (hf j)
  have hsm : ∀ j, ContDiff ℝ ∞ (heat S (f j)) := fun j => contDiff_heat (had j) hS
  have hd : ∀ j, Continuous fun x => fderiv ℝ (heat S (f j)) x (e j) := fun j =>
    ((hsm j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ : ∀ j : Fin 2, Continuous fun x => fderiv ℝ ψ x (e j) := fun j =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : ∀ j, Integrable fun x => fderiv ℝ (heat S (f j)) x (e j) * ψ x := fun j =>
    ((hd j).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h1 : ∀ j, ∫ x, heat S (f j) x * fderiv ℝ ψ x (e j) =
      -∫ x, fderiv ℝ (heat S (f j)) x (e j) * ψ x := by
    intro j
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 j) ?_ ?_
      (fun x _ => (hsm j).differentiable (by simp) x)
      (fun x _ => hψ.differentiable (by simp) x)
    · exact ((hsm j).continuous.mul (hdψ j)).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (e j)).mul_left
    · exact ((hsm j).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun j _ => i1 j]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [divHeat, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [fderiv_heat_apply (had j) hS x j]

end Magnetic.GaugeEquation
