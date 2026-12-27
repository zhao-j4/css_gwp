module

public import css_gwp.Caloric.ExtDefs
public import css_gwp.Caloric.MetricDefs
public import css_gwp.Conservation.Defs
public import Mathlib.Topology.EMetricSpace.Defs
import css_gwp.Caloric.Energy
import css_gwp.Configurations.ChangeConnection
import css_gwp.Caloric.GeneralMetric.Approx
import css_gwp.Conservation.Continuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Definition 1.1: the topology on the space of finite-energy configurations

The definitions are in `css_gwp.Basic`: `FEConfig` is the space `𝔈` of finite-energy
configurations and `distE` the metric `dist_𝔈`. This file proves the properties of the topology. The
topology of `𝔈` in the paper is finer than that of `dist_𝔈`: it is the coarsest topology for which

* (i) `(A, φ) ↦ 𝐃φ ∈ L²`,
* (ii) `(A, φ) ↦ G ∈ H¹ ∩ L^∞`,
* (iii) `(A, φ) ↦ (A, φ) ∈ (L⁴ ∩ Ḣ¹) × (L² + L^∞)`

are continuous. It is given by the extended metric `edist X Y = dist_𝔈(X, Y) + ‖δG‖_{L^∞}`.
Configurations are functions, not classes modulo null sets, so this is a pseudometric:
`edist X Y = 0` if and only if `X` and `Y` agree almost everywhere (`FEConfig.edist_eq_zero_iff`).

The space `C_t(I → 𝔈)` consists of the `X : ℝ → FEConfig` with `ContinuousOn X I`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace Magnetic

section Aux

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f g h : Plane → E}

private theorem tendsto_add_zero_iff {ι : Type*} {l : Filter ι} {u v : ι → ℝ≥0∞} :
    Tendsto (fun i => u i + v i) l (𝓝 0) ↔ Tendsto u l (𝓝 0) ∧ Tendsto v l (𝓝 0) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by simpa using h.1.add h.2⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun _ => le_self_add
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun _ => le_add_self

private theorem tendsto_sum_zero_iff {ι : Type*} {l : Filter ι} {u : Fin 2 → ι → ℝ≥0∞} :
    Tendsto (fun i => ∑ j, u j i) l (𝓝 0) ↔ ∀ j, Tendsto (u j) l (𝓝 0) := by
  simp only [Fin.sum_univ_two, tendsto_add_zero_iff, Fin.forall_fin_two]

end Aux

/-- A function with vanishing `L² + L^∞` norm vanishes almost everywhere. -/
private theorem ae_eq_zero_of_normL2Linf {f : Plane → ℂ} (h : normL2Linf f = 0) :
    f =ᵐ[volume] 0 := by
  have hε : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    ENNReal.inv_pos.2 (by finiteness)
  have hg : ∀ n : ℕ, ∃ g : Plane → ℂ, eLpNorm g 2 volume +
      eLpNorm (fun x => f x - g x) ⊤ volume < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    iInf_lt_iff.1 (h.trans_lt (hε n))
  choose g hg using hg
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h1
  have h2 : Tendsto (fun n => eLpNorm (g n - 0) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => by simpa using le_self_add.trans (hg n).le
  have hgm : ∀ n, AEStronglyMeasurable (g n) volume := fun n => by
    by_contra hn
    have := le_self_add.trans_lt (hg n)
    rw [eLpNorm_of_not_aestronglyMeasurable hn] at this
    exact not_top_lt this
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h2).exists_seq_tendsto_ae
  have hsup : ∀ n, ∀ᵐ x, ‖f x - g n x‖ₑ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    have hm : AEStronglyMeasurable (fun x => f x - g n x) volume := by
      by_contra hn
      have := le_add_self.trans_lt (hg n)
      rw [eLpNorm_of_not_aestronglyMeasurable hn] at this
      exact not_top_lt this
    have h3 := ae_le_eLpNormEssSup (f := fun x => f x - g n x) (μ := (volume : Measure Plane))
    filter_upwards [h3] with x hx
    rw [← eLpNorm_exponent_top hm] at hx
    exact hx.trans (le_add_self.trans (hg n).le)
  filter_upwards [hae, ae_all_iff.2 hsup] with x hx hs
  have h4 : Tendsto (fun k => g (ns k) x) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim.comp hns.tendsto_atTop) (fun _ => zero_le) fun k => ?_
    rw [edist_comm, eDist_eq_eNorm_sub]
    exact hs (ns k)
  exact tendsto_nhds_unique h4 hx

private theorem weakDeriv_ae_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {v : Plane} {f f' g g' : Plane → F} (h : HasWeakDeriv univ v f g)
    (h' : HasWeakDeriv univ v f' g') (hf : f =ᵐ[volume] f') : g =ᵐ[volume] g' := by
  have h1 := HasWeakDeriv.congr_ae h (g' := g) (by simpa using hf) (by rfl)
  simpa using HasWeakDeriv.ae_unique isOpen_univ h1 h'

theorem FEConfig.edist_def (X Y : FEConfig) :
    edist X Y = distE X Y + eLpNorm (fun x => X.G x - Y.G x) ⊤ volume := rfl

theorem distE_le_edist (X Y : FEConfig) : distE X Y ≤ edist X Y := le_self_add

/-- Two configurations have distance zero if and only if they agree almost everywhere. -/
theorem FEConfig.edist_eq_zero_iff (X Y : FEConfig) : edist X Y = 0 ↔ X.Equiv Y := by
  constructor
  · intro h
    simp only [FEConfig.edist_def, distE, distA, add_eq_zero, Finset.sum_eq_zero_iff,
      Finset.mem_univ, true_imp_iff] at h
    obtain ⟨⟨⟨-, ha, -⟩, hφ⟩, -⟩ := h
    refine ⟨fun k => ?_, ?_⟩
    · have h0 := (eLpNorm_eq_zero_iff (by norm_num)).1 (ha k)
      filter_upwards [h0] with x hx using sub_eq_zero.1 hx
    · filter_upwards [ae_eq_zero_of_normL2Linf hφ] with x hx using sub_eq_zero.1 hx
  · intro h
    have hda : ∀ j k, X.da j k =ᵐ[volume] Y.da j k := fun j k =>
      weakDeriv_ae_eq (X.weak_da j k) (Y.weak_da j k) (h.1 k)
    have hF : (fun x => X.da 0 1 x - X.da 1 0 x) =ᵐ[volume] fun x => Y.da 0 1 x - Y.da 1 0 x := by
      filter_upwards [hda 0 1, hda 1 0] with x h1 h2 using by rw [h1, h2]
    have hG : X.G =ᵐ[volume] Y.G := by
      filter_upwards [hF, h.2] with x h1 h2
      simp only [FEConfig.G, FEConfig.F, gaussTension, h1, h2]
    have hdG : ∀ j, X.dG j =ᵐ[volume] Y.dG j := fun j =>
      weakDeriv_ae_eq (X.weak_dG j) (Y.weak_dG j) hG
    have hDφ : ∀ j, X.Dφ j =ᵐ[volume] Y.Dφ j := by
      intro j
      have h1 := weakDeriv_ae_eq (X.weak_Dφ j).2 (Y.weak_Dφ j).2 h.2
      filter_upwards [h1, h.1 j, h.2] with x h1 h2 h3
      simp only [conn_apply_basis, h2, h3] at h1
      exact add_right_cancel h1
    have hz : ∀ {E : Type} [NormedAddCommGroup E] {p : ℝ≥0∞} {f g : Plane → E},
        f =ᵐ[volume] g → eLpNorm (fun x => f x - g x) p volume = 0 := by
      intro E _ p f g hfg
      rw [eLpNorm_congr_ae (g := fun _ => 0) (hfg.mono fun x hx => by simp [hx])]
      simp
    have hφ : normL2Linf (fun x => X.φ x - Y.φ x) = 0 := by
      rw [normL2Linf_congr_ae (g := fun _ => 0) (h.2.mono fun x hx => by simp [hx]),
        normL2Linf_zero]
    simp only [FEConfig.edist_def, distE, distDφ, distG, distA, hz hG, hz (hda _ _), hz (hdG _),
      hz (hDφ _), hz (h.1 _), hφ, Finset.sum_const_zero, add_zero]

/-- **Definition 1.1**, the topology of `𝔈`. A family of configurations converges to `Y` if and only
if its images under the maps (i) `𝐃φ ∈ L²`, (ii) `G ∈ H¹ ∩ L^∞` and
(iii) `(A, φ) ∈ (L⁴ ∩ Ḣ¹) × (L² + L^∞)` converge to those of `Y`. -/
theorem FEConfig.tendsto_iff {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig} :
    Tendsto X l (𝓝 Y) ↔
      (∀ j, Tendsto (fun i => eLpNorm (fun x => (X i).Dφ j x - Y.Dφ j x) 2 volume) l (𝓝 0)) ∧
      (Tendsto (fun i => eLpNorm (fun x => (X i).G x - Y.G x) 2 volume) l (𝓝 0) ∧
        (∀ j, Tendsto (fun i => eLpNorm (fun x => (X i).dG j x - Y.dG j x) 2 volume) l (𝓝 0)) ∧
        Tendsto (fun i => eLpNorm (fun x => (X i).G x - Y.G x) ⊤ volume) l (𝓝 0)) ∧
      (∀ k, Tendsto (fun i => eLpNorm (fun x => (X i).a k x - Y.a k x) 4 volume) l (𝓝 0)) ∧
      (∀ j k,
        Tendsto (fun i => eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume) l (𝓝 0)) ∧
      Tendsto (fun i => normL2Linf (fun x => (X i).φ x - Y.φ x)) l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp only [FEConfig.edist_def, distE, distDφ, distG, distA, tendsto_add_zero_iff,
    tendsto_sum_zero_iff]
  tauto

/-- The abelian Higgs energy is continuous on `𝔈`. -/
theorem FEConfig.continuous_higgsEnergy (lam : ℝ) :
    Continuous fun X : FEConfig => X.higgsEnergy lam := by
  refine continuous_iff_continuousAt.2 fun Y => tendsto_higgsEnergy lam ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.1 tendsto_id) (fun _ => zero_le) fun X => distE_le_edist X Y

/-- The topological degree is continuous on `𝔈`. -/
theorem FEConfig.continuous_degree : Continuous fun X : FEConfig => X.degree := by
  refine continuous_iff_continuousAt.2 fun Y => tendsto_degree ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.1 tendsto_id) (fun _ => zero_le) fun X => distE_le_edist X Y

end Magnetic
