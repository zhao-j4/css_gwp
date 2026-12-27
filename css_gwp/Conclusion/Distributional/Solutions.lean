module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Conclusion.Distributional.HeatGauge.Defs
import css_gwp.Conclusion.Basic
import css_gwp.Conclusion.CaloricTemporal
import css_gwp.Conclusion.Distributional.Ampere
import css_gwp.Conclusion.Distributional.Basic
import css_gwp.Conclusion.Distributional.GaugeEquation
import css_gwp.Conclusion.Distributional.GaugeTransform
import css_gwp.Conclusion.Distributional.Limit
import css_gwp.Conclusion.Distributional.Potential
import css_gwp.Conclusion.Distributional.Reduced
import css_gwp.Conclusion.Distributional.Uniqueness
import css_gwp.Conclusion.Smooth.Coulomb
import css_gwp.Conclusion.Transformation
import css_gwp.Caloric.Extension
import css_gwp.Caloric.Extension.Existence
import css_gwp.Caloric.GeneralMetric
import css_gwp.Caloric.GeneralRegularisation
import css_gwp.Caloric.Uniqueness

/-!
# Section 11: finite-energy solutions in caloric-temporal gauge

Theorem 11.1 (`thm:cts`) in caloric-temporal gauge for the solutions `IsSolutionCT`, in the sense of
distributions: existence (`exists_solutionCT`), unconditional uniqueness (`solutionCT_unique`),
continuity of the data-to-solution map (`solutionCT_continuous`) and the conservation laws
(`solutionCT_conserved`). Proposition 11.2 (`prop:ctc-to-dt`): the transformation to DeTurck gauge
(`IsSolutionCT.to_dt`, `solutionCT_to_dt_continuous`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Finite-energy solutions and the equations at `s = 0` -/

/-- The path `t ↦ (A_x(t), φ(t))` of a solution solves the equations at `s = 0`, where the electric
potential is `∫_0^S ∂^j e^{rΔ}F_{tj}(0) dr`. -/
theorem IsSolutionCT.isReducedCT {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {E : ℝ → CaloricExt lam S} {At : ℝ → ℝ → Plane → ℝ}
    (h : IsSolutionCT lam S (Icc 0 T) E At) :
    IsReducedCT lam S (Icc 0 T) fun t => (E t).X where
  continuousOn t ht := by
    obtain ⟨C, hC⟩ := CaloricExt.distE_le_dist1 (S := S) hlam (le_refl 2) 0
    rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
    have h1 := h.continuous 2 0 t ht
    have h2 : Tendsto (fun r => ((C + 1 : ℝ≥0) : ℝ≥0∞) * ((E r).dist1 2 0 (E t) +
        eLpNorm (fun x => (E r).X.G x - (E t).X.G x) ⊤ volume)) (𝓝[Icc 0 T] t) (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.coe_ne_top (r := C + 1)))
      rwa [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun r => ?_
    rw [FEConfig.edist_def, mul_add]
    refine add_le_add ((hC _ _).trans ?_) ?_
    · gcongr
      exact le_self_add
    · refine le_mul_of_one_le_left zero_le ?_
      exact ENNReal.one_le_coe_iff.2 le_add_self
  schrodinger ψ hψ hc t ht := by
    have ht' := interior_subset ht
    have h1 := h.schrodinger ψ hψ hc t ht
    rwa [integral_congr_ae (g := fun x => ((E t).X.elecPot S 0 x : ℂ) * (E t).X.φ x * (ψ x : ℂ))
      ((h.elecPot_ae hlam hT hS t ht' 0 (left_mem_Icc.2 hS.le)).mono
        fun x hx => by simp only [hx])] at h1
  ampere j ψ hψ hc t ht := by
    have ht' := interior_subset ht
    have h1 := h.ampere j ψ hψ hc t ht
    rwa [FEConfig.amperePair_eq _ j hψ hc, integral_congr_ae
      (f := fun x => At t 0 x * fderiv ℝ ψ x (e j))
      (g := fun x => (E t).X.elecPot S 0 x * fderiv ℝ ψ x (e j))
      ((h.elecPot_ae hlam hT hS t ht' 0 (left_mem_Icc.2 hS.le)).mono
        fun x hx => by simp only [hx])] at h1

/-- **Theorem 11.1** (`thm:cts`), unconditional uniqueness in caloric-temporal gauge: two
finite-energy solutions on `[0, T]` with the same data agree, on `[0, T] × ℝ² × [0, S]`. -/
theorem solutionCT_unique {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {E E' : ℝ → CaloricExt lam S} {At At' : ℝ → ℝ → Plane → ℝ}
    (h : IsSolutionCT lam S (Icc 0 T) E At) (h' : IsSolutionCT lam S (Icc 0 T) E' At')
    (h0 : (E 0).X.Equiv (E' 0).X) : ∀ t ∈ Icc 0 T,
      (E t).X.Equiv (E' t).X ∧
      (∀ s ∈ Ioc 0 S, (∀ k, (E t).conn s k =ᵐ[volume] (E' t).conn s k) ∧
        (E t).scalar s =ᵐ[volume] (E' t).scalar s) ∧
      ∀ s ∈ Icc 0 S, At t s =ᵐ[volume] At' t s := by
  intro t ht
  have h1 := (h.isReducedCT hlam hT hS).unique hlam hT hS (h'.isReducedCT hlam hT hS) h0 t ht
  refine ⟨h1, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h2, h3, -⟩ := (E t).unique (E' t) h1 hs
    exact ⟨h2, h3 []⟩
  · refine (h.elecPot_ae hlam hT hS t ht s hs).trans
      (EventuallyEq.trans ?_ (h'.elecPot_ae hlam hT hS t ht s hs).symm)
    rw [h1.isGaugeTransform.elecPot_eq S s]

/-- Unconditional uniqueness on `[0, ∞)`. -/
theorem solutionCT_unique_global {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    {E E' : ℝ → CaloricExt lam S} {At At' : ℝ → ℝ → Plane → ℝ}
    (h : IsSolutionCT lam S (Ici 0) E At) (h' : IsSolutionCT lam S (Ici 0) E' At')
    (h0 : (E 0).X.Equiv (E' 0).X) : ∀ t ≥ 0,
      (E t).X.Equiv (E' t).X ∧
      (∀ s ∈ Ioc 0 S, (∀ k, (E t).conn s k =ᵐ[volume] (E' t).conn s k) ∧
        (E t).scalar s =ᵐ[volume] (E' t).scalar s) ∧
      ∀ s ∈ Icc 0 S, At t s =ᵐ[volume] At' t s := fun t ht =>
  solutionCT_unique hlam (by linarith) hS (h.mono Icc_subset_Ici_self)
    (h'.mono Icc_subset_Ici_self) h0 t ⟨ht, (lt_add_one t).le⟩

/-! ### Existence -/

/-- The conservation laws keep a limit of smooth solutions in `𝔈(S)`. -/
theorem IsLimitCT.memE {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsLimitCT lam T S X) (hm : MemE (1 / 2) lam S (X 0)) :
    ∀ t ∈ Icc 0 T, MemE (1 / 2) lam S (X t) := fun t ht => by
  obtain ⟨h1, -, h2⟩ := (h.conserved hlam hT hS).2 t ht
  have h3 : ∀ j, (X t).dG j =ᵐ[volume] (X 0).dG j := fun j => by
    have h4 : HasWeakDeriv univ (e j) (X t).G ((X 0).dG j) :=
      ((X 0).weak_dG j).congr_ae (by rw [Measure.restrict_univ]; exact h2.symm) EventuallyEq.rfl
    have h5 := HasWeakDeriv.ae_unique isOpen_univ
      (show HasWeakDeriv univ (e j) (X t).G ((X t).dG j) from (X t).weak_dG j) h4
    rwa [Measure.restrict_univ] at h5
  unfold MemE at hm ⊢
  rw [h1]
  simp only [eLpNorm_congr_ae (h3 _)]
  exact hm

/-- **Theorem 11.1** (`thm:cts`), global existence in caloric-temporal gauge: for data in Coulomb
gauge in `𝔈(S)` there is a finite-energy solution on `[0, ∞)`, and it is the limit of smooth
solutions, uniformly on compact intervals of time. -/
theorem exists_solutionCT {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {X₀ : FEConfig}
    (hc : X₀.IsCoulomb) (hm : MemE (1 / 2) lam S X₀) :
    ∃ (E : ℝ → CaloricExt lam S) (At : ℝ → ℝ → Plane → ℝ), IsSolutionCT lam S (Ici 0) E At ∧
      (E 0).X.Equiv X₀ ∧
      ∃ (Γ : ℝ) (A : ℕ → DConn) (φ : ℕ → DSpace → ℂ) (Y : ℕ → ℝ → ℝ → FEConfig),
        (∀ n : ℕ, IsSmoothCT lam (n + 1) S (A n) (φ n) (Y n)) ∧
        (∀ n, eLpNorm (Y n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ) ∧
        ∀ T > 0, Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t 0) (E t).X) atTop (𝓝 0) := by
  obtain ⟨X, -, hX0, hX, Γ, A, φ, Y, h1, h2, h3⟩ := exists_limitCT hlam hS hc hm
  have hm0 : MemE (1 / 2) lam S (X 0) := hX0.symm.memE hm
  have hmem : ∀ t, MemE (1 / 2) lam S (X (max t 0)) := fun t =>
    (hX (max t 0 + 1) (by positivity)).memE hlam (by positivity) hS hm0 _
      ⟨le_max_right _ _, (lt_add_one _).le⟩
  choose E hE using fun t => exists_caloricExt (hmem t)
  have hE' : ∀ t, 0 ≤ t → (E t).X = X t := fun t ht => by rw [hE, max_eq_left ht]
  refine ⟨E, fun t s => (X (max t 0)).elecPot S s, IsSolutionCT.of_forall fun T hT => ?_, ?_, Γ, A,
    φ, Y, h1, h2, fun T hT => ?_⟩
  · refine IsReducedCT.isSolutionCT (X := fun t => X (max t 0)) hlam hT hS ?_ hE
    exact ((hX T hT).isReducedCT hlam hT hS).congr fun t ht => by rw [max_eq_left ht.1]
  · rw [hE' 0 le_rfl]
    exact hX0
  · refine (h3 T hT).congr fun n => ?_
    exact iSup_congr fun t => iSup_congr fun ht => by rw [hE' t ht.1]

/-- Every finite-energy solution with data in Coulomb gauge is a limit of smooth solutions. -/
theorem IsSolutionCT.isLimitCT {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {E : ℝ → CaloricExt lam S} {At : ℝ → ℝ → Plane → ℝ}
    (h : IsSolutionCT lam S (Icc 0 T) E At) (hc : (E 0).X.IsCoulomb) :
    IsLimitCT lam T S fun t => (E t).X := by
  obtain ⟨X, -, hX0, hX, -⟩ := exists_limitCT hlam hS hc (E 0).memE
  have hu := ((hX T hT).isReducedCT hlam hT hS).unique hlam hT hS (h.isReducedCT hlam hT hS) hX0
  obtain ⟨Γ, A, φ, Y, h1, h2, h3⟩ := hX T hT
  refine ⟨Γ, A, φ, Y, h1, h2, h3.congr fun n => ?_⟩
  exact iSup_congr fun t => iSup_congr fun ht => distE_congr_right _ (hu t ht)

/-! ### Conservation laws and continuity of the data-to-solution map -/

/-- **Theorem 11.1** (`thm:cts`): the energy, the degree and the Gauss tension field of a
finite-energy solution in caloric-temporal gauge are conserved. -/
theorem solutionCT_conserved {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {E : ℝ → CaloricExt lam S} {At : ℝ → ℝ → Plane → ℝ}
    (h : IsSolutionCT lam S (Icc 0 T) E At) (hc : (E 0).X.IsCoulomb) : ∀ t ∈ Icc 0 T,
      (E t).X.higgsEnergy lam = (E 0).X.higgsEnergy lam ∧ (E t).X.degree = (E 0).X.degree ∧
        (E t).X.G =ᵐ[volume] (E 0).X.G :=
  ((h.isLimitCT hlam hT hS hc).conserved hlam hT hS).2

/-- **Theorem 11.1** (`thm:cts`): the solution in caloric-temporal gauge depends continuously, in
`C_t([0, T] → 𝔈)`, on data in Coulomb gauge in `𝔈(S)`. -/
theorem solutionCT_continuous {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    (Φ : FEConfig → ℝ → CaloricExt lam S) (At : FEConfig → ℝ → ℝ → Plane → ℝ)
    (hΦ : ∀ X₀ : FEConfig, X₀.IsCoulomb → MemE (1 / 2) lam S X₀ →
      IsSolutionCT lam S (Icc 0 T) (Φ X₀) (At X₀) ∧ (Φ X₀ 0).X.Equiv X₀)
    {X₀ : FEConfig} (hc : X₀.IsCoulomb) (hm : MemE (1 / 2) lam S X₀) :
    TendstoUniformlyOn (fun Y t => (Φ Y t).X) (fun t => (Φ X₀ t).X)
      (𝓝[{Y | Y.IsCoulomb}] X₀) (Icc 0 T) :=
  limitCT_continuous hlam hT hS (fun Y t => (Φ Y t).X) (fun Y hY hY' =>
    ⟨(hΦ Y hY hY').1.isLimitCT hlam hT hS ((hΦ Y hY hY').2.symm.isCoulomb hY), (hΦ Y hY hY').2⟩)
    hc hm

/-! ### The transformation to DeTurck gauge -/

/-- **Proposition 11.2** (`prop:ctc-to-dt`) for finite-energy solutions: every solution in
caloric-temporal gauge is gauge equivalent to a solution of (CSS-DT) with the same data, by a gauge
transformation in `C([0, T]; H²)` which solves `∂_tχ - Δχ = ∂^jA_j - A_t`, `χ(0) = 0`. -/
theorem IsSolutionCT.to_dt {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {E : ℝ → CaloricExt lam S} {At : ℝ → ℝ → Plane → ℝ}
    (h : IsSolutionCT lam S (Icc 0 T) E At) :
    ∃ (Y : ℝ → FEConfig) (g : ℝ → Gauge), IsSolutionDT lam (Icc 0 T) Y ∧ (Y 0).Equiv (E 0).X ∧
      IsHeatGauge T (fun t x => (E t).X.da 0 0 x + (E t).X.da 1 1 x - At t 0 x) g ∧
      ∀ t ∈ Icc 0 T, IsGaugeTransform (g t) (E t).X (Y t) := by
  have hr := h.isReducedCT hlam hT hS
  obtain ⟨g, hg⟩ := hr.exists_isHeatGauge hT hS
  obtain ⟨Y, hY, hYX⟩ := hr.exists_solutionDT hlam hT hS hg
  refine ⟨Y, g, hY, hg.equiv_zero (hYX 0 (left_mem_Icc.2 hT.le)), ⟨hg.init, hg.memLp, hg.memLp_d,
    hg.continuous, fun t ht => (hg.heat t ht).congr fun r => ?_⟩, hYX⟩
  refine eLpNorm_congr_ae ?_
  filter_upwards [h.elecPot_ae hlam hT hS t (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.2 hS.le)]
    with x hx
  simp only [hx]

/-- **Proposition 11.2** (`prop:ctc-to-dt`), continuity of the transformation: if finite-energy
solutions in caloric-temporal gauge with data in Coulomb gauge converge in `C_t([0, T] → 𝔈)`, then
so do the solutions of (CSS-DT) with the same data. -/
theorem solutionCT_to_dt_continuous {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {E : ℕ → ℝ → CaloricExt lam S} {At : ℕ → ℝ → ℝ → Plane → ℝ} {E' : ℝ → CaloricExt lam S}
    {At' : ℝ → ℝ → Plane → ℝ} (h : ∀ n, IsSolutionCT lam S (Icc 0 T) (E n) (At n))
    (h' : IsSolutionCT lam S (Icc 0 T) E' At') (hc : ∀ n, (E n 0).X.IsCoulomb)
    (hc' : (E' 0).X.IsCoulomb) {Y : ℕ → ℝ → FEConfig} {Y' : ℝ → FEConfig}
    (hY : ∀ n, IsSolutionDT lam (Icc 0 T) (Y n)) (hY' : IsSolutionDT lam (Icc 0 T) Y')
    (h0 : ∀ n, (Y n 0).Equiv (E n 0).X) (h0' : (Y' 0).Equiv (E' 0).X)
    (hlim : TendstoUniformlyOn (fun n t => (E n t).X) (fun t => (E' t).X) atTop (Icc 0 T)) :
    TendstoUniformlyOn Y Y' atTop (Icc 0 T) :=
  ctc_to_dt_continuous hlam hT hS (fun n => (h n).isLimitCT hlam hT hS (hc n))
    (h'.isLimitCT hlam hT hS hc') hY hY' h0 h0' hlim

end Magnetic
