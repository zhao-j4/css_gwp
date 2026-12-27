module

public import css_gwp.Introduction.Topology
public import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Configurations.ChangeConnection
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Continuity of the fields of a family of finite-energy configurations

If `X r → Y` in the topology of `𝔈` (Definition 1.1) along a filter, then `A → A` in `L⁴`,
`∇A, 𝐃φ, G, ∇G, F₁₂, |φ|²` converge in `L²`, `G` converges in `L^∞`, and `φ` converges in `L⁴(s)`
for every set `s` of finite measure, as do the partial derivatives `∂_jφ = 𝐃_jφ + i A_j φ` in
`L²(s)`.

For a path `X` with `ContinuousOn X I` use `h.continuousOn t ht : Tendsto X (𝓝[I] t) (𝓝 (X t))`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public section

namespace Magnetic

variable {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig} {s : Set Plane}

/-- `A_k` converges in `L⁴`. -/
theorem FEConfig.tendsto_eLpNorm_a (h : Tendsto X l (𝓝 Y)) (k : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => (X i).a k x - Y.a k x) 4 volume) l (𝓝 0) :=
  (FEConfig.tendsto_iff.1 h).2.2.1 k

/-- `∂_j A_k` converges in `L²`. -/
theorem FEConfig.tendsto_eLpNorm_da (h : Tendsto X l (𝓝 Y)) (j k : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume) l (𝓝 0) :=
  (FEConfig.tendsto_iff.1 h).2.2.2.1 j k

/-- `𝐃_j φ` converges in `L²`. -/
theorem FEConfig.tendsto_eLpNorm_Dφ (h : Tendsto X l (𝓝 Y)) (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => (X i).Dφ j x - Y.Dφ j x) 2 volume) l (𝓝 0) :=
  (FEConfig.tendsto_iff.1 h).1 j

/-- The Gauss tension field converges in `L²`. -/
theorem FEConfig.tendsto_eLpNorm_G (h : Tendsto X l (𝓝 Y)) :
    Tendsto (fun i => eLpNorm (fun x => (X i).G x - Y.G x) 2 volume) l (𝓝 0) :=
  (FEConfig.tendsto_iff.1 h).2.1.1

/-- The Gauss tension field converges in `L^∞`. -/
theorem FEConfig.tendsto_eLpNorm_G_top (h : Tendsto X l (𝓝 Y)) :
    Tendsto (fun i => eLpNorm (fun x => (X i).G x - Y.G x) ⊤ volume) l (𝓝 0) :=
  (FEConfig.tendsto_iff.1 h).2.1.2.2

/-- `∂_j G` converges in `L²`. -/
theorem FEConfig.tendsto_eLpNorm_dG (h : Tendsto X l (𝓝 Y)) (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => (X i).dG j x - Y.dG j x) 2 volume) l (𝓝 0) :=
  (FEConfig.tendsto_iff.1 h).2.1.2.1 j

/-- The magnetic field `F₁₂` converges in `L²`. -/
theorem FEConfig.tendsto_eLpNorm_F (h : Tendsto X l (𝓝 Y)) :
    Tendsto (fun i => eLpNorm (fun x => (X i).F x - Y.F x) 2 volume) l (𝓝 0) := by
  have h2 := (FEConfig.tendsto_eLpNorm_da h 0 1).add (FEConfig.tendsto_eLpNorm_da h 1 0)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => (X i).F x - Y.F x) = (fun x => (X i).da 0 1 x - Y.da 0 1 x) -
      fun x => (X i).da 1 0 x - Y.da 1 0 x := by
    funext x; simp only [FEConfig.F, Pi.sub_apply]; ring
  rw [e]
  exact eLpNorm_sub_le one_le_two

/-- `|φ|²` converges in `L²`. -/
theorem FEConfig.tendsto_eLpNorm_normSq (h : Tendsto X l (𝓝 Y)) :
    Tendsto (fun i => eLpNorm (fun x => ‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2) 2 volume) l (𝓝 0) := by
  have h2 := (FEConfig.tendsto_eLpNorm_G h).add (FEConfig.tendsto_eLpNorm_F h)
  rw [add_zero] at h2
  have h3 := ENNReal.Tendsto.const_mul (a := ‖(2 : ℝ)‖ₑ) h2 (Or.inr (by simp))
  rw [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => ‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2) = (-2 : ℝ) •
      ((fun x => (X i).G x - Y.G x) + fun x => (X i).F x - Y.F x) := by
    funext x
    simp only [FEConfig.G, gaussTension, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e, eLpNorm_const_smul, show ‖(-2 : ℝ)‖ₑ = ‖(2 : ℝ)‖ₑ from eNorm_neg _]
  gcongr
  exact eLpNorm_add_le one_le_two

/-- `‖√|d|‖_{L⁴} = ‖d‖_{L²}^{1/2}`. -/
private theorem eLpNorm_sqrt_abs_four (d : Plane → ℝ) (hd : AEStronglyMeasurable d volume)
    (μ : Measure Plane) (hμ : μ ≤ volume) :
    eLpNorm (fun x => √|d x|) 4 μ = eLpNorm d 2 μ ^ (1 / 2 : ℝ) := by
  have hd' : AEStronglyMeasurable d μ := hd.mono_measure hμ
  have e : (fun x => √|d x|) = fun x => ‖d x‖ ^ (1 / 2 : ℝ) := by
    funext x; rw [Real.sqrt_eq_rpow, Real.norm_eq_abs]
  rw [e, eLpNorm_norm_rpow d hd' (by norm_num)]
  congr 2
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- The scalar field of a finite-energy configuration is in `L⁴` on every set of finite measure. -/
theorem FEConfig.memLp_φ_four (Z : FEConfig) (hs : volume s ≠ ⊤)
    (hφ : AEStronglyMeasurable Z.φ volume) : MemLp Z.φ 4 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs.lt_top⟩
  have hc : MemLp (fun x => 1 - ‖Z.φ x‖ ^ 2) 2 (volume.restrict s) := Z.memLp_charge.restrict s
  have h1 : MemLp (fun x => ‖Z.φ x‖ ^ 2) 2 (volume.restrict s) := by
    have := (memLp_const (1 : ℝ)).sub hc
    refine this.ae_eq (Eventually.of_forall fun x => ?_)
    simp
  have h2 : eLpNorm (fun x => √|‖Z.φ x‖ ^ 2|) 4 (volume.restrict s) < ⊤ := by
    rw [eLpNorm_sqrt_abs_four (fun x => ‖Z.φ x‖ ^ 2) (hφ.norm.pow 2) _ Measure.restrict_le_self]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1.eLpNorm_lt_top.ne
  have h3 : (fun x => √|‖Z.φ x‖ ^ 2|) = fun x => ‖Z.φ x‖ := by
    funext x; rw [abs_of_nonneg (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [h3, eLpNorm_norm _ hφ.restrict] at h2
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 h2

/-- `φ` converges in `L⁴` on every set of finite measure. -/
theorem FEConfig.tendsto_eLpNorm_φ (h : Tendsto X l (𝓝 Y)) (hs : volume s ≠ ⊤) :
    Tendsto (fun i => eLpNorm (fun x => (X i).φ x - Y.φ x) 4 (volume.restrict s)) l (𝓝 0) := by
  have hL := (FEConfig.tendsto_iff.1 h).2.2.2.2
  set μ : Measure Plane := volume.restrict s with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; simpa using hs.lt_top⟩
  have hY : MemLp Y.φ 4 μ := Y.memLp_φ_four hs Y.aestronglyMeasurable_φ
  set V : ℝ≥0∞ := μ univ ^ (4 : ℝ)⁻¹ with hV
  have hVtop : V ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)).ne
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact Eventually.of_forall fun _ => le_top
  have h3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  have h3top : ε / 3 ≠ ⊤ := ENNReal.div_ne_top hεtop (by norm_num)
  -- the height `λ`
  obtain ⟨c, hc0, hcV⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal (2 * c) * V ≤ ε / 3 := by
    have h1 : Tendsto (fun c : ℝ => ENNReal.ofReal (2 * c) * V) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun c : ℝ => ENNReal.ofReal (2 * c)) (𝓝 0) (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.comp (continuous_const_mul (2 : ℝ))).tendsto 0
        simpa [Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const (b := V) h2 (Or.inr hVtop)
    obtain ⟨c, hc, hc0⟩ := (((ENNReal.tendsto_nhds_zero.1 h1 _ (pos_iff_ne_zero.2 h3)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨c, hc0, hc⟩
  -- absolute continuity of `|Y.φ|⁴`
  have h6 : ε / 3 / 2 ≠ 0 := (ENNReal.div_pos h3 ENNReal.ofNat_ne_top).ne'
  obtain ⟨d, hd0, hd⟩ := hY.eLpNorm_indicator_le (by norm_num) (by norm_num) (pos_iff_ne_zero.2 h6)
  -- the smallness `ρ` of the `L² + L^∞` norm
  obtain ⟨ρ, hρ0, hρ1, hρd⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ c ∧ ENNReal.ofReal ((ρ / c) ^ 2) ≤ d := by
    have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal ((ρ / c) ^ 2)) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.comp ((continuous_id.div_const c).pow 2)).tendsto 0
      simpa [Function.comp_def] using this
    obtain ⟨ρ, ⟨hρd, hρc⟩, hρ0⟩ := ((((ENNReal.tendsto_nhds_zero.1 h1 d hd0).and
      (Iic_mem_nhds hc0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ρ, hρ0, hρc, hρd⟩
  have hsq : Tendsto (fun i => eLpNorm (fun x => ‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2) 2 volume ^
      (1 / 2 : ℝ)) l (𝓝 0) := by
    have := (FEConfig.tendsto_eLpNorm_normSq h).ennrpow_const (1 / 2 : ℝ)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hL (ENNReal.ofReal ρ) (by simpa using hρ0) |>.and
    (hL.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal ρ by simpa using hρ0)),
    ENNReal.tendsto_nhds_zero.1 hsq _ (pos_iff_ne_zero.2 h3)] with i hi hi2
  obtain ⟨g, hg⟩ := iInf_lt_iff.1 hi.2
  have hXm := (X i).aestronglyMeasurable_φ
  have hfm : AEStronglyMeasurable (fun x => (X i).φ x - Y.φ x) volume :=
    hXm.sub Y.aestronglyMeasurable_φ
  have hgm : AEStronglyMeasurable g volume := by
    by_contra hn
    have := le_self_add.trans_lt hg
    rw [eLpNorm_of_not_aestronglyMeasurable hn] at this
    exact not_top_lt this
  set g' := hgm.mk g with hg'
  have hgg' : g =ᵐ[volume] g' := hgm.ae_eq_mk
  set E : Set Plane := {x | c ≤ ‖g' x‖} with hE
  have hEm : MeasurableSet E :=
    measurableSet_le measurable_const hgm.stronglyMeasurable_mk.norm.measurable
  -- the set where `g` is large is small
  have hEvol : volume E ≤ d := by
    have h1 := meas_ge_le_mul_pow_eLpNorm_eNorm (μ := volume) (f := g') (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top (ε := ENNReal.ofReal c) (by simpa using hc0) (by simp)
    have h2 : {x | ENNReal.ofReal c ≤ ‖g' x‖ₑ} = E := by
      ext x
      simp only [hE, mem_ofPred_eq, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
    rw [h2] at h1
    have h4 : eLpNorm g' 2 volume ≤ ENNReal.ofReal ρ := by
      rw [← eLpNorm_congr_ae hgg']
      exact le_self_add.trans hg.le
    refine h1.trans (le_trans ?_ hρd)
    rw [ENNReal.toReal_ofNat]
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow h4 zero_le_two) _).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos hc0, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hc0),
      ENNReal.ofReal_rpow_of_pos hρ0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_two, Real.rpow_two]
    ring
  have hsup : ∀ᵐ x, ‖(X i).φ x - Y.φ x - g x‖ ≤ ρ := by
    have hm : AEStronglyMeasurable (fun x => (X i).φ x - Y.φ x - g x) volume := hfm.sub hgm
    have h1 := ae_le_eLpNormEssSup (f := fun x => (X i).φ x - Y.φ x - g x)
      (μ := (volume : Measure Plane))
    filter_upwards [h1] with x hx
    rw [← eLpNorm_exponent_top hm] at hx
    have h2 := hx.trans (le_add_self.trans hg.le)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hρ0.le] at h2
  -- split
  set f := fun x => (X i).φ x - Y.φ x with hf
  have hsplit : f = Eᶜ.indicator f + E.indicator f := (indicator_compl_add_self E f).symm
  have hfμ : AEStronglyMeasurable f μ := hfm.restrict
  have hsmall : eLpNorm (Eᶜ.indicator f) 4 μ ≤ ε / 3 := by
    refine le_trans ?_ hcV
    have hb : ∀ᵐ x ∂μ, ‖Eᶜ.indicator f x‖ ≤ 2 * c := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hsup, hgg'] with x h1 h2
      by_cases hx : x ∈ E
      · simp [hx, hc0.le]
      · rw [indicator_of_mem (mem_compl hx)]
        have h3 : ‖g x‖ ≤ c := by
          rw [h2]
          exact (not_le.1 hx).le
        have := norm_le_norm_add_norm_sub' (f x) (g x)
        simp only [hf] at this ⊢
        linarith
    refine (eLpNorm_le_of_ae_bound (hfμ.indicator hEm.compl) hb).trans_eq ?_
    rw [hV, ENNReal.toReal_ofNat, mul_comm]
  set D := fun x => ‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2 with hD
  have hDm : AEStronglyMeasurable D volume :=
    (hXm.norm.pow 2).sub (Y.aestronglyMeasurable_φ.norm.pow 2)
  have hlarge : eLpNorm (E.indicator f) 4 μ ≤ ε / 3 + ε / 3 := by
    have hpt : ∀ x, ‖E.indicator f x‖ ≤
        ‖(2 : ℝ) * ‖E.indicator Y.φ x‖ + √|D x|‖ := by
      intro x
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have h1 : ‖(X i).φ x‖ ≤ ‖Y.φ x‖ + √|D x| := by
          have h2 : ‖(X i).φ x‖ ^ 2 ≤ ‖Y.φ x‖ ^ 2 + |D x| := by
            have := le_abs_self (D x)
            simp only [hD] at this ⊢
            linarith
          have h3 := Real.sq_sqrt (abs_nonneg (D x))
          have h4 := Real.sqrt_nonneg |D x|
          nlinarith [norm_nonneg ((X i).φ x), norm_nonneg (Y.φ x)]
        have := norm_sub_le ((X i).φ x) (Y.φ x)
        simp only [hf]
        linarith
      · rw [indicator_of_notMem hx, norm_zero]
        positivity
    have hm1 : AEStronglyMeasurable (fun x => (2 : ℝ) * ‖E.indicator Y.φ x‖) μ :=
      (hY.aestronglyMeasurable.indicator hEm).norm.const_mul 2
    have hm2 : AEStronglyMeasurable (fun x => √|D x|) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hDm.restrict.norm
    refine (eLpNorm_mono (hfμ.indicator hEm) hpt).trans
      ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_))
    · have e : (fun x => (2 : ℝ) * ‖E.indicator Y.φ x‖) =
          (2 : ℝ) • fun x => ‖E.indicator Y.φ x‖ := rfl
      rw [e, eLpNorm_const_smul,
        eLpNorm_norm (E.indicator Y.φ) (hY.aestronglyMeasurable.indicator hEm),
        show ‖(2 : ℝ)‖ₑ = 2 by rw [← ofReal_norm]; norm_num]
      have h1 := hd E hEm.nullMeasurableSet (le_trans (Measure.restrict_le_self E) hEvol)
      exact (mul_le_mul_right h1 2).trans (by rw [ENNReal.mul_div_cancel two_ne_zero
        ENNReal.ofNat_ne_top])
    · rw [eLpNorm_sqrt_abs_four D hDm μ Measure.restrict_le_self]
      exact le_trans (ENNReal.rpow_le_rpow (eLpNorm_mono_measure _ Measure.restrict_le_self)
        (by norm_num)) hi2
  calc eLpNorm f 4 μ = eLpNorm (Eᶜ.indicator f + E.indicator f) 4 μ := by rw [← hsplit]
    _ ≤ eLpNorm (Eᶜ.indicator f) 4 μ + eLpNorm (E.indicator f) 4 μ :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add hsmall hlarge
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- `A_j φ` is in `L²` on every set of finite measure. -/
theorem FEConfig.memLp_a_mul_φ_restrict (Z : FEConfig) (hs : volume s ≠ ⊤) (j : Fin 2) :
    MemLp (fun x => (Z.a j x : ℂ) * Z.φ x) 2 (volume.restrict s) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact MemLp.mul (p := 4) (q := 4) (r := 2) (((Z.memLp_a j).ofReal (K := ℂ)).restrict s)
    (Z.memLp_φ_four hs Z.aestronglyMeasurable_φ)

/-- The partial derivative `∂_jφ = 𝐃_jφ + i A_j φ` of a finite-energy configuration. -/
theorem FEConfig.hasWeakDeriv_φ (Z : FEConfig) (j : Fin 2) :
    HasWeakDeriv univ (e j) Z.φ
      (fun x => Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x)) := by
  have h := (Z.weak_Dφ j).2
  simpa only [conn_apply_basis, mul_assoc] using h

/-- `∂_jφ` is in `L²` on every set of finite measure. -/
theorem FEConfig.memLp_dφ (Z : FEConfig) (hs : volume s ≠ ⊤) (j : Fin 2) :
    MemLp (fun x => Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x)) 2 (volume.restrict s) :=
  ((Z.memLp_Dφ j).restrict s).add ((Z.memLp_a_mul_φ_restrict hs j).const_mul Complex.I)

/-- Products converge: `L^p × L^q → L^r`. -/
theorem tendsto_eLpNorm_mul_sub {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedRing 𝕜] {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (hr : 1 ≤ r) (hq : 1 ≤ q)
    {l : Filter ι}
    {a b : ι → α → 𝕜} {a₀ b₀ : α → 𝕜} (ha₀ : MemLp a₀ p μ) (hb₀ : MemLp b₀ q μ)
    (ham : ∀ᶠ i in l, AEStronglyMeasurable (a i) μ) (hbm : ∀ᶠ i in l, AEStronglyMeasurable (b i) μ)
    (ha : Tendsto (fun i => eLpNorm (fun x => a i x - a₀ x) p μ) l (𝓝 0))
    (hb : Tendsto (fun i => eLpNorm (fun x => b i x - b₀ x) q μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => a i x * b i x - a₀ x * b₀ x) r μ) l (𝓝 0) := by
  have h1 : Tendsto (fun i => eLpNorm (fun x => a i x - a₀ x) p μ *
      (eLpNorm (fun x => b i x - b₀ x) q μ + eLpNorm b₀ q μ) +
      eLpNorm a₀ p μ * eLpNorm (fun x => b i x - b₀ x) q μ) l (𝓝 0) := by
    have h2 := ENNReal.Tendsto.mul ha (Or.inr (by simpa using hb₀.eLpNorm_lt_top.ne))
      (hb.add_const (eLpNorm b₀ q μ)) (Or.inr ENNReal.zero_ne_top)
    have h3 := ENNReal.Tendsto.const_mul (a := eLpNorm a₀ p μ) hb (Or.inr ha₀.eLpNorm_lt_top.ne)
    simpa using h2.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ham, hbm] with i ham hbm
  have hmul : ∀ {f g : α → 𝕜}, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    intro f g hf hg
    have := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hf hg
    exact this
  have hda : AEStronglyMeasurable (fun x => a i x - a₀ x) μ := ham.sub ha₀.aestronglyMeasurable
  have hdb : AEStronglyMeasurable (fun x => b i x - b₀ x) μ := hbm.sub hb₀.aestronglyMeasurable
  have e : (fun x => a i x * b i x - a₀ x * b₀ x) =
      (fun x => (a i x - a₀ x) * b i x) + fun x => a₀ x * (b i x - b₀ x) := by
    funext x; simp only [Pi.add_apply, sub_mul, mul_sub, sub_add_sub_cancel]
  have hbi : eLpNorm (b i) q μ ≤ eLpNorm (fun x => b i x - b₀ x) q μ + eLpNorm b₀ q μ := by
    have e2 : b i = (fun x => b i x - b₀ x) + b₀ := by
      funext x; simp
    conv_lhs => rw [e2]
    exact eLpNorm_add_le hq
  rw [e]
  refine (eLpNorm_add_le hr).trans (add_le_add ?_ (hmul ha₀.aestronglyMeasurable hdb))
  exact (hmul hda hbm).trans (mul_le_mul_right hbi _)

/-- `A_j φ` converges in `L²` on every set of finite measure. -/
theorem FEConfig.tendsto_eLpNorm_a_mul_φ (h : Tendsto X l (𝓝 Y)) (hs : volume s ≠ ⊤)
    (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => ((X i).a j x : ℂ) * (X i).φ x - (Y.a j x : ℂ) * Y.φ x) 2
      (volume.restrict s)) l (𝓝 0) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  have hcast : ∀ Z : FEConfig, MemLp (fun x => (Z.a j x : ℂ)) 4 (volume.restrict s) :=
    fun Z => ((Z.memLp_a j).ofReal (K := ℂ)).restrict s
  refine tendsto_eLpNorm_mul_sub (p := 4) (q := 4) one_le_two (by norm_num) (hcast Y)
    (Y.memLp_φ_four hs Y.aestronglyMeasurable_φ)
    (Eventually.of_forall fun i => (hcast (X i)).aestronglyMeasurable)
    (Eventually.of_forall fun i => (X i).aestronglyMeasurable_φ.restrict) ?_
    (FEConfig.tendsto_eLpNorm_φ h hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (FEConfig.tendsto_eLpNorm_a h j) (fun _ => zero_le) fun i => ?_
  have e : (fun x => ((X i).a j x : ℂ) - (Y.a j x : ℂ)) =
      fun x => (((X i).a j x - Y.a j x : ℝ) : ℂ) := by
    funext x; push_cast; rfl
  have hm : AEStronglyMeasurable (fun x => (X i).a j x - Y.a j x) volume :=
    (((X i).memLp_a j).sub (Y.memLp_a j)).aestronglyMeasurable
  rw [e]
  exact (eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm.restrict)
    hm.restrict (Eventually.of_forall fun x => Complex.norm_real _)).le.trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- `∂_jφ` converges in `L²` on every set of finite measure. -/
theorem FEConfig.tendsto_eLpNorm_dφ (h : Tendsto X l (𝓝 Y)) (hs : volume s ≠ ⊤) (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x =>
      ((X i).Dφ j x + Complex.I * (((X i).a j x : ℂ) * (X i).φ x)) -
        (Y.Dφ j x + Complex.I * ((Y.a j x : ℂ) * Y.φ x))) 2 (volume.restrict s)) l (𝓝 0) := by
  have h2 := (FEConfig.tendsto_eLpNorm_Dφ h j).add
    (FEConfig.tendsto_eLpNorm_a_mul_φ h hs j)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => ((X i).Dφ j x + Complex.I * (((X i).a j x : ℂ) * (X i).φ x)) -
        (Y.Dφ j x + Complex.I * ((Y.a j x : ℂ) * Y.φ x))) =
      (fun x => (X i).Dφ j x - Y.Dφ j x) +
        Complex.I • fun x => ((X i).a j x : ℂ) * (X i).φ x - (Y.a j x : ℂ) * Y.φ x := by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans
    (add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_)
  rw [eLpNorm_const_smul, show ‖Complex.I‖ₑ = 1 by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one], one_mul]

end Magnetic
