module

public import css_gwp.Difference.RoughDifference.Pointwise
public import css_gwp.Difference.WeakEnergy.Continuity
public import css_gwp.Conservation.Defs
public import css_gwp.Introduction.Topology
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# The data of the weak equations for `φ` and `A_k`, locally in space

For a finite-energy configuration `Z` and an index `o` (`none` for the scalar field, `some k` for
`A_k`) the functions `u`, `∂_j u`, `f_j`, `g` with `∂_t u = ∂_j f_j + g`: their local `L^p` bounds,
and their continuity with respect to `Z` in the topology of `𝔈`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public noncomputable section

namespace Magnetic

/-- The unknown: `φ` or `A_k`. -/
@[expose] def rdu (Z : FEConfig) : Option (Fin 2) → Plane → ℂ
  | none => Z.φ
  | some k => fun x => (Z.a k x : ℂ)

/-- Its derivative `∂_j`. -/
@[expose] def rddu (Z : FEConfig) : Option (Fin 2) → Fin 2 → Plane → ℂ
  | none => fun j x => Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x)
  | some k => fun j x => (Z.da j k x : ℂ)

/-- The flux `f_j` of the equation. -/
@[expose] def rdf (Z : FEConfig) : Option (Fin 2) → Fin 2 → Plane → ℂ
  | none => fun j x => Complex.I * Z.Dφ j x
  | some k => fun j x => (Z.da j k x : ℂ)

/-- The zero order term `g` of the equation. -/
@[expose] def rdg (lam : ℝ) (Z : FEConfig) : Option (Fin 2) → Plane → ℂ
  | none => fun x => rdG lam (‖Z.φ x‖ ^ 2) (fun j => Z.a j x) (Z.φ x) (fun j => Z.Dφ j x)
      (fun j k => Z.da j k x)
  | some k => fun x => (Z.heatSource k x : ℂ)

/-! ### Hölder exponents -/

private theorem holder_four_two : ENNReal.HolderTriple 4 2 (4 / 3) := ⟨by
  rw [ENNReal.inv_div (by simp) (by simp),
    ← ENNReal.toReal_eq_toReal_iff' (by simp) (ENNReal.div_ne_top (by simp) (by simp)),
    ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num⟩

private theorem holder_two_four : ENNReal.HolderTriple 2 4 (4 / 3) := ⟨by
  rw [add_comm]
  exact holder_four_two.inv_add_inv_eq_inv⟩

private theorem one_le_four_thirds : (1 : ℝ≥0∞) ≤ 4 / 3 := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_num

private theorem four_thirds_le_two : (4 / 3 : ℝ≥0∞) ≤ 2 := by
  rw [ENNReal.div_le_iff_le_mul (by simp) (by simp)]
  norm_num

/-! ### Calculus of `L^p` convergence -/

section Lp

variable {ι α : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} {p : ℝ≥0∞}
  {F G : ι → α → ℂ} {F₀ G₀ : α → ℂ}

private theorem tendsto_Lp_add (hp : 1 ≤ p)
    (hF : Tendsto (fun i => eLpNorm (fun x => F i x - F₀ x) p μ) l (𝓝 0))
    (hG : Tendsto (fun i => eLpNorm (fun x => G i x - G₀ x) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => (F i x + G i x) - (F₀ x + G₀ x)) p μ) l (𝓝 0) := by
  have h := hF.add hG
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => (F i x + G i x) - (F₀ x + G₀ x)) =
      (fun x => F i x - F₀ x) + fun x => G i x - G₀ x := by
    funext x; simp only [Pi.add_apply]; ring
  rw [e]
  exact eLpNorm_add_le hp

private theorem tendsto_Lp_sub (hp : 1 ≤ p)
    (hF : Tendsto (fun i => eLpNorm (fun x => F i x - F₀ x) p μ) l (𝓝 0))
    (hG : Tendsto (fun i => eLpNorm (fun x => G i x - G₀ x) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => (F i x - G i x) - (F₀ x - G₀ x)) p μ) l (𝓝 0) := by
  have h := hF.add hG
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => (F i x - G i x) - (F₀ x - G₀ x)) =
      (fun x => F i x - F₀ x) - fun x => G i x - G₀ x := by
    funext x; simp only [Pi.sub_apply]; ring
  rw [e]
  exact eLpNorm_sub_le hp

/-- Convergence under a pointwise linear bound of the differences. -/
private theorem tendsto_Lp_of_le {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {H : ι → α → E} {K : ι → α → E'} {c : ℝ}
    (hm : ∀ i, AEStronglyMeasurable (H i) μ) (hle : ∀ i x, ‖H i x‖ ≤ c * ‖K i x‖)
    (hK : Tendsto (fun i => eLpNorm (K i) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (H i) p μ) l (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) hK (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm i) (Eventually.of_forall (hle i)) p

/-- `L²` convergence implies `L^{4/3}` convergence on a set of finite measure. -/
private theorem tendsto_Lp_four_thirds [IsFiniteMeasure μ] {H : ι → α → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (H i) μ)
    (hH : Tendsto (fun i => eLpNorm (H i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (H i) (4 / 3) μ) l (𝓝 0) := by
  set c : ℝ≥0∞ := μ univ ^ (1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hc
  have hct : c ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top _ _)).ne
    rw [ENNReal.toReal_div]
    norm_num
  have h := ENNReal.Tendsto.mul_const (b := c) hH (Or.inr hct)
  rw [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => eLpNorm_le_eLpNorm_mul_rpow_measure_univ four_thirds_le_two (hm i)

end Lp

/-! ### Bounds on balls -/

section Ball

variable (Z : FEConfig) (R : ℝ)

private theorem finite_ball : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) R)) :=
  ⟨by simpa using (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := 0) (r := R))⟩

private theorem mem_a (j : Fin 2) :
    MemLp (fun x => (Z.a j x : ℂ)) 4 (volume.restrict (Metric.ball (0 : Plane) R)) :=
  ((Z.memLp_a j).ofReal (K := ℂ)).restrict _

private theorem mem_φ : MemLp Z.φ 4 (volume.restrict (Metric.ball (0 : Plane) R)) :=
  Z.memLp_φ_four measure_ball_lt_top.ne Z.aestronglyMeasurable_φ

private theorem mem_conj_φ :
    MemLp (fun x => conj (Z.φ x)) 4 (volume.restrict (Metric.ball (0 : Plane) R)) :=
  (mem_φ Z R).star

private theorem mem_da (j k : Fin 2) :
    MemLp (fun x => (Z.da j k x : ℂ)) 2 (volume.restrict (Metric.ball (0 : Plane) R)) :=
  ((Z.memLp_da j k).ofReal (K := ℂ)).restrict _

private theorem mem_dG (j : Fin 2) :
    MemLp (fun x => (Z.dG j x : ℂ)) 2 (volume.restrict (Metric.ball (0 : Plane) R)) :=
  ((Z.memLp_dG j).ofReal (K := ℂ)).restrict _

private theorem mem_charge : MemLp (fun x => (((1 - ‖Z.φ x‖ ^ 2 : ℝ)) : ℂ)) 2
    (volume.restrict (Metric.ball (0 : Plane) R)) :=
  (Z.memLp_charge.ofReal (K := ℂ)).restrict _

private theorem mem_aD (j : Fin 2) : MemLp (fun x => (Z.a j x : ℂ) * Z.Dφ j x) (4 / 3)
    (volume.restrict (Metric.ball (0 : Plane) R)) := by
  have := holder_four_two
  exact MemLp.mul (p := 4) (q := 2) (mem_a Z R j) ((Z.memLp_Dφ j).restrict _)

private theorem mem_divφ :
    MemLp (fun x => Complex.I * ((Z.da 0 0 x : ℂ) + (Z.da 1 1 x : ℂ)) * Z.φ x) (4 / 3)
      (volume.restrict (Metric.ball (0 : Plane) R)) := by
  have := holder_two_four
  exact MemLp.mul (p := 2) (q := 4) (((mem_da Z R 0 0).add (mem_da Z R 1 1)).const_mul _)
    (mem_φ Z R)

private theorem mem_chargeφ (lam : ℝ) :
    MemLp (fun x => Complex.I * ((lam / 2 : ℝ) : ℂ) * (((1 - ‖Z.φ x‖ ^ 2 : ℝ)) : ℂ) * Z.φ x)
      (4 / 3) (volume.restrict (Metric.ball (0 : Plane) R)) := by
  have := holder_two_four
  exact MemLp.mul (p := 2) (q := 4) ((mem_charge Z R).const_mul _) (mem_φ Z R)

private theorem mem_conjD (k : Fin 2) : MemLp (fun x => conj (Z.φ x) * Z.Dφ k x) (4 / 3)
    (volume.restrict (Metric.ball (0 : Plane) R)) := by
  have := holder_four_two
  exact MemLp.mul (p := 4) (q := 2) (mem_conj_φ Z R) ((Z.memLp_Dφ k).restrict _)

private theorem rdg_none (lam : ℝ) : rdg lam Z none = fun x =>
    ((Z.a 0 x : ℂ) * Z.Dφ 0 x + (Z.a 1 x : ℂ) * Z.Dφ 1 x) +
      (Complex.I * ((Z.da 0 0 x : ℂ) + (Z.da 1 1 x : ℂ)) * Z.φ x +
        Complex.I * ((lam / 2 : ℝ) : ℂ) * (((1 - ‖Z.φ x‖ ^ 2 : ℝ)) : ℂ) * Z.φ x) := by
  funext x
  simp only [rdg, rdG, Fin.sum_univ_two]
  push_cast
  ring

/-- `Re c`, `Im c` as complex numbers. -/
private def reC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private def imC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

private theorem rdg_some (lam : ℝ) (k : Fin 2) : rdg lam Z (some k) = fun x =>
    (reC (conj (Z.φ x) * Z.Dφ k x) + (Z.dG k x : ℂ)) -
      ((eps k 0 : ℂ) * (imC (conj (Z.φ x) * Z.Dφ 0 x) + reC (conj (Z.φ x) * Z.Dφ 0 x) +
          (Z.dG 0 x : ℂ)) +
        (eps k 1 : ℂ) * (imC (conj (Z.φ x) * Z.Dφ 1 x) + reC (conj (Z.φ x) * Z.Dφ 1 x) +
          (Z.dG 1 x : ℂ))) := by
  funext x
  simp only [rdg, FEConfig.heatSource, FEConfig.current, reC, imC,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.ofRealCLM_apply]
  push_cast
  rw [Fin.sum_univ_two]

/-- The unknowns are in `L⁴` on balls. -/
theorem memLp_rdu (o : Option (Fin 2)) :
    MemLp (rdu Z o) 4 (volume.restrict (Metric.ball (0 : Plane) R)) := by
  cases o with
  | none => exact mem_φ Z R
  | some k => exact mem_a Z R k

/-- Their derivatives are in `L²` on balls. -/
theorem memLp_rddu (o : Option (Fin 2)) (j : Fin 2) :
    MemLp (rddu Z o j) 2 (volume.restrict (Metric.ball (0 : Plane) R)) := by
  cases o with
  | none => exact Z.memLp_dφ measure_ball_lt_top.ne j
  | some k => exact mem_da Z R j k

/-- The fluxes are in `L²` on balls. -/
theorem memLp_rdf (o : Option (Fin 2)) (j : Fin 2) :
    MemLp (rdf Z o j) 2 (volume.restrict (Metric.ball (0 : Plane) R)) := by
  cases o with
  | none => exact ((Z.memLp_Dφ j).restrict _).const_mul _
  | some k => exact mem_da Z R j k

/-- The zero order terms are in `L^{4/3}` on balls. -/
theorem memLp_rdg (lam : ℝ) (o : Option (Fin 2)) :
    MemLp (rdg lam Z o) (4 / 3) (volume.restrict (Metric.ball (0 : Plane) R)) := by
  have := finite_ball R
  cases o with
  | none =>
    rw [rdg_none]
    exact ((mem_aD Z R 0).add (mem_aD Z R 1)).add ((mem_divφ Z R).add (mem_chargeφ Z R lam))
  | some k =>
    rw [rdg_some]
    have hG : ∀ j, MemLp (fun x => (Z.dG j x : ℂ)) (4 / 3)
        (volume.restrict (Metric.ball (0 : Plane) R)) :=
      fun j => (mem_dG Z R j).mono_exponent four_thirds_le_two
    have hre : ∀ j, MemLp (fun x => reC (conj (Z.φ x) * Z.Dφ j x)) (4 / 3)
        (volume.restrict (Metric.ball (0 : Plane) R)) :=
      fun j => reC.comp_memLp' (mem_conjD Z R j)
    have him : ∀ j, MemLp (fun x => imC (conj (Z.φ x) * Z.Dφ j x)) (4 / 3)
        (volume.restrict (Metric.ball (0 : Plane) R)) :=
      fun j => imC.comp_memLp' (mem_conjD Z R j)
    exact ((hre k).add (hG k)).sub
      (((((him 0).add (hre 0)).add (hG 0)).const_mul _).add
        ((((him 1).add (hre 1)).add (hG 1)).const_mul _))

/-- The weak derivatives. -/
theorem hasWeakDeriv_rdu (o : Option (Fin 2)) (j : Fin 2) :
    HasWeakDeriv univ (e j) (rdu Z o) (rddu Z o j) := by
  cases o with
  | none => exact Z.hasWeakDeriv_φ j
  | some k => exact HasWeakDeriv.clm_comp Complex.ofRealCLM (Z.weak_da j k)

end Ball

/-! ### Continuity -/

section Continuity

variable {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}

private theorem tendsto_ofReal {p : ℝ≥0∞} {μ : Measure Plane} {H : ι → Plane → ℝ}
    {H₀ : Plane → ℝ} (hm : ∀ i, AEStronglyMeasurable (fun x => (H i x : ℂ) - (H₀ x : ℂ)) μ)
    (hμ : μ ≤ volume)
    (h : Tendsto (fun i => eLpNorm (fun x => H i x - H₀ x) p volume) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => (H i x : ℂ) - (H₀ x : ℂ)) p μ) l (𝓝 0) := by
  refine tendsto_Lp_of_le (c := 1) (K := fun i x => H i x - H₀ x) hm (fun i x => ?_) ?_
  · rw [one_mul, ← Complex.ofReal_sub, Complex.norm_real]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun i => eLpNorm_mono_measure _ hμ

variable (h : Tendsto X l (𝓝 Y)) (R : ℝ)
include h

private theorem tendsto_a (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => ((X i).a j x : ℂ) - (Y.a j x : ℂ)) 4
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) :=
  tendsto_ofReal (fun i => (mem_a (X i) R j).aestronglyMeasurable.sub
    (mem_a Y R j).aestronglyMeasurable) Measure.restrict_le_self (FEConfig.tendsto_eLpNorm_a h j)

private theorem tendsto_da (j k : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => ((X i).da j k x : ℂ) - (Y.da j k x : ℂ)) 2
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) :=
  tendsto_ofReal (fun i => (mem_da (X i) R j k).aestronglyMeasurable.sub
    (mem_da Y R j k).aestronglyMeasurable) Measure.restrict_le_self
    (FEConfig.tendsto_eLpNorm_da h j k)

private theorem tendsto_dG (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => ((X i).dG j x : ℂ) - (Y.dG j x : ℂ)) 2
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) :=
  tendsto_ofReal (fun i => (mem_dG (X i) R j).aestronglyMeasurable.sub
    (mem_dG Y R j).aestronglyMeasurable) Measure.restrict_le_self
    (FEConfig.tendsto_eLpNorm_dG h j)

private theorem tendsto_D (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => (X i).Dφ j x - Y.Dφ j x) 2
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (FEConfig.tendsto_eLpNorm_Dφ h j)
    (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self

private theorem tendsto_φ :
    Tendsto (fun i => eLpNorm (fun x => (X i).φ x - Y.φ x) 4
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) :=
  FEConfig.tendsto_eLpNorm_φ h measure_ball_lt_top.ne

private theorem tendsto_conj_φ :
    Tendsto (fun i => eLpNorm (fun x => conj ((X i).φ x) - conj (Y.φ x)) 4
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  refine tendsto_Lp_of_le (c := 1) (fun i => (mem_conj_φ (X i) R).aestronglyMeasurable.sub
    (mem_conj_φ Y R).aestronglyMeasurable) (fun i x => ?_) (tendsto_φ h R)
  rw [one_mul, ← map_sub, Complex.norm_conj]

private theorem tendsto_charge :
    Tendsto (fun i => eLpNorm (fun x => (((1 - ‖(X i).φ x‖ ^ 2 : ℝ)) : ℂ) -
      (((1 - ‖Y.φ x‖ ^ 2 : ℝ)) : ℂ)) 2 (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  refine tendsto_Lp_of_le (c := 1) (K := fun i x => ‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2)
    (fun i => (mem_charge (X i) R).aestronglyMeasurable.sub
      (mem_charge Y R).aestronglyMeasurable) (fun i x => ?_) ?_
  · rw [one_mul, ← Complex.ofReal_sub, Complex.norm_real,
      show (1 - ‖(X i).φ x‖ ^ 2) - (1 - ‖Y.φ x‖ ^ 2) = -(‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2) by ring,
      norm_neg]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (FEConfig.tendsto_eLpNorm_normSq h) (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self

private theorem tendsto_aD (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => ((X i).a j x : ℂ) * (X i).Dφ j x -
      (Y.a j x : ℂ) * Y.Dφ j x) (4 / 3) (volume.restrict (Metric.ball (0 : Plane) R)))
      l (𝓝 0) := by
  have := holder_four_two
  exact tendsto_eLpNorm_mul_sub (p := 4) (q := 2) one_le_four_thirds one_le_two (mem_a Y R j)
    ((Y.memLp_Dφ j).restrict _)
    (Eventually.of_forall fun i => (mem_a (X i) R j).aestronglyMeasurable)
    (Eventually.of_forall fun i => (((X i).memLp_Dφ j).restrict _).aestronglyMeasurable)
    (tendsto_a h R j) (tendsto_D h R j)

private theorem tendsto_conjD (k : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => conj ((X i).φ x) * (X i).Dφ k x -
      conj (Y.φ x) * Y.Dφ k x) (4 / 3) (volume.restrict (Metric.ball (0 : Plane) R)))
      l (𝓝 0) := by
  have := holder_four_two
  exact tendsto_eLpNorm_mul_sub (p := 4) (q := 2) one_le_four_thirds one_le_two
    (mem_conj_φ Y R) ((Y.memLp_Dφ k).restrict _)
    (Eventually.of_forall fun i => (mem_conj_φ (X i) R).aestronglyMeasurable)
    (Eventually.of_forall fun i => (((X i).memLp_Dφ k).restrict _).aestronglyMeasurable)
    (tendsto_conj_φ h R) (tendsto_D h R k)

private theorem tendsto_divφ :
    Tendsto (fun i => eLpNorm (fun x =>
      Complex.I * (((X i).da 0 0 x : ℂ) + ((X i).da 1 1 x : ℂ)) * (X i).φ x -
        Complex.I * ((Y.da 0 0 x : ℂ) + (Y.da 1 1 x : ℂ)) * Y.φ x) (4 / 3)
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  have := holder_two_four
  have hm : ∀ Z : FEConfig, MemLp (fun x => Complex.I * ((Z.da 0 0 x : ℂ) + (Z.da 1 1 x : ℂ))) 2
      (volume.restrict (Metric.ball (0 : Plane) R)) :=
    fun Z => ((mem_da Z R 0 0).add (mem_da Z R 1 1)).const_mul _
  refine tendsto_eLpNorm_mul_sub (p := 2) (q := 4) one_le_four_thirds (by norm_num) (hm Y)
    (mem_φ Y R) (Eventually.of_forall fun i => (hm (X i)).aestronglyMeasurable)
    (Eventually.of_forall fun i => (mem_φ (X i) R).aestronglyMeasurable) ?_ (tendsto_φ h R)
  refine tendsto_Lp_of_le (c := 1) (K := fun i x =>
      (((X i).da 0 0 x : ℂ) + ((X i).da 1 1 x : ℂ)) - ((Y.da 0 0 x : ℂ) + (Y.da 1 1 x : ℂ)))
    (fun i => (hm (X i)).aestronglyMeasurable.sub (hm Y).aestronglyMeasurable) (fun i x => ?_)
    (tendsto_Lp_add one_le_two (tendsto_da h R 0 0) (tendsto_da h R 1 1))
  rw [one_mul, ← mul_sub, norm_mul, Complex.norm_I, one_mul]

private theorem tendsto_chargeφ (lam : ℝ) :
    Tendsto (fun i => eLpNorm (fun x =>
      Complex.I * ((lam / 2 : ℝ) : ℂ) * (((1 - ‖(X i).φ x‖ ^ 2 : ℝ)) : ℂ) * (X i).φ x -
        Complex.I * ((lam / 2 : ℝ) : ℂ) * (((1 - ‖Y.φ x‖ ^ 2 : ℝ)) : ℂ) * Y.φ x) (4 / 3)
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  have := holder_two_four
  have hm : ∀ Z : FEConfig, MemLp (fun x => Complex.I * ((lam / 2 : ℝ) : ℂ) *
      (((1 - ‖Z.φ x‖ ^ 2 : ℝ)) : ℂ)) 2 (volume.restrict (Metric.ball (0 : Plane) R)) :=
    fun Z => (mem_charge Z R).const_mul _
  refine tendsto_eLpNorm_mul_sub (p := 2) (q := 4) one_le_four_thirds (by norm_num) (hm Y)
    (mem_φ Y R) (Eventually.of_forall fun i => (hm (X i)).aestronglyMeasurable)
    (Eventually.of_forall fun i => (mem_φ (X i) R).aestronglyMeasurable) ?_ (tendsto_φ h R)
  refine tendsto_Lp_of_le (c := ‖Complex.I * ((lam / 2 : ℝ) : ℂ)‖)
    (fun i => (hm (X i)).aestronglyMeasurable.sub (hm Y).aestronglyMeasurable) (fun i x => ?_)
    (tendsto_charge h R)
  rw [← mul_sub, norm_mul]

/-- Continuity of the unknowns in `L⁴` on balls. -/
theorem tendsto_rdu (o : Option (Fin 2)) :
    Tendsto (fun i => eLpNorm (fun x => rdu (X i) o x - rdu Y o x) 4
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  cases o with
  | none => exact tendsto_φ h R
  | some k => exact tendsto_a h R k

/-- Continuity of the derivatives in `L²` on balls. -/
theorem tendsto_rddu (o : Option (Fin 2)) (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => rddu (X i) o j x - rddu Y o j x) 2
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  cases o with
  | none => exact FEConfig.tendsto_eLpNorm_dφ h measure_ball_lt_top.ne j
  | some k => exact tendsto_da h R j k

/-- Continuity of the fluxes in `L²` on balls. -/
theorem tendsto_rdf (o : Option (Fin 2)) (j : Fin 2) :
    Tendsto (fun i => eLpNorm (fun x => rdf (X i) o j x - rdf Y o j x) 2
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  cases o with
  | none =>
    refine tendsto_Lp_of_le (c := 1) (K := fun i x => (X i).Dφ j x - Y.Dφ j x)
      (fun i => (memLp_rdf (X i) R none j).aestronglyMeasurable.sub
        (memLp_rdf Y R none j).aestronglyMeasurable) (fun i x => ?_) (tendsto_D h R j)
    simp only [rdf]
    rw [one_mul, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  | some k => exact tendsto_da h R j k

/-- Continuity of the zero order terms in `L^{4/3}` on balls. -/
theorem tendsto_rdg (lam : ℝ) (o : Option (Fin 2)) :
    Tendsto (fun i => eLpNorm (fun x => rdg lam (X i) o x - rdg lam Y o x) (4 / 3)
      (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := by
  have := finite_ball R
  have h1 := one_le_four_thirds
  cases o with
  | none =>
    simp only [rdg_none]
    exact tendsto_Lp_add h1 (tendsto_Lp_add h1 (tendsto_aD h R 0) (tendsto_aD h R 1))
      (tendsto_Lp_add h1 (tendsto_divφ h R) (tendsto_chargeφ h R lam))
  | some k =>
    simp only [rdg_some]
    have hG : ∀ j, Tendsto (fun i => eLpNorm (fun x => ((X i).dG j x : ℂ) - (Y.dG j x : ℂ))
        (4 / 3) (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := fun j =>
      tendsto_Lp_four_thirds (fun i => (mem_dG (X i) R j).aestronglyMeasurable.sub
        (mem_dG Y R j).aestronglyMeasurable) (tendsto_dG h R j)
    have hclm : ∀ (T : ℂ →L[ℝ] ℂ) (j : Fin 2), Tendsto (fun i => eLpNorm (fun x =>
        T (conj ((X i).φ x) * (X i).Dφ j x) - T (conj (Y.φ x) * Y.Dφ j x)) (4 / 3)
        (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := fun T j => by
      refine tendsto_Lp_of_le (c := ‖T‖) (fun i =>
        (T.comp_memLp' (mem_conjD (X i) R j)).aestronglyMeasurable.sub
          (T.comp_memLp' (mem_conjD Y R j)).aestronglyMeasurable) (fun i x => ?_)
        (tendsto_conjD h R j)
      rw [← map_sub]
      exact T.le_opNorm _
    have hc : ∀ (c : ℂ) (j : Fin 2), Tendsto (fun i => eLpNorm (fun x =>
        c * (imC (conj ((X i).φ x) * (X i).Dφ j x) + reC (conj ((X i).φ x) * (X i).Dφ j x) +
            ((X i).dG j x : ℂ)) -
          c * (imC (conj (Y.φ x) * Y.Dφ j x) + reC (conj (Y.φ x) * Y.Dφ j x) +
            (Y.dG j x : ℂ))) (4 / 3)
        (volume.restrict (Metric.ball (0 : Plane) R))) l (𝓝 0) := fun c j => by
      have hs := tendsto_Lp_add h1 (tendsto_Lp_add h1 (hclm imC j) (hclm reC j)) (hG j)
      have hm : ∀ Z : FEConfig, AEStronglyMeasurable (fun x =>
          imC (conj (Z.φ x) * Z.Dφ j x) + reC (conj (Z.φ x) * Z.Dφ j x) + (Z.dG j x : ℂ))
          (volume.restrict (Metric.ball (0 : Plane) R)) := fun Z =>
        (((imC.comp_memLp' (mem_conjD Z R j)).aestronglyMeasurable.add
          (reC.comp_memLp' (mem_conjD Z R j)).aestronglyMeasurable).add
          (mem_dG Z R j).aestronglyMeasurable)
      refine tendsto_Lp_of_le (c := ‖c‖) (fun i => ((hm (X i)).const_mul c).sub
        ((hm Y).const_mul c)) (fun i x => ?_) hs
      rw [← mul_sub, norm_mul]
    exact tendsto_Lp_sub h1 (tendsto_Lp_add h1 (hclm reC k) (hG k))
      (tendsto_Lp_add h1 (hc _ 0) (hc _ 1))

end Continuity

end Magnetic
