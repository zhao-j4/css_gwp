module

public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Configurations.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Conclusion.Distributional.ElecField
import css_gwp.Conclusion.Distributional.HeatDivPot
import css_gwp.Conclusion.Limit.Fields
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# Continuity of the pairings of the reduced equations in `dist_𝔈`

The right sides of the equations of `IsReducedCT`, tested against a function of `x`, are
continuous in `dist_𝔈`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}

/-! ### Convergence in `L²` -/

/-- `f i → g` in `L²(ℝ²)`. -/
private structure LimitCTL2 {E : Type*} [NormedAddCommGroup E] (l : Filter ι)
    (f : ι → Plane → E) (g : Plane → E) : Prop where
  mem : ∀ i, MemLp (f i) 2 volume
  mem_lim : MemLp g 2 volume
  tendsto : Tendsto (fun i => eLpNorm (fun x => f i x - g x) 2 volume) l (𝓝 0)

private theorem LimitCTL2.const {E : Type*} [NormedAddCommGroup E] {g : Plane → E}
    (hg : MemLp g 2 volume) : LimitCTL2 l (fun _ => g) g :=
  ⟨fun _ => hg, hg, by simpa only [sub_self, eLpNorm_fun_zero] using tendsto_const_nhds⟩

private theorem LimitCTL2.of_norm_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ι → Plane → E} {g : Plane → E} {f' : ι → Plane → F} {g' : Plane → F}
    (h : LimitCTL2 l f g) (hf : ∀ i, AEStronglyMeasurable (f' i) volume)
    (hg : AEStronglyMeasurable g' volume) (h1 : ∀ i x, ‖f' i x‖ = ‖f i x‖)
    (h2 : ∀ x, ‖g' x‖ = ‖g x‖) (h3 : ∀ i x, ‖f' i x - g' x‖ = ‖f i x - g x‖) :
    LimitCTL2 l f' g' := by
  refine ⟨fun i => (h.mem i).of_le (hf i) (Eventually.of_forall fun x => (h1 i x).le),
    h.mem_lim.of_le hg (Eventually.of_forall fun x => (h2 x).le), ?_⟩
  refine h.tendsto.congr fun i => ?_
  exact eLpNorm_congr_norm_ae ((h.mem i).aestronglyMeasurable.sub h.mem_lim.aestronglyMeasurable)
    ((hf i).sub hg) (Eventually.of_forall fun x => (h3 i x).symm)

private theorem LimitCTL2.ofReal {f : ι → Plane → ℝ} {g : Plane → ℝ} (h : LimitCTL2 l f g) :
    LimitCTL2 l (fun i x => (f i x : ℂ)) (fun x => (g x : ℂ)) :=
  h.of_norm_eq (fun i => Complex.continuous_ofReal.comp_aestronglyMeasurable
      (h.mem i).aestronglyMeasurable)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable h.mem_lim.aestronglyMeasurable)
    (fun _ _ => Complex.norm_real _) (fun _ => Complex.norm_real _)
    fun i x => by rw [← Complex.ofReal_sub, Complex.norm_real]

private theorem LimitCTL2.conj {f : ι → Plane → ℂ} {g : Plane → ℂ} (h : LimitCTL2 l f g) :
    LimitCTL2 l (fun i x => conj (f i x)) (fun x => conj (g x)) :=
  h.of_norm_eq (fun i => Complex.continuous_conj.comp_aestronglyMeasurable
      (h.mem i).aestronglyMeasurable)
    (Complex.continuous_conj.comp_aestronglyMeasurable h.mem_lim.aestronglyMeasurable)
    (fun _ _ => RCLike.norm_conj _) (fun _ => RCLike.norm_conj _)
    fun i x => by rw [← map_sub, RCLike.norm_conj]

/-- The integral of a product is continuous on `L² × L²`. -/
private theorem LimitCTL2.integral_mul {f g : ι → Plane → ℂ} {f₀ g₀ : Plane → ℂ}
    (hf : LimitCTL2 l f f₀) (hg : LimitCTL2 l g g₀) :
    Tendsto (fun i => ∫ x, f i x * g i x) l (𝓝 (∫ x, f₀ x * g₀ x)) := by
  refine tendsto_integral_of_L1' (fun x => f₀ x * g₀ x)
    (Eventually.of_forall fun i => (hf.mem i).integrable_mul (hg.mem i)) ?_
  have hle : ∀ i, eLpNorm ((fun x => f i x * g i x) - fun x => f₀ x * g₀ x) 1 volume ≤
      eLpNorm (fun x => f i x - f₀ x) 2 volume *
        (eLpNorm (fun x => g i x - g₀ x) 2 volume + eLpNorm g₀ 2 volume) +
      eLpNorm f₀ 2 volume * eLpNorm (fun x => g i x - g₀ x) 2 volume := by
    intro i
    have hdf : AEStronglyMeasurable (fun x => f i x - f₀ x) volume :=
      (hf.mem i).aestronglyMeasurable.sub hf.mem_lim.aestronglyMeasurable
    have hdg : AEStronglyMeasurable (fun x => g i x - g₀ x) volume :=
      (hg.mem i).aestronglyMeasurable.sub hg.mem_lim.aestronglyMeasurable
    have e : ((fun x => f i x * g i x) - fun x => f₀ x * g₀ x) =
        ((fun x => f i x - f₀ x) • g i) + (f₀ • fun x => g i x - g₀ x) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        hdf (hg.mem i).aestronglyMeasurable).trans (mul_le_mul_right ?_ _)
      have e2 : g i = (fun x => g i x - g₀ x) + g₀ := by
        funext x
        simp
      conv_lhs => rw [e2]
      exact eLpNorm_add_le one_le_two
    · exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        hf.mem_lim.aestronglyMeasurable hdg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
  have h1 := ENNReal.Tendsto.mul hf.tendsto (Or.inr (by
      simpa using hg.mem_lim.eLpNorm_ne_top)) (hg.tendsto.add_const (eLpNorm g₀ 2 volume))
    (Or.inr ENNReal.zero_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := eLpNorm f₀ 2 volume) hg.tendsto
    (Or.inr hf.mem_lim.eLpNorm_ne_top)
  simpa using h1.add h2

/-! ### The fields of a configuration, against a test function -/

private theorem limitCT_weight {E : Type*} [NormedAddCommGroup E] {w : Plane → E}
    (hw : Continuous w) (hc : HasCompactSupport w) : MemLp w 2 volume :=
  hw.memLp_of_hasCompactSupport hc

private theorem limitCT_Dφ (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j : Fin 2) :
    LimitCTL2 l (fun i => (X i).Dφ j) (Y.Dφ j) :=
  ⟨fun i => (X i).memLp_Dφ j, Y.memLp_Dφ j,
    tendsto_zero_of_le_distE h fun i => eLpNorm_Dφ_le_distE (X i) Y j⟩

private theorem limitCT_dG (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j : Fin 2) :
    LimitCTL2 l (fun i => (X i).dG j) (Y.dG j) :=
  ⟨fun i => (X i).memLp_dG j, Y.memLp_dG j,
    tendsto_zero_of_le_distE h fun i => eLpNorm_dG_le_distE (X i) Y j⟩

private theorem limitCT_charge (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    LimitCTL2 l (fun i x => 1 - ‖(X i).φ x‖ ^ 2) (fun x => 1 - ‖Y.φ x‖ ^ 2) :=
  ⟨fun i => (X i).memLp_charge, Y.memLp_charge, tendsto_distE_charge h⟩

private theorem limitCT_φ (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) {ψ : Plane → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    LimitCTL2 l (fun i x => (X i).φ x * (ψ x : ℂ)) (fun x => Y.φ x * (ψ x : ℂ)) := by
  set K := tsupport ψ with hKdef
  have hKm : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hK : volume K ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ
  have hψC : Continuous fun x => (ψ x : ℂ) := Complex.continuous_ofReal.comp hψ
  have hind : ∀ u : Plane → ℂ,
      (fun x => u x * (ψ x : ℂ)) = K.indicator fun x => u x * (ψ x : ℂ) := by
    intro u
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero,
        mul_zero]
  have hbd : ∀ u : Plane → ℂ, ∀ x, ‖u x * (ψ x : ℂ)‖ ≤ M * ‖u x‖ := by
    intro u x
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hmem : ∀ Z : FEConfig, MemLp (fun x => Z.φ x * (ψ x : ℂ)) 2 volume := by
    intro Z
    have h1 := Z.memLp_φ_two_restrict hK
    rw [hind Z.φ, memLp_indicator_iff_restrict hKm.nullMeasurableSet]
    exact h1.of_le_mul (h1.aestronglyMeasurable.mul hψC.aestronglyMeasurable)
      (Eventually.of_forall (hbd Z.φ))
  refine ⟨fun i => hmem (X i), hmem Y, ?_⟩
  have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) (tendsto_distE_φ h hK)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => (X i).φ x * (ψ x : ℂ) - Y.φ x * (ψ x : ℂ)) =
      K.indicator fun x => ((X i).φ x - Y.φ x) * (ψ x : ℂ) := by
    rw [← hind fun x => (X i).φ x - Y.φ x]
    funext x
    ring
  have hm : AEStronglyMeasurable (fun x => (X i).φ x - Y.φ x) (volume.restrict K) :=
    ((X i).memLp_φ_two_restrict hK).aestronglyMeasurable.sub
      (Y.memLp_φ_two_restrict hK).aestronglyMeasurable
  dsimp only
  rw [e, eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.mul hψC.aestronglyMeasurable)
    (Eventually.of_forall (hbd fun x => (X i).φ x - Y.φ x)) 2

private theorem limitCT_a (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) {ψ : Plane → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin 2) :
    LimitCTL2 l (fun i x => (X i).a j x * ψ x) (fun x => Y.a j x * ψ x) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have e : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [e, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  have hψ4 : MemLp ψ 4 volume := hψ.memLp_of_hasCompactSupport hc
  have hmem : ∀ Z : FEConfig, MemLp (fun x => Z.a j x * ψ x) 2 volume := fun Z =>
    (Z.memLp_a j).fun_mul hψ4
  refine ⟨fun i => hmem (X i), hmem Y, ?_⟩
  have h4 : Tendsto (fun i => eLpNorm (fun x => (X i).a j x - Y.a j x) 4 volume) l (𝓝 0) :=
    tendsto_zero_of_le_distE h fun i => eLpNorm_a_le_distE (X i) Y j
  have h0 := ENNReal.Tendsto.const_mul (a := eLpNorm ψ 4 volume) h4
    (Or.inr hψ4.eLpNorm_ne_top)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => (X i).a j x * ψ x - Y.a j x * ψ x) =
      ψ • fun x => (X i).a j x - Y.a j x := by
    funext x
    simp only [Pi.smul_apply', smul_eq_mul]
    ring
  dsimp only
  rw [e]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    hψ4.aestronglyMeasurable
    ((((X i).memLp_a j).sub (Y.memLp_a j)).aestronglyMeasurable)

private theorem limitCT_elecPot {S : ℝ} (hS : 0 < S)
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    LimitCTL2 l (fun i => (X i).elecPot S 0) (Y.elecPot S 0) := by
  obtain ⟨C, hC⟩ := heatDivPot_sub_le hS
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hfin : ∀ Z : FEConfig, ∀ j, normSum 2 (6 / 5) (Z.elecField j) < ⊤ := fun Z j =>
    Z.normSum_elecField_lt_top j
  have key := fun i => hC _ _ (hfin (X i)) (hfin Y) 0 h0
  refine ⟨fun i => (key i).1, (hC _ _ (hfin Y) (hfin Y) 0 h0).1, ?_⟩
  have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 2))
    fun j _ => tendsto_distE_elecField h j
  rw [Finset.sum_const_zero] at h1
  have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => (key i).2

/-! ### The pairings -/

/-- `FEConfig.covPair` is continuous in `dist_𝔈`. -/
theorem tendsto_distE_covPair (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (lam : ℝ)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => (X i).covPair lam ψ) l (𝓝 (Y.covPair lam ψ)) := by
  have hd : ∀ j, MemLp (fun x => -((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) 2 volume := fun j =>
    (limitCT_weight (w := fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
      (SobolevScalar.hasCompactSupport_ofReal (hc.fderiv_apply ℝ (e j)))).neg
  set P : FEConfig → Fin 2 → Plane → ℂ := fun Z j x =>
    -((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * Z.Dφ j x with hP
  set Q : FEConfig → Fin 2 → Plane → ℂ := fun Z j x =>
    Complex.I * ((Z.a j x * ψ x : ℝ) : ℂ) * Z.Dφ j x with hQ
  set V : FEConfig → Plane → ℂ := fun Z x =>
    ((lam / 2 * (1 - ‖Z.φ x‖ ^ 2) : ℝ) : ℂ) * (Z.φ x * (ψ x : ℂ)) with hV
  have hIa : ∀ j, LimitCTL2 l (fun i x => Complex.I * (((X i).a j x * ψ x : ℝ) : ℂ))
      (fun x => Complex.I * ((Y.a j x * ψ x : ℝ) : ℂ)) := by
    intro j
    have h1 := (limitCT_a h hψ.continuous hc j).ofReal
    refine h1.of_norm_eq (fun i => (h1.mem i).aestronglyMeasurable.const_mul _)
      (h1.mem_lim.aestronglyMeasurable.const_mul _) (fun i x => ?_) (fun x => ?_) fun i x => ?_
    · rw [norm_mul, Complex.norm_I, one_mul]
    · rw [norm_mul, Complex.norm_I, one_mul]
    · rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
  have hW : LimitCTL2 l (fun i x => ((lam / 2 * (1 - ‖(X i).φ x‖ ^ 2) : ℝ) : ℂ))
      (fun x => ((lam / 2 * (1 - ‖Y.φ x‖ ^ 2) : ℝ) : ℂ)) := by
    refine LimitCTL2.ofReal ?_
    have h1 := limitCT_charge h
    refine ⟨fun i => (h1.mem i).const_mul _, h1.mem_lim.const_mul _, ?_⟩
    have h2 := ENNReal.Tendsto.const_mul (a := ‖lam / 2‖ₑ) h1.tendsto (Or.inr (by simp))
    rw [mul_zero] at h2
    refine h2.congr fun i => ?_
    rw [← eLpNorm_const_smul]
    exact congrArg (eLpNorm · 2 volume) (funext fun x => by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
  have hPi : ∀ (Z : FEConfig) j, Integrable (P Z j) := fun Z j =>
    (hd j).integrable_mul (Z.memLp_Dφ j)
  have hψC : Continuous fun x => (ψ x : ℂ) := Complex.continuous_ofReal.comp hψ.continuous
  have hQi : ∀ j, (∀ i, Integrable (Q (X i) j)) ∧ Integrable (Q Y j) := fun j =>
    ⟨fun i => ((hIa j).mem i).integrable_mul ((X i).memLp_Dφ j),
      (hIa j).mem_lim.integrable_mul (Y.memLp_Dφ j)⟩
  have hVi : (∀ i, Integrable (V (X i))) ∧ Integrable (V Y) :=
    ⟨fun i => (hW.mem i).integrable_mul ((limitCT_φ h hψ.continuous hc).mem i),
      hW.mem_lim.integrable_mul (limitCT_φ h hψ.continuous hc).mem_lim⟩
  have hsplit : ∀ Z : FEConfig, (∀ j, Integrable (Q Z j)) → Integrable (V Z) →
      Z.covPair lam ψ = (∑ j, ((∫ x, P Z j x) - ∫ x, Q Z j x)) + ∫ x, V Z x := by
    intro Z h1 h2
    have h3 : ∀ j, Integrable fun x => P Z j x - Q Z j x := fun j => (hPi Z j).sub (h1 j)
    have h4 : Integrable fun x => ∑ j, (P Z j x - Q Z j x) :=
      integrable_finsetSum _ fun j _ => h3 j
    simp only [← integral_sub (hPi Z _) (h1 _)]
    rw [← integral_finsetSum _ fun j _ => h3 j, ← integral_add h4 h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hP, hQ, hV, Fin.sum_univ_two, Complex.ofReal_mul]
    ring
  rw [hsplit Y (fun j => (hQi j).2) hVi.2]
  simp only [fun i => hsplit (X i) (fun j => (hQi j).1 i) (hVi.1 i)]
  refine (tendsto_finsetSum _ fun j _ => Tendsto.sub ?_ ?_).add ?_
  · exact (LimitCTL2.const (hd j)).integral_mul (limitCT_Dφ h j)
  · exact (hIa j).integral_mul (limitCT_Dφ h j)
  · exact hW.integral_mul (limitCT_φ h hψ.continuous hc)

/-- `∫ A_t φ ψ`, with `A_t` the electric potential at `s = 0`, is continuous in `dist_𝔈`. -/
theorem tendsto_distE_elecPot_φ {S : ℝ} (hS : 0 < S)
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) {ψ : Plane → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ x, ((X i).elecPot S 0 x : ℂ) * (X i).φ x * (ψ x : ℂ)) l
      (𝓝 (∫ x, (Y.elecPot S 0 x : ℂ) * Y.φ x * (ψ x : ℂ))) := by
  simp only [mul_assoc]
  exact (limitCT_elecPot hS h).ofReal.integral_mul (limitCT_φ h hψ hc)

/-- `∫ A_t χ`, with `A_t` the electric potential at `s = 0` and `χ` continuous with compact
support, is continuous in `dist_𝔈`. -/
theorem tendsto_distE_elecPot_weight {S : ℝ} (hS : 0 < S)
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) {χ : Plane → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) :
    Tendsto (fun i => ∫ x, (X i).elecPot S 0 x * χ x) l (𝓝 (∫ x, Y.elecPot S 0 x * χ x)) := by
  have h1 := (limitCT_elecPot hS h).ofReal.integral_mul
    (LimitCTL2.const (l := l) (limitCT_weight hχ hc)).ofReal
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have e : ∀ Z : FEConfig, (∫ x, (Z.elecPot S 0 x : ℂ) * (χ x : ℂ)).re =
      ∫ x, Z.elecPot S 0 x * χ x := by
    intro Z
    simp only [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  simpa only [Function.comp_def, e] using h2

/-- `∫ F_{tj} ψ`, with `F_{tj}` the electric field at `s = 0`, is continuous in `dist_𝔈`. -/
theorem tendsto_distE_elecField_weight (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0))
    (j : Fin 2) {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ x, (X i).elecField j x * ψ x) l
      (𝓝 (∫ x, Y.elecField j x * ψ x)) := by
  set P : FEConfig → Fin 2 → Plane → ℂ := fun Z k x =>
    conj (Z.φ x * (ψ x : ℂ)) * Z.Dφ k x with hP
  set G : FEConfig → Plane → ℂ := fun Z x => (Z.dG j x : ℂ) * (ψ x : ℂ) with hG
  set F : FEConfig → ℝ := fun Z =>
    -(∑ k, eps j k * (∫ x, P Z k x).im) + (∫ x, P Z j x).re + (∫ x, G Z x).re with hF
  have hφ := limitCT_φ h hψ hc
  have hw := (LimitCTL2.const (l := l) (limitCT_weight hψ hc)).ofReal
  have hPt : ∀ k, Tendsto (fun i => ∫ x, P (X i) k x) l (𝓝 (∫ x, P Y k x)) := fun k =>
    hφ.conj.integral_mul (limitCT_Dφ h k)
  have hGt : Tendsto (fun i => ∫ x, G (X i) x) l (𝓝 (∫ x, G Y x)) :=
    (limitCT_dG h j).ofReal.integral_mul hw
  have hFt : Tendsto (fun i => F (X i)) l (𝓝 (F Y)) := by
    refine ((Tendsto.neg (tendsto_finsetSum _ fun k _ => ?_)).add ?_).add ?_
    · exact ((Complex.continuous_im.tendsto _).comp (hPt k)).const_mul _
    · exact (Complex.continuous_re.tendsto _).comp (hPt j)
    · exact (Complex.continuous_re.tendsto _).comp hGt
  have e : ∀ Z : FEConfig, (∀ k, Integrable (P Z k)) → Integrable (G Z) →
      ∫ x, Z.elecField j x * ψ x = F Z := by
    intro Z h1 h2
    have hPim : ∀ k, Integrable fun x => eps j k * (P Z k x).im := fun k =>
      ((h1 k).im).const_mul _
    have hsum : Integrable fun x => -(∑ k, eps j k * (P Z k x).im) :=
      (integrable_finsetSum _ fun k _ => hPim k).neg
    have hre : Integrable fun x => (P Z j x).re := (h1 j).re
    have hGre : Integrable fun x => (G Z x).re := h2.re
    have hsr : Integrable fun x => -(∑ k, eps j k * (P Z k x).im) + (P Z j x).re :=
      hsum.add hre
    have i1 : ∀ k, (∫ x, P Z k x).im = ∫ x, (P Z k x).im := fun k => (integral_im (h1 k)).symm
    have i2 : (∫ x, P Z j x).re = ∫ x, (P Z j x).re := (integral_re (h1 j)).symm
    have i3 : (∫ x, G Z x).re = ∫ x, (G Z x).re := (integral_re h2).symm
    have i4 : (∑ k, eps j k * ∫ x, (P Z k x).im) = ∫ x, ∑ k, eps j k * (P Z k x).im := by
      rw [integral_finsetSum _ fun k _ => hPim k]
      simp only [integral_const_mul]
    simp only [hF, i1, i2, i3]
    rw [i4, ← integral_neg, ← integral_add hsum hre, ← integral_add hsr hGre]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hcur : ∀ k, (P Z k x).im = Z.current k x * ψ x := by
      intro k
      simp only [hP, FEConfig.current, map_mul, Complex.conj_ofReal, Complex.mul_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hrr : (P Z j x).re = (conj (Z.φ x) * Z.Dφ j x).re * ψ x := by
      simp only [hP, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hgg : (G Z x).re = Z.dG j x * ψ x := by
      simp [hG]
    simp only [hcur, hrr, hgg, FEConfig.elecField, Fin.sum_univ_two]
    ring
  have hPi : ∀ i k, Integrable (P (X i) k) := fun i k =>
    (hφ.conj.mem i).integrable_mul ((X i).memLp_Dφ k)
  have hGi : ∀ i, Integrable (G (X i)) := fun i =>
    ((limitCT_dG h j).ofReal.mem i).integrable_mul (hw.mem i)
  rw [e Y (fun k => hφ.conj.mem_lim.integrable_mul (Y.memLp_Dφ k))
    ((limitCT_dG h j).ofReal.mem_lim.integrable_mul hw.mem_lim)]
  exact hFt.congr fun i => (e (X i) (hPi i) (hGi i)).symm

end Magnetic
