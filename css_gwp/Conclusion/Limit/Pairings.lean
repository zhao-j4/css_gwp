module

public import css_gwp.Introduction.Topology
import css_gwp.Conclusion.Limit.Fields
import css_gwp.Conclusion.Limit.Complete
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# Continuity of the right sides of (CSS-DT) in `dist_𝔈`

The pairings `FEConfig.schrPair`, `FEConfig.heatPair`, `∫ φ ψ` and `∫ A_j ψ` with a test function
`ψ` are continuous for the convergence in `dist_𝔈`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Convergence in `L^p` -/

section Calculus

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure Plane} {l : Filter ι} {p q r : ℝ≥0∞}

/-- `f i → g` in `L^p(μ)`. -/
private structure LimitLp (μ : Measure Plane) (l : Filter ι) (p : ℝ≥0∞) (f : ι → Plane → E)
    (g : Plane → E) : Prop where
  memLim : MemLp g p μ
  mem : ∀ i, MemLp (f i) p μ
  tendsto : Tendsto (fun i => eLpNorm (fun x => f i x - g x) p μ) l (𝓝 0)

private theorem LimitLp.const {g : Plane → E} (hg : MemLp g p μ) :
    LimitLp μ l p (fun _ => g) g :=
  ⟨hg, fun _ => hg, by simpa using tendsto_const_nhds⟩

private theorem LimitLp.add (hp : 1 ≤ p) {f f' : ι → Plane → E} {g g' : Plane → E}
    (h : LimitLp μ l p f g) (h' : LimitLp μ l p f' g') :
    LimitLp μ l p (fun i x => f i x + f' i x) (fun x => g x + g' x) := by
  refine ⟨h.memLim.add h'.memLim, fun i => (h.mem i).add (h'.mem i), ?_⟩
  have h2 := h.tendsto.add h'.tendsto
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have e : (fun x => f i x + f' i x - (g x + g' x)) =
      (fun x => f i x - g x) + fun x => f' i x - g' x := by
    funext x; simp only [Pi.add_apply]; abel
  rw [e]
  exact eLpNorm_add_le hp

private theorem LimitLp.clm [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ι → Plane → E} {g : Plane → E}
    (h : LimitLp μ l p f g) : LimitLp μ l p (fun i x => L (f i x)) (fun x => L (g x)) := by
  refine ⟨L.comp_memLp' h.memLim, fun i => L.comp_memLp' (h.mem i), ?_⟩
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) h.tendsto
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => ?_
  have hm : AEStronglyMeasurable (fun x => f i x - g x) μ :=
    (h.mem i).aestronglyMeasurable.sub h.memLim.aestronglyMeasurable
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((L.continuous.comp_aestronglyMeasurable (h.mem i).aestronglyMeasurable).sub
      (L.continuous.comp_aestronglyMeasurable h.memLim.aestronglyMeasurable))
    (Eventually.of_forall fun x => ?_) p
  change ‖L (f i x) - L (g x)‖ ≤ _
  rw [← map_sub]
  exact L.le_opNorm _

private theorem LimitLp.neg [NormedSpace ℝ E] {f : ι → Plane → E} {g : Plane → E}
    (h : LimitLp μ l p f g) : LimitLp μ l p (fun i x => -f i x) (fun x => -g x) :=
  h.clm (-ContinuousLinearMap.id ℝ E)

private theorem LimitLp.mul {𝕜 : Type*} [NormedRing 𝕜] [ENNReal.HolderTriple p q r]
    (hr : 1 ≤ r) (hq : 1 ≤ q) {f f' : ι → Plane → 𝕜} {g g' : Plane → 𝕜}
    (h : LimitLp μ l p f g) (h' : LimitLp μ l q f' g') :
    LimitLp μ l r (fun i x => f i x * f' i x) (fun x => g x * g' x) :=
  ⟨MemLp.mul (p := p) (q := q) (r := r) h.memLim h'.memLim,
    fun i => MemLp.mul (p := p) (q := q) (r := r) (h.mem i) (h'.mem i),
    tendsto_eLpNorm_mul_sub (p := p) (q := q) hr hq h.memLim h'.memLim
      (Eventually.of_forall fun i => (h.mem i).aestronglyMeasurable)
      (Eventually.of_forall fun i => (h'.mem i).aestronglyMeasurable) h.tendsto h'.tendsto⟩

private theorem LimitLp.mono_exponent [IsFiniteMeasure μ] (hp : 1 ≤ p) (hpq : p ≤ q)
    {f : ι → Plane → E} {g : Plane → E} (h : LimitLp μ l q f g) : LimitLp μ l p f g := by
  refine ⟨h.memLim.mono_exponent hpq, fun i => (h.mem i).mono_exponent hpq, ?_⟩
  set C : ℝ≥0∞ := μ univ ^ (1 / p.toReal - 1 / q.toReal) with hC
  have hC' : C ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [sub_nonneg]
    rcases eq_or_ne q ⊤ with rfl | hq
    · simp
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne'
      (ne_top_of_le_ne_top hq hpq)
    exact one_div_le_one_div_of_le hp0 (ENNReal.toReal_mono hq hpq)
  have h2 := ENNReal.Tendsto.mul_const (b := C) h.tendsto (Or.inr hC')
  rw [zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
      ((h.mem i).aestronglyMeasurable.sub h.memLim.aestronglyMeasurable)

private theorem LimitLp.integral [NormedSpace ℝ E] [CompleteSpace E]
    {f : ι → Plane → E} {g : Plane → E}
    (h : LimitLp μ l 1 f g) : Tendsto (fun i => ∫ x, f i x ∂μ) l (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_of_L1' g
    (Eventually.of_forall fun i => memLp_one_iff_integrable.1 (h.mem i)) h.tendsto

end Calculus

/-! ### The fields of a family of configurations -/

section Fields

variable {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig} {K : Set Plane}

private theorem limit_of_le_distE (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0))
    {u : ι → ℝ≥0∞} (hu : ∀ i, u i ≤ distE (X i) Y) : Tendsto u l (𝓝 0) :=
  tendsto_zero_of_le_distE h hu

private theorem limit_restrict {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : ι → Plane → E} {g : Plane → E} (hg : MemLp g p volume) (hf : ∀ i, MemLp (f i) p volume)
    (h : Tendsto (fun i => eLpNorm (fun x => f i x - g x) p volume) l (𝓝 0)) :
    LimitLp (volume.restrict K) l p f g :=
  ⟨hg.restrict K, fun i => (hf i).restrict K,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self⟩

private theorem limit_φ (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (hK : volume K ≠ ⊤) :
    LimitLp (volume.restrict K) l 2 (fun i => (X i).φ) Y.φ :=
  ⟨Y.memLp_φ_two_restrict hK, fun i => (X i).memLp_φ_two_restrict hK, tendsto_distE_φ h hK⟩

private theorem limit_Dφ (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j : Fin 2) :
    LimitLp (volume.restrict K) l 2 (fun i => (X i).Dφ j) (Y.Dφ j) :=
  limit_restrict (Y.memLp_Dφ j) (fun i => (X i).memLp_Dφ j)
    (limit_of_le_distE h fun i => eLpNorm_Dφ_le_distE (X i) Y j)

private theorem limit_a (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j : Fin 2) :
    LimitLp (volume.restrict K) l 4 (fun i => (X i).a j) (Y.a j) :=
  limit_restrict (Y.memLp_a j) (fun i => (X i).memLp_a j)
    (limit_of_le_distE h fun i => eLpNorm_a_le_distE (X i) Y j)

private theorem limit_da (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j k : Fin 2) :
    LimitLp (volume.restrict K) l 2 (fun i => (X i).da j k) (Y.da j k) :=
  limit_restrict (Y.memLp_da j k) (fun i => (X i).memLp_da j k)
    (limit_of_le_distE h fun i => eLpNorm_da_le_distE (X i) Y j k)

private theorem limit_dG (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j : Fin 2) :
    LimitLp (volume.restrict K) l 2 (fun i => (X i).dG j) (Y.dG j) :=
  limit_restrict (Y.memLp_dG j) (fun i => (X i).memLp_dG j)
    (limit_of_le_distE h fun i => eLpNorm_dG_le_distE (X i) Y j)

private theorem limit_charge (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    LimitLp (volume.restrict K) l 2 (fun i x => 1 - ‖(X i).φ x‖ ^ 2)
      (fun x => 1 - ‖Y.φ x‖ ^ 2) :=
  limit_restrict Y.memLp_charge (fun i => (X i).memLp_charge) (tendsto_distE_charge h)

/-- A continuous compactly supported weight. -/
private theorem limit_weight {E : Type*} [NormedAddCommGroup E] {w : Plane → E}
    (hw : Continuous w) (hc : HasCompactSupport w) (p : ℝ≥0∞) :
    LimitLp (volume.restrict K) l p (fun _ => w) w :=
  LimitLp.const ((hw.memLp_of_hasCompactSupport hc).restrict K)

private theorem limit_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (h : ∀ x ∉ K, f x = 0) : ∫ x, f x = ∫ x in K, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

/-- `∫ φ ψ` is continuous in `dist_𝔈`. -/
theorem tendsto_distE_integral_φ (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ x, (X i).φ x * (ψ x : ℂ)) l (𝓝 (∫ x, Y.φ x * (ψ x : ℂ))) := by
  have hK : volume (tsupport ψ) ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by simpa using hK.lt_top⟩
  have hsupp : ∀ f : Plane → ℂ, ∫ x, f x * (ψ x : ℂ) = ∫ x in tsupport ψ, f x * (ψ x : ℂ) :=
    fun f => limit_setIntegral _ fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
  simp only [hsupp]
  exact (LimitLp.mul (p := 2) (q := 2) (r := 1) le_rfl one_le_two (limit_φ h hK)
    (limit_weight (w := fun x => (ψ x : ℂ)) (Complex.continuous_ofReal.comp hψ)
      (SobolevScalar.hasCompactSupport_ofReal hc) 2)).integral

/-- `∫ A_j ψ` is continuous in `dist_𝔈`. -/
theorem tendsto_distE_integral_a (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (j : Fin 2) :
    Tendsto (fun i => ∫ x, (X i).a j x * ψ x) l (𝓝 (∫ x, Y.a j x * ψ x)) := by
  have hK : volume (tsupport ψ) ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by simpa using hK.lt_top⟩
  have hsupp : ∀ f : Plane → ℝ, ∫ x, f x * ψ x = ∫ x in tsupport ψ, f x * ψ x :=
    fun f => limit_setIntegral _ fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  simp only [hsupp]
  have : ENNReal.HolderTriple 4 (4 / 3) 1 := ⟨by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_one,
      ← one_div, ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  exact (LimitLp.mul (p := 4) (q := 4 / 3) (r := 1) le_rfl
    ((ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).2 (by norm_num))
    (limit_a h j) (limit_weight hψ hc (4 / 3))).integral

/-- The right side of the Schrödinger equation is continuous in `dist_𝔈`. -/
theorem tendsto_distE_schrPair (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (lam : ℝ)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => (X i).schrPair lam ψ) l (𝓝 (Y.schrPair lam ψ)) := by
  set K := tsupport ψ with hKdef
  have hK : volume K ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.lt_top⟩
  have hsupp : ∀ Z : FEConfig, Z.schrPair lam ψ = ∫ x in K,
      ((∑ j, (-((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * Z.Dφ j x -
        Complex.I * (Z.a j x : ℂ) * Z.Dφ j x * (ψ x : ℂ))) +
      ((Z.da 0 0 x + Z.da 1 1 x + lam / 2 * (1 - ‖Z.φ x‖ ^ 2) : ℝ) : ℂ) * Z.φ x *
        (ψ x : ℂ)) := by
    intro Z
    refine limit_setIntegral _ fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  simp only [hsupp]
  have hψC : ∀ p : ℝ≥0∞, LimitLp (volume.restrict K) l p (fun _ x => (ψ x : ℂ))
      (fun x => (ψ x : ℂ)) := fun p =>
    limit_weight (w := fun x => (ψ x : ℂ)) (Complex.continuous_ofReal.comp hψ.continuous)
      (SobolevScalar.hasCompactSupport_ofReal hc) p
  have hdψ : ∀ j, LimitLp (volume.restrict K) l 2
      (fun _ x => -((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) (fun x => -((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) :=
    fun j => (limit_weight (w := fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
      (SobolevScalar.hasCompactSupport_ofReal (hc.fderiv_apply ℝ (e j))) 2).neg
  have hsum : ∀ j, LimitLp (volume.restrict K) l 1
      (fun i x => -((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * (X i).Dφ j x +
        -(Complex.I * ((X i).a j x : ℂ) * (X i).Dφ j x * (ψ x : ℂ)))
      (fun x => -((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * Y.Dφ j x +
        -(Complex.I * (Y.a j x : ℂ) * Y.Dφ j x * (ψ x : ℂ))) := by
    intro j
    have h1 := LimitLp.mul (p := 2) (q := 2) (r := 1) le_rfl one_le_two (hdψ j) (limit_Dφ h j)
    have ha : LimitLp (volume.restrict K) l 2 (fun i x => Complex.I * ((X i).a j x : ℂ))
        (fun x => Complex.I * (Y.a j x : ℂ)) :=
      (((limit_a h j).mono_exponent one_le_two (by norm_num)).clm Complex.ofRealCLM).clm
        (ContinuousLinearMap.mul ℝ ℂ Complex.I)
    have h2 := LimitLp.mul (p := 1) (q := ⊤) (r := 1) le_rfl le_top
      (LimitLp.mul (p := 2) (q := 2) (r := 1) le_rfl one_le_two ha (limit_Dφ h j)) (hψC ⊤)
    exact h1.add le_rfl h2.neg
  have hc0 : LimitLp (volume.restrict K) l 2
      (fun i x => (X i).da 0 0 x + (X i).da 1 1 x + lam / 2 * (1 - ‖(X i).φ x‖ ^ 2))
      (fun x => Y.da 0 0 x + Y.da 1 1 x + lam / 2 * (1 - ‖Y.φ x‖ ^ 2)) :=
    ((limit_da h 0 0).add one_le_two (limit_da h 1 1)).add one_le_two
      ((limit_charge h).clm (ContinuousLinearMap.mul ℝ ℝ (lam / 2)))
  have h3 := LimitLp.mul (p := 1) (q := ⊤) (r := 1) le_rfl le_top
    (LimitLp.mul (p := 2) (q := 2) (r := 1) le_rfl one_le_two (hc0.clm Complex.ofRealCLM)
      (limit_φ h hK)) (hψC ⊤)
  have htot := ((hsum 0).add le_rfl (hsum 1)).add le_rfl h3
  simp only [Fin.sum_univ_two, sub_eq_add_neg _ (Complex.I * _ * _ * _)]
  exact htot.integral

/-- The right side of the heat equation is continuous in `dist_𝔈`. -/
theorem tendsto_distE_heatPair (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j : Fin 2)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => (X i).heatPair j ψ) l (𝓝 (Y.heatPair j ψ)) := by
  set K := tsupport ψ with hKdef
  have hK : volume K ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.lt_top⟩
  have hsupp : ∀ Z : FEConfig, Z.heatPair j ψ = ∫ x in K,
      (-∑ m, fderiv ℝ ψ x (e m) * Z.da m j x + Z.heatSource j x * ψ x) := by
    intro Z
    refine limit_setIntegral _ fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  simp only [hsupp]
  have h1 : ∀ m, LimitLp (volume.restrict K) l 1
      (fun i x => fderiv ℝ ψ x (e m) * (X i).da m j x)
      (fun x => fderiv ℝ ψ x (e m) * Y.da m j x) := fun m =>
    LimitLp.mul (p := 2) (q := 2) (r := 1) le_rfl one_le_two
      (limit_weight (w := fun x => fderiv ℝ ψ x (e m))
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hc.fderiv_apply ℝ (e m)) 2) (limit_da h m j)
  have hprod : ∀ k, LimitLp (volume.restrict K) l 1
      (fun i x => conj ((X i).φ x) * (X i).Dφ k x) (fun x => conj (Y.φ x) * Y.Dφ k x) :=
    fun k => LimitLp.mul (p := 2) (q := 2) (r := 1) le_rfl one_le_two
      ((limit_φ h hK).clm (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (limit_Dφ h k)
  have hdG : ∀ k, LimitLp (volume.restrict K) l 1 (fun i => (X i).dG k) (Y.dG k) :=
    fun k => (limit_dG h k).mono_exponent le_rfl one_le_two
  have hterm : ∀ k, LimitLp (volume.restrict K) l 1
      (fun i x => eps j k * ((X i).current k x + (conj ((X i).φ x) * (X i).Dφ k x).re +
        (X i).dG k x))
      (fun x => eps j k * (Y.current k x + (conj (Y.φ x) * Y.Dφ k x).re + Y.dG k x)) :=
    fun k => ((((hprod k).clm Complex.imCLM).add le_rfl ((hprod k).clm Complex.reCLM)).add le_rfl
      (hdG k)).clm (ContinuousLinearMap.mul ℝ ℝ (eps j k))
  have hsource : LimitLp (volume.restrict K) l 1 (fun i => (X i).heatSource j)
      (Y.heatSource j) := by
    have := (((hprod j).clm Complex.reCLM).add le_rfl (hdG j)).add le_rfl
      ((hterm 0).add le_rfl (hterm 1)).neg
    unfold FEConfig.heatSource
    simp only [Fin.sum_univ_two, sub_eq_add_neg]
    exact this
  have htot := (((h1 0).add le_rfl (h1 1)).neg).add le_rfl
    (LimitLp.mul (p := 1) (q := ⊤) (r := 1) le_rfl le_top hsource (limit_weight hψ.continuous hc ⊤))
  simp only [Fin.sum_univ_two]
  exact htot.integral

end Fields

end Magnetic
