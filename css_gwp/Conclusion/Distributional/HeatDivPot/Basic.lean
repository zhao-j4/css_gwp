module

public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Magnetic.Heat.Initial
public import css_gwp.Caloric.Existence.Tools

/-!
# The integral `∫_s^S ∂^j e^{σΔ} f_j dσ` for `f_j ∈ L² + L^{6/5}`: `L²` bounds

The integrand `divHeat f σ = ∑ j, ∂_j e^{σΔ} f_j` satisfies `‖divHeat f σ‖₂ ≤ C σ^{-5/6} N(f)`,
where `N(f) = ∑ j, ‖f_j‖_{L² + L^{6/5}}`. So it is integrable at `σ = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open Magnetic.Heat

/-- The integrand `∑ j, ∂_j e^{σΔ} f_j` of `heatDivPot`. -/
@[expose] noncomputable def divHeat (f : Fin 2 → Plane → ℝ) (σ : ℝ) (x : Plane) : ℝ :=
  ∑ j, dheat j σ (f j) x

/-- A function of `L² + L^{6/5}` is a sum of an `L²` and an `L^{6/5}` function. -/
theorem exists_split_of_normSum_lt_top {u : Plane → ℝ} (hu : normSum 2 (6 / 5) u < ⊤) :
    ∃ g : Plane → ℝ, MemLp g 2 volume ∧ MemLp (fun x => u x - g x) (6 / 5) volume := by
  unfold normSum at hu
  obtain ⟨g, hg⟩ := iInf_lt_iff.1 hu
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 hg
  exact ⟨g, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h1,
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.div_ne_zero.2 ⟨by norm_num, by norm_num⟩)).2 h2⟩

/-- `1 ≤ 6/5` in `[0, ∞]`. -/
theorem one_le_six_div_five : (1 : ℝ≥0∞) ≤ 6 / 5 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Functions of `L² + L^{6/5}` are admissible for the heat propagator. -/
theorem heatAdm_of_normSum_lt_top {u : Plane → ℝ} (hu : normSum 2 (6 / 5) u < ⊤) :
    HeatAdm u := by
  obtain ⟨g, hg, hh⟩ := exists_split_of_normSum_lt_top hu
  have h := (heatAdm_of_memLp one_le_two hg).add (heatAdm_of_memLp one_le_six_div_five hh)
  have e1 : (g + fun x => u x - g x) = u := by
    funext x
    simp
  rwa [e1] at h

/-- To bound a quantity by `K ‖u‖_{L² + L^{6/5}}` it suffices to do so for every splitting. -/
theorem le_mul_normSum {u : Plane → ℝ} {X K : ℝ≥0∞} (hK0 : K ≠ 0) (hK : K ≠ ⊤)
    (h : ∀ g : Plane → ℝ, MemLp g 2 volume → MemLp (fun x => u x - g x) (6 / 5) volume →
      X ≤ K * (eLpNorm g 2 volume + eLpNorm (fun x => u x - g x) (6 / 5) volume)) :
    X ≤ K * normSum 2 (6 / 5) u := by
  unfold normSum
  rw [ENNReal.mul_iInf_of_ne hK0 hK]
  refine le_iInf fun g => ?_
  by_cases hg : eLpNorm g 2 volume + eLpNorm (fun x => u x - g x) (6 / 5) volume = ⊤
  · rw [hg, ENNReal.mul_top hK0]
    exact le_top
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 (lt_top_iff_ne_top.2 hg)
  exact h g ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h1)
    ((memLp_iff_eLpNorm_of_ne_zero (ENNReal.div_ne_zero.2 ⟨by norm_num, by norm_num⟩)).2 h2)

private lemma toReal_inv_six_div_five :
    (((6 : ℝ≥0∞) / 5)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 3 := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_div]
  norm_num

/-- `‖∂_j e^{σΔ} u‖₂ ≤ C σ^{-5/6} ‖u‖_{L² + L^{6/5}}` for `0 < σ ≤ S`. -/
theorem eLpNorm_dheat_le_normSum {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0, ∀ (u : Plane → ℝ)
    (j : Fin 2) (σ : ℝ), σ ∈ Ioc 0 S →
      eLpNorm (dheat j σ u) 2 volume ≤
        C * ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) * normSum 2 (6 / 5) u := by
  set M : ℝ := 2 * max (S ^ (1 / 3 : ℝ)) 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M.toNNReal, fun u j σ hσ => ?_⟩
  have hσ0 : 0 < σ := hσ.1
  have hp : 0 < σ ^ (-(5 / 6) : ℝ) := Real.rpow_pos_of_pos hσ0 _
  refine le_mul_normSum (mul_ne_zero ?_ ?_) (ENNReal.mul_ne_top ENNReal.coe_ne_top
    ENNReal.ofReal_ne_top) fun g hg hh => ?_
  · exact ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 hM0).ne'
  · exact (ENNReal.ofReal_pos.2 hp).ne'
  set h : Plane → ℝ := fun x => u x - g x with hhdef
  have ag := heatAdm_of_memLp one_le_two hg
  have ah := heatAdm_of_memLp one_le_six_div_five hh
  have esum : dheat j σ u = dheat j σ g + dheat j σ h := by
    funext x
    simp only [dheat, Pi.add_apply]
    rw [← integral_add (integrable_dHeatKernel_smul ag j hσ0 x)
      (integrable_dHeatKernel_smul ah j hσ0 x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hhdef, smul_eq_mul]
    ring
  have key : ∀ (v : Plane → ℝ) (q : ℝ≥0∞), 1 ≤ q → q ≤ 2 → MemLp v q volume →
      eLpNorm (dheat j σ v) 2 volume ≤
        ENNReal.ofReal (2 * σ ^ (-(1 / 2) - ((q⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal))) *
          eLpNorm v q volume := by
    intro v q hq hq2 hv
    have e1 : dheat j σ v = fun x => fderiv ℝ (heat σ v) x (e j) := by
      funext x
      rw [fderiv_heat_apply (heatAdm_of_memLp hq hv) hσ0]
    rw [e1]
    exact eLpNorm_fderiv_heat_le hv.aestronglyMeasurable hσ0 hq hq2 j
  have h2le : (6 / 5 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have c1 : 2 * σ ^ (-(1 / 2) - (((2 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal)) ≤
      M * σ ^ (-(5 / 6) : ℝ) := by
    rw [sub_self, sub_zero]
    have : σ ^ (-(1 / 2) : ℝ) = σ ^ (1 / 3 : ℝ) * σ ^ (-(5 / 6) : ℝ) := by
      rw [← Real.rpow_add hσ0]
      norm_num
    rw [this, hM, mul_assoc]
    gcongr
    exact le_max_of_le_left (Real.rpow_le_rpow hσ0.le hσ.2 (by norm_num))
  have c2 : 2 * σ ^ (-(1 / 2) - ((((6 : ℝ≥0∞) / 5)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal)) ≤
      M * σ ^ (-(5 / 6) : ℝ) := by
    rw [toReal_inv_six_div_five, show -(1 / 2) - (1 / 3) = (-(5 / 6) : ℝ) by norm_num, hM]
    gcongr
    exact le_mul_of_one_le_right zero_le_two (le_max_right _ _)
  have eC : (M.toNNReal : ℝ≥0∞) * ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) =
      ENNReal.ofReal (M * σ ^ (-(5 / 6) : ℝ)) := by
    rw [ENNReal.ofReal_mul hM0.le]
    rfl
  rw [esum, eC, mul_add]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact (key g 2 one_le_two le_rfl hg).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal c1) _)
  · exact (key h _ one_le_six_div_five h2le hh).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal c2) _)

/-- `divHeat f σ` as a sum of functions. -/
theorem divHeat_eq_sum (f : Fin 2 → Plane → ℝ) (σ : ℝ) :
    divHeat f σ = ∑ j, dheat j σ (f j) := by
  funext x
  simp [divHeat]

/-- `‖divHeat f σ‖₂ ≤ C σ^{-5/6} N(f)` for `0 < σ ≤ S`. -/
theorem eLpNorm_divHeat_le {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0, ∀ (f : Fin 2 → Plane → ℝ),
    (∀ j, normSum 2 (6 / 5) (f j) < ⊤) → ∀ σ ∈ Ioc 0 S,
      eLpNorm (divHeat f σ) 2 volume ≤
        C * ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) * ∑ j, normSum 2 (6 / 5) (f j) := by
  obtain ⟨C, hC⟩ := eLpNorm_dheat_le_normSum hS
  refine ⟨C, fun f hf σ hσ => ?_⟩
  rw [divHeat_eq_sum, Finset.mul_sum]
  exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ => hC (f j) j σ hσ)

/-- `(σ, x) ↦ divHeat f σ x` is continuous for `σ > 0`. -/
theorem continuousOn_divHeat {f : Fin 2 → Plane → ℝ} (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) :
    ContinuousOn (fun q : ℝ × Plane => divHeat f q.1 q.2) (Ioi 0 ×ˢ univ) :=
  continuousOn_finsetSum _ fun j _ =>
    (contDiffOn_dheat (heatAdm_of_normSum_lt_top (hf j)) j).continuousOn

/-- Joint measurability of `divHeat f` on `I × ℝ²`, `I ⊆ (0, ∞)`. -/
theorem aestronglyMeasurable_divHeat_prod {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {I : Set ℝ} (hI : I ⊆ Ioi 0)
    (hIm : MeasurableSet I) :
    AEStronglyMeasurable (fun q : ℝ × Plane => divHeat f q.1 q.2)
      ((volume.restrict I).prod volume) := by
  have h := ((continuousOn_divHeat hf).mono (prod_mono hI subset_rfl)).aestronglyMeasurable
    (μ := volume.prod volume) (hIm.prod MeasurableSet.univ)
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at h

/-- `∫_a^b σ^{-5/6} dσ = 6 (b^{1/6} - a^{1/6})`. -/
theorem lintegral_rpow_neg_five_sixth {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ σ in Ioc a b, ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) =
      ENNReal.ofReal (6 * (b ^ (1 / 6 : ℝ) - a ^ (1 / 6 : ℝ))) := by
  have hi : IntervalIntegrable (fun σ : ℝ => σ ^ (-(5 / 6) : ℝ)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
    hi), ← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl (by norm_num))]
  · rw [show (-(5 / 6) : ℝ) + 1 = 1 / 6 by norm_num]
    congr 1
    ring
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun σ hσ =>
      Real.rpow_nonneg (ha.trans hσ.1.le) _

/-- `‖∫_a^b |divHeat f σ| dσ‖₂ ≤ 6 C (b^{1/6} - a^{1/6}) N(f)`. -/
theorem eLpNorm_lintegral_divHeat_le {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (f : Fin 2 → Plane → ℝ), (∀ j, normSum 2 (6 / 5) (f j) < ⊤) → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ S → eLpNorm (fun x => ∫⁻ σ in Ioc a b, ‖divHeat f σ x‖ₑ) 2 volume ≤
        C * (∑ j, normSum 2 (6 / 5) (f j)) *
          ENNReal.ofReal (6 * (b ^ (1 / 6 : ℝ) - a ^ (1 / 6 : ℝ))) := by
  obtain ⟨C, hC⟩ := eLpNorm_divHeat_le hS
  refine ⟨C, fun f hf a b ha hab hb => ?_⟩
  have hsub : Ioc a b ⊆ Ioi 0 := fun σ hσ => ha.trans_lt hσ.1
  have hm := (aestronglyMeasurable_divHeat_prod hf hsub measurableSet_Ioc).eNorm
  refine (Existence.eLpNorm_lintegral_le (G := fun σ x => ‖divHeat f σ x‖ₑ)
    (ν := volume.restrict (Ioc a b)) hm ENNReal.one_lt_two ENNReal.ofNat_ne_top).trans ?_
  have hN : (∑ j, normSum 2 (6 / 5) (f j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => (hf j).ne
  rw [← lintegral_rpow_neg_five_sixth ha hab,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hN)]
  refine setLIntegral_mono' measurableSet_Ioc fun σ hσ => ?_
  have hmσ : AEStronglyMeasurable (divHeat f σ) volume := by
    rw [divHeat_eq_sum]
    exact Finset.aestronglyMeasurable_sum _ fun j _ =>
      (continuous_dheat (heatAdm_of_normSum_lt_top (hf j)) j (hsub hσ)).aestronglyMeasurable
  rw [eLpNorm_eNorm _ hmσ]
  refine (hC f hf σ ⟨hsub hσ, hσ.2.trans hb⟩).trans_eq ?_
  ring

/-- For a.e. `x` the integral defining `heatDivPot` converges absolutely. -/
theorem ae_integrableOn_divHeat {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {S : ℝ} (hS : 0 < S) :
    ∀ᵐ x, IntegrableOn (fun σ => divHeat f σ x) (Ioc 0 S) volume := by
  obtain ⟨C, hC⟩ := eLpNorm_lintegral_divHeat_le hS
  have hm := aestronglyMeasurable_divHeat_prod hf (I := Ioc 0 S) (fun σ hσ => hσ.1)
    measurableSet_Ioc
  have hHm : AEMeasurable (fun x => ∫⁻ σ in Ioc 0 S, ‖divHeat f σ x‖ₑ) volume :=
    hm.eNorm.prod_swap.lintegral_prod_right'
  have hN : (∑ j, normSum 2 (6 / 5) (f j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => (hf j).ne
  have hfin : eLpNorm (fun x => ∫⁻ σ in Ioc 0 S, ‖divHeat f σ x‖ₑ) 2 volume < ⊤ :=
    (hC f hf 0 S le_rfl hS.le le_rfl).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.coe_lt_top hN.lt_top) ENNReal.ofReal_lt_top)
  have h2 := ae_lt_top' (hHm.pow_const 2)
    (ne_of_lt (by
      have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
        ENNReal.ofNat_ne_top hfin
      simpa using this))
  filter_upwards [h2, hm.prod_swap.prodMk_left] with x hx hxm
  refine ⟨hxm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (ENNReal.pow_lt_top_iff.1 hx).resolve_right (by norm_num)

/-- `heatDivPot` as a set integral of `divHeat`. -/
theorem heatDivPot_eq_setIntegral {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {S s : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S) (x : Plane) :
    heatDivPot S s f x = ∫ σ in Ioc s S, divHeat f σ x := by
  unfold heatDivPot
  rw [intervalIntegral.integral_of_le hsS]
  refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
  exact Finset.sum_congr rfl fun j _ =>
    fderiv_heat_apply (heatAdm_of_normSum_lt_top (hf j)) (hs.trans_lt hσ.1) x j

/-- `heatDivPot S s f` is a.e. strongly measurable for `0 ≤ s ≤ S`. -/
theorem aestronglyMeasurable_heatDivPot {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {S s : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S) :
    AEStronglyMeasurable (heatDivPot S s f) volume := by
  have hm := aestronglyMeasurable_divHeat_prod hf (I := Ioc s S) (fun σ hσ => hs.trans_lt hσ.1)
    measurableSet_Ioc
  exact (hm.prod_swap.integral_prod_right').congr
    (Eventually.of_forall fun x => (heatDivPot_eq_setIntegral hf hs hsS x).symm)

/-- `‖P(a) - P(b)‖₂ ≤ 6 C (b^{1/6} - a^{1/6}) N(f)`, `P(s) = ∫_s^S ∂^j e^{σΔ} f_j dσ`. -/
theorem eLpNorm_heatDivPot_increment_le {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (f : Fin 2 → Plane → ℝ), (∀ j, normSum 2 (6 / 5) (f j) < ⊤) → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ S → eLpNorm (fun x => heatDivPot S a f x - heatDivPot S b f x) 2 volume ≤
        C * (∑ j, normSum 2 (6 / 5) (f j)) *
          ENNReal.ofReal (6 * (b ^ (1 / 6 : ℝ) - a ^ (1 / 6 : ℝ))) := by
  obtain ⟨C, hC⟩ := eLpNorm_lintegral_divHeat_le hS
  refine ⟨C, fun f hf a b ha hab hb => le_trans ?_ (hC f hf a b ha hab hb)⟩
  refine eLpNorm_mono_eNorm_ae ((aestronglyMeasurable_heatDivPot hf ha (hab.trans hb)).sub
    (aestronglyMeasurable_heatDivPot hf (ha.trans hab) hb)) ?_
  filter_upwards [ae_integrableOn_divHeat hf hS] with x hx
  have h1 : IntegrableOn (fun σ => divHeat f σ x) (Ioc a b) volume :=
    hx.mono_set (Ioc_subset_Ioc ha hb)
  have h2 : IntegrableOn (fun σ => divHeat f σ x) (Ioc b S) volume :=
    hx.mono_set (Ioc_subset_Ioc (ha.trans hab) le_rfl)
  have e1 : heatDivPot S a f x - heatDivPot S b f x = ∫ σ in Ioc a b, divHeat f σ x := by
    rw [heatDivPot_eq_setIntegral hf ha (hab.trans hb),
      heatDivPot_eq_setIntegral hf (ha.trans hab) hb, ← Ioc_union_Ioc_eq_Ioc hab hb,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2]
    ring
  rw [e1, eNorm_eq_self]
  exact eNorm_integral_le_lintegral_eNorm _

end Magnetic
