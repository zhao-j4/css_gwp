module

public import css_gwp.Conclusion.Distributional.HeatDivPot.Pairing

/-!
# Second derivatives of `e^{τΔ} ∫_0^S ∂_j e^{σΔ} v dσ`

For `v ∈ L^q`, `q ∈ {2, 6/5}`, these are bounded in `L²` by `C τ^{-5/6} ‖v‖_q`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open Magnetic.Heat

/-- A word of derivatives of the heat flow is the convolution with a polynomial kernel. -/
theorem exists_iterD_heat_eq_heatOp {u : Plane → ℝ} (hu : HeatAdm u) (J : List (Fin 2)) :
    ∃ P : MvPolynomial (Fin 3) ℝ, ∀ σ : ℝ, 0 < σ → iterD e J (heat σ u) = heatOp P u σ := by
  induction J with
  | nil =>
    exact ⟨1, fun σ _ => funext fun x => (heatOp_one u σ x).symm⟩
  | cons j J ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨kernDx j P, fun σ hσ => funext fun x => ?_⟩
    change fderiv ℝ (iterD e J (heat σ u)) x (e j) = _
    rw [hP σ hσ, (hasFDerivAt_heatOp_space hu P hσ x).fderiv]
    fin_cases j <;> simp [e, Fin.sum_univ_two]

/-- Joint continuity of `(σ, x) ↦ ∂_J e^{(c+σ)Δ} u (x)` for `σ > 0`. -/
theorem continuousOn_iterD_heat {u : Plane → ℝ} (hu : HeatAdm u) (J : List (Fin 2)) {c : ℝ}
    (hc : 0 ≤ c) :
    ContinuousOn (fun q : ℝ × Plane => iterD e J (heat (c + q.1) u) q.2) (Ioi 0 ×ˢ univ) := by
  obtain ⟨P, hP⟩ := exists_iterD_heat_eq_heatOp hu J
  have h := (contDiffOn_heatOp hu P).continuousOn.comp
    (f := fun q : ℝ × Plane => (c + q.1, q.2)) (s := Ioi 0 ×ˢ univ) (by fun_prop)
    (fun q hq => ⟨add_pos_of_nonneg_of_pos hc hq.1, mem_univ _⟩)
  refine h.congr fun q hq => ?_
  simp only [Function.comp, hP _ (add_pos_of_nonneg_of_pos hc hq.1)]

/-- Fubini for `∂_a e^{tΔ}` applied to an integral in `σ`. -/
theorem dheat_setIntegral {I : Set ℝ} {G : ℝ → Plane → ℝ}
    (hGm : AEStronglyMeasurable (fun q : ℝ × Plane => G q.1 q.2)
      ((volume.restrict I).prod volume))
    (hfin : ∫⁻ σ in I, eLpNorm (G σ) 2 volume < ⊤) (a : Fin 2) {t : ℝ} (ht : 0 < t)
    (x : Plane) :
    dheat a t (fun y => ∫ σ in I, G σ y) x = ∫ σ in I, dheat a t (G σ) x := by
  have hk : MemLp (fun y => dHeatKernel a t (x - y)) 2 volume := by
    have h0 : MemLp (dHeatKernel a t) 2 volume := by
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
      exact (eLpNorm_dHeatKernel_le ht a one_le_two).trans_lt ENNReal.ofReal_lt_top
    exact h0.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have h := (integrable_and_integral_setIntegral_mul hGm hfin hk).2
  simp only [dheat, smul_eq_mul]
  simp only [mul_comm (dHeatKernel a t _)]
  exact h

/-- `∫_0^S (τ + σ)^{-3/2} dσ` and `∫_0^S (τ + σ)^{-11/6} dσ` are `O(τ^{-5/6})`. -/
theorem lintegral_add_rpow_le {S : ℝ} (hS : 0 < S) : ∃ M : ℝ≥0, ∀ τ : ℝ, 0 < τ → ∀ α : ℝ,
    α = 3 / 2 ∨ α = 11 / 6 → ∫⁻ σ in Ioc 0 S, ENNReal.ofReal ((τ + σ) ^ (-α)) ≤
      M * ENNReal.ofReal (τ ^ (-(5 / 6) : ℝ)) := by
  set M : ℝ := max (3 * S ^ (1 / 3 : ℝ)) (6 / 5) with hM
  have hM0 : 0 ≤ M := le_max_of_le_right (by norm_num)
  refine ⟨M.toNNReal, fun τ hτ α hα => ?_⟩
  have hp : 0 ≤ τ ^ (-(5 / 6) : ℝ) := Real.rpow_nonneg hτ.le _
  have e1 : (M.toNNReal : ℝ≥0∞) * ENNReal.ofReal (τ ^ (-(5 / 6) : ℝ)) =
      ENNReal.ofReal (M * τ ^ (-(5 / 6) : ℝ)) := by
    rw [ENNReal.ofReal_mul hM0]
    rfl
  have hcont : ∀ β : ℝ, ContinuousOn (fun σ : ℝ => (τ + σ) ^ β) (Icc 0 S) := fun β =>
    (by fun_prop : Continuous fun σ : ℝ => τ + σ).continuousOn.rpow_const
      fun σ hσ => Or.inl (add_pos_of_pos_of_nonneg hτ hσ.1).ne'
  have hint : IntegrableOn (fun σ : ℝ => (τ + σ) ^ (-α)) (Ioc 0 S) volume :=
    (hcont _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ =>
      Real.rpow_nonneg (add_pos hτ hσ.1).le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hα with rfl | rfl
  · have hi : IntervalIntegrable (fun σ : ℝ => σ ^ (-(2 / 3) : ℝ)) volume 0 S :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hS.le).1 hi
    have h1 : ∫ σ in Ioc 0 S, (τ + σ) ^ (-(3 / 2) : ℝ) ≤
        ∫ σ in Ioc 0 S, τ ^ (-(5 / 6) : ℝ) * σ ^ (-(2 / 3) : ℝ) := by
      refine setIntegral_mono_on hint (hi'.const_mul _) measurableSet_Ioc fun σ hσ => ?_
      have hs : 0 < τ + σ := add_pos hτ hσ.1
      rw [show (-(3 / 2) : ℝ) = -(5 / 6) + -(2 / 3) by norm_num, Real.rpow_add hs]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hτ (le_add_of_nonneg_right hσ.1.le) (by norm_num))
        (Real.rpow_le_rpow_of_nonpos hσ.1 (le_add_of_nonneg_left hτ.le) (by norm_num))
        (Real.rpow_nonneg hs.le _) hp
    refine h1.trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hS.le,
      integral_rpow (Or.inl (by norm_num)), mul_comm M]
    refine mul_le_mul_of_nonneg_left ?_ hp
    rw [show (-(2 / 3) : ℝ) + 1 = 1 / 3 by norm_num,
      Real.zero_rpow (by norm_num), sub_zero]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    ring
  · rw [← intervalIntegral.integral_of_le hS.le,
      intervalIntegral.integral_comp_add_left (fun s : ℝ => s ^ (-(11 / 6) : ℝ)), add_zero,
      integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hτ (by linarith)⟩),
      show (-(11 / 6) : ℝ) + 1 = -(5 / 6) by norm_num]
    have h2 : 0 ≤ (τ + S) ^ (-(5 / 6) : ℝ) := Real.rpow_nonneg (by linarith) _
    have h3 : (6 / 5) * τ ^ (-(5 / 6) : ℝ) ≤ M * τ ^ (-(5 / 6) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hp
    refine le_trans ?_ h3
    rw [div_le_iff_of_neg (by norm_num)]
    linarith

/-- `‖∂_a ∂_b e^{τΔ} ∫_0^S ∂_j e^{σΔ} v dσ‖₂ ≤ C τ^{-5/6} ‖v‖_q` for `q = 2, 6/5`. -/
theorem eLpNorm_iterD_heat_potential_le {S : ℝ} (hS : 0 < S) : ∃ K : ℝ≥0,
    ∀ (v : Plane → ℝ) (q : ℝ≥0∞), q = 2 ∨ q = 6 / 5 → MemLp v q volume → ∀ (a b j : Fin 2)
      (τ : ℝ), 0 < τ →
      eLpNorm (iterD e [a, b] (heat τ fun x => ∫ σ in Ioc 0 S, dheat j σ v x)) 2 volume ≤
        K * ENNReal.ofReal (τ ^ (-(5 / 6) : ℝ)) * eLpNorm v q volume := by
  obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := ℝ) 3
  obtain ⟨M, hM⟩ := lintegral_add_rpow_le hS
  obtain ⟨C0, hC0⟩ := eLpNorm_dheat_le_normSum hS
  refine ⟨C * M, fun v q hq hv a b j τ hτ => ?_⟩
  have hq1 : 1 ≤ q := by
    rcases hq with rfl | rfl
    · exact one_le_two
    · exact one_le_six_div_five
  have hq2 : q ≤ 2 := by
    rcases hq with rfl | rfl
    · exact le_rfl
    · rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num
  have hav := heatAdm_of_memLp hq1 hv
  have hτ2 : 0 < τ / 2 := half_pos hτ
  have hsub : Ioc (0 : ℝ) S ⊆ Ioi 0 := fun σ hσ => hσ.1
  have hNv : normSum 2 (6 / 5) v < ⊤ := by
    refine lt_of_le_of_lt ?_ hv.eLpNorm_lt_top
    rcases hq with rfl | rfl
    · refine (iInf_le _ v).trans_eq ?_
      simp
    · refine (iInf_le _ 0).trans_eq ?_
      simp
  -- the three families
  set G : ℝ → Plane → ℝ := fun σ => dheat j σ v with hG
  set G1 : ℝ → Plane → ℝ := fun σ => iterD e [b, j] (heat (τ / 2 + σ) v) with hG1
  set G2 : ℝ → Plane → ℝ := fun σ => iterD e [a, b, j] (heat (τ + σ) v) with hG2
  have eG : ∀ σ, 0 < σ → G σ = iterD e [j] (heat σ v) := fun σ hσ =>
    funext fun x => (fderiv_heat_apply hav hσ x j).symm
  have e1 : ∀ σ, 0 < σ → dheat b (τ / 2) (G σ) = G1 σ := by
    intro σ hσ
    have h1 : MemLp (iterD e [j] (heat σ v)) 2 volume :=
      memLp_iterD_heat [j] hq1 hq2 hv hσ
    funext x
    rw [eG σ hσ, ← fderiv_heat_apply (heatAdm_of_memLp one_le_two h1) hτ2,
      ← iterD_heat_add [j] hq1 hv hτ2 hσ]
    rfl
  have e2 : ∀ σ, 0 < σ → dheat a (τ / 2) (G1 σ) = G2 σ := by
    intro σ hσ
    have hs : 0 < τ / 2 + σ := add_pos hτ2 hσ
    have h1 : MemLp (iterD e [b, j] (heat (τ / 2 + σ) v)) 2 volume :=
      memLp_iterD_heat [b, j] hq1 hq2 hv hs
    funext x
    change dheat a (τ / 2) (iterD e [b, j] (heat (τ / 2 + σ) v)) x = _
    rw [← fderiv_heat_apply (heatAdm_of_memLp one_le_two h1) hτ2,
      ← iterD_heat_add [b, j] hq1 hv hτ2 hs, show τ / 2 + (τ / 2 + σ) = τ + σ by ring]
    rfl
  -- measurability
  have hmeas : ∀ H : ℝ → Plane → ℝ,
      ContinuousOn (fun p : ℝ × Plane => H p.1 p.2) (Ioi 0 ×ˢ univ) →
      AEStronglyMeasurable (fun p : ℝ × Plane => H p.1 p.2)
        ((volume.restrict (Ioc 0 S)).prod volume) := by
    intro H hH
    have h := (hH.mono (prod_mono hsub subset_rfl)).aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioc.prod MeasurableSet.univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  have mG : AEStronglyMeasurable (fun p : ℝ × Plane => G p.1 p.2)
      ((volume.restrict (Ioc 0 S)).prod volume) :=
    hmeas G (contDiffOn_dheat hav j).continuousOn
  have mG1 : AEStronglyMeasurable (fun p : ℝ × Plane => G1 p.1 p.2)
      ((volume.restrict (Ioc 0 S)).prod volume) :=
    hmeas G1 (continuousOn_iterD_heat hav [b, j] hτ2.le)
  have mG2 : AEStronglyMeasurable (fun p : ℝ × Plane => G2 p.1 p.2)
      ((volume.restrict (Ioc 0 S)).prod volume) :=
    hmeas G2 (continuousOn_iterD_heat hav [a, b, j] hτ.le)
  -- integrability in `σ`
  have fG : ∫⁻ σ in Ioc 0 S, eLpNorm (G σ) 2 volume < ⊤ := by
    have h1 : ∫⁻ σ in Ioc 0 S, eLpNorm (G σ) 2 volume ≤ ∫⁻ σ in Ioc 0 S,
        C0 * normSum 2 (6 / 5) v * ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) :=
      setLIntegral_mono' measurableSet_Ioc fun σ hσ => (hC0 v j σ hσ).trans_eq (by ring)
    refine h1.trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hNv.ne),
      lintegral_rpow_neg_five_sixth le_rfl hS.le]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hNv) ENNReal.ofReal_lt_top
  have fG1 : ∫⁻ σ in Ioc 0 S, eLpNorm (G1 σ) 2 volume < ⊤ := by
    set c : ℝ≥0∞ := ENNReal.ofReal (2 * (τ / 2) ^ (-(1 / 2) -
      (((2 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal))) with hc
    have h1 : ∫⁻ σ in Ioc 0 S, eLpNorm (G1 σ) 2 volume ≤
        ∫⁻ σ in Ioc 0 S, c * eLpNorm (G σ) 2 volume := by
      refine setLIntegral_mono' measurableSet_Ioc fun σ hσ => ?_
      have h2 : MemLp (G σ) 2 volume := by
        rw [eG σ hσ.1]
        exact memLp_iterD_heat [j] hq1 hq2 hv hσ.1
      have h3 := eLpNorm_fderiv_heat_le h2.aestronglyMeasurable hτ2 (σ := 2) (p := 2)
        one_le_two le_rfl b
      have e3 : (fun x => fderiv ℝ (heat (τ / 2) (G σ)) x (e b)) = G1 σ := by
        rw [← e1 σ hσ.1]
        exact funext fun x => fderiv_heat_apply (heatAdm_of_memLp one_le_two h2) hτ2 x b
      rwa [e3] at h3
    refine h1.trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fG
  -- the representation
  have rep : iterD e [a, b] (heat τ fun x => ∫ σ in Ioc 0 S, dheat j σ v x) =
      fun x => ∫ σ in Ioc 0 S, G2 σ x := by
    set w : Plane → ℝ := fun x => ∫ σ in Ioc 0 S, G σ x with hw
    have hwL : MemLp w 2 volume := by
      have hwm : AEStronglyMeasurable w volume := mG.prod_swap.integral_prod_right'
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
      have hle : eLpNorm w 2 volume ≤
          eLpNorm (fun x => ∫⁻ σ in Ioc 0 S, ‖G σ x‖ₑ) 2 volume := by
        refine eLpNorm_mono_eNorm_ae hwm (Eventually.of_forall fun x => ?_)
        rw [eNorm_eq_self]
        exact eNorm_integral_le_lintegral_eNorm _
      refine hle.trans_lt ?_
      refine (Existence.eLpNorm_lintegral_le (G := fun σ x => ‖G σ x‖ₑ)
        (ν := volume.restrict (Ioc 0 S)) mG.eNorm ENNReal.one_lt_two
        ENNReal.ofNat_ne_top).trans_lt ?_
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun σ hσ => ?_) fG
      have hm : AEStronglyMeasurable (G σ) volume :=
        (continuous_dheat hav j hσ.1).aestronglyMeasurable
      exact (eLpNorm_eNorm _ hm).le
    have haw := heatAdm_of_memLp one_le_two hwL
    have esplit : heat (τ / 2 + τ / 2) w = heat τ w := by rw [add_halves]
    have hb : iterD e [b] (heat (τ / 2) w) = fun x => ∫ σ in Ioc 0 S, G1 σ x := by
      funext x
      change fderiv ℝ (heat (τ / 2) w) x (e b) = _
      rw [fderiv_heat_apply haw hτ2, hw, dheat_setIntegral mG fG b hτ2]
      exact setIntegral_congr_fun measurableSet_Ioc fun σ hσ => congrFun (e1 σ hσ.1) x
    have hbL : MemLp (iterD e [b] (heat (τ / 2) w)) 2 volume :=
      memLp_iterD_heat [b] one_le_two le_rfl hwL hτ2
    change iterD e [a] (iterD e [b] (heat τ w)) = _
    rw [← esplit, iterD_heat_add [b] one_le_two hwL hτ2 hτ2]
    funext x
    change fderiv ℝ (heat (τ / 2) (iterD e [b] (heat (τ / 2) w))) x (e a) = _
    rw [fderiv_heat_apply (heatAdm_of_memLp one_le_two hbL) hτ2, hb,
      dheat_setIntegral mG1 fG1 a hτ2]
    exact setIntegral_congr_fun measurableSet_Ioc fun σ hσ => congrFun (e2 σ hσ.1) x
  -- the bound
  set α : ℝ := ((q⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal) + 3 / 2 with hα
  have hα' : α = 3 / 2 ∨ α = 11 / 6 := by
    rcases hq with rfl | rfl
    · left
      rw [hα, sub_self, zero_add]
    · right
      rw [hα, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_div]
      norm_num
  have hm2 : AEStronglyMeasurable (fun x => ∫ σ in Ioc 0 S, G2 σ x) volume :=
    mG2.prod_swap.integral_prod_right'
  have hle : eLpNorm (fun x => ∫ σ in Ioc 0 S, G2 σ x) 2 volume ≤
      eLpNorm (fun x => ∫⁻ σ in Ioc 0 S, ‖G2 σ x‖ₑ) 2 volume := by
    refine eLpNorm_mono_eNorm_ae hm2 (Eventually.of_forall fun x => ?_)
    rw [eNorm_eq_self]
    exact eNorm_integral_le_lintegral_eNorm _
  rw [rep]
  refine hle.trans ((Existence.eLpNorm_lintegral_le (G := fun σ x => ‖G2 σ x‖ₑ)
    (ν := volume.restrict (Ioc 0 S)) mG2.eNorm ENNReal.one_lt_two ENNReal.ofNat_ne_top).trans ?_)
  have h1 : ∫⁻ σ in Ioc 0 S, eLpNorm (fun x => ‖G2 σ x‖ₑ) 2 volume ≤
      ∫⁻ σ in Ioc 0 S, C * eLpNorm v q volume * ENNReal.ofReal ((τ + σ) ^ (-α)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun σ hσ => ?_
    have hs : 0 < τ + σ := add_pos hτ hσ.1
    have hm : AEStronglyMeasurable (G2 σ) volume :=
      (memLp_iterD_heat [a, b, j] hq1 hq2 hv hs).aestronglyMeasurable
    rw [eLpNorm_eNorm _ hm]
    refine (hC [a, b, j] rfl 2 q v (τ + σ) hq1 hq2 hv hs).trans_eq ?_
    rw [show -((q⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal) - ((3 : ℕ) : ℝ) / 2 = -α by
      rw [hα]; push_cast; ring]
    ring
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hv.eLpNorm_ne_top)]
  refine (mul_le_mul_right (hM τ hτ α hα') _).trans_eq ?_
  push_cast
  ring

end Magnetic
