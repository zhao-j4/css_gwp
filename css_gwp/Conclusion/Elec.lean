module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.ElecPotential
import css_gwp.Conclusion.Strong
import css_gwp.Conclusion.Scalar
import css_gwp.Conclusion.Elec.Ampere
import css_gwp.Conclusion.Elec.Field
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Caloric.Energy
import css_gwp.Tension.Slice.Data
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Topology.Semicontinuity.Basic
import css_gwp.Magnetic.Parabolic.Norms

/-!
# Section 11: the electric field at `s = 0`

`at_le_elec` is in `css_gwp.Conclusion.ElecPotential`. Here `ct_elec_cauchy`: by Ampère's law at
`s = 0` the electric field consists of the quadratic terms `φ̄𝐃φ` and of `∂G`, so that the
differences of the electric fields of the solutions tend to `0` in `L²_t L²_x`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace ElecAux

/-- The `L^∞_x` norm of the difference of two smooth scalar fields at `s = 0` is measurable in
time. -/
private theorem aemeasurable_top {T S : ℝ} (hS : 0 < S) {φ φ' : DSpace → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (dboxClosed T S)) (hφ' : ContDiffOn ℝ ∞ φ' (dboxClosed T S)) :
    AEMeasurable (fun t => eLpNorm (fun x => dslice φ t 0 x - dslice φ' t 0 x) ⊤ volume)
      (volume.restrict (Ioo 0 T)) := by
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hc : ∀ ψ : DSpace → ℂ, ContDiffOn ℝ ∞ ψ (dboxClosed T S) →
      (∀ t ∈ Ioo 0 T, Continuous fun x => ψ (0, (t, x))) ∧
      ∀ x : Plane, ContinuousOn (fun t => ψ (0, (t, x))) (Ioo 0 T) := by
    intro ψ hψ
    refine ⟨fun t ht => hψ.continuousOn.comp_continuous
      (by fun_prop : Continuous fun x : Plane => ((0, (t, x)) : DSpace))
      fun x => ⟨h0S, Ioo_subset_Icc_self ht, mem_univ x⟩, fun x => ?_⟩
    exact hψ.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => ((0, (t, x)) : DSpace)).continuousOn
      fun t ht => ⟨h0S, Ioo_subset_Icc_self ht, mem_univ x⟩
  have hm : AEMeasurable (fun t => ⨆ n,
      ‖φ (0, (t, TopologicalSpace.denseSeq Plane n)) -
        φ' (0, (t, TopologicalSpace.denseSeq Plane n))‖ₑ) (volume.restrict (Ioo 0 T)) :=
    AEMeasurable.iSup fun n => (((hc φ hφ).2 _).sub ((hc φ' hφ').2 _)).eNorm.aemeasurable
      measurableSet_Ioo
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (eLpNorm_top_eq_iSup_denseSeq (((hc φ hφ).1 t ht).sub ((hc φ' hφ').1 t ht))).symm

/-- `‖ū v - ū' v'‖_{L²} ≤ ‖u - u'‖_{L^∞} ‖v‖_{L²} + ‖u'‖_{L^∞} ‖v - v'‖_{L²}`. -/
private theorem eLpNorm_conj_mul_sub_le {u u' v v' : Plane → ℂ}
    (hu : AEStronglyMeasurable u volume) (hu' : AEStronglyMeasurable u' volume) :
    eLpNorm (fun x => conj (u x) * v x - conj (u' x) * v' x) 2 volume ≤
      eLpNorm (fun x => u x - u' x) ⊤ volume * eLpNorm v 2 volume +
        eLpNorm u' ⊤ volume * eLpNorm (fun x => v x - v' x) 2 volume := by
  have hc : ∀ {w : Plane → ℂ}, AEStronglyMeasurable w volume →
      AEStronglyMeasurable (fun x => conj (w x)) volume := fun hw =>
    Complex.continuous_conj.comp_aestronglyMeasurable hw
  have hcn : ∀ {w : Plane → ℂ}, AEStronglyMeasurable w volume →
      eLpNorm (fun x => conj (w x)) ⊤ volume = eLpNorm w ⊤ volume := fun hw =>
    eLpNorm_congr_norm_ae (hc hw) hw (Eventually.of_forall fun x => RCLike.norm_conj _)
  have e : (fun x => conj (u x) * v x - conj (u' x) * v' x) =
      (fun x => conj (u x - u' x)) • v + (fun x => conj (u' x)) • fun x => v x - v' x := by
    funext x
    simp only [Pi.add_apply, smul_eq_mul, Pi.mul_apply, map_sub]
    ring
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 
      (hc (w := fun x => u x - u' x) (hu.sub hu'))).trans_eq ?_
    rw [hcn (w := fun x => u x - u' x) (hu.sub hu')]
  · refine (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 (hc hu')).trans_eq ?_
    rw [hcn hu']

/-- The pointwise bound for the difference of the two sides of Ampère's law. -/
private theorem norm_ampere_sub_le (j : Fin 2) (q q' : Fin 2 → ℂ) (g g' : ℝ) :
    ‖(-(∑ k, eps j k * (q k).im) + (q j).re + g) -
        (-(∑ k, eps j k * (q' k).im) + (q' j).re + g')‖ ≤
      (∑ k, ‖q k - q' k‖) + (∑ k, ‖q k - q' k‖) + ‖g - g'‖ := by
  have e : (-(∑ k, eps j k * (q k).im) + (q j).re + g) -
      (-(∑ k, eps j k * (q' k).im) + (q' j).re + g') =
      -(∑ k, eps j k * (q k - q' k).im) + (q j - q' j).re + (g - g') := by
    simp only [Complex.sub_im, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Complex.abs_im_le_norm _)
    fin_cases j <;> fin_cases k <;> simp [eps]
  · exact (Complex.abs_re_le_norm _).trans
      (Finset.single_le_sum (f := fun k => ‖q k - q' k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j))

/-- The difference of the electric fields at `s = 0` at a fixed time. -/
private theorem eLpNorm_elec_sub_le {lam T S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X') {t : ℝ} (ht : t ∈ Ioo 0 T)
    (j : Fin 2) :
    eLpNorm (fun x => A.elec t 0 j x - A'.elec t 0 j x) 2 volume ≤
      4 * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) *
          eLpNorm (fun x => dslice φ t 0 x - dslice φ' t 0 x) ⊤ volume +
        2 * (eLpNorm (dslice φ' t 0) ⊤ volume * distE (X t 0) (X' t 0)) +
        distE (X t 0) (X' t 0) := by
  have ht' := Ioo_subset_Icc_self ht
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  set Y := X t 0 with hY
  set Y' := X' t 0 with hY'
  have hYφ : Y.φ = dslice φ t 0 := h.slice_φ t ht' 0 h0S
  have hY'φ : Y'.φ = dslice φ' t 0 := h'.slice_φ t ht' 0 h0S
  have hm : ∀ {Z : FEConfig} {ψ : DSpace → ℂ}, ContDiffOn ℝ ∞ ψ (dboxClosed T S) →
      Z.φ = dslice ψ t 0 → AEStronglyMeasurable Z.φ volume := by
    intro Z ψ hψ hZ
    rw [hZ]
    exact (hψ.continuousOn.comp_continuous
      (by fun_prop : Continuous fun x : Plane => ((0, (t, x)) : DSpace))
      fun x => ⟨h0S, ht', mem_univ x⟩).aestronglyMeasurable
  have mφ := hm h.smooth_φ hYφ
  have mφ' := hm h'.smooth_φ hY'φ
  have mD : ∀ (Z : FEConfig) k, AEStronglyMeasurable (Z.Dφ k) volume := by
    intro Z k
    have h1 := (Z.weak_Dφ k).1.aestronglyMeasurable
    have h3 := (Z.weak_Dφ k).2.2.1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h1 h3
    refine (h3.sub (h1.const_mul Complex.I)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have mG : ∀ (Z : FEConfig) k, AEStronglyMeasurable (Z.dG k) volume := by
    intro Z k
    have h1 : LocallyIntegrableOn (Z.dG k) univ volume := (Z.weak_dG k).2.1
    simpa only [Measure.restrict_univ] using h1.aestronglyMeasurable
  set q : Fin 2 → Plane → ℂ := fun k x => conj (Y.φ x) * Y.Dφ k x with hq
  set q' : Fin 2 → Plane → ℂ := fun k x => conj (Y'.φ x) * Y'.Dφ k x with hq'
  have mq : ∀ k, AEStronglyMeasurable (fun x => q k x - q' k x) volume := fun k =>
    ((Complex.continuous_conj.comp_aestronglyMeasurable mφ).mul (mD Y k)).sub
      ((Complex.continuous_conj.comp_aestronglyMeasurable mφ').mul (mD Y' k))
  set P : Plane → ℝ := fun x => ∑ k, ‖q k x - q' k x‖ with hP
  have mP : AEStronglyMeasurable P volume := by
    have e : P = ∑ k, fun x => ‖q k x - q' k x‖ := by
      funext x
      simp [hP]
    rw [e]
    exact Finset.aestronglyMeasurable_sum _ fun k _ => (mq k).norm
  set g : Plane → ℝ := fun x => Y.dG j x - Y'.dG j x with hg
  have mg : AEStronglyMeasurable g volume := (mG Y j).sub (mG Y' j)
  have hdiff : (fun x => A.elec t 0 j x - A'.elec t 0 j x) =ᵐ[volume] fun x =>
      (-(∑ k, eps j k * (q k x).im) + (q j x).re + Y.dG j x) -
        (-(∑ k, eps j k * (q' k x).im) + (q' j x).re + Y'.dG j x) := by
    filter_upwards [h.elec_zero_ae hS ht j, h'.elec_zero_ae hS ht j] with x e1 e2
    rw [e1, e2]
  have hmeas : AEStronglyMeasurable (fun x => A.elec t 0 j x - A'.elec t 0 j x) volume := by
    have hT : 0 < T := ht.1.trans ht.2
    exact ((hinf_elecSlice_elec h hT hS h0S ht j).sub
      (hinf_elecSlice_elec h' hT hS h0S ht j)).aestronglyMeasurable
  have h1 : eLpNorm (fun x => A.elec t 0 j x - A'.elec t 0 j x) 2 volume ≤
      eLpNorm (P + P + fun x => ‖g x‖) 2 volume := by
    refine eLpNorm_mono_ae_real hmeas ?_
    filter_upwards [hdiff] with x hx
    rw [hx]
    exact norm_ampere_sub_le j (fun k => q k x) (fun k => q' k x) _ _
  set δ := eLpNorm (fun x => dslice φ t 0 x - dslice φ' t 0 x) ⊤ volume with hδ
  set M := eLpNorm (dslice φ' t 0) ⊤ volume with hM
  set c := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hc
  set d := distE Y Y' with hd
  have hDb : ∀ k, eLpNorm (Y.Dφ k) 2 volume ≤ c := by
    intro k
    obtain ⟨-, -, hD, -, -⟩ := MemE.bounds le_rfl hlam hS (h.mem t ht')
    exact hD k
  have hdD : ∑ k, eLpNorm (fun x => Y.Dφ k x - Y'.Dφ k x) 2 volume ≤ d := by
    rw [hd, distE]
    exact le_self_add.trans (le_self_add.trans le_self_add)
  have hdG : eLpNorm g 2 volume ≤ d := by
    have h2 : eLpNorm g 2 volume ≤ distG Y Y' := by
      rw [distG]
      exact (Finset.single_le_sum
        (f := fun k => eLpNorm (fun x => Y.dG k x - Y'.dG k x) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self
    refine h2.trans ?_
    rw [hd, distE]
    exact le_add_self.trans (le_self_add.trans le_self_add)
  have hPb : eLpNorm P 2 volume ≤ 2 * c * δ + M * d := by
    have e : P = ∑ k, fun x => ‖q k x - q' k x‖ := by
      funext x
      simp [hP]
    have hk : ∀ k, eLpNorm (fun x => ‖q k x - q' k x‖) 2 volume ≤
        δ * c + M * eLpNorm (fun x => Y.Dφ k x - Y'.Dφ k x) 2 volume := by
      intro k
      rw [eLpNorm_norm _ (mq k)]
      refine (eLpNorm_conj_mul_sub_le mφ mφ').trans ?_
      rw [hYφ, hY'φ]
      exact add_le_add (mul_le_mul' le_rfl (hDb k)) le_rfl
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    refine add_le_add (le_of_eq ?_) (mul_le_mul' le_rfl hdD)
    push_cast
    ring
  refine h1.trans ?_
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [eLpNorm_norm _ mg]
  refine (add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add hPb hPb)) hdG).trans_eq ?_
  ring
where
  hinf_elecSlice_elec {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}
      (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) {s t : ℝ} (hs : s ∈ Icc 0 S)
      (ht : t ∈ Ioo 0 T) (j : Fin 2) : Continuous fun x => A.elec t s j x := by
    have e : (fun x => A.elec t s j x) = fun x => elecBox T S A j (s, (t, x)) :=
      funext fun x => h.elec_eq hs ht j x
    rw [e]
    exact (hinf_elecSlice h hT hS j hs ht).1.continuous

end ElecAux

open ElecAux in
/-- **Section 11.** The electric fields at `s = 0` of smooth solutions in caloric-temporal gauge
whose data converge are a Cauchy sequence in `L²_t L²_x`. -/
theorem ct_elec_cauchy {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) (j : Fin 2) :
    Tendsto (fun p : ℕ × ℕ => ∫⁻ t in Ioo 0 T,
      eLpNorm (fun x => (A p.1).elec t 0 j x - (A p.2).elec t 0 j x) 2 volume ^ 2)
      atTop (𝓝 0) := by
  set c : ℝ≥0∞ := 4 * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hc
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  obtain ⟨B, hB⟩ := ct_scalar_bound hlam hT hS h
  set σ : ℕ × ℕ → ℝ≥0∞ := fun p => ⨆ t ∈ Icc 0 T, distE (X p.1 t 0) (X p.2 t 0) with hσ
  set I : ℕ × ℕ → ℝ≥0∞ := fun p => ∫⁻ t in Ioo 0 T,
    eLpNorm (fun x => dslice (φ p.1) t 0 x - dslice (φ p.2) t 0 x) ⊤ volume ^ 2 with hI
  have hσ0 : Tendsto σ atTop (𝓝 0) := ct_energy_cauchy hlam hT hS h
  have hI0 : Tendsto I atTop (𝓝 0) := ct_scalar_cauchy hlam hT hS h
  have h3 : ∀ a b d : ℝ≥0∞, (a + b + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 2 * d ^ 2 := by
    intro a b d
    have h2 : ∀ p q : ℝ≥0∞, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
      intro p q
      have := ENNReal.rpow_add_le_mul_rpow_add_rpow p q (p := 2) one_le_two
      norm_num at this
      exact this
    refine (h2 (a + b) d).trans ?_
    refine (mul_le_mul_right (add_le_add (h2 a b) le_rfl) 2).trans_eq ?_
    ring
  set F : ℕ × ℕ → ℝ≥0∞ := fun p =>
    4 * c ^ 2 * I p + 16 * σ p ^ 2 * B + 2 * σ p ^ 2 * ENNReal.ofReal T with hF
  have hle : ∀ p : ℕ × ℕ, ∫⁻ t in Ioo 0 T,
      eLpNorm (fun x => (A p.1).elec t 0 j x - (A p.2).elec t 0 j x) 2 volume ^ 2 ≤ F p := by
    intro p
    have h1 := (h.sol p.1).dp
    have h2 := (h.sol p.2).dp
    set δ : ℝ → ℝ≥0∞ := fun t =>
      eLpNorm (fun x => dslice (φ p.1) t 0 x - dslice (φ p.2) t 0 x) ⊤ volume with hδ
    set M : ℝ → ℝ≥0∞ := fun t => eLpNorm (dslice (φ p.2) t 0) ⊤ volume with hM
    have mδ : AEMeasurable δ (volume.restrict (Ioo 0 T)) :=
      aemeasurable_top hS h1.smooth_φ h2.smooth_φ
    have mM : AEMeasurable M (volume.restrict (Ioo 0 T)) := by
      have := aemeasurable_top (φ' := fun _ => 0) hS h2.smooth_φ contDiffOn_const
      refine this.congr (Eventually.of_forall fun t => ?_)
      exact congrArg (fun f => eLpNorm f ⊤ volume) (funext fun x => sub_zero _)
    have hpt : ∀ t ∈ Ioo 0 T,
        eLpNorm (fun x => (A p.1).elec t 0 j x - (A p.2).elec t 0 j x) 2 volume ^ 2 ≤
          4 * c ^ 2 * δ t ^ 2 + 16 * σ p ^ 2 * M t ^ 2 + 2 * σ p ^ 2 := by
      intro t ht
      have hd : distE (X p.1 t 0) (X p.2 t 0) ≤ σ p :=
        le_iSup₂ (f := fun t _ => distE (X p.1 t 0) (X p.2 t 0)) t (Ioo_subset_Icc_self ht)
      have key := eLpNorm_elec_sub_le hlam hS h1 h2 ht j
      have key' : eLpNorm (fun x => (A p.1).elec t 0 j x - (A p.2).elec t 0 j x) 2 volume ≤
          c * δ t + 2 * (M t * σ p) + σ p :=
        key.trans (add_le_add (add_le_add le_rfl
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl hd))) hd)
      refine (pow_le_pow_left' key' 2).trans ((h3 _ _ _).trans_eq ?_)
      ring
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)).trans ?_
    have m1 : AEMeasurable (fun t => 4 * c ^ 2 * δ t ^ 2) (volume.restrict (Ioo 0 T)) :=
      (mδ.pow_const 2).const_mul _
    have m2 : AEMeasurable (fun t => 16 * σ p ^ 2 * M t ^ 2) (volume.restrict (Ioo 0 T)) :=
      (mM.pow_const 2).const_mul _
    rw [lintegral_add_right _ measurable_const, lintegral_add_left' m1,
      lintegral_const_mul'' _ (mδ.pow_const 2), lintegral_const_mul'' _ (mM.pow_const 2),
      setLIntegral_const, Real.volume_Ioo, sub_zero]
    exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (hB p.2))) le_rfl
  have hF0 : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun p => σ p ^ 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.pow (n := 2) hσ0
    have t1 : Tendsto (fun p => 4 * c ^ 2 * I p) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := 4 * c ^ 2) hI0
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top hctop)))
      rwa [mul_zero] at this
    have t2 : Tendsto (fun p => 16 * σ p ^ 2 * B) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := (B : ℝ≥0∞))
        (ENNReal.Tendsto.const_mul (a := 16) hsq (Or.inr ENNReal.ofNat_ne_top))
        (Or.inr ENNReal.coe_ne_top)
      rwa [mul_zero, zero_mul] at this
    have t3 : Tendsto (fun p => 2 * σ p ^ 2 * ENNReal.ofReal T) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal T)
        (ENNReal.Tendsto.const_mul (a := 2) hsq (Or.inr ENNReal.ofNat_ne_top))
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero, zero_mul] at this
    simpa only [hF, add_zero] using (t1.add t2).add t3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF0 (fun _ => zero_le) hle

end Magnetic
