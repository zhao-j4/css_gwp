module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Envelopes
import css_gwp.Conclusion.Weak
import css_gwp.Conclusion.Scalar.Heat
import css_gwp.Conclusion.Scalar.Fixed
import css_gwp.Energy.Global
import css_gwp.Energy.Control.Pointwise
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Section 11: the scalar field in `L²_t L^∞_x`

For smooth solutions in caloric-temporal gauge whose data converge in `𝔈`, the scalar fields are
bounded and Cauchy in `L²_t L^∞_x`. The small heat-times are controlled by the covariant Strichartz
bounds (`css_gwp.Conclusion.Scalar.Heat`), a fixed positive heat-time by the weak distance
(`css_gwp.Conclusion.Scalar.Fixed`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- The global covariant bounds along the sequence, with uniform constants. -/
private theorem scalar_uniform {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) :
    ∃ (K C₁ B : ℝ≥0) (c : ℕ → ℝ → ℝ≥0∞),
      (∀ n, IsPathEnvelope K lam S (X n 0 0) ((A n).slice 0) (dslice (φ n) 0) (c n)) ∧
      (∀ n, ∫⁻ t in Ioo 0 T, cSharp S (X n) (φ n) t 0 ≤ B) ∧
      ∀ n, ∀ s ∈ Ioc 0 S, ∑ m ∈ Finset.range 2,
        hessMixed (Ioo 0 T) 4 4 (1 / 8 - 1 / 2) m (A n) (φ n) s ≤ C₁ * c n s := by
  obtain ⟨K, c, henv, -, -⟩ := ct_envelopes hlam hT hS h
  obtain ⟨C₀, C, hC⟩ := global_covariant_bounds hlam K hS
  obtain ⟨κ, -, hκ⟩ := hC Γ
  have hpq : IsAdmissible 4 4 := by
    refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
    rw [ENNReal.div_add_div_same, show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  refine ⟨K, C 1 4 4 * (Real.exp (κ * T)).toNNReal, (κ * (1 + T)).toNNReal, c, henv,
    fun n => ?_, fun n s hs => ?_⟩
  · obtain ⟨h1, -, -⟩ := hκ T (A n) (φ n) (X n) (c n) hT (h.sol n).dp (h.gauss n) (henv n)
    exact h1 0 (left_mem_Icc.2 hS.le) T (right_mem_Icc.2 hT.le)
  · obtain ⟨-, -, h3⟩ := hκ T (A n) (φ n) (X n) (c n) hT (h.sol n).dp (h.gauss n) (henv n)
    have h4 := h3 1 4 4 hpq s hs
    have he : ((4 : ℝ≥0∞)⁻¹).toReal / 2 - 1 / 2 = (1 / 8 - 1 / 2 : ℝ) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    rw [he] at h4
    refine h4.trans_eq ?_
    rw [ENNReal.coe_mul, mul_right_comm]
    rfl

public section

/-- The scalar fields are bounded in `L²_t L^∞_x`. -/
theorem ct_scalar_bound {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ t in Ioo 0 T, eLpNorm (dslice (φ n) t 0) ⊤ volume ^ 2 ≤ C := by
  obtain ⟨-, -, B, -, -, hB, -⟩ := scalar_uniform hlam hT hS h
  refine ⟨B, fun n => (lintegral_mono fun t => ?_).trans (hB n)⟩
  unfold cSharp
  exact le_add_self.trans le_self_add

/-- The scalar fields are Cauchy in `L²_t L^∞_x`. -/
theorem ct_scalar_cauchy {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) :
    Tendsto (fun p : ℕ × ℕ => ∫⁻ t in Ioo 0 T,
      eLpNorm (fun x => dslice (φ p.1) t 0 x - dslice (φ p.2) t 0 x) ⊤ volume ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨K, C₁, -, c, henv, -, hstr⟩ := scalar_uniform hlam hT hS h
  obtain ⟨Ct, w, hw, htail⟩ := scalar_heat_tail (lam := lam) hS K C₁
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- the small heat-times
  set Q : ℝ≥0∞ := 8 * (Ct : ℝ≥0∞) ^ 2 * ENNReal.ofReal T ^ (1 / 2 : ℝ) with hQ
  have hQt : Q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hW : Tendsto (fun r : ℝ => ∫⁻ s in Ioo 0 r, w s) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (volume.restrict (Ioo 0 (S / 2))) (Ioo 0 r)) (𝓝[>] 0)
        (𝓝 0) := by
      have h2 : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
        have := (ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 0))).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun _ => zero_le) fun r => ?_
      refine (Measure.restrict_apply_le _ _).trans_eq ?_
      rw [Real.volume_Ioo, sub_zero]
    have h3 := tendsto_setLIntegral_zero (μ := volume.restrict (Ioo 0 (S / 2))) (f := w) hw h1
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hS)] with r hr
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_right hr.2.le)]
  have hW2 : Tendsto (fun r : ℝ => Q * (∫⁻ s in Ioo 0 r, w s) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) hW) (Or.inr hQt)
    simpa using this
  obtain ⟨r, hrQ, hr⟩ := ((hW2.eventually_le_const hε2).and
    (Ioo_mem_nhdsGT (half_pos hS))).exists
  have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans (half_lt_self hS)⟩
  -- the fixed heat-time
  obtain ⟨L, hL⟩ := scalar_slice_bounds hlam hS hrS
  obtain ⟨Cd, hCd⟩ := scalar_slice_diff hlam hS hrS
  set L' : ℝ := 2 * (L * (1 + T)) + 1 with hL'
  have hL'0 : 0 < L' := by
    have : (0 : ℝ) ≤ L * (1 + T) := mul_nonneg L.coe_nonneg (by linarith)
    linarith
  set β : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (2 * L' * ρ) with hβ
  have hβ0 : Tendsto β (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => 2 * L' * ρ) (𝓝 0) (𝓝 (2 * L' * 0)) :=
      tendsto_id.const_mul _
    rw [mul_zero] at h1
    have := (ENNReal.tendsto_ofReal h1).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [ENNReal.ofReal_zero] using this
  have hβ2 : Tendsto (fun ρ => 2 * ENNReal.ofReal T * (2 * β ρ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := 2) hβ0 (Or.inr ENNReal.ofNat_ne_top)
    rw [mul_zero] at h1
    have := ENNReal.Tendsto.const_mul (a := 2 * ENNReal.ofReal T)
      (ENNReal.Tendsto.pow (n := 2) h1) (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        ENNReal.ofReal_ne_top))
    simpa using this
  obtain ⟨ρ, hρε, hρ⟩ := ((hβ2.eventually_le_const hε2).and self_mem_nhdsWithin).exists
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hβpos : 0 < β ρ := ENNReal.ofReal_pos.2 (mul_pos (mul_pos two_pos hL'0) hρ0)
  set D : ℕ × ℕ → ℝ≥0∞ := fun p => ⨆ t ∈ Icc 0 T, distPathE0 2 1 S (X p.1 t 0) (X p.2 t 0)
    ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t) (dslice (φ p.2) t) with hD
  have hD0 : Tendsto D atTop (𝓝 0) :=
    ct_weak_cauchy hlam hT hS le_rfl one_le_two le_rfl h
  have hD1 : Tendsto (fun p => ENNReal.ofReal (1 + 1 / ρ) * (Cd * D p)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 1 / ρ))
      (ENNReal.Tendsto.const_mul (a := (Cd : ℝ≥0∞)) hD0 (Or.inr ENNReal.coe_ne_top))
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  filter_upwards [hD1.eventually_le_const hβpos] with p hp
  obtain ⟨n, m⟩ := p
  set a : ℝ≥0∞ := 2 * β ρ with ha
  obtain ⟨In, hIn, hInL, hInp⟩ := htail T (A n) (φ n) (X n) (c n) hT (h.sol n).dp
    (h.sol n).gauge.caloric (henv n) (hstr n) r ⟨hr.1, hr.2.le⟩
  obtain ⟨Im, hIm, hImL, hImp⟩ := htail T (A m) (φ m) (X m) (c m) hT (h.sol m).dp
    (h.sol m).gauge.caloric (henv m) (hstr m) r ⟨hr.1, hr.2.le⟩
  have hpt : ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => dslice (φ n) t 0 x - dslice (φ m) t 0 x) ⊤ volume ^ 2 ≤
        2 * a ^ 2 + (4 * (Ct : ℝ≥0∞) ^ 2 * In t ^ 2 + 4 * (Ct : ℝ≥0∞) ^ 2 * Im t ^ 2) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
    have hc : Continuous fun x => dslice (φ n) t 0 x - dslice (φ m) t 0 x :=
      ((h.sol n).dp.contDiff_dslice h0S ht').continuous.sub
        ((h.sol m).dp.contDiff_dslice h0S ht').continuous
    obtain ⟨hdn, hbn⟩ := hL T (A n) (φ n) (X n) hT (h.sol n).dp (h.sol n).gauge
      (h.sol n).coulomb t ht'
    obtain ⟨hdm, hbm⟩ := hL T (A m) (φ m) (X m) hT (h.sol m).dp (h.sol m).gauge
      (h.sol m).coulomb t ht'
    set f : Plane → ℂ := fun x => dslice (φ n) t r x - dslice (φ m) t r x with hf
    have hfd : Differentiable ℝ f := hdn.sub hdm
    have hfb : ∀ x j, ‖fderiv ℝ f x (e j)‖ ≤ L' := by
      intro x j
      have h1 : fderiv ℝ f x = fderiv ℝ (dslice (φ n) t r) x - fderiv ℝ (dslice (φ m) t r) x :=
        fderiv_sub (hdn x) (hdm x)
      rw [h1, sub_apply]
      refine (norm_sub_le _ _).trans ((add_le_add (hbn x j) (hbm x j)).trans ?_)
      rw [hL', two_mul]
      exact le_add_of_nonneg_right zero_le_one
    have hfr : ∀ x, ‖f x‖ₑ ≤ a := by
      intro x
      refine (scalar_lipschitz_sup f hfd hL'0.le hfb hρ0 x).trans ?_
      rw [ha, two_mul (β ρ)]
      refine add_le_add (le_trans (mul_le_mul' le_rfl ?_) hp) le_rfl
      refine (hCd T (A n) (A m) (φ n) (φ m) (X n) (X m) hT (h.sol n).dp (h.sol m).dp
        (h.sol n).gauge (h.sol m).gauge t ht').trans (mul_le_mul' le_rfl ?_)
      exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => distPathE0 2 1 S (X n t 0) (X m t 0)
        ((A n).slice t) ((A m).slice t) (dslice (φ n) t) (dslice (φ m) t)) t ht'
    have hx : ∀ x : Plane, ‖dslice (φ n) t 0 x - dslice (φ m) t 0 x‖ₑ ≤
        a + (Ct * In t + Ct * Im t) := by
      intro x
      obtain ⟨mn, hmn, hdn', hcn, hin⟩ := hInp t ht x
      obtain ⟨mm, hmm, hdm', hcm, him⟩ := hImp t ht x
      choose! fn hfn using hdn'
      choose! fm hfm using hdm'
      have hftc := control_ftc (f := fun s => φ n (s, (t, x)) - φ m (s, (t, x)))
        (f' := fun s => fn s - fm s) (a := fun _ => 0) (m := fun s => mn s + mm s) hr.1.le
        (hcn.sub hcm) (hmn.add hmm) (fun s hs => (hfn s hs).1.sub (hfm s hs).1)
        (fun s hs => by
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
          exact (norm_sub_le _ _).trans (add_le_add (hfn s hs).2 (hfm s hs).2))
      have hnn : ∀ s ∈ Ioo 0 r, 0 ≤ mn s := fun s hs => (norm_nonneg _).trans (hfn s hs).2
      have hnm : ∀ s ∈ Ioo 0 r, 0 ≤ mm s := fun s hs => (norm_nonneg _).trans (hfm s hs).2
      have hint : ENNReal.ofReal (∫ s in (0 : ℝ)..r, (mn s + mm s)) ≤
          Ct * In t + Ct * Im t := by
        have hi : IntegrableOn (fun s => mn s + mm s) (Ioo 0 r) :=
          ((hmn.add hmm).integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
        rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hi
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
              add_nonneg (hnn s hs) (hnm s hs))]
        refine le_trans (lintegral_mono fun s => ENNReal.ofReal_add_le) ?_
        rw [lintegral_add_left hmn.measurable.ennreal_ofReal]
        exact add_le_add hin him
      have h1 : ‖dslice (φ n) t 0 x - dslice (φ m) t 0 x‖ₑ ≤
          ‖f x‖ₑ + ENNReal.ofReal (∫ s in (0 : ℝ)..r, (mn s + mm s)) := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hftc).trans ENNReal.ofReal_add_le
      exact h1.trans (add_le_add (hfr x) hint)
    have h1 : eLpNorm (fun x => dslice (φ n) t 0 x - dslice (φ m) t 0 x) ⊤ volume ≤
        a + (Ct * In t + Ct * Im t) := by
      rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hx)
    have hsq : ∀ u v : ℝ≥0∞, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
      intro u v
      have h4 := ENNReal.rpow_add_le_mul_rpow_add_rpow u v (p := 2) (by norm_num)
      norm_num [ENNReal.rpow_two] at h4
      exact h4.trans_eq (mul_add _ _ _)
    refine (pow_le_pow_left₀ zero_le h1 2).trans ((hsq _ _).trans (add_le_add le_rfl ?_))
    refine (mul_le_mul' le_rfl (hsq _ _)).trans_eq ?_
    ring
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  have hvol : volume (Ioo (0 : ℝ) T) = ENNReal.ofReal T := by rw [Real.volume_Ioo, sub_zero]
  rw [lintegral_add_left measurable_const,
    lintegral_add_left ((hIn.pow_const 2).const_mul _), lintegral_const_mul _ (hIn.pow_const 2),
    lintegral_const_mul _ (hIm.pow_const 2), setLIntegral_const, hvol]
  rw [← ENNReal.add_halves ε]
  refine add_le_add (le_trans (le_of_eq (by ring)) hρε) ?_
  refine (add_le_add (mul_le_mul' le_rfl hInL) (mul_le_mul' le_rfl hImL)).trans
    (le_trans (le_of_eq ?_) hrQ)
  rw [hQ]
  ring

end

end Magnetic
