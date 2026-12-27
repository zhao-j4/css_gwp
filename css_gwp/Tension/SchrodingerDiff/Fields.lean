module

public import css_gwp.Tension.SchrodingerDiff.Words
public import css_gwp.Tension.MagneticField
public import css_gwp.Tension.HeatTools
public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Magnetic.HeatPropagator
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Heat.Smoothing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 6: bounds for one caloric extension used in the Schrödinger difference estimate

Bounds for `𝐃^{(k)}φ` in `L^∞` and `L²`, for `‖φ(s)‖_∞`, and `L²_{ds/s} L^∞_x` bounds for the
derivatives of solutions of the linear heat equation from the time `s₀/2`. The constants depend on
`S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

private theorem flow_on {lam S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) : IsCaloricFlow S X A φ := by
  obtain ⟨T, hT, hf⟩ := h.flow
  exact hf.mono hT.le

/-- The bounds for the covariant derivatives of `φ` of orders `1, …, n`: in `L^∞_x`, both in
`L²_{ds/s}` and uniformly in `s`, and in `L²_x`. -/
theorem exists_scalar_jet_bounds (lam S : ℝ) (hlam : 0 < lam) (hS : 0 < S) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ), IsSmoothExt lam S X A φ →
      scaleNorm (Ioo 0 S) 2 (fun s => ∑ k ∈ Finset.range n, parNorm A 0 (k + 1) ⊤ φ s) ≤ C ∧
      (∀ s ∈ Ioo 0 S, ∑ k ∈ Finset.range n, parNorm A 0 (k + 1) ⊤ φ s ≤ C) ∧
      (∀ k < n, ∀ s ∈ Ioo 0 S,
        parNorm A 0 (k + 1) 2 φ s ≤ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * C) := by
  set D : ℝ≥0 := Real.toNNReal (2 * S ^ (-(1 / 2) : ℝ)) with hD
  have hsm : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ),
      IsSmoothExt lam S X A φ → scaleNorm (Ioo 0 S) 2 (parNorm A 0 (k + 1) ⊤ φ) ≤ C * D := by
    intro k
    have h0 : -((⊤ : ℝ≥0∞)⁻¹).toReal = 0 := by simp
    cases k with
    | zero =>
      obtain ⟨C, hC⟩ := covD_strichartz (p := ⊤) ENNReal.ofNat_lt_top
      refine ⟨C, fun X A φ h => ?_⟩
      obtain ⟨-, -, hF, hDφ, -⟩ := h.basic hlam
      have := hC S X A φ hS (flow_on h) hF
      rw [h0] at this
      exact this.trans (mul_le_mul' le_rfl hDφ)
    | succ k =>
      obtain ⟨C, hC⟩ := covD_smoothing k
      refine ⟨C, fun X A φ h => ?_⟩
      obtain ⟨-, -, hF, hDφ, -⟩ := h.basic hlam
      have := hC S X A φ ⊤ hS (flow_on h) hF le_top
      rw [h0] at this
      exact (le_add_self.trans this).trans (mul_le_mul' le_rfl hDφ)
  choose C1 hC1 using hsm
  choose C2 hC2 using IsSmoothExt.parNorm_scalar_le
  set K1 : ℝ≥0 := ∑ k ∈ Finset.range n, C1 k * D with hK1
  set K2 : ℝ≥0 := ∑ k ∈ Finset.range n, C2 k * D with hK2
  refine ⟨K1 + K2, fun X A φ h => ?_⟩
  have hflow := flow_on h
  have hDφ : ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ D := (h.basic hlam).2.2.2.1
  have hC2' : ∀ k < n, ∀ p : ℝ≥0∞, 2 ≤ p → ∀ s ∈ Ioo 0 S,
      parNorm A (-(p⁻¹).toReal) (k + 1) p φ s ≤ (C2 k * D : ℝ≥0) := by
    intro k _ p hp s hs
    refine (hC2 k lam S X A φ p s hlam h hp ⟨hs.1, hs.2.le⟩).trans ?_
    rw [ENNReal.coe_mul]
    exact mul_le_mul' le_rfl hDφ
  refine ⟨?_, fun s hs => ?_, fun k hk s hs => ?_⟩
  · refine (scaleNorm_sum_le one_le_two _ _).trans ?_
    have : ∑ k ∈ Finset.range n, scaleNorm (Ioo 0 S) 2 (parNorm A 0 (k + 1) ⊤ φ) ≤ K1 := by
      rw [hK1, ENNReal.ofNNReal_finsetSum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ENNReal.coe_mul]
      exact hC1 k X A φ h
    exact this.trans (ENNReal.coe_le_coe.2 le_self_add)
  · have : ∑ k ∈ Finset.range n, parNorm A 0 (k + 1) ⊤ φ s ≤ K2 := by
      rw [hK2, ENNReal.ofNNReal_finsetSum]
      refine Finset.sum_le_sum fun k hk => ?_
      have h1 := hC2' k (Finset.mem_range.1 hk) ⊤ le_top s hs
      simpa using h1
    exact this.trans (ENNReal.coe_le_coe.2 le_add_self)
  · rw [parNorm_zero_eq_rpow_mul hs.1]
    refine mul_le_mul' le_rfl ?_
    have h1 := hC2' k hk 2 le_rfl s hs
    have h2 : -((2 : ℝ≥0∞)⁻¹).toReal = -(1 / 2) := by simp
    rw [h2] at h1
    refine h1.trans (ENNReal.coe_le_coe.2 (le_add_left ?_))
    exact Finset.single_le_sum (f := fun k => C2 k * D) (fun _ _ => zero_le)
      (Finset.mem_range.2 hk)

/-- For `s₀ < S / 1000` the logarithm `log(S/s₀)` is at least one. -/
theorem one_le_log_div {S s₀ : ℝ} (hs₀ : 0 < s₀) (h : s₀ < S / 1000) : 1 ≤ Real.log (S / s₀) := by
  have h1 : (1000 : ℝ) ≤ S / s₀ := by
    rw [le_div_iff₀ hs₀]
    linarith
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (by norm_num) h1)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h1

/-- `‖φ(s)‖_∞ ≤ C (1 + log^{1/2}(S/s))`. -/
theorem exists_scalar_top_bound (lam S : ℝ) (hlam : 0 < lam) (hS : 0 < S) :
    ∃ C : ℝ≥0, ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ), IsSmoothExt lam S X A φ →
      ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≤
        C * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := scalar_Linfty hlam
  refine ⟨C * Real.toNNReal (S ^ (-(1 / 2) : ℝ)), fun X A φ h s hs => ?_⟩
  refine (hC (1 / 2) S X A φ s le_rfl hS h.mem (flow_on h) hs).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hS.le _), ENNReal.coe_mul, mul_assoc]
  rfl

/-- **The linear heat equation from the time `s₀/2`**: if `Q(τ + s₀/2) = e^{τΔ} u₀`, then
`‖s^{1/2} (s^{1/2}∇)^{(n)} Q‖_{L²_{ds/s} L^∞_x (s₀, S)} ≤ C ‖u₀‖₂`. -/
theorem exists_scaleNorm_heat_top_le (n : ℕ) : ∃ C : ℝ≥0, ∀ (S s₀ : ℝ) (Q : HPlane → ℂ)
    (u₀ : Plane → ℂ), 0 < s₀ → s₀ < S → ContDiffOn ℝ ∞ Q (slab S) → MemLp u₀ 2 volume →
    (∀ τ ∈ Ioo 0 (S - s₀ / 2), (fun x : Plane => Q (τ + s₀ / 2, x)) = heat τ u₀) →
    scaleNorm (Ioo s₀ S) 2 (parNorm 0 (1 / 2) n ⊤ Q) ≤ C * eLpNorm u₀ 2 volume := by
  obtain ⟨CH, hCH⟩ := heat_strichartz n (p := ⊤) le_top (by simp)
  set c : ℝ≥0 := Real.toNNReal (2 ^ (((n : ℝ) + 1) / 2)) with hc
  refine ⟨c * CH, fun S s₀ Q u₀ hs₀ hsS hQ hu₀ hrep => ?_⟩
  set h : ℝ := s₀ / 2 with hh
  have hh0 : 0 < h := by positivity
  set v : HPlane → ℂ := fun z => Q (z.1 + h, z.2) with hv
  have hvs : ContDiffOn ℝ ∞ v (slab (S - h)) := by
    refine hQ.comp (f := fun z : HPlane => ((z.1 + h, z.2) : HPlane)) (by fun_prop) fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_slab.1 hz
    exact mem_slab.2 ⟨by linarith, by linarith⟩
  have h0v : ContDiffOn ℝ ∞ (0 : HConn) (slab (S - h)) := contDiffOn_const
  have h0Q : ContDiffOn ℝ ∞ (0 : HConn) (slab S) := contDiffOn_const
  set F : ℝ → ℝ≥0∞ := parNorm 0 (1 / 2) n ⊤ v with hF
  set g : ℝ → ℝ≥0∞ := parNorm 0 (1 / 2) n ⊤ Q with hg
  have hFm : AEMeasurable F (volume.restrict (Ioo 0 (S - h))) := aemeasurable_parNorm h0v hvs _ _ _
  have hgm : AEMeasurable g (volume.restrict (Ioo s₀ S)) :=
    (aemeasurable_parNorm h0Q hQ _ _ _).mono_set (Ioo_subset_Ioo hs₀.le le_rfl)
  -- the bound for `F`
  have hFb : scaleNorm (Ioo 0 (S - h)) 2 F ≤ CH * eLpNorm u₀ 2 volume := by
    refine (scaleNorm_mono measurableSet_Ioo hFm fun τ hτ => le_of_eq ?_).trans
      ((scaleNorm_mono_set (J := Ioi 0) (fun τ (hτ : τ ∈ Ioo 0 (S - h)) => hτ.1) _ _).trans
        (hCH u₀ hu₀))
    have he : 1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + (n : ℝ) / 2 = 1 / 2 + (n : ℝ) / 2 := by simp
    rw [hF, he]
    unfold parNorm gradNorm
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun J _ => ?_)
    have hτ' : (fun x : Plane => v (τ, x)) = heat τ u₀ := hrep τ hτ
    have hslice : sliceA (0 : HConn) τ = 0 := by
      funext x
      ext w
      simp [sliceA_apply]
    rw [← hτ', ← iterCovD_zero]
    congr 1
    funext x
    rw [iterCovD_slice h0v hvs ⟨hτ.1, hτ.2⟩, hslice]
  -- change of variables
  have hpt : ∀ s ∈ Ioo s₀ S, g s ≤ c * F (s - h) := by
    intro s hs
    have hs0 : 0 < s := hs₀.trans hs.1
    have hτ0 : 0 < s - h := by
      have := hs.1
      rw [hh]
      linarith
    have hτ : s - h ∈ Ioo 0 (S - h) := ⟨hτ0, by linarith [hs.2]⟩
    have hsum : ∀ J : Fin n → Fin 2,
        (fun x : Plane => iterCovD 0 ex (List.ofFn J) v (s - h, x)) =
          fun x : Plane => iterCovD 0 ex (List.ofFn J) Q (s, x) := by
      intro J
      have hsS' : s ∈ Ioo 0 S := ⟨hs0, hs.2⟩
      have hslice : ∀ t : ℝ, sliceA (0 : HConn) t = 0 := by
        intro t
        funext x
        ext w
        simp [sliceA_apply]
      have hvQ : (fun y : Plane => v (s - h, y)) = fun y => Q (s, y) := by
        funext y
        simp only [hv, sub_add_cancel]
      funext x
      rw [iterCovD_slice h0v hvs hτ, iterCovD_slice h0Q hQ hsS', hslice, hslice, hvQ]
    have hw : s ^ (1 / 2 + (n : ℝ) / 2) ≤
        2 ^ (((n : ℝ) + 1) / 2) * (s - h) ^ (1 / 2 + (n : ℝ) / 2) := by
      have he : 1 / 2 + (n : ℝ) / 2 = ((n : ℝ) + 1) / 2 := by ring
      rw [he, ← Real.mul_rpow zero_le_two hτ0.le]
      refine Real.rpow_le_rpow hs0.le ?_ (by positivity)
      have := hs.1
      rw [hh]
      linarith
    simp only [hg, hF, parNorm]
    rw [← mul_assoc]
    refine mul_le_mul' ?_ (le_of_eq (Finset.sum_congr rfl fun J _ => by rw [hsum J]))
    refine (ENNReal.ofReal_le_ofReal hw).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    rfl
  have hFm' : AEMeasurable (fun s => F (s - h)) (volume.restrict (Ioo s₀ S)) := by
    have hmp : MeasurePreserving (fun s : ℝ => s - h) (volume.restrict (Ioo s₀ S))
        (volume.restrict (Ioo (s₀ - h) (S - h))) := by
      have := (measurePreserving_sub_right volume h).restrict_preimage (s := Ioo (s₀ - h) (S - h))
        measurableSet_Ioo
      rwa [preimage_sub_const_Ioo, sub_add_cancel, sub_add_cancel] at this
    exact (hFm.mono_set (Ioo_subset_Ioo (by rw [hh]; linarith) le_rfl)).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving
  have hshift : scaleNorm (Ioo s₀ S) 2 (fun s => F (s - h)) ≤ scaleNorm (Ioo 0 (S - h)) 2 F := by
    rw [scaleNorm_two_eq hFm', scaleNorm_two_eq hFm]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    set G : ℝ → ℝ≥0∞ := (Ioo 0 (S - h)).indicator fun τ => F τ ^ 2 * ENNReal.ofReal τ⁻¹ with hG
    calc ∫⁻ s in Ioo s₀ S, F (s - h) ^ 2 * ENNReal.ofReal s⁻¹
        ≤ ∫⁻ s in Ioo s₀ S, G (s - h) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          have hτ0 : 0 < s - h := by
            have := hs.1
            rw [hh]
            linarith
          rw [hG, indicator_of_mem (show s - h ∈ Ioo 0 (S - h) from
            ⟨hτ0, by linarith [hs.2]⟩)]
          exact mul_le_mul' le_rfl
            (ENNReal.ofReal_le_ofReal (inv_anti₀ hτ0 (by linarith)))
      _ ≤ ∫⁻ s, G (s - h) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ τ, G τ := lintegral_sub_right_eq_self G h
      _ = ∫⁻ τ in Ioo 0 (S - h), F τ ^ 2 * ENNReal.ofReal τ⁻¹ := by
          rw [hG, lintegral_indicator measurableSet_Ioo]
  refine (scaleNorm_mono measurableSet_Ioo hgm hpt).trans ?_
  refine (scaleNorm_const_mul_le c hFm').trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl (hshift.trans hFb)

/-- The derivatives of `∂_j F₁₂` in `L²_{ds/s} L^∞_x (s₀, S)`: they are bounded by
`C log^{1/2}(S/s₀)`. -/
theorem exists_scaleNorm_dMag_top_le (lam S : ℝ) (hlam : 0 < lam) (hS : 0 < S) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (s₀ : ℝ) (j : Fin 2),
      IsSmoothExt lam S X A φ → 0 < s₀ → s₀ < S / 1000 →
      scaleNorm (Ioo s₀ S) 2 (parNorm 0 (1 / 2) n ⊤ (dMag A j)) ≤
        C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  obtain ⟨CH, hCH⟩ := exists_scaleNorm_heat_top_le n
  obtain ⟨CF, hCF⟩ := core_magField_Lp 0
  obtain ⟨CP, hCP⟩ := exists_scalar_top_bound lam S hlam hS
  set D : ℝ≥0 := Real.toNNReal (2 * S ^ (-(1 / 2) : ℝ)) with hD
  set K : ℝ≥0 := CF * (CP * 3 * D + Real.toNNReal S⁻¹) with hK
  refine ⟨CH * K, fun X A φ s₀ j h hs₀ hsS => ?_⟩
  have hflow := flow_on h
  have hs₀S : s₀ < S := by linarith
  have hr0 : 0 < s₀ / 2 := by positivity
  have hrS : s₀ / 2 ∈ Ioo 0 S := ⟨hr0, by linarith⟩
  set F₀ : Plane → ℂ := fun x => (X.F x : ℂ) with hF₀
  have hF₀m : MemLp F₀ 2 volume := X.memLp_F.ofReal
  set u₀ : Plane → ℂ := iterD e [j] (heat (s₀ / 2) F₀) with hu₀
  have hu₀m : MemLp u₀ 2 volume := Heat.memLp_iterD_heat [j] one_le_two le_rfl hF₀m hr0
  set Fc : HPlane → ℂ := fun w => (magField A w : ℂ) with hFc
  have hFcs : ContDiffOn ℝ ∞ Fc (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField (isOpen_slab S) hflow.ym.smooth)
  have hslice : ∀ t ∈ Ioo 0 S, (fun x : Plane => Fc (t, x)) = heat t F₀ := by
    intro t ht
    funext x
    have h1 := magField_eq_heat hflow.ym hflow.mag X.memLp_F ht x
    simp only [hFc, h1, heat, hF₀]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  have hd : ∀ t ∈ Ioo 0 S, (fun x : Plane => dMag A j (t, x)) = iterD e [j] (heat t F₀) := by
    intro t ht
    funext x
    have hdiff : DifferentiableAt ℝ Fc (t, x) :=
      (hFcs.contDiffAt ((isOpen_slab S).mem_nhds (mem_slab.2 ht))).differentiableAt (by simp)
    change fderiv ℝ Fc (t, x) (ex j) = fderiv ℝ (heat t F₀) x (e j)
    rw [← hslice t ht, fderiv_slice hdiff]
    rfl
  have hrep : ∀ τ ∈ Ioo 0 (S - s₀ / 2),
      (fun x : Plane => dMag A j (τ + s₀ / 2, x)) = heat τ u₀ := by
    intro τ hτ
    have ht : τ + s₀ / 2 ∈ Ioo 0 S := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [hd _ ht, hu₀]
    exact Heat.iterD_heat_add [j] one_le_two hF₀m hτ.1 hr0
  refine (hCH S s₀ (dMag A j) u₀ hs₀ hs₀S (contDiffOn_dMag hflow.ym.smooth j) hu₀m hrep).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  -- the data
  set l : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hl
  have hlog := one_le_log_div hs₀ hsS
  have hl1 : 1 ≤ l := Real.one_le_rpow hlog (by norm_num)
  have h1 : eLpNorm u₀ 2 volume ≤ parNorm 0 (-(1 / 2)) 1 2 Fc (s₀ / 2) := by
    have hw := eLpNorm_word_le_parNorm 0 (-(1 / 2)) 2 Fc (s₀ / 2) [j]
    have he : -(1 / 2) + (([j] : List (Fin 2)).length : ℝ) / 2 = 0 := by norm_num
    rw [he, Real.rpow_zero, ENNReal.ofReal_one, one_mul, iterCovD_zero] at hw
    refine le_of_eq_of_le ?_ hw
    rw [hu₀, ← hd _ hrS]
    rfl
  have h2 : eLpNorm (fun x : Plane => φ (s₀ / 2, x)) ⊤ volume ≤ CP * 3 * ENNReal.ofReal l := by
    refine (hCP X A φ h _ hrS).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.log (S / (s₀ / 2)) ^ (1 / 2 : ℝ) ≤ 2 * l := by
      have e1 : S / (s₀ / 2) = 2 * (S / s₀) := by
        field_simp
      have e2 : Real.log (S / (s₀ / 2)) ≤ 2 * Real.log (S / s₀) := by
        rw [e1, Real.log_mul two_ne_zero (div_ne_zero hS.ne' hs₀.ne')]
        have := Real.log_two_lt_d9
        linarith
      have e3 : 0 ≤ Real.log (S / (s₀ / 2)) := Real.log_nonneg (by
        rw [le_div_iff₀ hr0]
        linarith)
      refine (Real.rpow_le_rpow e3 e2 (by norm_num)).trans ?_
      rw [Real.mul_rpow zero_le_two (by linarith), ← hl]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one 2)
    linarith
  have hL1 : 1 ≤ ENNReal.ofReal l := by rwa [ENNReal.one_le_ofReal]
  have hp2 : -((2 : ℝ≥0∞)⁻¹).toReal = -(1 / 2) := by simp
  have h4 := hCF lam S X A φ (s₀ / 2) 2 hlam hS h ⟨hr0, hrS.2.le⟩ le_rfl
  rw [hp2] at h4
  refine h1.trans (h4.trans ?_)
  rw [hK, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [ENNReal.coe_add, add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' h2 (h.basic hlam).2.2.2.1).trans_eq ?_
    change (CP : ℝ≥0∞) * 3 * ENNReal.ofReal l * D = _
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  · exact le_mul_of_one_le_right' hL1

end Magnetic
