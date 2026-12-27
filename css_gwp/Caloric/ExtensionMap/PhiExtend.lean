module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.HigherEnergy.Slices
import css_gwp.Magnetic.DifferenceIdentities
import css_gwp.Magnetic.Parabolic.DiffConnection
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.MaximumPrinciple
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import css_gwp.Magnetic.Heat.HeatBounds

/-!
# The caloric extension map: the scalar field at `s = S`

The difference `Φ = φ - φ'` of two caloric extensions solves `(𝐃_s - 𝐃^ℓ𝐃_ℓ) Φ = R`, where `R`
involves only `δA`, `div δA`, `𝐃'φ'` and `φ'`. The parabolic maximum principle and the smoothing
of the heat kernel then bound `‖Φ(S)‖_{L^∞}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {S : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}

/-- The data `φ̄` of a finite-energy configuration is measurable. -/
private theorem aesm_data (X : FEConfig) : AEStronglyMeasurable X.φ volume := by
  have := (X.weak_Dφ 0).2.1.aestronglyMeasurable
  rwa [Measure.restrict_univ] at this

private theorem hasTrace_one_sub {U U' : HPlane → ℂ} {U₀ U₀' : Plane → ℂ}
    (h : HasTrace 2 U U₀) (h' : HasTrace 2 U' U₀')
    (hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun x => U (s, x)) volume ∧
      AEStronglyMeasurable (fun x => U' (s, x)) volume)
    (h0 : AEStronglyMeasurable U₀ volume) (h0' : AEStronglyMeasurable U₀' volume) :
    HasTrace 1 (fun z => U z - U' z) (fun x => U₀ x - U₀' x) := by
  intro K hK
  set μ := volume.restrict K with hμ
  have hfin : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (by rw [hμ, Measure.restrict_apply_univ]; exact hK.measure_lt_top.ne)
  have hlim := ((h K hK).add (h' K hK))
  rw [add_zero] at hlim
  have hlim2 := ENNReal.Tendsto.mul_const hlim (Or.inr hfin)
  rw [zero_mul] at hlim2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with s hs
  have h1 : AEStronglyMeasurable (fun x => U (s, x) - U₀ x) μ := (hs.1.sub h0).restrict
  have h2 : AEStronglyMeasurable (fun x => U' (s, x) - U₀' x) μ := (hs.2.sub h0').restrict
  have e : (fun x => U (s, x) - U' (s, x) - (U₀ x - U₀' x)) =
      (fun x => U (s, x) - U₀ x) - fun x => U' (s, x) - U₀' x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [e]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (h1.sub h2)).trans ?_
  exact mul_le_mul_left (eLpNorm_sub_le one_le_two) _

/-- The source of the equation for `φ - φ'`. -/
private theorem parOp_sub_eq (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ')
    {z : HPlane} (hz : z ∈ slab S) :
    parOp A (fun y => φ y - φ' y) z =
      -2 * Complex.I * ∑ j, ((A z (ex j) - A' z (ex j) : ℝ) : ℂ) * covD A' (ex j) φ' z
        - Complex.I * ((∑ j, fderiv ℝ (fun y => A y (ex j) - A' y (ex j)) z (ex j) : ℝ) : ℂ) * φ' z
        - ((∑ j, (A z (ex j) - A' z (ex j)) ^ 2 : ℝ) : ℂ) * φ' z := by
  have hn := (isOpen_slab S).mem_nhds hz
  have hA : DifferentiableAt ℝ A z := (h.ym.smooth.contDiffAt hn).differentiableAt (by simp)
  have hA' : DifferentiableAt ℝ A' z := (h'.ym.smooth.contDiffAt hn).differentiableAt (by simp)
  have hφ2 : ContDiffAt ℝ 2 φ z := (h.smooth.contDiffAt hn).of_le (by norm_cast)
  have hφ'2 : ContDiffAt ℝ 2 φ' z := (h'.smooth.contDiffAt hn).of_le (by norm_cast)
  rw [← diff_covLap_commutator hA hA' hφ2 hφ'2 ex, parOp]
  congr 1
  have e1 := h.eq z hz
  have e2 := h'.eq z hz
  rw [parOp, sub_eq_zero, covD, h.caloric z hz] at e1
  rw [parOp, sub_eq_zero, covD, h'.caloric z hz] at e2
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at e1 e2
  have hfd : fderiv ℝ (fun y => φ y - φ' y) z es = fderiv ℝ φ z es - fderiv ℝ φ' z es := by
    rw [fderiv_fun_sub (hφ2.differentiableAt (by norm_num)) (hφ'2.differentiableAt (by norm_num))]
    rfl
  rw [covD, h.caloric z hz, hfd, e1, e2]
  simp

/-- `‖(𝐃_s - 𝐃^ℓ𝐃_ℓ)(φ - φ')(r)‖_{L²}` in terms of the norms of its factors. -/
private theorem eLpNorm_parOp_sub_le (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ')
    {r : ℝ} (hr : r ∈ Ioo 0 S) {a d v f : ℝ≥0∞}
    (ha : ∀ j, eLpNorm (fun x : Plane => A (r, x) (ex j) - A' (r, x) (ex j)) 4 volume ≤ a)
    (hd : ∀ j, eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 4 volume ≤ d)
    (hv : eLpNorm (fun x : Plane => ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (r, x) (ex l))
      2 volume ≤ v)
    (hf : eLpNorm (fun x : Plane => φ' (r, x)) ⊤ volume ≤ f) :
    AEStronglyMeasurable (fun x : Plane => parOp A (fun y => φ y - φ' y) (r, x)) volume ∧
      eLpNorm (fun x : Plane => parOp A (fun y => φ y - φ' y) (r, x)) 2 volume ≤
        4 * a * d + v * f + 2 * a * a * f := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩
  have hz : ∀ x : Plane, ((r, x) : HPlane) ∈ slab S := fun x => ⟨hr, mem_univ _⟩
  set δ : Fin 2 → Plane → ℂ := fun j x => ((A (r, x) (ex j) - A' (r, x) (ex j) : ℝ) : ℂ) with hδ
  set dv : Plane → ℂ := fun x =>
    ((∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (r, x) (ex l) : ℝ) : ℂ) with hdv
  set D : Fin 2 → Plane → ℂ := fun j x => covD A' (ex j) φ' (r, x) with hD
  set P : Plane → ℂ := fun x => φ' (r, x) with hP
  have hAc : ∀ j, ContDiffOn ℝ ∞ (fun w => A w (ex j) - A' w (ex j)) (slab S) := fun j =>
    (h.ym.smooth.clm_apply contDiffOn_const).sub (h'.ym.smooth.clm_apply contDiffOn_const)
  have hδc : ∀ j, Continuous (δ j) := fun j =>
    Complex.continuous_ofReal.comp
      (continuous_slice_of_continuousOn_slab (hAc j).continuousOn hr)
  have hdvc : Continuous dv := by
    refine Complex.continuous_ofReal.comp (continuous_finsetSum _ fun l _ => ?_)
    refine continuous_slice_of_continuousOn_slab (f := fun z =>
      fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) z (ex l)) ?_ hr
    exact ((hAc l).continuousOn_fderiv_of_isOpen (isOpen_slab S) (by simp)).clm_apply
      continuousOn_const
  have hDc : ∀ j, Continuous (D j) := fun j =>
    continuous_slice_of_continuousOn_slab
      (contDiffOn_covD (isOpen_slab S) h'.ym.smooth h'.smooth (ex j)).continuousOn hr
  have hPc : Continuous P := continuous_slice_of_continuousOn_slab h'.smooth.continuousOn hr
  have e : (fun x : Plane => parOp A (fun y => φ y - φ' y) (r, x)) =
      (fun x => -2 * Complex.I * ∑ j, δ j x * D j x) - (fun x => Complex.I * (dv x * P x))
        - fun x => ∑ j, (δ j x * δ j x) * P x := by
    funext x
    rw [parOp_sub_eq h h' (hz x)]
    simp only [Pi.sub_apply, hδ, hD, hdv, hP, Complex.ofReal_sum, Complex.ofReal_pow,
      ← Finset.sum_mul, ← pow_two, mul_assoc]
  have c1 : Continuous fun x => -2 * Complex.I * ∑ j, δ j x * D j x :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => (hδc j).mul (hDc j))
  have c2 : Continuous fun x => Complex.I * (dv x * P x) := continuous_const.mul (hdvc.mul hPc)
  have c3 : Continuous fun x => ∑ j, (δ j x * δ j x) * P x :=
    continuous_finsetSum _ fun j _ => ((hδc j).mul (hδc j)).mul hPc
  rw [e]
  refine ⟨((c1.sub c2).sub c3).aestronglyMeasurable, ?_⟩
  have hnr : ∀ (g : Plane → ℝ) (p : ℝ≥0∞), Continuous g →
      eLpNorm (fun x => (g x : ℂ)) p volume = eLpNorm g p volume := fun g p hg =>
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hg).aestronglyMeasurable
      hg.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
  have hδn : ∀ j, eLpNorm (δ j) 4 volume ≤ a := fun j => by
    rw [hδ]
    exact (hnr _ 4 (continuous_slice_of_continuousOn_slab (hAc j).continuousOn hr)).trans_le (ha j)
  have hdvn : eLpNorm dv 2 volume ≤ v := by
    refine (hnr _ 2 ?_).trans_le hv
    refine continuous_finsetSum _ fun l _ => ?_
    refine continuous_slice_of_continuousOn_slab (f := fun z =>
      fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) z (ex l)) ?_ hr
    exact ((hAc l).continuousOn_fderiv_of_isOpen (isOpen_slab S) (by simp)).clm_apply
      continuousOn_const
  have b1 : eLpNorm (fun x => -2 * Complex.I * ∑ j, δ j x * D j x) 2 volume ≤ 4 * a * d := by
    have e1 : (fun x => -2 * Complex.I * ∑ j, δ j x * D j x) =
        (-2 * Complex.I) • ∑ j, fun x => δ j x * D j x := by
      funext x
      simp
    have hI : ‖(-2 * Complex.I : ℂ)‖ₑ = 2 := by
      rw [← ofReal_norm]
      simp
    rw [e1, eLpNorm_const_smul, hI]
    calc 2 * eLpNorm (∑ j, fun x => δ j x * D j x) 2 volume
        ≤ 2 * ∑ j : Fin 2, eLpNorm (fun x => δ j x * D j x) 2 volume := by
          gcongr
          exact eLpNorm_sum_le one_le_two
      _ ≤ 2 * ∑ _j : Fin 2, a * d := by
          gcongr with j
          exact (HigherEnergyAux.holder_mul (hδc j) (hDc j) 4 4).trans (mul_le_mul' (hδn j) (hd j))
      _ = 4 * a * d := by
          rw [Fin.sum_univ_two]
          ring
  have b2 : eLpNorm (fun x => Complex.I * (dv x * P x)) 2 volume ≤ v * f := by
    have e2 : (fun x => Complex.I * (dv x * P x)) = Complex.I • fun x => dv x * P x := rfl
    have hI : ‖Complex.I‖ₑ = 1 := by
      rw [← ofReal_norm]
      simp
    rw [e2, eLpNorm_const_smul, hI, one_mul]
    exact (HigherEnergyAux.holder_mul hdvc hPc 2 ⊤).trans (mul_le_mul' hdvn hf)
  have b3 : eLpNorm (fun x => ∑ j, (δ j x * δ j x) * P x) 2 volume ≤ 2 * a * a * f := by
    have e3 : (fun x => ∑ j, (δ j x * δ j x) * P x) =
        ∑ j, fun x => δ j x * (δ j x * P x) := by
      funext x
      simp [Finset.sum_apply, mul_assoc]
    have : ENNReal.HolderTriple 4 ⊤ 4 := ⟨by simp⟩
    rw [e3]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    calc ∑ j : Fin 2, eLpNorm (fun x => δ j x * (δ j x * P x)) 2 volume
        ≤ ∑ _j : Fin 2, a * (a * f) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (HigherEnergyAux.holder_mul (hδc j) ((hδc j).mul hPc) 4 4).trans (mul_le_mul' (hδn j) ?_)
          have h4 := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := ⊤) (r := 4)
            (μ := (volume : Measure Plane)) (hδc j).aestronglyMeasurable hPc.aestronglyMeasurable
          exact h4.trans (mul_le_mul' (hδn j) hf)
      _ = 2 * a * a * f := by
          rw [Fin.sum_univ_two]
          ring
  refine (eLpNorm_sub_le one_le_two).trans ?_
  exact add_le_add ((eLpNorm_sub_le one_le_two).trans (add_le_add b1 b2)) b3

/-- Scalar field difference at `s = S` (`parabolic.tex`, the bound on `δφ(S)` in the proof that
the caloric extension map is Lipschitz). -/
theorem phi_extend {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (X X' : FEConfig)
    (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K →
    eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤
      C * (normL2Linf (fun x => X.φ x - X'.φ x) + distA X X') := by
  obtain ⟨Cd, hCd⟩ := diff_connection_bounds
  obtain ⟨C4, hC4⟩ := covD_smoothing 0
  obtain ⟨Cw, hCw⟩ := scalar_weighted_Linfty (lam := lam) (γ := 1 / 8) hlam (by norm_num)
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set D2 : ℝ≥0∞ := ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hD2
  set α : ℝ≥0∞ := 1 + Cd * ENNReal.ofReal (S ^ (1 / 4 : ℝ)) with hα
  set β : ℝ≥0∞ := K + Cd * ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * (σ + σ) with hβ
  set d : ℝ≥0∞ := C4 * D2 with hd
  set w : ℝ≥0∞ := Cw * ENNReal.ofReal (S ^ ((1 / 8 : ℝ) - 1 / 2)) with hw
  set Q : ℝ≥0∞ := 4 * α * d + w + 2 * β * α * w with hQ
  set M : ℝ≥0∞ := max σ 1 with hM
  have hMtop : M ≠ ⊤ := by simp [hM, hσ]
  have hQtop : Q ≠ ⊤ := by
    simp only [hQ, hα, hβ, hd, hw, hσ, hD2]
    finiteness
  refine ⟨(M + 8 * Q).toNNReal, fun X X' A A' φ φ' hx hx' hK => ?_⟩
  have htop : M + 8 * Q ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hMtop, ENNReal.mul_ne_top (by simp) hQtop⟩
  rw [ENNReal.coe_toNNReal htop]
  obtain ⟨hS, hS1, hF, -, -⟩ := hx.basic hlam
  obtain ⟨-, -, hF', hD', -⟩ := hx'.basic hlam
  have h := hx.toFlow
  have h' := hx'.toFlow
  set N := distA X X' with hN
  -- the connection difference
  set g : Fin 2 → Fin 2 → Plane → ℝ := fun j k x => X.da j k x - X'.da j k x with hg
  have hweak : ∀ j k, HasWeakDeriv univ (e j) (fun x => X.a k x - X'.a k x) (g j k) :=
    fun j k => (X.weak_da j k).sub (X'.weak_da j k)
  obtain ⟨hFg, hdiff⟩ := hCd S A A' X.F X'.F X.a X'.a g hS h.ym h'.ym h.caloric h'.caloric h.mag
    h'.mag X.memLp_F X'.memLp_F h.trace_a h'.trace_a hweak
  have hgN : ∑ j, ∑ k, eLpNorm (g j k) 2 volume ≤ N := le_add_self
  have haN : ∀ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume ≤ N := fun k =>
    (Finset.single_le_sum (f := fun k => eLpNorm (fun x => X.a k x - X'.a k x) 4 volume)
      (fun i _ => zero_le) (Finset.mem_univ k)).trans le_self_add
  have haK : ∀ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume ≤ K := by
    intro k
    refine (eLpNorm_sub_le (f := X.a k) (g := X'.a k) (by norm_num)).trans (le_trans ?_ hK)
    exact add_le_add
      (Finset.single_le_sum (f := fun k => eLpNorm (X.a k) 4 volume) (fun i _ => zero_le)
        (Finset.mem_univ k))
      (Finset.single_le_sum (f := fun k => eLpNorm (X'.a k) 4 volume) (fun i _ => zero_le)
        (Finset.mem_univ k))
  have hδF : eLpNorm (fun x => X.F x - X'.F x) 2 volume ≤ σ + σ :=
    (eLpNorm_sub_le one_le_two).trans (add_le_add hF hF')
  have hR : ∀ r ∈ Ioo 0 S,
      AEStronglyMeasurable (fun x : Plane => parOp A (fun y => φ y - φ' y) (r, x)) volume ∧
      eLpNorm (fun x : Plane => parOp A (fun y => φ y - φ' y) (r, x)) 2 volume ≤
        Q * N * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := (hr.2.trans hS1).le
    set ρ := ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) with hρ
    have hpow : ∀ c : ℝ, -(1 / 2) ≤ c → ENNReal.ofReal (r ^ c) ≤ ρ := fun c hc =>
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hc)
    have hs4 : ENNReal.ofReal (r ^ (1 / 4 : ℝ)) ≤ ENNReal.ofReal (S ^ (1 / 4 : ℝ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr0.le hr.2.le (by norm_num))
    have ha : ∀ j, eLpNorm (fun x : Plane => A (r, x) (ex j) - A' (r, x) (ex j)) 4 volume ≤
        α * N := by
      intro j
      refine ((hdiff r hr).1 j).trans ?_
      rw [hα, add_mul, one_mul]
      exact add_le_add (haN j) (mul_le_mul' (mul_le_mul_right hs4 _) (hFg.trans hgN))
    have haβ : ∀ j, eLpNorm (fun x : Plane => A (r, x) (ex j) - A' (r, x) (ex j)) 4 volume ≤
        β := by
      intro j
      refine ((hdiff r hr).1 j).trans ?_
      exact add_le_add (haK j) (mul_le_mul' (mul_le_mul_right hs4 _) hδF)
    have hd4 : ∀ j, eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 4 volume ≤
        d * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
      intro j
      have h1 := (le_supNorm (g := parNorm A' (-((4 : ℝ≥0∞)⁻¹).toReal) (0 + 1) 4 φ') hr).trans
        (le_self_add.trans (hC4 S X' A' φ' 4 hS h' hF' (by norm_num)))
      have he : (-((4 : ℝ≥0∞)⁻¹).toReal) + ((0 + 1 : ℕ) : ℝ) / 2 = 1 / 4 := by
        rw [ENNReal.toReal_inv]
        norm_num
      rw [parNorm, he] at h1
      have h2 : eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 4 volume ≤
          ∑ J : Fin (0 + 1) → Fin 2,
            eLpNorm (fun x => iterCovD A' ex (List.ofFn J) φ' (r, x)) 4 volume :=
        Finset.single_le_sum (f := fun J : Fin (0 + 1) → Fin 2 =>
          eLpNorm (fun x => iterCovD A' ex (List.ofFn J) φ' (r, x)) 4 volume)
          (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j)
      calc eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 4 volume
          ≤ (ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * ∑ J : Fin (0 + 1) → Fin 2,
              eLpNorm (fun x => iterCovD A' ex (List.ofFn J) φ' (r, x)) 4 volume) *
              ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
              ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
            exact h2
        _ ≤ d * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) :=
            mul_le_mul_left (h1.trans (mul_le_mul_right hD' _)) _
    have hf : eLpNorm (fun x : Plane => φ' (r, x)) ⊤ volume ≤
        w * ENNReal.ofReal (r ^ (-(1 / 8) : ℝ)) := by
      have h1 := (le_supNorm (g := fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
        eLpNorm (fun x : Plane => φ' (s, x)) ⊤ volume) hr).trans
          (hCw (1 / 2) S X' A' φ' le_rfl hS hx'.mem h')
      calc eLpNorm (fun x : Plane => φ' (r, x)) ⊤ volume
          = (ENNReal.ofReal (r ^ (1 / 8 : ℝ)) * eLpNorm (fun x : Plane => φ' (r, x)) ⊤ volume) *
              ENNReal.ofReal (r ^ (-(1 / 8) : ℝ)) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
              ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul_left h1 _
    obtain ⟨hm, hb⟩ := eLpNorm_parOp_sub_le h h' hr ha hd4 ((hdiff r hr).2.trans hgN) hf
    refine ⟨hm, ?_⟩
    have hb' : eLpNorm (fun x : Plane => parOp A (fun y => φ y - φ' y) (r, x)) 2 volume ≤
        4 * (α * N) * (d * ρ) + N * (w * ρ) + 2 * β * (α * N) * (w * ρ) := by
      -- one factor `‖δA‖₄` is bounded by `β`, the other by `α N`
      have hmin : ∀ j, eLpNorm (fun x : Plane => A (r, x) (ex j) - A' (r, x) (ex j)) 4 volume ≤
          min (α * N) β := fun j => le_min (ha j) (haβ j)
      obtain ⟨-, hb2⟩ := eLpNorm_parOp_sub_le h h' hr hmin hd4 ((hdiff r hr).2.trans hgN) hf
      refine hb2.trans (add_le_add (add_le_add ?_ ?_) ?_)
      · exact mul_le_mul' (mul_le_mul_right (min_le_left _ _) _)
          (mul_le_mul_right (hpow _ (by norm_num)) _)
      · exact mul_le_mul_right (mul_le_mul_right (hpow _ (by norm_num)) _) _
      · refine mul_le_mul' (mul_le_mul' (mul_le_mul_right (min_le_right _ _) _)
          (min_le_left _ _)) (mul_le_mul_right (hpow _ (by norm_num)) _)
    refine hb'.trans (le_of_eq ?_)
    rw [hQ]
    ring
  -- the maximum principle
  set Φ : HPlane → ℂ := fun y => φ y - φ' y with hΦ
  have hXm := aesm_data X
  have hXm' := aesm_data X'
  set Φ₀ : Plane → ℂ := fun x => X.φ x - X'.φ x with hΦ₀
  have hΦ₀m : AEStronglyMeasurable Φ₀ volume := hXm.sub hXm'
  have hslice : ∀ {ψ : HPlane → ℂ}, ContDiffOn ℝ ∞ ψ (slab S) → ∀ s ∈ Ioo 0 S,
      AEStronglyMeasurable (fun x => ψ (s, x)) volume := fun hψ s hs =>
    (continuous_slice_of_continuousOn_slab hψ.continuousOn hs).aestronglyMeasurable
  have hΦs : ContDiffOn ℝ ∞ Φ (slab S) := h.smooth.sub h'.smooth
  have htrace : HasTrace 1 Φ Φ₀ := by
    refine hasTrace_one_sub h.trace_φ h'.trace_φ ?_ hXm hXm'
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    exact ⟨hslice h.smooth s hs, hslice h'.smooth s hs⟩
  have hgrowth : ExpGrowth S Φ := by
    refine expGrowth_of_eLpNorm (p := ⊤) le_top
      (hΦs.continuousOn.aestronglyMeasurable (isOpen_slab S).measurableSet) ?_
    have hb : ∀ {Y : FEConfig} {B : HConn} {ψ : HPlane → ℂ}, IsSmoothExt lam S Y B ψ →
        ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume ≤
          w * ENNReal.ofReal (s ^ (-(1 / 8) : ℝ)) := by
      intro Y B ψ hy s hs
      have h1 := (le_supNorm (g := fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
        eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume) hs).trans
          (hCw (1 / 2) S Y B ψ le_rfl hS hy.mem hy.toFlow)
      calc eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume
          = (ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume) *
              ENNReal.ofReal (s ^ (-(1 / 8) : ℝ)) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
              ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul_left h1 _
    have hwtop : w ≠ ⊤ := by
      rw [hw]
      finiteness
    calc ∫⁻ s in Ioo 0 S, eLpNorm (fun x => Φ (s, x)) ⊤ volume
        ≤ ∫⁻ s in Ioo 0 S, (w + w) * ENNReal.ofReal (s ^ (-(1 / 8) : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          rw [add_mul]
          exact (eLpNorm_sub_le (f := fun x => φ (s, x)) (g := fun x => φ' (s, x)) le_top).trans
            (add_le_add (hb hx s hs) (hb hx' s hs))
      _ = (w + w) * ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (-(1 / 8) : ℝ)) :=
          lintegral_const_mul _ (by fun_prop)
      _ < ⊤ := by
          rw [lintegral_Ioo_rpow_neg hS.le (by norm_num)]
          exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hwtop.lt_top, hwtop.lt_top⟩)
            ENNReal.ofReal_lt_top
  have hpt : ∀ x : Plane, ‖Φ (S, x)‖ₑ ≤ M * normL2Linf Φ₀ + 8 * Q * N := by
    intro x
    have hcont : ContinuousWithinAt Φ (slab S) (S, x) := by
      obtain ⟨T, hT, hfl⟩ := hx.flow
      obtain ⟨T', hT', hfl'⟩ := hx'.flow
      have c1 := hfl.smooth.continuousOn.continuousAt
        ((isOpen_slab T).mem_nhds (show ((S, x) : HPlane) ∈ slab T from ⟨⟨hS, hT⟩, mem_univ _⟩))
      have c2 := hfl'.smooth.continuousOn.continuousAt
        ((isOpen_slab T').mem_nhds (show ((S, x) : HPlane) ∈ slab T' from ⟨⟨hS, hT'⟩, mem_univ _⟩))
      exact (c1.sub c2).continuousWithinAt
    have hmax := parabolic_maximum_principle_endpoint hS (h.ym.smooth.of_le (by norm_cast))
      (hΦs.of_le (by norm_cast)) hgrowth htrace x hcont
    refine hmax.trans (add_le_add ?_ ?_)
    · rw [normL2Linf, ENNReal.mul_iInf_of_ne (by simp [hM]) hMtop]
      refine le_iInf fun G => ?_
      by_cases hG : AEStronglyMeasurable G volume
      swap
      · rw [eLpNorm_of_not_aestronglyMeasurable hG, top_add,
          ENNReal.mul_top (by simp [hM])]
        exact le_top
      have hsub : AEStronglyMeasurable (fun y => Φ₀ y - G y) volume := hΦ₀m.sub hG
      calc heatL S (fun y => ‖Φ₀ y‖ₑ) x
          ≤ heatL S (fun y => ‖G y‖ₑ + ‖Φ₀ y - G y‖ₑ) x := by
            refine Heat.heatL_mono S (Eventually.of_forall fun y => ?_) x
            exact le_trans (le_of_eq (by rw [add_sub_cancel])) (eNorm_add_le _ _)
        _ = heatL S (fun y => ‖G y‖ₑ) x + heatL S (fun y => ‖Φ₀ y - G y‖ₑ) x := by
            simp only [heatL, mul_add]
            exact lintegral_add_left' ((Heat.measurable_ofReal_heatKernel_sub S x).aemeasurable.mul hG.eNorm) _
        _ ≤ M * eLpNorm G 2 volume + M * eLpNorm (fun y => Φ₀ y - G y) ⊤ volume := by
            refine add_le_add ?_ ?_
            · refine (Heat.heatL_enorm_le_eLpNorm hS one_le_two hG x).trans
                (mul_le_mul_left (le_trans (le_of_eq ?_) (le_max_left _ _)) _)
              rw [hσ, ENNReal.toReal_inv]
              norm_num
            · refine (Heat.heatL_le_of_ae_le hS (K := eLpNorm (fun y => Φ₀ y - G y) ⊤ volume)
                ?_ x).trans (le_mul_of_one_le_left' (le_max_right _ _))
              rw [eLpNorm_exponent_top hsub]
              exact ae_le_eLpNormEssSup
        _ = M * (eLpNorm G 2 volume + eLpNorm (fun y => Φ₀ y - G y) ⊤ volume) :=
            (mul_add _ _ _).symm
    · calc ∫⁻ r in Ioo 0 S, heatL (S - r) (fun y => ‖parOp A Φ (r, y)‖ₑ) x
          ≤ ∫⁻ r in Ioo 0 S, Q * N *
              ENNReal.ofReal ((S - r) ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            obtain ⟨hm, hb⟩ := hR r hr
            have hSr : 0 < S - r := sub_pos.2 hr.2
            refine (Heat.heatL_enorm_le_eLpNorm hSr one_le_two hm x).trans ?_
            have he : (-((2 : ℝ≥0∞)⁻¹).toReal) = -(1 / 2) := by
              rw [ENNReal.toReal_inv]
              norm_num
            rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg hSr.le _)]
            refine (mul_le_mul_right hb _).trans (le_of_eq ?_)
            ring
        _ = Q * N * ∫⁻ r in Ioo 0 S,
              ENNReal.ofReal ((S - r) ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ Q * N * 8 := by
            refine mul_le_mul_right ((lintegral_Ioo_beta_le hS (by norm_num) le_rfl).trans
              (le_of_eq ?_)) _
            rw [sub_self, Real.rpow_zero]
            norm_num
        _ = 8 * Q * N := by ring
  have hfinal : eLpNorm (fun x : Plane => Φ (S, x)) ⊤ volume ≤ M * normL2Linf Φ₀ + 8 * Q * N := by
    have hm : AEStronglyMeasurable (fun x : Plane => Φ (S, x)) volume := by
      obtain ⟨T, hT, hfl⟩ := hx.flow
      obtain ⟨T', hT', hfl'⟩ := hx'.flow
      have c1 : Continuous fun x : Plane => φ (S, x) :=
        hfl.smooth.continuousOn.comp_continuous (Continuous.prodMk_right S)
          fun x => ⟨⟨hS, hT⟩, mem_univ _⟩
      have c2 : Continuous fun x : Plane => φ' (S, x) :=
        hfl'.smooth.continuousOn.comp_continuous (Continuous.prodMk_right S)
          fun x => ⟨⟨hS, hT'⟩, mem_univ _⟩
      exact (c1.sub c2).aestronglyMeasurable
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hpt)
  refine hfinal.trans ?_
  rw [mul_add (M + 8 * Q)]
  exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)

end Magnetic
