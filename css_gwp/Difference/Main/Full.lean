module

public import css_gwp.Difference.Defs
public import css_gwp.Difference.Main.HighLow
import css_gwp.Difference.Scalar
import css_gwp.Difference.Distance
import css_gwp.Gauge.Differences.ConnFour
import css_gwp.Gauge.Differences.ConnEnergy
import css_gwp.Gauge.Differences.L4
import css_gwp.Picard.PathHelmholtz
import css_gwp.Picard.Path.Slices
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Energy.Envelope
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 10: the differential inequality for the weak distance

* `sqDistE0_ineq`: (10.4), integrated in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.GaugeDiff

variable {lam T S : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}

/-- A function whose derivative on `(0, T)` is bounded by `C H` grows by at most `C ∫ H`. -/
private lemma main_ftc {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 T)) {H : ℝ → ℝ≥0∞} {C : ℝ≥0}
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t ∧ ENNReal.ofReal |deriv F t| ≤ C * H t)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc 0 T) (h₂ : t₂ ∈ Icc 0 T) :
    ENNReal.ofReal (F t₂) ≤
      ENNReal.ofReal (F t₁) + C * ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂), H t := by
  set p := min t₁ t₂ with hp
  set q := max t₁ t₂ with hq
  have hpq : p ≤ q := min_le_max
  have hsub : Icc p q ⊆ Icc 0 T := Icc_subset_Icc (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)
  have hsubo : Ioo p q ⊆ Ioo 0 T := Ioo_subset_Ioo (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)
  have hle : (∫⁻ t in Ioo p q, ENNReal.ofReal |deriv F t|) ≤ C * ∫⁻ t in Ioo p q, H t := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht => (hd t (hsubo ht)).2)
  rcases eq_or_ne (∫⁻ t in Ioo p q, ENNReal.ofReal |deriv F t|) ⊤ with htop | htop
  · rw [htop, top_le_iff] at hle
    rw [hle, add_top]
    exact le_top
  have hint : IntegrableOn (deriv F) (Ioo p q) := by
    refine ⟨(measurable_deriv F).aestronglyMeasurable, ?_⟩
    change (∫⁻ t in Ioo p q, ‖deriv F t‖ₑ) < ⊤
    simp only [Real.eNorm_eq_ofReal_abs]
    exact htop.lt_top
  have hii : IntervalIntegrable (deriv F) volume p q :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).2 hint
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hF.mono hsub)
    (fun t ht => (hd t (hsubo ht)).1.hasDerivAt) hii
  have h2 : |F q - F p| ≤ ∫ t in Ioo p q, |deriv F t| := by
    rw [← h1, intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo]
    exact abs_integral_le_integral_abs
  have h3 : F t₂ ≤ F t₁ + ∫ t in Ioo p q, |deriv F t| := by
    have h4 : F t₂ - F t₁ ≤ |F q - F p| := by
      rcases le_total t₁ t₂ with h12 | h12
      · rw [hp, hq, min_eq_left h12, max_eq_right h12]
        exact le_abs_self _
      · rw [hp, hq, min_eq_right h12, max_eq_left h12, abs_sub_comm]
        exact le_abs_self _
    linarith only [h2, h4]
  refine (ENNReal.ofReal_le_ofReal h3).trans (ENNReal.ofReal_add_le.trans ?_)
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) hle)
  exact ofReal_integral_eq_lintegral_ofReal hint.abs (ae_of_all _ fun _ => abs_nonneg _)

/-- A family which is Lipschitz in `L^p` has a continuous norm. -/
private lemma main_continuousOn_norm {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ → Plane → G} {I : Set ℝ} (hm : ∀ t ∈ I, MemLp (f t) p volume) {K : ℝ≥0}
    (hK : ∀ s ∈ I, ∀ t ∈ I, eLpNorm (fun x => f t x - f s x) p volume ≤
      K * ENNReal.ofReal |t - s|) :
    ContinuousOn (fun t => (eLpNorm (f t) p volume).toReal) I := by
  refine (LipschitzOnWith.of_dist_le_mul (K := K) fun t ht s hs => ?_).continuousOn
  have h1 : ∀ a ∈ I, ∀ b ∈ I, (eLpNorm (f a) p volume).toReal ≤
      (eLpNorm (f b) p volume).toReal + K * |a - b| := by
    intro a ha b hb
    have h2 : eLpNorm (f a) p volume ≤ eLpNorm (f b) p volume + K * ENNReal.ofReal |a - b| := by
      have e1 : f a = f b + fun x => f a x - f b x := by
        funext x; simp
      calc eLpNorm (f a) p volume = eLpNorm (f b + fun x => f a x - f b x) p volume := by
            rw [← e1]
        _ ≤ eLpNorm (f b) p volume + eLpNorm (fun x => f a x - f b x) p volume :=
            eLpNorm_add_le Fact.out
        _ ≤ _ := add_le_add le_rfl (hK b hb a ha)
    have htop : (K : ℝ≥0∞) * ENNReal.ofReal |a - b| ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨(hm b hb).eLpNorm_ne_top, htop⟩) h2
    rwa [ENNReal.toReal_add (hm b hb).eLpNorm_ne_top htop, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (abs_nonneg _)] at h3
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  refine ⟨by linarith only [h1 t ht s hs], ?_⟩
  have := h1 s hs t ht
  rw [abs_sub_comm s t] at this
  linarith only [this]

/-! ### The norms of `δA_x(S)` -/

/-- `‖δA_k(t, S)‖_{L⁴}` is finite and continuous on `[0, T]`. -/
private lemma main_four (hlam : 0 < lam) (hS : 0 < S) (hT : 0 < T)
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hA : IsCaloricTemporal T S A) (hA' : IsCaloricTemporal T S A') (k : Fin 2) :
    (∀ t ∈ Icc 0 T, MemLp (fun x => A.pot t S k x - A'.pot t S k x) 4 volume) ∧
      ContinuousOn (fun t => (eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume).toReal)
        (Icc 0 T) := by
  obtain ⟨C4, h4⟩ := sobolev_four
  have data := topDiff_data h h' hA hA' hS hT k
  obtain ⟨M0, hM0top, hGb⟩ := topDiff_elec_le hlam h h' hS k
  set F : HPlane → ℝ := fun w => topPath S A k w - topPath S A' k w with hF
  set P : Fin 2 → HPlane → ℝ := fun j w => topD T S A j k w - topD T S A' j k w with hP
  have hFsm : ∀ r ∈ Icc 0 T, ContDiff ℝ ∞ fun x => F (r, x) := data.slice
  have hF4 : ∀ r ∈ Icc 0 T, MemLp (fun x => F (r, x)) 4 volume := data.memLp
  have hFx : ∀ r ∈ Icc 0 T, ∀ j x, fderiv ℝ (fun y => F (r, y)) x (e j) = P j (r, x) :=
    data.fderiv_slice
  choose Q hQ using fun j => (data.hinf j).eLpNorm_sub_le hT
  set K : ℝ≥0 := C4 * (M0.toNNReal + ∑ j, Q j) with hK
  have inc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => F (t, x) - F (s, x)) 4 volume ≤ K * ENNReal.ofReal |t - s| := by
    intro s hs t ht
    have h0 := eLpNorm_increment_le data.smooth.continuousOn data.cont data.deriv ht hs fun r hr =>
      hGb r ⟨(le_min hs.1 ht.1).trans_lt hr.1, hr.2.trans_le (max_le hs.2 ht.2)⟩
    have hj : ∀ j, (fun x => fderiv ℝ (fun y => F (t, y) - F (s, y)) x (e j)) =
        fun x => P j (t, x) - P j (s, x) := by
      intro j
      funext x
      rw [fderiv_fun_sub ((hFsm t ht).differentiable (by simp) x)
        ((hFsm s hs).differentiable (by simp) x), sub_apply, hFx t ht, hFx s hs]
    have hj2 : ∀ j, eLpNorm (fun x => fderiv ℝ (fun y => F (t, y) - F (s, y)) x (e j)) 2 volume ≤
        Q j * ENNReal.ofReal |t - s| := fun j => by
      rw [hj j]; exact hQ j s hs t ht
    have htop' : ∀ c : ℝ≥0∞, c ≠ ⊤ → c * ENNReal.ofReal |t - s| < ⊤ := fun c hc =>
      ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top
    have hsm : ContDiff ℝ ∞ fun y => F (t, y) - F (s, y) := (hFsm t ht).sub (hFsm s hs)
    have mem2 : ∀ {f : Plane → ℝ} {B : ℝ≥0∞}, eLpNorm f 2 volume ≤ B → B < ⊤ →
        MemLp f 2 volume := by
      intro f B hf hB
      unfold MemLp
      rw [inhmgELpNorm_eq_eLpNorm one_le_two]
      exact hf.trans_lt hB
    have m2 : MemLp (fun y => F (t, y) - F (s, y)) 2 volume := mem2 h0 (htop' _ hM0top)
    have md : ∀ j, MemLp (fun x => fderiv ℝ (fun y => F (t, y) - F (s, y)) x (e j)) 2 volume :=
      fun j => mem2 (hj2 j) (htop' _ ENNReal.coe_ne_top)
    refine (h4 _ hsm m2 md).2.trans ?_
    refine (mul_le_mul' le_rfl (add_le_add h0 (Finset.sum_le_sum fun j _ => hj2 j))).trans_eq ?_
    rw [hK, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_toNNReal hM0top,
      ENNReal.ofNNReal_finsetSum, ← Finset.sum_mul, ← add_mul, ← mul_assoc]
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact ⟨hF4, main_continuousOn_norm (p := 4) (f := fun t x => F (t, x)) hF4 inc⟩

/-- The norms of `∇^{m+1}δA_x(t, S)` are finite and continuous on `[0, T]`. -/
private lemma main_energy (hS : 0 < S) (hT : 0 < T)
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X') (k : Fin 2) (m : ℕ)
    (J : Fin (m + 1) → Fin 2) :
    (∀ t ∈ Icc 0 T,
      MemLp (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume) ∧
      ContinuousOn (fun t => (eLpNorm
        (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume).toReal)
        (Icc 0 T) := by
  have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  set l := List.ofFn (fun i : Fin m => J i.castSucc) with hl
  set j := J (Fin.last m) with hj
  have hJ : List.ofFn J = l ++ [j] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  set P : HPlane → ℝ := fun w => topD T S A j k w - topD T S A' j k w with hP
  have hPh : HinfPath T P := (hinf_topD h hT hS j k).sub (hinf_topD h' hT hS j k)
  obtain ⟨p, hp, hpP⟩ := hasDerivWithinAt_iterD_slice hT hPh l
  have htop : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
      IsSmoothDP lam T S B ψ Y → ∀ r ∈ Icc 0 T,
      ContDiff ℝ ∞ fun y : Plane => topPath S B k (r, y) :=
    fun hB r hr => contDiff_slice_closed (smooth_topPath hB hS k) hr
  have hslice : ∀ r ∈ Icc 0 T,
      (iterD e (List.ofFn J) fun x => A.pot r S k x - A'.pot r S k x) = fun x => p (r, x) := by
    intro r hr
    rw [(hpP r hr).1, hJ, iterD_append]
    refine congrArg _ (funext fun x => ?_)
    change fderiv ℝ (fun y => topPath S A k (r, y) - topPath S A' k (r, y)) x (e j) = P (r, x)
    rw [fderiv_fun_sub ((htop h r hr).differentiable (by simp) x)
      ((htop h' r hr).differentiable (by simp) x), sub_apply, hP]
    dsimp only
    rw [topD_eq h hS j k hr, topD_eq h' hS j k hr]
  have hm : ∀ r ∈ Icc 0 T, MemLp (fun x => p (r, x)) 2 volume := fun r hr =>
    (hp.slice hT r hr).2 []
  obtain ⟨K, hK⟩ := hp.eLpNorm_sub_le hT
  refine ⟨fun t ht => hslice t ht ▸ hm t ht, ?_⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  refine (main_continuousOn_norm (p := 2) (f := fun t x => p (t, x)) hm hK).congr fun t ht => ?_
  rw [hslice t ht]

/-! ### The differential inequality -/

/-- The integrand on the right side of (10.4). -/
private noncomputable def mainH (N M : ℕ) (S : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ)
    (X X' : ℝ → ℝ → FEConfig) (σ : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t)) *
    ENNReal.ofReal (Real.log (S / σ t)) *
    (ENNReal.ofReal (σ t) + sqDistE0 N M S X X' A A' φ φ' t)

/-- `log (S / σ) ≥ 1` if `σ < S / 1000`. -/
private lemma main_one_le_log {S σ : ℝ} (h0 : 0 < σ) (h : σ < S / 1000) :
    1 ≤ Real.log (S / σ) := by
  have h1 : (1000 : ℝ) ≤ S / σ := by
    rw [le_div_iff₀ h0]; linarith only [h]
  rw [Real.le_log_iff_exp_le (by linarith only [h1])]
  exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h1

/-- The time derivative of the connection terms. -/
private lemma main_conn_bound {σ : ℝ} (h0 : 0 < σ) (hσ : σ < S / 1000) {t : ℝ} (ht : 0 ≤ t)
    {D Q g : ℝ≥0∞} {K Cd : ℝ≥0} (hD : D ^ 2 ≤ Cd * Q) :
    (K : ℝ≥0∞) * ENNReal.ofReal (Real.log (S / σ) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal σ + D ^ 2) ≤
      (K * (1 + Cd) : ℝ≥0) *
        ((g + ENNReal.ofReal (1 + t)) * ENNReal.ofReal (Real.log (S / σ)) *
          (ENNReal.ofReal σ + Q)) := by
  have hL := main_one_le_log h0 hσ
  have h1 : ENNReal.ofReal (Real.log (S / σ) ^ (1 / 2 : ℝ)) ≤
      (g + ENNReal.ofReal (1 + t)) * ENNReal.ofReal (Real.log (S / σ)) := by
    have h2 : Real.log (S / σ) ^ (1 / 2 : ℝ) ≤ Real.log (S / σ) := by
      conv_rhs => rw [← Real.rpow_one (Real.log (S / σ))]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have h3 : (1 : ℝ≥0∞) ≤ g + ENNReal.ofReal (1 + t) := by
      refine le_add_left ?_
      rw [ENNReal.one_le_ofReal]
      linarith only [ht]
    calc ENNReal.ofReal (Real.log (S / σ) ^ (1 / 2 : ℝ))
        ≤ 1 * ENNReal.ofReal (Real.log (S / σ)) := by
          rw [one_mul]; exact ENNReal.ofReal_le_ofReal h2
      _ ≤ _ := mul_le_mul' h3 le_rfl
  have h4 : ENNReal.ofReal σ + D ^ 2 ≤ (1 + Cd) * (ENNReal.ofReal σ + Q) := by
    rw [add_mul, one_mul]
    exact add_le_add le_self_add (hD.trans (mul_le_mul' le_rfl le_add_self))
  refine (mul_le_mul' (mul_le_mul' le_rfl h1) h4).trans_eq ?_
  push_cast
  ring

/-- **(10.4)** (`eq:diff-ineq`), the differential inequality for the weak distance, integrated in
time. -/
theorem sqDistE0_ineq {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N M : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hN : 2 ≤ N) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (σ : ℝ → ℝ), 0 < T →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    (∀ t ∈ Ioo 0 T, 0 < σ t ∧ σ t < S / 1000) → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
    sqDistE0 N M S X X' A A' φ φ' t₂ ≤ sqDistE0 N M S X X' A A' φ φ' t₁ +
      C * ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂),

        (eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t)) *
          ENNReal.ofReal (Real.log (S / σ t)) *
          (ENNReal.ofReal (σ t) + sqDistE0 N M S X X' A A' φ φ' t) := by
  obtain ⟨CH, hH⟩ := high_diff hlam hS N hM
  obtain ⟨CL, hL⟩ := low_diff hlam hS hM hMN
  obtain ⟨K4, h4⟩ := connFour_deriv hlam hS N M
  obtain ⟨KE, hE⟩ := connEnergy_deriv hlam hS N M
  obtain ⟨CS, hsc⟩ := scalar_diff hlam hS hM hN
  obtain ⟨Cd, h3⟩ := distPathE0_sq_le N M
  refine ⟨CH + CL + K4 * (1 + Cd) + KE * (1 + Cd) + CS,
    fun T A A' φ φ' X X' σ hT h h' hA hA' hd0 hd0' hσ t₁ h₁ t₂ h₂ => ?_⟩
  change _ ≤ _ + _ * ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂), mainH N M S A A' φ φ' X X' σ t
  set I := ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂), mainH N M S A A' φ φ' X X' σ t with hI
  have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  -- the high frequencies
  have p1 : highDiff N S A A' φ φ' t₂ ≤ highDiff N S A A' φ φ' t₁ + CH * I :=
    hH T A A' φ φ' X X' σ hT h h' hA hA' hd0 hd0' hσ t₁ h₁ t₂ h₂
  -- the Gauss tension field
  have p2 : ∀ t ∈ Icc 0 T, eLpNorm (fun x => (X t 0).G x - (X' t 0).G x) 2 volume =
      eLpNorm (fun x => (X 0 0).G x - (X' 0 0).G x) 2 volume := fun t ht =>
    eLpNorm_congr_ae ((h.G_ae_eq hT hS ht).sub (h'.G_ae_eq hT hS ht))
  -- the low frequencies
  have p3 : lowDiff M S A A' φ φ' t₂ ≤ lowDiff M S A A' φ φ' t₁ + CL * I := by
    refine (hL T A A' φ φ' X X' σ hT h h' hA hA' hd0 hd0' hσ t₁ h₁ t₂ h₂).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_mono fun t => ?_)))
    exact mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl
  -- the `L⁴` norm of the connection
  have m4 := fun k => main_four hlam hS hT h h' hA hA' k
  have e4 : ∀ t ∈ Icc 0 T,
      (∑ k, eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume ^ 2) =
        ENNReal.ofReal (connFour S A A' t) := by
    intro t ht
    unfold connFour
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((m4 k).1 t ht).eLpNorm_ne_top]
  have p4 : ENNReal.ofReal (connFour S A A' t₂) ≤
      ENNReal.ofReal (connFour S A A' t₁) + (K4 * (1 + Cd) : ℝ≥0) * I := by
    refine main_ftc ?_ (fun t ht => ?_) h₁ h₂
    · exact continuousOn_finsetSum _ fun k _ => (m4 k).2.pow 2
    obtain ⟨hσ0, hσS⟩ := hσ t ht
    obtain ⟨d1, d2⟩ := h4 T A A' φ φ' X X' t (σ t) h h' hA hA' ht hσ0 hσS
    exact ⟨d1, d2.trans (main_conn_bound hσ0 hσS ht.1.le
      (h3 lam T S A A' φ φ' X X' t hT hS h h' (Ioo_subset_Icc_self ht)))⟩
  -- the derivatives of the connection
  have mE := fun (m : ℕ) (k : Fin 2) (J : Fin (m + 1) → Fin 2) => main_energy hS hT h h' k m J
  have e5 : ∀ t ∈ Icc 0 T,
      (∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2,
        eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume ^ 2) =
        ENNReal.ofReal (connEnergy M S A A' t) := by
    intro t ht
    unfold connEnergy
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((mE m k J).1 t ht).eLpNorm_ne_top]
  have p5 : ENNReal.ofReal (connEnergy M S A A' t₂) ≤
      ENNReal.ofReal (connEnergy M S A A' t₁) + (KE * (1 + Cd) : ℝ≥0) * I := by
    refine main_ftc ?_ (fun t ht => ?_) h₁ h₂
    · exact continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun k _ =>
        continuousOn_finsetSum _ fun J _ => (mE m k J).2.pow 2
    obtain ⟨hσ0, hσS⟩ := hσ t ht
    obtain ⟨d1, d2⟩ := hE T A A' φ φ' X X' t (σ t) h h' hA hA' ht hσ0 hσS
    exact ⟨d1, d2.trans (main_conn_bound hσ0 hσS ht.1.le
      (h3 lam T S A A' φ φ' X X' t hT hS h h' (Ioo_subset_Icc_self ht)))⟩
  -- the scalar field in `L^∞`
  have p6 : eLpNorm (fun x => dslice φ t₂ S x - dslice φ' t₂ S x) ⊤ volume ^ 2 ≤
      eLpNorm (fun x => dslice φ t₁ S x - dslice φ' t₁ S x) ⊤ volume ^ 2 + CS * I := by
    set w : ℝ → Plane → ℂ := fun t x => dslice φ t S x - dslice φ' t S x with hw
    set E := eLpNorm (w t₁) ⊤ volume ^ 2 + CS * I with hEd
    have hcx : ∀ x, ContinuousOn (fun t => w t x) (Icc 0 T) := by
      intro x
      have : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
          IsSmoothDP lam T S B ψ Y → ContinuousOn (fun t => ψ (S, (t, x))) (Icc 0 T) := fun hB =>
        hB.smooth_φ.continuousOn.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          fun t ht => ⟨hSI, ht, mem_univ x⟩
      exact (this h).sub (this h')
    have hct : Continuous (w t₁) := by
      have : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
          IsSmoothDP lam T S B ψ Y → Continuous fun x => ψ (S, (t₁, x)) := fun hB =>
        hB.smooth_φ.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun x => ⟨hSI, h₁, mem_univ x⟩
      exact (this h).sub (this h')
    have hsup : ∀ x, ‖w t₁ x‖ₑ ≤ eLpNorm (w t₁) ⊤ volume := by
      intro x
      rw [eLpNorm_exponent_top hct.aestronglyMeasurable]
      by_contra hx
      rw [not_le] at hx
      have ho : IsOpen {y | eLpNormEssSup (w t₁) volume < ‖w t₁ y‖ₑ} :=
        isOpen_lt continuous_const hct.eNorm
      have h0 : volume {y | eLpNormEssSup (w t₁) volume < ‖w t₁ y‖ₑ} = 0 := by
        refine measure_mono_null ?_ (ae_iff.1 (eNorm_ae_le_eLpNormEssSup (w t₁) volume))
        intro y hy
        exact not_le.2 hy
      have h6 := (ho.measure_eq_zero_iff volume).1 h0
      exact (Set.eq_empty_iff_forall_notMem.1 h6 x) hx
    have hsq : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have hx : ∀ x, ‖w t₂ x‖ₑ ^ 2 ≤ E := by
      intro x
      have h5 : ENNReal.ofReal (‖w t₂ x‖ ^ 2) ≤ ENNReal.ofReal (‖w t₁ x‖ ^ 2) + CS * I := by
        refine main_ftc (F := fun t => ‖w t x‖ ^ 2) ((hcx x).norm.pow 2) (fun t ht => ?_) h₁ h₂
        obtain ⟨hσ0, hσS⟩ := hσ t ht
        obtain ⟨d1, d2⟩ := hsc T A A' φ φ' X X' t (σ t) x h h' hA hA' hd0 hd0' ht hσ0 hσS
        refine ⟨d1, d2.trans ?_⟩
        unfold mainH
        rw [mul_assoc, mul_assoc, ← mul_assoc (ENNReal.ofReal (1 + t))]
        exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)
      rw [← hsq, ← hsq] at h5
      exact h5.trans (add_le_add (pow_le_pow_left' (hsup x) 2) le_rfl)
    have hroot : ∀ x, ‖w t₂ x‖ₑ ≤ E ^ (1 / 2 : ℝ) := by
      intro x
      have := ENNReal.rpow_le_rpow (hx x) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this
    have hct2 : Continuous (w t₂) := by
      have : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
          IsSmoothDP lam T S B ψ Y → Continuous fun x => ψ (S, (t₂, x)) := fun hB =>
        hB.smooth_φ.continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun x => ⟨hSI, h₂, mem_univ x⟩
      exact (this h).sub (this h')
    have hle : eLpNorm (w t₂) ⊤ volume ≤ E ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_exponent_top hct2.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ hroot)
    refine (pow_le_pow_left' hle 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  -- the sum
  unfold sqDistE0
  rw [p2 t₂ h₂, p2 t₁ h₁, e4 t₂ h₂, e4 t₁ h₁, e5 t₂ h₂, e5 t₁ h₁]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add p1 le_rfl) p3) p4) p5)
    p6).trans_eq ?_
  simp only [ENNReal.coe_add]
  ring

end Magnetic
