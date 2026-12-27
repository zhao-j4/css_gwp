module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.ExtensionMap.Source
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Magnetic.ParabolicDifference
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Difference.Scalar.Translate
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.Gronwall
import css_gwp.Caloric.GradientSmoothing.L2
import css_gwp.Magnetic.Parabolic.Translate

/-!
# Parabolic smoothing for differences of caloric extensions at `s = S`

The difference estimate `lem:diff-smooth` applied to `𝐃φ` on the interval `(S/4, S)`: the
derivatives `δ𝐃^{(n+1)}φ(S)`, `n ≤ 3`, are controlled by `δ𝐃φ` on `[S/4, S)` and by the difference
of the connections at heat-time `S/4`. The bound is linear in the `L⁴` norm of the connections.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open ExtensionMapAux

/-! ### The estimate -/

/-- The `L^p` norm does not increase under a pointwise limit of continuous functions. -/
private theorem eLpNorm_le_of_tendsto_slice {T s₁ S : ℝ} {g : HPlane → ℂ}
    (hg : ContinuousOn g (slab T)) (hs₁ : 0 ≤ s₁) (hsS : s₁ < S) (hST : S < T) {M : ℝ≥0∞}
    (h : ∀ s ∈ Ioo s₁ S, eLpNorm (fun x : Plane => g (s, x)) 2 volume ≤ M) :
    eLpNorm (fun x : Plane => g (S, x)) 2 volume ≤ M := by
  have hcont : ∀ r ∈ Ioo 0 T, Continuous fun x : Plane => g (r, x) := fun r hr =>
    continuous_slice_of_continuousOn_slab hg hr
  have hS : S ∈ Ioo 0 T := ⟨hs₁.trans_lt hsS, hST⟩
  have : (𝓝[<] S).NeBot := inferInstance
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[<] S)
  have hmem : ∀ᶠ n in atTop, u n ∈ Ioo s₁ S := hu.eventually (Ioo_mem_nhdsLT hsS)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
  set v : ℕ → ℝ := fun n => u (n + N) with hv
  have hvm : ∀ n, v n ∈ Ioo s₁ S := fun n => hN _ (Nat.le_add_left _ _)
  have hvT : ∀ n, v n ∈ Ioo 0 T := fun n =>
    ⟨hs₁.trans_lt (hvm n).1, (hvm n).2.trans hST⟩
  have hvlim : Tendsto v atTop (𝓝 S) :=
    (hu.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  have hpt : ∀ x : Plane, Tendsto (fun n => g (v n, x)) atTop (𝓝 (g (S, x))) := by
    intro x
    have h1 : ContinuousAt g (S, x) := hg.continuousAt
      ((isOpen_slab T).mem_nhds ⟨hS, mem_univ _⟩)
    exact h1.tendsto.comp (hvlim.prodMk_nhds tendsto_const_nhds)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n x => g (v n, x))
    (fun n => (hcont _ (hvT n)).aestronglyMeasurable) (fun x => g (S, x))
    (hcont S hS).aestronglyMeasurable (Eventually.of_forall hpt)).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (h _ (hvm n))

/-! ### The data and the shifted fields -/

/-- A field on the half-space, translated in the heat-time by `S / 4`. -/
private noncomputable abbrev sh {Y : Type*} (S : ℝ) (f : HPlane → Y) : HPlane → Y :=
  fun z => f (z + (S / 4, 0))

/-- The size of the data: `(1 + β) (V + δ + α + G)`. -/
private noncomputable abbrev dataSize (β : ℝ≥0) (V δ α G : ℝ≥0∞) : ℝ≥0∞ := (1 + β) * (V + δ + α + G)

/-- Two smooth caloric extensions, flows up to a time `T > S`, with the bounds `β`, `V`, `δ`,
`α`, `G` for their connections at heat-time `S / 4` and for `δ𝐃φ` on `[S/4, S)`. -/
private structure ShiftData (lam S T : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ)
    (β : ℝ≥0) (V δ α G : ℝ≥0∞) : Prop where
  /-- The first extension. -/
  ext : IsSmoothExt lam S X A φ
  /-- The second extension. -/
  ext' : IsSmoothExt lam S X' A' φ'
  /-- The first flow. -/
  flow : IsCaloricFlow T X A φ
  /-- The second flow. -/
  flow' : IsCaloricFlow T X' A' φ'
  /-- The flows exist beyond `S`. -/
  lt : S < T
  /-- The `L⁴` norm of the connections. -/
  conn : ∑ k, (eLpNorm (fun x : Plane => A (S / 4, x) (ex k)) 4 volume +
    eLpNorm (fun x : Plane => A' (S / 4, x) (ex k)) 4 volume) ≤ β
  /-- The difference of `𝐃φ`. -/
  jet : ∀ s ∈ Ico (S / 4) S, jetDiff A A' 1 2 φ φ' s ≤ V
  /-- The difference of the magnetic fields. -/
  mag : eLpNorm (fun x : Plane => magField A (S / 4, x) - magField A' (S / 4, x)) 2 volume ≤ δ
  /-- The `L⁴` norm of the difference of the connections. -/
  conn4 : ∑ k, eLpNorm (fun x : Plane => A (S / 4, x) (ex k) - A' (S / 4, x) (ex k)) 4 volume ≤ α
  /-- The `L²` norm of the gradient of the difference of the connections. -/
  grad : ∑ j, ∑ k, eLpNorm (fun x : Plane => fderiv ℝ
    (fun y : Plane => A (S / 4, y) (ex k) - A' (S / 4, y) (ex k)) x (e j)) 2 volume ≤ G

/-- The bound `B` at level `n` for the shifted fields: on `δ` of order `n` uniformly in the
heat-time, and on `δ` of order `n + 1` in `L²_{ds/s}`. -/
private def LevelBound (S : ℝ) (A A' : HConn) (φ φ' : HPlane → ℂ) (n : ℕ) (B : ℝ≥0∞) : Prop :=
  (∀ r ∈ Ioo 0 (3 * S / 4), Tn (sh S A) (sh S A') (sh S φ) (sh S φ') n r ≤ B) ∧
    scaleNorm (Ioo 0 (3 * S / 4)) 2 (Tn (sh S A) (sh S A') (sh S φ) (sh S φ') (n + 1)) ≤ B

/-- The bound at level `n` with constant `C`, for all data. -/
private def LevelClaim (lam S : ℝ) (n : ℕ) (C : ℝ≥0) : Prop :=
  ∀ (T : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (β : ℝ≥0) (V δ α G : ℝ≥0∞),
    ShiftData lam S T X X' A A' φ φ' β V δ α G → LevelBound S A A' φ φ' n (C * dataSize β V δ α G)

/-- A bound for the derivatives of orders `≤ 6` of the shifted `𝐃φ` of one solution. -/
private def SmoothBound (lam S : ℝ) (Gc : ℝ≥0) : Prop :=
  ∀ (T : ℝ) (Z : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Z B ψ →
    IsCaloricFlow T Z B ψ → S < T → ∀ b ≤ 6, ∀ l : Fin 2, ∀ r ∈ Ioo 0 (3 * S / 4),
    parNorm (sh S B) 0 b 2 (covD (sh S B) (ex l) (sh S ψ)) r ≤
      Gc * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))

/-! ### Facts on one solution -/

/-- The smoothing estimates give a `SmoothBound`. -/
private lemma exists_smoothBound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) :
    ∃ Gc : ℝ≥0, SmoothBound lam S Gc := by
  choose Cg hCg using covD_smoothing_two
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set g : ℕ → ℝ≥0 := fun b => Cg b * 2 with hg
  refine ⟨∑ b ∈ Finset.range 7, g b, fun T Z B ψ hy hf hST b hb l r hr => ?_⟩
  obtain ⟨-, -, hFZ, hD, -⟩ := hy.basic hlam
  have hrc : r + S / 4 ∈ Ioo 0 S := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h1 : parNorm B 0 b 2 (covD B (ex l) ψ) (r + S / 4) ≤
      (∑ b ∈ Finset.range 7, g b : ℝ≥0) * σ := by
    refine (le_supNorm hrc).trans ((hCg b S Z B ψ hS hy.toFlow hFZ l).1.trans ?_)
    have h1 : g b ≤ ∑ b ∈ Finset.range 7, g b := Finset.single_le_sum (f := g)
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
    refine le_trans ?_ (mul_le_mul_left (ENNReal.coe_le_coe.2 h1) _)
    refine (mul_le_mul_right hD _).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← hσ, hg, ENNReal.coe_mul,
      ENNReal.coe_ofNat, mul_assoc]
  refine le_trans ?_ h1
  unfold parNorm
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (Finset.sum_le_sum fun J _ => ?_)
  · rw [zero_add]
    exact Real.rpow_le_rpow hr.1.le (by linarith) (by positivity)
  · refine le_of_eq (congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (funext fun x => ?_))
    unfold sh
    rw [heatShift_covD, heatShift_iterCovD]
    simp only [Prod.mk_add_mk, add_zero]

/-- The weight `s^{1/8}` only costs `S^{1/8}` on a sub-interval of `(0, S)`. -/
private lemma supNorm_parNorm_eighth_le {S S' : ℝ} (hS' : S' ≤ S) {B : HConn} {U : HPlane → ℂ}
    {m : ℕ} {Q : ℝ≥0∞} (h : ∀ r ∈ Ioo 0 S', parNorm B 0 m 2 U r ≤ Q) :
    supNorm (Ioo 0 S') (parNorm B (1 / 8) m 2 U) ≤ ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * Q := by
  refine supNorm_le fun r hr => ?_
  have e : parNorm B (1 / 8) m 2 U r =
      ENNReal.ofReal (r ^ (1 / 8 : ℝ)) * parNorm B 0 m 2 U r := by
    unfold parNorm
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
      zero_add]
  rw [e]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow hr.1.le (by linarith [hr.2]) (by norm_num))) (h r hr)

/-- The shifted scalar field solves the parabolic equation of the shifted connection. -/
private lemma parOp_sh_eq_zero {S T : ℝ} (hS : 0 < S) (hST : S < T) {B : HConn}
    {ψ : HPlane → ℂ} {Z : FEConfig} (hf : IsCaloricFlow T Z B ψ) :
    ∀ z ∈ slab (3 * S / 4), parOp (sh S B) (sh S ψ) z = 0 := by
  intro z hz
  have hc0 : (0 : ℝ) ≤ S / 4 := by positivity
  have hST' : S / 4 + 3 * S / 4 ≤ T := by linarith
  have e1 : covLap (sh S B) ex (sh S ψ) z = covLap B ex ψ (z + (S / 4, 0)) := by
    unfold covLap sh
    exact Finset.sum_congr rfl fun j _ => by rw [heatShift_covD, heatShift_covD]
  unfold parOp
  rw [e1]
  unfold sh
  rw [heatShift_covD]
  exact hf.eq _ (heatShift_mem_slab_shift hc0 hST' hz)

/-- The magnetic field at heat-time `S / 4` is bounded in `L²`. -/
private lemma eLpNorm_mag_quarter_le {lam S T : ℝ} (hlam : 0 < lam) (hS : 0 < S) (hST : S < T)
    {Z : FEConfig} {B : HConn} {ψ : HPlane → ℂ} (hy : IsSmoothExt lam S Z B ψ)
    (hf : IsCaloricFlow T Z B ψ) :
    eLpNorm (fun x : Plane => magField B (S / 4, x)) 2 volume ≤
      ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) :=
  (heatShift_eLpNorm_magField_slice_le hf ⟨by positivity, by linarith⟩).trans
    (hy.basic hlam).2.2.1

/-! ### Integrals with the weight `r^{-1/2}` -/

/-- `∫_0^S r^{-1/2} dr = 2 √S`. -/
private lemma lintegral_rpow_neg_half {S : ℝ} (hS : 0 < S) :
    ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) = 2 * ENNReal.ofReal (√S) := by
  rw [lintegral_Ioo_rpow_neg hS.le (by norm_num), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  refine congrArg ENNReal.ofReal ?_
  rw [Real.sqrt_eq_rpow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  ring

/-- `∫ r^{-1/2} f ≤ 2 √S sup f`. -/
private lemma lintegral_rpow_mul_le_of_le {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ r ∈ Ioo 0 S, f r ≤ B) :
    ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * f r ≤
      2 * ENNReal.ofReal (√S) * B := by
  refine (setLIntegral_mono' (g := fun r => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * B)
    measurableSet_Ioo fun r hr => mul_le_mul' le_rfl (h r hr)).trans_eq ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_rpow_neg_half hS]

/-- `∫ r^{-1/2} f ≤ √S ‖f‖_{L²_{ds/s}}`, by the Cauchy–Schwarz inequality. -/
private lemma lintegral_rpow_mul_le_of_scaleNorm {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo 0 S))) {B : ℝ≥0∞}
    (h : scaleNorm (Ioo 0 S) 2 f ≤ B) :
    ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * f r ≤ ENNReal.ofReal (√S) * B := by
  have hsq : ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * f r ≤
      scaleNorm (Ioo 0 S) 2 (fun r => ENNReal.ofReal (√r)) * scaleNorm (Ioo 0 S) 2 f := by
    refine lintegral_mul_inv_le measurableSet_Ioo (by fun_prop) hf fun r hr => le_of_eq ?_
    have h2 : ENNReal.ofReal (√r) * ENNReal.ofReal r⁻¹ =
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.rpow_neg hr.1.le,
        ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.sqrt_div_self]
    rw [← h2]
    ring
  refine hsq.trans ?_
  rw [scaleNorm_two_sqrt hS.le]
  exact mul_le_mul' le_rfl h

/-! ### The steps at level `n` -/

/-- The measurability of `Tn` for the shifted fields. -/
private lemma aemeasurable_Tn_sh {lam S T : ℝ} {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} {β : ℝ≥0} {V δ α G : ℝ≥0∞} (hS : 0 < S)
    (d : ShiftData lam S T X X' A A' φ φ' β V δ α G) (b : ℕ) :
    AEMeasurable (Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b)
      (volume.restrict (Ioo 0 (3 * S / 4))) := by
  have hc0 : (0 : ℝ) ≤ S / 4 := by positivity
  have hST' : S / 4 + 3 * S / 4 ≤ T := by linarith [d.lt]
  exact aemeasurable_parNormDiff (heatShift_ym d.flow.ym hc0 hST').smooth
    (heatShift_ym d.flow'.ym hc0 hST').smooth (heatShift_contDiffOn_shift d.flow.smooth hc0 hST')
    (heatShift_contDiffOn_shift d.flow'.smooth hc0 hST') _ _ _

/-- At level `0`, `Tn` is the difference of `𝐃φ`, which is at most `V`. -/
private lemma Tn_zero_sh_le {lam S T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    {β : ℝ≥0} {V δ α G : ℝ≥0∞} (d : ShiftData lam S T X X' A A' φ φ' β V δ α G) {r : ℝ}
    (hr : r ∈ Ioo 0 (3 * S / 4)) : Tn (sh S A) (sh S A') (sh S φ) (sh S φ') 0 r ≤ V := by
  have hrc : r + S / 4 ∈ Ico (S / 4) S := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have e : Tn (sh S A) (sh S A') (sh S φ) (sh S φ') 0 r = jetDiff A A' 1 2 φ φ' (r + S / 4) := by
    unfold Tn parNormDiff jetDiff
    have e0 : r ^ (-(1 / 2) + (((0 + 1 : ℕ)) : ℝ) / 2 : ℝ) = 1 := by norm_num
    rw [e0, ENNReal.ofReal_one, one_mul]
    refine Finset.sum_congr rfl fun J _ => congrArg (fun F : Plane → ℂ =>
      eLpNorm F 2 volume) (funext fun x => ?_)
    unfold sh
    rw [heatShift_iterCovD, heatShift_iterCovD]
    simp only [Prod.mk_add_mk, add_zero]
  rw [e]
  exact d.jet _ hrc

/-- The integrals `∫ r^{-1/2} Tn_b`, `b ≤ n`, from the bounds at the levels below `n`: at level
`0` by `V`, below `n` by the uniform bound, at `n` by the `L²_{ds/s}` bound of level `n - 1`. -/
private lemma lintegral_Tn_le {lam S T : ℝ} {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} {β : ℝ≥0} {V δ α G : ℝ≥0∞} (hS : 0 < S)
    (d : ShiftData lam S T X X' A A' φ φ' β V δ α G) {n : ℕ} {Cl : ℝ≥0} (hCl1 : 1 ≤ Cl)
    (hlow : ∀ m < n, LevelBound S A A' φ φ' m (Cl * dataSize β V δ α G)) :
    ∀ b ≤ n, ∫⁻ r in Ioo 0 (3 * S / 4), ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r ≤
      (ENNReal.ofReal (√(3 * S / 4)) * ENNReal.ofReal (√(3 * S / 4)) * 2 +
        ENNReal.ofReal (√(3 * S / 4)) * 2) * Cl * dataSize β V δ α G := by
  intro b hb
  set ρ := ENNReal.ofReal (√(3 * S / 4)) with hρ
  set Y := dataSize β V δ α G with hY
  have hS'0 : 0 < 3 * S / 4 := by positivity
  have hsup : (∀ r ∈ Ioo 0 (3 * S / 4), Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r ≤
        Cl * Y) → ∫⁻ r in Ioo 0 (3 * S / 4), ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r ≤ (ρ * ρ * 2 + ρ * 2) * Cl * Y := by
    intro hb'
    refine (lintegral_rpow_mul_le_of_le hS'0 hb').trans ?_
    rw [← hρ, mul_comm (2 : ℝ≥0∞), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have hVY : V ≤ Y :=
      (le_self_add.trans (le_self_add.trans le_self_add)).trans (le_mul_of_one_le_left' le_self_add)
    exact hsup fun r hr => (Tn_zero_sh_le d hr).trans
      (hVY.trans (le_mul_of_one_le_left' (by exact_mod_cast hCl1)))
  rcases hb.lt_or_eq with hbn | rfl
  · exact hsup (hlow b hbn).1
  have hprev := (hlow (b - 1) (by omega)).2
  rw [Nat.sub_add_cancel hb0] at hprev
  refine (lintegral_rpow_mul_le_of_scaleNorm hS'0 (aemeasurable_Tn_sh hS d b) hprev).trans ?_
  rw [← hρ, ← mul_assoc]
  refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
  exact le_trans (le_mul_of_one_le_right' one_le_two) le_add_self

/-- The difference of the source terms `N = (∂_s - Δ_A) 𝐃φ` in `L¹_{ds/s}`, from the integrals
`∫ r^{-1/2} Tn_b`. -/
private lemma exists_scaleNorm_source_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {Gc : ℝ≥0}
    (hGc : SmoothBound lam S Gc) : ∃ Cs : ℕ → ℝ≥0, ∀ (T : ℝ) (X X' : FEConfig) (A A' : HConn)
    (φ φ' : HPlane → ℂ) (β : ℝ≥0) (V δ α G : ℝ≥0∞),
    ShiftData lam S T X X' A A' φ φ' β V δ α G → ∀ m ≤ 3, ∀ K : ℝ≥0∞,
    (∀ b ≤ m, ∫⁻ r in Ioo 0 (3 * S / 4), ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r ≤ K * dataSize β V δ α G) →
    ∀ j : Fin 2,
    scaleNorm (Ioo 0 (3 * S / 4)) 1 (parNormDiff (sh S A) (sh S A') 1 m 2
        (parOp (sh S A) (covD (sh S A) (ex j) (sh S φ)))
        (parOp (sh S A') (covD (sh S A') (ex j) (sh S φ')))) ≤
      Cs m * ((m + 1 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (√(3 * S / 4)) * 2 * (Gc * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) +
          ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) * K) * dataSize β V δ α G := by
  choose Cs hCs using source_diff
  refine ⟨Cs, fun T X X' A A' φ φ' β V δ α G d m hm K hint j => ?_⟩
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set ρ := ENNReal.ofReal (√(3 * S / 4)) with hρ
  set Y := dataSize β V δ α G with hY
  set S' : ℝ := 3 * S / 4 with hS'
  have hS'0 : 0 < S' := by positivity
  have hσt : σ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc0 : (0 : ℝ) ≤ S / 4 := by positivity
  have hST' : S / 4 + S' ≤ T := by linarith [d.lt]
  have hcT : S / 4 ∈ Ioo 0 T := ⟨by positivity, by linarith [d.lt]⟩
  have hym := heatShift_ym (S' := S') d.flow.ym hc0 hST'
  have hym' := heatShift_ym (S' := S') d.flow'.ym hc0 hST'
  have hsφ : ContDiffOn ℝ ∞ (sh S φ) (slab S') :=
    heatShift_contDiffOn_shift d.flow.smooth hc0 hST'
  have hsφ' : ContDiffOn ℝ ∞ (sh S φ') (slab S') :=
    heatShift_contDiffOn_shift d.flow'.smooth hc0 hST'
  have hmag := heatShift_mag d.flow hcT hST'
  have hmag' := heatShift_mag d.flow' hcT hST'
  have hmem : ∀ {Z : FEConfig} {B : HConn} {ψ : HPlane → ℂ}, IsSmoothExt lam S Z B ψ →
      IsCaloricFlow T Z B ψ → MemLp (fun x : Plane => magField B (S / 4, x)) 2 volume :=
    fun hy hf => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((eLpNorm_mag_quarter_le hlam hS d.lt hy hf).trans_lt hσt.lt_top)
  have hδY : δ ≤ Y := (le_add_self.trans (le_self_add.trans le_self_add)).trans
    (le_mul_of_one_le_left' le_self_add)
  have hTm : ∀ b, AEMeasurable (Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b)
      (volume.restrict (Ioo 0 S')) := aemeasurable_Tn_sh hS d
  have hmT : AEMeasurable (parNormDiff (sh S A) (sh S A') 1 m 2
      (parOp (sh S A) (covD (sh S A) (ex j) (sh S φ)))
      (parOp (sh S A') (covD (sh S A') (ex j) (sh S φ')))) (volume.restrict (Ioo 0 S')) := by
    have hsm : ∀ {B : HConn} {ψ : HPlane → ℂ}, ContDiffOn ℝ ∞ B (slab S') →
        ContDiffOn ℝ ∞ ψ (slab S') → ContDiffOn ℝ ∞ (parOp B (covD B (ex j) ψ)) (slab S') :=
      fun hB hψ => contDiffOn_parOp (isOpen_slab S') hB
        (contDiffOn_covD (isOpen_slab S') hB hψ (ex j))
    exact aemeasurable_parNormDiff hym.smooth hym'.smooth (hsm hym.smooth hsφ)
      (hsm hym'.smooth hsφ') 1 m 2
  have hmb : ∀ b, AEMeasurable (fun r => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
      (δ * (Gc * σ) + σ * Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r))
      (volume.restrict (Ioo 0 S')) := fun b =>
    (show AEMeasurable (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)))
      (volume.restrict (Ioo 0 S')) by fun_prop).mul
        (aemeasurable_const.add ((hTm b).const_mul _))
  -- the source estimate at each heat-time
  have h1 : scaleNorm (Ioo 0 S') 1 (parNormDiff (sh S A) (sh S A') 1 m 2
        (parOp (sh S A) (covD (sh S A) (ex j) (sh S φ)))
        (parOp (sh S A') (covD (sh S A') (ex j) (sh S φ')))) ≤
      Cs m * ∑ b ∈ Finset.range (m + 1), ∫⁻ r in Ioo 0 S',
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
          (δ * (Gc * σ) + σ * Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r) := by
    rw [scaleNorm_one_eq hmT, ← lintegral_finsetSum' _ (fun b _ => hmb b),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)
    have h1 := hCs m S' (sh S A) (sh S A') _ _ (sh S φ) (sh S φ') hym hym' hmag hmag'
      (hmem d.ext d.flow) (hmem d.ext' d.flow') hsφ hsφ'
      (parOp_sh_eq_zero hS d.lt d.flow) (parOp_sh_eq_zero hS d.lt d.flow') r hr σ δ (Gc * σ)
      (eLpNorm_mag_quarter_le hlam hS d.lt d.ext' d.flow') d.mag
      (fun b hb l => hGc T X A φ d.ext d.flow d.lt b (by omega) l r hr) j
    refine (mul_le_mul_left h1 _).trans_eq ?_
    have h2 : ENNReal.ofReal (√r) * ENNReal.ofReal r⁻¹ =
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.rpow_neg hr.1.le,
        ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.sqrt_div_self]
    rw [← h2, ← Finset.mul_sum]
    ring
  -- each integral
  have hb : ∀ b ∈ Finset.range (m + 1), ∫⁻ r in Ioo 0 S',
      ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        (δ * (Gc * σ) + σ * Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r) ≤
        (ρ * 2 * (Gc * σ) + σ * K) * Y := by
    intro b hb
    have hbm : b ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    have e : (fun r => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
          (δ * (Gc * σ) + σ * Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r)) =
        fun r => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (δ * (Gc * σ)) +
          σ * (ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
            Tn (sh S A) (sh S A') (sh S φ) (sh S φ') b r) := by
      funext r
      ring
    rw [e, lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
      lintegral_const_mul' _ _ hσt, lintegral_rpow_neg_half hS'0, ← hρ]
    calc 2 * ρ * (δ * (Gc * σ)) + σ * _
        ≤ 2 * ρ * (Y * (Gc * σ)) + σ * (K * Y) := by
          exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' hδY le_rfl))
            (mul_le_mul' le_rfl (hint b hbm))
      _ = (ρ * 2 * (Gc * σ) + σ * K) * Y := by ring
  refine h1.trans ((mul_le_mul' le_rfl (Finset.sum_le_sum hb)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The data term of the parabolic difference estimate is at most `K (1 + β) (V + δ + α + G)`. -/
private lemma dataTerm_le {p q K a b g α G : ℝ≥0∞} {β : ℝ≥0} {V δ : ℝ≥0∞} (hp : p ≤ 1)
    (hq : q ≤ 1) (ha : a ≤ α) (hb : b ≤ β) (hg : g ≤ G) :
    p * K * (a + q * b * a + q * g) ≤ K * dataSize β V δ α G := by
  refine mul_le_mul' ((mul_le_mul' hp le_rfl).trans_eq (one_mul _)) ?_
  refine (add_le_add (add_le_add ha (mul_le_mul' (mul_le_mul' hq hb) ha))
    (mul_le_mul' hq hg)).trans ?_
  rw [one_mul, one_mul, dataSize]
  have e : α + β * α + G = (1 + β) * α + G := by ring
  rw [e]
  refine le_trans (add_le_add le_rfl (le_mul_of_one_le_left' (le_self_add :
    (1 : ℝ≥0∞) ≤ 1 + β))) ?_
  rw [← mul_add]
  exact mul_le_mul' le_rfl (add_le_add le_add_self le_rfl)

/-- The parabolic difference estimate applied to `𝐃_j φ` for the shifted fields, when the
source differences have size at most `Src · (1 + β) (V + δ + α + G)`. -/
private lemma exists_supNorm_add_scaleNorm_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    {Gc : ℝ≥0} (hGc : SmoothBound lam S Gc) (n : ℕ) (hn : n ≤ 3) :
    ∃ Cd : ℝ≥0, ∀ (T : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (β : ℝ≥0)
    (V δ α G : ℝ≥0∞), ShiftData lam S T X X' A A' φ φ' β V δ α G → ∀ (Src : ℝ≥0∞) (j : Fin 2),
    ∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 (3 * S / 4)) 1
        (parNormDiff (sh S A) (sh S A') 1 m 2 (parOp (sh S A) (covD (sh S A) (ex j) (sh S φ)))
          (parOp (sh S A') (covD (sh S A') (ex j) (sh S φ')))) ≤ Src * dataSize β V δ α G →
    supNorm (Ioo 0 (3 * S / 4)) (parNormDiff (sh S A) (sh S A') 0 n 2
          (covD (sh S A) (ex j) (sh S φ)) (covD (sh S A') (ex j) (sh S φ'))) +
        scaleNorm (Ioo 0 (3 * S / 4)) 2 (parNormDiff (sh S A) (sh S A') 0 (n + 1) 2
          (covD (sh S A) (ex j) (sh S φ)) (covD (sh S A') (ex j) (sh S φ'))) ≤
      Cd * (2 * (1 + Src + 2 * (2 * (ENNReal.ofReal (S ^ (1 / 8 : ℝ)) *
        (Gc * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)))) + 1))) * dataSize β V δ α G := by
  choose Cd hCd using parabolic_difference
  refine ⟨Cd n, fun T X X' A A' φ φ' β V δ α G d Src j hsrc => ?_⟩
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set K0 : ℝ≥0∞ := 2 * (ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * (Gc * σ)) + 1 with hK0
  set Y := dataSize β V δ α G with hY
  set S' : ℝ := 3 * S / 4 with hS'
  set c : ℝ := S / 4 with hc
  have hS'0 : 0 < S' := by positivity
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hST' : c + S' ≤ T := by linarith [d.lt]
  have hcT : c ∈ Ioo 0 T := ⟨by positivity, by linarith [d.lt]⟩
  have hym := heatShift_ym (S' := S') d.flow.ym hc0 hST'
  have hym' := heatShift_ym (S' := S') d.flow'.ym hc0 hST'
  have hsφ : ContDiffOn ℝ ∞ (sh S φ) (slab S') :=
    heatShift_contDiffOn_shift d.flow.smooth hc0 hST'
  have hsφ' : ContDiffOn ℝ ∞ (sh S φ') (slab S') :=
    heatShift_contDiffOn_shift d.flow'.smooth hc0 hST'
  have hcal : IsCaloric S' (sh S A) := fun z hz =>
    d.flow.caloric _ (heatShift_mem_slab_shift hc0 hST' hz)
  have hcal' : IsCaloric S' (sh S A') := fun z hz =>
    d.flow'.caloric _ (heatShift_mem_slab_shift hc0 hST' hz)
  have hmag := heatShift_mag d.flow hcT hST'
  have hmag' := heatShift_mag d.flow' hcT hST'
  have hK0t : K0 ≠ ⊤ := by
    have hσt : σ ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [hK0]
    finiteness
  have hK0' : ((K0.toNNReal : ℝ≥0) : ℝ≥0∞) = K0 := ENNReal.coe_toNNReal hK0t
  have hK0pos : 0 < K0.toNNReal :=
    ENNReal.toNNReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self)) hK0t
  have hbnd : ∀ m ≤ n + 2,
      supNorm (Ioo 0 S') (parNorm (sh S A) (1 / 8) m 2 (covD (sh S A) (ex j) (sh S φ))) +
        supNorm (Ioo 0 S') (parNorm (sh S A') (1 / 8) m 2 (covD (sh S A') (ex j) (sh S φ'))) ≤
        K0.toNNReal := by
    intro m hm
    have hS'S : S' ≤ S := by linarith
    rw [hK0', hK0, two_mul]
    exact (add_le_add
      (supNorm_parNorm_eighth_le hS'S fun r hr =>
        hGc T X A φ d.ext d.flow d.lt m (by omega) j r hr)
      (supNorm_parNorm_eighth_le hS'S fun r hr =>
        hGc T X' A' φ' d.ext' d.flow' d.lt m (by omega) j r hr)).trans le_self_add
  have hFS : ∀ {Z : FEConfig} {B : HConn} {ψ : HPlane → ℂ}, IsSmoothExt lam S Z B ψ →
      IsCaloricFlow T Z B ψ → eLpNorm (fun x : Plane => magField B (c, x)) 2 volume ≤
        ENNReal.ofReal (S' ^ (-(1 / 2) : ℝ)) := fun hy hf =>
    (eLpNorm_mag_quarter_le hlam hS d.lt hy hf).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hS'0 (by linarith) (by norm_num)))
  -- the traces at heat-time `S / 4`
  have hsA : ∀ {B : HConn} {ψ : HPlane → ℂ} {Z : FEConfig}, IsCaloricFlow T Z B ψ →
      ∀ k : Fin 2, ContDiff ℝ ∞ fun x : Plane => B (c, x) (ex k) := fun hf k =>
    contDiff_slice (hf.ym.smooth.clm_apply contDiffOn_const) hcT
  have hweak : ∀ i k, HasWeakDeriv univ (e i)
      (fun x => A (c, x) (ex k) - A' (c, x) (ex k))
      (fun x => fderiv ℝ (fun y : Plane => A (c, y) (ex k) - A' (c, y) (ex k)) x (e i)) :=
    fun i k => hasWeakDeriv_of_contDiffOn isOpen_univ
      (((hsA d.flow k).sub (hsA d.flow' k)).of_le (by simp)).contDiffOn (e i)
  have htr : ∀ {B : HConn} {ψ : HPlane → ℂ} {Z : FEConfig}, IsCaloricFlow T Z B ψ →
      (∀ k, HasTrace 1 (fun z => sh S B z (ex k)) fun x => B (c, x) (ex k)) ∧
      HasTrace 2 (covD (sh S B) (ex j) (sh S ψ)) (fun x => covD B (ex j) ψ (c, x)) := by
    intro B ψ Z hf
    refine ⟨fun k => hasTrace_translate hcT
      (hf.ym.smooth.clm_apply contDiffOn_const).continuousOn 1, ?_⟩
    unfold sh
    rw [heatShift_covD]
    exact hasTrace_translate hcT
      (contDiffOn_covD (isOpen_slab T) hf.ym.smooth hf.smooth (ex j)).continuousOn 2
  have hpd := hCd n S' (sh S A) (sh S A') _ _ (fun k x => A (c, x) (ex k))
    (fun k x => A' (c, x) (ex k))
    (fun i k x => fderiv ℝ (fun y : Plane => A (c, y) (ex k) - A' (c, y) (ex k)) x (e i))
    (covD (sh S A) (ex j) (sh S φ)) (covD (sh S A') (ex j) (sh S φ'))
    (parOp (sh S A) (covD (sh S A) (ex j) (sh S φ)))
    (parOp (sh S A') (covD (sh S A') (ex j) (sh S φ'))) (fun x => covD A (ex j) φ (c, x))
    (fun x => covD A' (ex j) φ' (c, x)) K0.toNNReal hS'0 hK0pos hym hym' hcal hcal' hmag
    hmag' (hFS d.ext d.flow) (hFS d.ext' d.flow') (htr d.flow).1 (htr d.flow').1 hweak
    (contDiffOn_covD (isOpen_slab S') hym.smooth hsφ (ex j))
    (contDiffOn_covD (isOpen_slab S') hym'.smooth hsφ' (ex j))
    (fun _ _ => rfl) (fun _ _ => rfl) (htr d.flow).2 (htr d.flow').2 hbnd
  refine hpd.trans ?_
  rw [mul_assoc (Cd n : ℝ≥0∞)]
  refine mul_le_mul' le_rfl ?_
  have hVY : V ≤ Y :=
    (le_self_add.trans (le_self_add.trans le_self_add)).trans (le_mul_of_one_le_left' le_self_add)
  have h0 : eLpNorm (fun x => covD A (ex j) φ (c, x) - covD A' (ex j) φ' (c, x)) 2 volume ≤
      Y := by
    refine le_trans ?_ ((d.jet c ⟨le_rfl, by linarith⟩).trans hVY)
    unfold jetDiff
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun J : Fin 1 → Fin 2 => eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) φ (c, x) - iterCovD A' ex (List.ofFn J) φ' (c, x))
        2 volume) (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j))
    simp [List.ofFn_succ, iterCovD]
  have hS'1 : S' ≤ 1 := by
    have := (d.ext.basic hlam).2.1
    linarith
  have hpow : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal (S' ^ a) ≤ 1 := fun a ha =>
    ENNReal.ofReal_le_one.2 (Real.rpow_le_one hS'0.le hS'1 ha)
  have hdata := dataTerm_le (V := V) (δ := δ) (K := (K0.toNNReal : ℝ≥0∞))
    (hpow (1 / 8) (by norm_num)) (hpow (1 / 4) (by norm_num)) d.conn4 d.conn d.grad
  rw [← hY] at hdata
  nth_rewrite 2 [hK0'] at hdata
  refine (add_le_add (add_le_add h0 hsrc) hdata).trans ?_
  have e : 2 * (1 + Src + 2 * K0) * Y =
      (Y + Src * Y + K0 * Y) + (Y + Src * Y + 3 * (K0 * Y)) := by
    ring
  rw [e]
  exact le_self_add

/-- **The induction on the level**: the bound at level `n ≤ 3` for the shifted fields. -/
private lemma exists_levelClaim {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) :
    ∀ n ≤ 3, ∃ C : ℝ≥0, LevelClaim lam S n C := by
  obtain ⟨Gc, hGc⟩ := exists_smoothBound hlam hS
  obtain ⟨Cs, hCs⟩ := exists_scaleNorm_source_le hlam hS hGc
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set ρ : ℝ≥0∞ := ENNReal.ofReal (√(3 * S / 4)) with hρ
  set K0 : ℝ≥0∞ := 2 * (ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * (Gc * σ)) + 1 with hK0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  -- Step 1: one constant for all the lower levels
  have ih' : ∃ Cl : ℝ≥0, 1 ≤ Cl ∧ ∀ m < n, LevelClaim lam S m Cl := by
    have : ∀ m : Fin n, ∃ C : ℝ≥0, LevelClaim lam S m C := fun m => ih m m.2 (by omega)
    choose c hc using this
    refine ⟨1 + ∑ m, c m, le_self_add,
      fun m hm T X X' A A' φ φ' β V δ α G d => ?_⟩
    have hle : (c ⟨m, hm⟩ : ℝ≥0∞) * dataSize β V δ α G ≤
        ((1 + ∑ m, c m : ℝ≥0) : ℝ≥0∞) * dataSize β V δ α G := by
      refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
      exact (Finset.single_le_sum (f := c) (fun _ _ => zero_le)
        (Finset.mem_univ _)).trans le_add_self
    obtain ⟨p, q⟩ := hc ⟨m, hm⟩ T X X' A A' φ φ' β V δ α G d
    exact ⟨fun r hr => (p r hr).trans hle, q.trans hle⟩
  obtain ⟨Cl, hCl1, hCl⟩ := ih'
  obtain ⟨Cd, hCd⟩ := exists_supNorm_add_scaleNorm_le hlam hS hGc n hn
  -- Step 2: the constant at level `n`
  set I : ℝ≥0∞ := ρ * 2 * (Gc * σ) + σ * ((ρ * ρ * 2 + ρ * 2) * Cl) with hI
  set Src : ℝ≥0∞ := ∑ m ∈ Finset.range (n + 1), Cs m * ((m + 1 : ℕ) : ℝ≥0∞) * I with hSrc
  set E : ℝ≥0∞ := Cd * (2 * (1 + Src + 2 * K0)) with hE
  have hEt : E ≠ ⊤ := by
    have hσt : σ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hρt : ρ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hIt : I ≠ ⊤ := by
      simp only [hI]
      finiteness
    have : Src ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => by finiteness
    have hK0t : K0 ≠ ⊤ := by
      simp only [hK0]
      finiteness
    simp only [hE]
    finiteness
  refine ⟨(2 * E).toNNReal, fun T X X' A A' φ φ' β V δ α G d => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEt)]
  set Y := dataSize β V δ α G with hY
  -- Step 3: the integrals of the lower orders, then the source terms
  have hint := lintegral_Tn_le hS d hCl1 (n := n)
    (fun m hm => hCl m hm T X X' A A' φ φ' β V δ α G d)
  -- Step 4: the parabolic difference estimate for `𝐃_j φ`
  have hmain : ∀ j : Fin 2,
      supNorm (Ioo 0 (3 * S / 4)) (parNormDiff (sh S A) (sh S A') 0 n 2
          (covD (sh S A) (ex j) (sh S φ)) (covD (sh S A') (ex j) (sh S φ'))) +
        scaleNorm (Ioo 0 (3 * S / 4)) 2 (parNormDiff (sh S A) (sh S A') 0 (n + 1) 2
          (covD (sh S A) (ex j) (sh S φ)) (covD (sh S A') (ex j) (sh S φ'))) ≤ E * Y := by
    intro j
    refine hCd T X X' A A' φ φ' β V δ α G d Src j ?_
    rw [hSrc, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    exact hCs T X X' A A' φ φ' β V δ α G d m (by omega) _
      (fun b hb => hint b (hb.trans hmn)) j
  -- Step 5: assemble the two components
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [Tn_eq, Fin.sum_univ_two, mul_assoc, two_mul]
    exact add_le_add ((le_supNorm hr).trans (le_self_add.trans (hmain 0)))
      ((le_supNorm hr).trans (le_self_add.trans (hmain 1)))
  · have e : Tn (sh S A) (sh S A') (sh S φ) (sh S φ') (n + 1) = ∑ j : Fin 2,
        parNormDiff (sh S A) (sh S A') 0 (n + 1) 2 (covD (sh S A) (ex j) (sh S φ))
          (covD (sh S A') (ex j) (sh S φ')) := by
      funext s
      rw [Tn_eq, Finset.sum_apply]
    unfold scaleNorm
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [Fin.sum_univ_two, mul_assoc, two_mul]
    exact add_le_add (le_add_self.trans (hmain 0)) (le_add_self.trans (hmain 1))

/-! ### The passage to `s = S` -/

/-- A uniform bound `Z` at level `n` on `(0, 3S/4)` gives the bound at `s = S` for the derivatives
of order `n + 1`, by passing to the limit. -/
private lemma jetDiff_end_of_bound {S T : ℝ} (hS : 0 < S) (hST : S < T) {X X' : FEConfig}
    {A A' : HConn} {φ φ' : HPlane → ℂ} (h : IsCaloricFlow T X A φ)
    (h' : IsCaloricFlow T X' A' φ') {n : ℕ} {Z : ℝ≥0∞}
    (hsup : ∀ r ∈ Ioo 0 (3 * S / 4), Tn (sh S A) (sh S A') (sh S φ) (sh S φ') n r ≤ Z) :
    jetDiff A A' (n + 1) 2 φ φ' S ≤
      Fintype.card (Fin (n + 1) → Fin 2) * (ENNReal.ofReal ((S / 4) ^ ((n : ℝ) / 2))⁻¹ * Z) := by
  set w : ℝ := (S / 4) ^ ((n : ℝ) / 2) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hword : ∀ J : Fin (n + 1) → Fin 2, eLpNorm (fun x : Plane =>
      iterCovD A ex (List.ofFn J) φ (S, x) - iterCovD A' ex (List.ofFn J) φ' (S, x))
      2 volume ≤ ENNReal.ofReal w⁻¹ * Z := by
    intro J
    refine eLpNorm_le_of_tendsto_slice (T := T) (s₁ := S / 2)
      (g := fun z => iterCovD A ex (List.ofFn J) φ z - iterCovD A' ex (List.ofFn J) φ' z)
      ((contDiffOn_iterCovD (isOpen_slab T) h.ym.smooth h.smooth ex _).continuousOn.sub
        (contDiffOn_iterCovD (isOpen_slab T) h'.ym.smooth h'.smooth ex _).continuousOn)
      (by positivity) (by linarith) hST fun s hs => ?_
    have hr : s - S / 4 ∈ Ioo 0 (3 * S / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := hsup _ hr
    unfold Tn parNormDiff at h1
    have e0 : -(1 / 2) + (((n + 1 : ℕ)) : ℝ) / 2 = (n : ℝ) / 2 := by
      push_cast
      ring
    rw [e0] at h1
    have h2 := (mul_le_mul' (le_refl _) (Finset.single_le_sum
      (f := fun J : Fin (n + 1) → Fin 2 => eLpNorm (fun x : Plane =>
        iterCovD (sh S A) ex (List.ofFn J) (sh S φ) (s - S / 4, x) -
          iterCovD (sh S A') ex (List.ofFn J) (sh S φ') (s - S / 4, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ J))).trans h1
    have e1 : (fun x : Plane => iterCovD (sh S A) ex (List.ofFn J) (sh S φ) (s - S / 4, x) -
          iterCovD (sh S A') ex (List.ofFn J) (sh S φ') (s - S / 4, x)) =
        fun x => iterCovD A ex (List.ofFn J) φ (s, x) -
          iterCovD A' ex (List.ofFn J) φ' (s, x) := by
      funext x
      unfold sh
      rw [heatShift_iterCovD, heatShift_iterCovD]
      simp only [Prod.mk_add_mk, sub_add_cancel, add_zero]
    rw [e1] at h2
    have hws : ENNReal.ofReal w ≤ ENNReal.ofReal ((s - S / 4) ^ ((n : ℝ) / 2)) :=
      ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity) (by linarith [hs.1]) (by positivity))
    have hinv : ENNReal.ofReal w⁻¹ * ENNReal.ofReal w = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hw0.le), inv_mul_cancel₀ hw0.ne',
        ENNReal.ofReal_one]
    calc eLpNorm (fun x => iterCovD A ex (List.ofFn J) φ (s, x) -
          iterCovD A' ex (List.ofFn J) φ' (s, x)) 2 volume
        = ENNReal.ofReal w⁻¹ * (ENNReal.ofReal w * eLpNorm (fun x =>
            iterCovD A ex (List.ofFn J) φ (s, x) -
              iterCovD A' ex (List.ofFn J) φ' (s, x)) 2 volume) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal w⁻¹ * Z := mul_le_mul' le_rfl ((mul_le_mul' hws le_rfl).trans h2)
  unfold jetDiff
  refine (Finset.sum_le_card_nsmul _ _ _ fun J _ => hword J).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ]

/-- **Parabolic smoothing for `δ𝐃φ` at `s = S`**, with a bound which is linear in the `L⁴` norm
`β` of the two connections at heat-time `S/4`. -/
theorem exists_jetDiff_end_le {lam S : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' → ∀ (β : ℝ≥0) (V δ α G : ℝ≥0∞),
    ∑ k, (eLpNorm (fun x : Plane => A (S / 4, x) (ex k)) 4 volume +
      eLpNorm (fun x : Plane => A' (S / 4, x) (ex k)) 4 volume) ≤ β →
    (∀ s ∈ Ico (S / 4) S, jetDiff A A' 1 2 φ φ' s ≤ V) →
    eLpNorm (fun x : Plane => magField A (S / 4, x) - magField A' (S / 4, x)) 2 volume ≤ δ →
    ∑ k, eLpNorm (fun x : Plane => A (S / 4, x) (ex k) - A' (S / 4, x) (ex k)) 4 volume ≤ α →
    ∑ j, ∑ k, eLpNorm (fun x : Plane => fderiv ℝ
      (fun y : Plane => A (S / 4, y) (ex k) - A' (S / 4, y) (ex k)) x (e j)) 2 volume ≤ G →
    ∀ n ≤ 3, jetDiff A A' (n + 1) 2 φ φ' S ≤ C * (1 + β) * (V + δ + α + G) := by
  by_cases hS : 0 < S
  swap
  · exact ⟨0, fun X X' A A' φ φ' hx => absurd (hx.basic hlam).1 hS⟩
  -- Step 1: the bounds for the shifted fields, and the passage to `s = S`, for each `n ≤ 3`
  have key : ∀ n ≤ 3, ∃ C : ℝ≥0, ∀ (T : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ)
      (β : ℝ≥0) (V δ α G : ℝ≥0∞), ShiftData lam S T X X' A A' φ φ' β V δ α G →
      jetDiff A A' (n + 1) 2 φ φ' S ≤ C * dataSize β V δ α G := by
    intro n hn
    obtain ⟨C, hC⟩ := exists_levelClaim hlam hS n hn
    refine ⟨Fintype.card (Fin (n + 1) → Fin 2) * (((S / 4) ^ ((n : ℝ) / 2))⁻¹.toNNReal * C),
      fun T X X' A A' φ φ' β V δ α G d => ?_⟩
    refine (jetDiff_end_of_bound hS d.lt d.flow d.flow'
      (hC T X X' A A' φ φ' β V δ α G d).1).trans_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc, mul_assoc]
    rfl
  -- Step 2: one constant for all `n`
  choose c hc using fun m : Fin 4 => key m (by omega)
  refine ⟨∑ m, c m, fun X X' A A' φ φ' hx hx' β V δ α G hβ hV hδ hα hG n hn => ?_⟩
  obtain ⟨T1, hT1, f1⟩ := hx.flow
  obtain ⟨T2, hT2, f2⟩ := hx'.flow
  have d : ShiftData lam S (min T1 T2) X X' A A' φ φ' β V δ α G :=
    ⟨hx, hx', f1.mono (min_le_left T1 T2), f2.mono (min_le_right T1 T2), lt_min hT1 hT2,
      hβ, hV, hδ, hα, hG⟩
  refine (hc ⟨n, by omega⟩ _ X X' A A' φ φ' β V δ α G d).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
  exact Finset.single_le_sum (f := c) (fun _ _ => zero_le) (Finset.mem_univ _)

end Magnetic
