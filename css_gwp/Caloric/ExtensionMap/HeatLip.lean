module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.Gronwall
import css_gwp.Caloric.GradientSmoothing.L2
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Caloric.ExtensionMap.Source
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.ParabolicDifference
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The caloric extension map: parabolic smoothing for the differences of `𝐃φ`

For two caloric extensions, `U_j = 𝐃_j φ` and `U'_j = 𝐃'_j φ'` solve covariant heat equations with
sources `N_j = -2i F_{jl} 𝐃_l φ`. The difference estimate of Section 2 is applied to each `j`; the
source is split as `δF · 𝐃φ + F' · δ𝐃φ`. At order zero the second term is absorbed by Grönwall's
inequality, and at higher orders it is controlled by the previous orders.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open ExtensionMapAux

variable {S : ℝ}

/-! ### Predicates for the inputs of the induction -/

/-- `‖(s^{1/2}𝐃)^{(b)} 𝐃φ‖₂ ≤ G S^{-1/2}` for `b ≤ n + 2`, for every extension. -/
private def SmoothBd (lam S : ℝ) (n : ℕ) (G : ℝ≥0∞) : Prop :=
  ∀ {Y : FEConfig} {B : HConn} {ψ : HPlane → ℂ}, IsSmoothExt lam S Y B ψ →
    ∀ b ≤ n + 2, ∀ l : Fin 2, ∀ r ∈ Ioo 0 S,
      parNorm B 0 b 2 (covD B (ex l) ψ) r ≤ G * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))

/-- The difference estimate of Section 2 for `δ𝐃_j φ` on `(0, T)`, `T ≤ S`, with constants
`Cd` and `Z`. -/
private def DiffEst (lam S : ℝ) (K : ℝ≥0) (n : ℕ) (Cd : ℝ≥0) (Z : ℝ≥0∞) : Prop :=
  ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K →
    ∀ T ∈ Ioc 0 S, ∀ j : Fin 2,
    supNorm (Ioo 0 T) (parNormDiff A A' 0 n 2 (covD A (ex j) φ) (covD A' (ex j) φ')) +
      scaleNorm (Ioo 0 T) 2
        (parNormDiff A A' 0 (n + 1) 2 (covD A (ex j) φ) (covD A' (ex j) φ')) ≤
      Cd * (distDφ X X' + (∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 T) 1
        (parNormDiff A A' 1 m 2 (parOp A (covD A (ex j) φ)) (parOp A' (covD A' (ex j) φ')))) +
        Z * distA X X')

/-- The source differences, integrated, are controlled by `T_b`, `b ≤ m`. -/
private def SourceEst (lam S : ℝ) (n : ℕ) (G : ℝ≥0∞) (Cs : ℕ → ℝ≥0) : Prop :=
  ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' → ∀ m ≤ n, ∀ T ∈ Ioc 0 S, ∀ j : Fin 2,
    scaleNorm (Ioo 0 T) 1
        (parNormDiff A A' 1 m 2 (parOp A (covD A (ex j) φ)) (parOp A' (covD A' (ex j) φ'))) ≤
      Cs m * ∑ b ∈ Finset.range (m + 1), ∫⁻ r in Ioo 0 T,
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
          (distA X X' * (G * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) +
            ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' b r)

/-- The conclusion of `heat_lip_Ioo`, with a given bound `C`. -/
private def TnBound (lam S : ℝ) (K : ℝ≥0) (n : ℕ) (C : ℝ≥0) : Prop :=
  ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K →
    supNorm (Ioo 0 S) (Tn A A' φ φ' n) + scaleNorm (Ioo 0 S) 2 (Tn A A' φ φ' (n + 1)) ≤
      C * (distDφ X X' + distA X X')

/-! ### Real-variable facts -/

/-- `S^{-1/2} √S = 1`. -/
private theorem ofReal_rpow_neg_half_mul_sqrt {S : ℝ} (hS : 0 < S) :
    ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (√S) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hS.le _), Real.sqrt_eq_rpow,
    ← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]

/-- `√r r⁻¹ = r^{-1/2}`. -/
private theorem ofReal_sqrt_mul_inv {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (√r) * ENNReal.ofReal r⁻¹ = ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.rpow_neg hr.le,
    ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.sqrt_div_self]

/-- `∫_0^T r^{-1/2} dr ≤ 2 √S` for `T ≤ S`. -/
private theorem lintegral_rpow_neg_half_le {S T : ℝ} (hT : T ∈ Ioc 0 S) :
    ∫⁻ r in Ioo 0 T, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) ≤ 2 * ENNReal.ofReal (√S) := by
  rw [lintegral_Ioo_rpow_neg hT.1.le (by norm_num), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : T ^ (1 - 1 / 2 : ℝ) = √T := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [h1, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have h2 := Real.sqrt_le_sqrt hT.2
  linarith

/-- If `x ≤ a + ∫_0^T f` for every `T ∈ (s, S)` and `f ≤ R` on `(s, S)`, then
`x ≤ a + ∫_0^s f`. -/
private theorem le_add_lintegral_of_forall_right {x a R : ℝ≥0∞} {f : ℝ → ℝ≥0∞} {s S : ℝ}
    (hs : s ∈ Ioo 0 S) (hR : R ≠ ⊤) (hf : ∀ r ∈ Ioo s S, f r ≤ R)
    (h : ∀ T ∈ Ioo s S, x ≤ a + ∫⁻ r in Ioo 0 T, f r) : x ≤ a + ∫⁻ r in Ioo 0 s, f r := by
  have h8 : ∀ T ∈ Ioo s S, x ≤ a + (∫⁻ r in Ioo 0 s, f r) + R * ENNReal.ofReal (T - s) := by
    intro T hT
    refine (h T hT).trans ?_
    rw [add_assoc]
    refine add_le_add_right ?_ _
    rw [← Ioc_union_Ioo_eq_Ioo hs.1.le hT.1]
    refine (lintegral_union_le _ _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    · refine (setLIntegral_mono measurable_const (g := fun _ => R) fun r (hr : r ∈ Ioo s T) =>
        hf r ⟨hr.1, hr.2.trans hT.2⟩).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioo]
  have hlim : Tendsto (fun T => a + (∫⁻ r in Ioo 0 s, f r) + R * ENNReal.ofReal (T - s))
      (𝓝[>] s) (𝓝 (a + ∫⁻ r in Ioo 0 s, f r)) := by
    have h9 : Tendsto (fun T => ENNReal.ofReal (T - s)) (𝓝[>] s) (𝓝 0) := by
      have : Tendsto (fun T => ENNReal.ofReal (T - s)) (𝓝 s) (𝓝 (ENNReal.ofReal (s - s))) :=
        ENNReal.tendsto_ofReal (tendsto_id.sub_const s)
      rw [sub_self, ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h9 (Or.inr hR))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hs.2] with T hT using h8 T hT

/-! ### The steps -/

/-- Covariant smoothing for one extension: a finite `G` with `SmoothBd`. -/
private theorem exists_smoothBd {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n : ℕ) :
    ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ SmoothBd lam S n G := by
  choose Cg hCg using covD_smoothing_two
  set g : ℕ → ℝ≥0∞ := fun b => Cg b * 2 with hg
  refine ⟨∑ b ∈ Finset.range (n + 3), g b,
    ENNReal.sum_ne_top.2 fun b _ => by simp only [hg]; finiteness, ?_⟩
  intro Y B ψ hy b hb l r hr
  obtain ⟨-, -, hF, hD, -⟩ := hy.basic hlam
  refine (le_supNorm hr).trans ((hCg b S Y B ψ hS hy.toFlow hF l).1.trans ?_)
  have h1 : g b ≤ ∑ b ∈ Finset.range (n + 3), g b :=
    Finset.single_le_sum (f := g) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  refine le_trans ?_ (mul_le_mul_left h1 _)
  refine (mul_le_mul_right hD _).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hg, mul_assoc]

/-- The smoothing bound with the weight `s^{1/8}`, on `(0, T)`, `T ≤ S`. -/
private theorem supNorm_weighted_le {lam S : ℝ} {n : ℕ} {G : ℝ≥0∞} (hsm : SmoothBd lam S n G)
    {Y : FEConfig} {B : HConn} {ψ : HPlane → ℂ} (hy : IsSmoothExt lam S Y B ψ) {T : ℝ}
    (hT : T ≤ S) {m : ℕ} (hm : m ≤ n + 2) (l : Fin 2) :
    supNorm (Ioo 0 T) (parNorm B (1 / 8) m 2 (covD B (ex l) ψ)) ≤
      ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * (G * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) := by
  refine supNorm_le fun r hr => ?_
  have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans_le hT⟩
  have e : parNorm B (1 / 8) m 2 (covD B (ex l) ψ) r =
      ENNReal.ofReal (r ^ (1 / 8 : ℝ)) * parNorm B 0 m 2 (covD B (ex l) ψ) r := by
    unfold parNorm
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
      zero_add]
  rw [e]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow hr.1.le hrS.2.le (by norm_num))) (hsm hy m hm l r hrS)

/-- Step 2: the difference estimate of Section 2, applied to each `j`. -/
private theorem exists_diffEst {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ)
    {G : ℝ≥0∞} (hGt : G ≠ ⊤) (hsm : SmoothBd lam S n G) :
    ∃ (Cd : ℝ≥0) (Z : ℝ≥0∞), Z ≠ ⊤ ∧ DiffEst lam S K n Cd Z := by
  obtain ⟨Cd, hCd⟩ := parabolic_difference n
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  have hσt : σ ≠ ⊤ := ENNReal.ofReal_ne_top
  set Kp : ℝ≥0∞ := 1 + 2 * (ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * (G * σ)) with hKp
  have hKpt : Kp ≠ ⊤ := by
    simp only [hKp]
    finiteness
  set Kn : ℝ≥0 := Kp.toNNReal with hKn
  have hKnc : (Kn : ℝ≥0∞) = Kp := ENNReal.coe_toNNReal hKpt
  have hKn0 : 0 < Kn := ENNReal.toNNReal_pos (by simp [hKp]) hKpt
  set Z : ℝ≥0∞ := ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * Kp *
    (1 + ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * K + ENNReal.ofReal (S ^ (1 / 4 : ℝ))) with hZ
  have hZt : Z ≠ ⊤ := by
    simp only [hZ]
    finiteness
  refine ⟨Cd, Z, hZt, ?_⟩
  intro X X' A A' φ φ' hx hx' hK T hT j
  obtain ⟨-, -, hF, -, -⟩ := hx.basic hlam
  obtain ⟨-, -, hF', -, -⟩ := hx'.basic hlam
  have h := hx.toFlow.mono hT.2
  have h' := hx'.toFlow.mono hT.2
  have hTσ : σ ≤ ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hT.1 hT.2 (by norm_num))
  have hweak : ∀ i k, HasWeakDeriv univ (e i) (fun x => X.a k x - X'.a k x)
      (fun x => X.da i k x - X'.da i k x) := fun i k => (X.weak_da i k).sub (X'.weak_da i k)
  have hUs : ContDiffOn ℝ ∞ (covD A (ex j) φ) (slab T) :=
    contDiffOn_covD (isOpen_slab T) h.ym.smooth h.smooth (ex j)
  have hUs' : ContDiffOn ℝ ∞ (covD A' (ex j) φ') (slab T) :=
    contDiffOn_covD (isOpen_slab T) h'.ym.smooth h'.smooth (ex j)
  have hbnd : ∀ m ≤ n + 2,
      supNorm (Ioo 0 T) (parNorm A (1 / 8) m 2 (covD A (ex j) φ)) +
        supNorm (Ioo 0 T) (parNorm A' (1 / 8) m 2 (covD A' (ex j) φ')) ≤ Kn := by
    intro m hm
    rw [hKnc, hKp, two_mul]
    exact (add_le_add (supNorm_weighted_le hsm hx hT.2 hm j)
      (supNorm_weighted_le hsm hx' hT.2 hm j)).trans le_add_self
  have hmain := hCd T A A' X.F X'.F X.a X'.a (fun i k x => X.da i k x - X'.da i k x)
    (covD A (ex j) φ) (covD A' (ex j) φ') (parOp A (covD A (ex j) φ))
    (parOp A' (covD A' (ex j) φ')) (X.Dφ j) (X'.Dφ j) Kn hT.1 hKn0 h.ym h'.ym h.caloric
    h'.caloric h.mag h'.mag (hF.trans hTσ) (hF'.trans hTσ) h.trace_a h'.trace_a hweak hUs hUs'
    (fun _ _ => rfl) (fun _ _ => rfl) (h.trace_Dφ j) (h'.trace_Dφ j) hbnd
  refine hmain.trans (mul_le_mul_right (add_le_add (add_le_add ?_ le_rfl) ?_) _)
  · exact Finset.single_le_sum (f := fun j => eLpNorm (fun x => X.Dφ j x - X'.Dφ j x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)
  have hT8 : ENNReal.ofReal (T ^ (1 / 8 : ℝ)) ≤ ENNReal.ofReal (S ^ (1 / 8 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hT.1.le hT.2 (by norm_num))
  have hT4 : ENNReal.ofReal (T ^ (1 / 4 : ℝ)) ≤ ENNReal.ofReal (S ^ (1 / 4 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hT.1.le hT.2 (by norm_num))
  set d4 := ∑ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume with hd4
  set dg := ∑ i, ∑ k, eLpNorm (fun x => X.da i k x - X'.da i k x) 2 volume with hdg
  have hd4A : d4 ≤ distA X X' := le_self_add
  have hdgA : dg ≤ distA X X' := le_add_self
  have hsumK : ∑ k, (eLpNorm (X.a k) 4 volume + eLpNorm (X'.a k) 4 volume) ≤ K := by
    rwa [Finset.sum_add_distrib]
  rw [hKnc, hZ]
  calc ENNReal.ofReal (T ^ (1 / 8 : ℝ)) * Kp *
        (d4 + ENNReal.ofReal (T ^ (1 / 4 : ℝ)) *
            (∑ k, (eLpNorm (X.a k) 4 volume + eLpNorm (X'.a k) 4 volume)) * d4 +
          ENNReal.ofReal (T ^ (1 / 4 : ℝ)) * dg)
      ≤ ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * Kp *
        (distA X X' + ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * K * distA X X' +
          ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * distA X X') := by
        gcongr
    _ = _ := by ring

/-- Step 3: the source `N_j` is split as `δF · 𝐃φ + F' · δ𝐃φ`. -/
private theorem exists_sourceEst {lam S : ℝ} (hlam : 0 < lam) (n : ℕ) {G : ℝ≥0∞}
    (hsm : SmoothBd lam S n G) : ∃ Cs : ℕ → ℝ≥0, SourceEst lam S n G Cs := by
  choose Cs hCs using source_diff
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  refine ⟨Cs, ?_⟩
  intro X X' A A' φ φ' hx hx' m hm T hT j
  obtain ⟨-, -, hF', -, -⟩ := hx'.basic hlam
  have h := hx.toFlow
  have h' := hx'.toFlow
  have hweak : ∀ i k, HasWeakDeriv univ (e i) (fun x => X.a k x - X'.a k x)
      (fun x => X.da i k x - X'.da i k x) := fun i k => (X.weak_da i k).sub (X'.weak_da i k)
  have hδF : eLpNorm (fun x => X.F x - X'.F x) 2 volume ≤ distA X X' := by
    have e : (fun x => X.F x - X'.F x) =
        (fun x => X.da 0 1 x - X'.da 0 1 x) - fun x => X.da 1 0 x - X'.da 1 0 x := by
      funext x
      simp only [FEConfig.F, Pi.sub_apply]
      ring
    rw [e]
    refine (eLpNorm_sub_le one_le_two).trans (le_trans ?_ le_add_self)
    simp only [Fin.sum_univ_two]
    exact add_le_add le_add_self le_self_add
  have hsmo : ∀ {B : HConn} {ψ : HPlane → ℂ}, ContDiffOn ℝ ∞ B (slab S) →
      ContDiffOn ℝ ∞ ψ (slab S) → ContDiffOn ℝ ∞ (parOp B (covD B (ex j) ψ)) (slab S) :=
    fun hB hψ => contDiffOn_parOp (isOpen_slab S) hB
      (contDiffOn_covD (isOpen_slab S) hB hψ (ex j))
  have hsubT : slab T ⊆ slab S := prod_mono (Ioo_subset_Ioo_right hT.2) Subset.rfl
  have hmT : AEMeasurable
      (parNormDiff A A' 1 m 2 (parOp A (covD A (ex j) φ)) (parOp A' (covD A' (ex j) φ')))
      (volume.restrict (Ioo 0 T)) :=
    aemeasurable_parNormDiff (h.ym.smooth.mono hsubT) (h'.ym.smooth.mono hsubT)
      ((hsmo h.ym.smooth h.smooth).mono hsubT) ((hsmo h'.ym.smooth h'.smooth).mono hsubT) 1 m 2
  have hmb : ∀ b, AEMeasurable (fun r => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
      (distA X X' * (G * σ) + σ * Tn A A' φ φ' b r)) (volume.restrict (Ioo 0 T)) := by
    intro b
    have h1 : AEMeasurable (Tn A A' φ φ' b) (volume.restrict (Ioo 0 T)) :=
      aemeasurable_parNormDiff (h.ym.smooth.mono hsubT) (h'.ym.smooth.mono hsubT)
        (h.smooth.mono hsubT) (h'.smooth.mono hsubT) _ _ _
    exact (show AEMeasurable (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)))
      (volume.restrict (Ioo 0 T)) by fun_prop).mul (aemeasurable_const.add (h1.const_mul _))
  rw [scaleNorm_one_eq hmT, ← lintegral_finsetSum' _ (fun b _ => hmb b),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)
  have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans_le hT.2⟩
  have h1 := hCs m S A A' X.F X'.F φ φ' h.ym h'.ym h.mag h'.mag X.memLp_F X'.memLp_F h.smooth
    h'.smooth h.eq h'.eq r hrS σ (distA X X') (G * σ) hF' hδF
    (fun b hb l => hsm hx b (by omega) l r hrS) j
  refine (mul_le_mul_left h1 _).trans_eq ?_
  rw [← ofReal_sqrt_mul_inv hr.1, ← Finset.mul_sum]
  ring

/-- From the two components `j` to `T_n`. -/
private theorem Tn_bound_of_components {S : ℝ} (n : ℕ) (A A' : HConn) (φ φ' : HPlane → ℂ)
    (B : ℝ≥0∞) (hB : ∀ j : Fin 2,
      supNorm (Ioo 0 S) (parNormDiff A A' 0 n 2 (covD A (ex j) φ) (covD A' (ex j) φ')) +
      scaleNorm (Ioo 0 S) 2
        (parNormDiff A A' 0 (n + 1) 2 (covD A (ex j) φ) (covD A' (ex j) φ')) ≤ B) :
    supNorm (Ioo 0 S) (Tn A A' φ φ' n) + scaleNorm (Ioo 0 S) 2 (Tn A A' φ φ' (n + 1)) ≤
      4 * B := by
  have h1 : supNorm (Ioo 0 S) (Tn A A' φ φ' n) ≤ B + B := by
    refine supNorm_le fun s hs => ?_
    rw [Tn_eq, Fin.sum_univ_two]
    exact add_le_add ((le_supNorm hs).trans (le_self_add.trans (hB 0)))
      ((le_supNorm hs).trans (le_self_add.trans (hB 1)))
  have h2 : scaleNorm (Ioo 0 S) 2 (Tn A A' φ φ' (n + 1)) ≤ B + B := by
    have e : Tn A A' φ φ' (n + 1) = ∑ j : Fin 2,
        parNormDiff A A' 0 (n + 1) 2 (covD A (ex j) φ) (covD A' (ex j) φ') := by
      funext s
      rw [Tn_eq, Finset.sum_apply]
    unfold scaleNorm
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [Fin.sum_univ_two]
    exact add_le_add (le_add_self.trans (hB 0)) (le_add_self.trans (hB 1))
  refine (add_le_add h1 h2).trans_eq ?_
  ring

/-- `T_0 ≤ 4 G S^{-1/2}` on `(0, S)`. -/
private theorem Tn_zero_le {lam S : ℝ} {G : ℝ≥0∞} (hsm : SmoothBd lam S 0 G)
    {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ} (hx : IsSmoothExt lam S X A φ)
    (hx' : IsSmoothExt lam S X' A' φ') :
    ∀ r ∈ Ioo 0 S, Tn A A' φ φ' 0 r ≤ 4 * (G * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) := by
  intro r hr
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  have h1 : ∀ j : Fin 2, parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ') r ≤
      G * σ + G * σ := by
    intro j
    have h2 : parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ') r ≤
        parNorm A 0 0 2 (covD A (ex j) φ) r + parNorm A' 0 0 2 (covD A' (ex j) φ') r := by
      simp only [parNormDiff, parNorm, Finset.univ_unique, Finset.sum_singleton,
        List.ofFn_zero, iterCovD, ← mul_add]
      exact mul_le_mul_right (eLpNorm_sub_le one_le_two) _
    exact h2.trans (add_le_add (hsm hx 0 (by omega) j r hr) (hsm hx' 0 (by omega) j r hr))
  rw [Tn_eq, Fin.sum_univ_two]
  refine (add_le_add (h1 0) (h1 1)).trans_eq ?_
  ring

/-- Order zero: the integral inequality
`T_0(s) ≤ E₀ Δ + ∫_0^s 2 C_d C_s S^{-1/2} r^{-1/2} T_0(r) dr` to which Grönwall applies. -/
private theorem Tn_zero_integral_ineq {lam S : ℝ} (hS : 0 < S) {K : ℝ≥0} {G Z : ℝ≥0∞}
    (hGt : G ≠ ⊤) {Cd : ℝ≥0} {Cs : ℕ → ℝ≥0} (hsm : SmoothBd lam S 0 G)
    (main : DiffEst lam S K 0 Cd Z)
    {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ} (hx : IsSmoothExt lam S X A φ)
    (hx' : IsSmoothExt lam S X' A' φ')
    (hK : ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K)
    (hsT : ∀ T ∈ Ioc 0 S, ∀ j : Fin 2,
      (∑ m ∈ Finset.range (0 + 1), scaleNorm (Ioo 0 T) 1 (parNormDiff A A' 1 m 2
        (parOp A (covD A (ex j) φ)) (parOp A' (covD A' (ex j) φ')))) ≤
        Cs 0 * (2 * G * (distDφ X X' + distA X X') + ∫⁻ r in Ioo 0 T,
          ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
            (ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' 0 r))) :
    ∀ s ∈ Ioo 0 S, Tn A A' φ φ' 0 s ≤
      2 * (Cd * (1 + Cs 0 * (2 * G) + Z)) * (distDφ X X' + distA X X') +
        ∫⁻ r in Ioo 0 s, ENNReal.ofReal
          (2 * Cd * Cs 0 * S ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' 0 r := by
  intro s hs
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set E0 : ℝ≥0∞ := 2 * (Cd * (1 + Cs 0 * (2 * G) + Z)) with hE0def
  set k : ℝ := 2 * Cd * Cs 0 * S ^ (-(1 / 2) : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  set Δ := distDφ X X' + distA X X' with hΔ
  have hdA : distA X X' ≤ Δ := le_add_self
  have hdD : distDφ X X' ≤ Δ := le_self_add
  set E : ℝ → ℝ≥0∞ := Tn A A' φ φ' 0 with hE
  have hEeq : ∀ s, E s = ∑ j : Fin 2,
      parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ') s := fun s => by
    rw [hE, Tn_eq]
  set a : ℝ≥0∞ := E0 * Δ with ha
  set f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r with hf
  have key : ∀ T ∈ Ioo s S, E s ≤ a + ∫⁻ r in Ioo 0 T, f r := by
    intro T hT
    have hTm : T ∈ Ioc 0 S := ⟨hs.1.trans hT.1, hT.2.le⟩
    set I := ∫⁻ r in Ioo 0 T, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (σ * E r) with hI
    have h1 : ∀ j : Fin 2,
        parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ') s ≤
          Cd * (Δ + Cs 0 * (2 * G * Δ + I) + Z * Δ) := by
      intro j
      have h2 := main X X' A A' φ φ' hx hx' hK T hTm j
      have h4 := hsT T hTm j
      have h5 : parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ') s ≤
          supNorm (Ioo 0 T) (parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ')) :=
        le_supNorm (g := parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ'))
          ⟨hs.1, hT.1⟩
      refine h5.trans (le_self_add.trans (h2.trans ?_))
      exact mul_le_mul_right (add_le_add (add_le_add hdD h4) (mul_le_mul_right hdA _)) _
    have h3 : ∫⁻ r in Ioo 0 T, f r = (2 * Cd * Cs 0 : ℝ≥0) * I := by
      rw [hI, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have e : ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) =
          (2 * Cd * Cs 0 : ℝ≥0) * σ * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
        rw [hk, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← hσ]
        congr 2
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast
        ring_nf
      simp only [hf, e]
      ring
    rw [h3, hEeq, Fin.sum_univ_two, ha, hE0def]
    refine (add_le_add (h1 0) (h1 1)).trans_eq ?_
    push_cast
    ring
  have hRt : ENNReal.ofReal (k * s ^ (-(1 / 2) : ℝ)) * (4 * (G * σ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hGt ENNReal.ofReal_ne_top))
  refine le_add_lintegral_of_forall_right hs hRt (fun r hr => ?_) key
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs.1 hr.1.le (by norm_num)) hk0))
    (Tn_zero_le hsm hx hx' r ⟨hs.1.trans hr.1, hr.2⟩)

/-- Order zero: the second-order source term is absorbed by Grönwall's inequality. -/
private theorem exists_TnBound_zero {lam S : ℝ} (hS : 0 < S) {K : ℝ≥0} {G Z : ℝ≥0∞}
    (hGt : G ≠ ⊤) (hZt : Z ≠ ⊤) {Cd : ℝ≥0} {Cs : ℕ → ℝ≥0} (hsm : SmoothBd lam S 0 G)
    (main : DiffEst lam S K 0 Cd Z) (hsrc : SourceEst lam S 0 G Cs) :
    ∃ C : ℝ≥0, TnBound lam S K 0 C := by
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set ρ : ℝ≥0∞ := ENNReal.ofReal (√S) with hρ
  have hσρ : σ * ρ = 1 := ofReal_rpow_neg_half_mul_sqrt hS
  set E0 : ℝ≥0∞ := 2 * (Cd * (1 + Cs 0 * (2 * G) + Z)) with hE0def
  have hE0 : E0 ≠ ⊤ := by
    simp only [hE0def]
    finiteness
  set k : ℝ := 2 * Cd * Cs 0 * S ^ (-(1 / 2) : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  set Eg : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (4 * k * S ^ (1 / 2 : ℝ))) with hEg
  set C1 : ℝ≥0∞ := Cd * (1 + Cs 0 * (2 * G) + Cs 0 * (2 * (Eg * E0)) + Z) with hC1
  have hEgt : Eg ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC1t : C1 ≠ ⊤ := by
    simp only [hC1]
    finiteness
  refine ⟨(4 * C1).toNNReal, fun X X' A A' φ φ' hx hx' hK => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by simp) hC1t)]
  set Δ := distDφ X X' + distA X X' with hΔ
  have hdA : distA X X' ≤ Δ := le_add_self
  have hdD : distDφ X X' ≤ Δ := le_self_add
  set E : ℝ → ℝ≥0∞ := Tn A A' φ φ' 0 with hE
  -- the source on `(0, T)`
  have hsT : ∀ T ∈ Ioc 0 S, ∀ j : Fin 2,
      (∑ m ∈ Finset.range (0 + 1), scaleNorm (Ioo 0 T) 1 (parNormDiff A A' 1 m 2
        (parOp A (covD A (ex j) φ)) (parOp A' (covD A' (ex j) φ')))) ≤
        Cs 0 * (2 * G * Δ + ∫⁻ r in Ioo 0 T,
          ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (σ * E r)) := by
    intro T hT j
    rw [zero_add, Finset.sum_range_one]
    refine (hsrc X X' A A' φ φ' hx hx' 0 (Nat.zero_le _) T hT j).trans ?_
    rw [zero_add, Finset.sum_range_one]
    refine mul_le_mul_right ?_ _
    simp only [mul_add]
    rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop)]
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_left (lintegral_rpow_neg_half_le hT) _).trans ?_
    calc 2 * ρ * (distA X X' * (G * σ)) = 2 * G * distA X X' * (σ * ρ) := by ring
      _ ≤ 2 * G * Δ := by
        rw [hσρ, mul_one]
        exact mul_le_mul_right hdA _
  -- Grönwall
  have hGr : ∀ s ∈ Ioo 0 S, E s ≤ Eg * (E0 * Δ) :=
    gronwall_sqrt (S := S) (k := k) hk0 (a := E0 * Δ) (M := 4 * (G * σ))
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hGt ENNReal.ofReal_ne_top))
      (Tn_zero_le hsm hx hx') (Tn_zero_integral_ineq hS hGt hsm main hx hx' hK hsT)
  -- conclusion
  have hfin : ∀ j : Fin 2,
      supNorm (Ioo 0 S) (parNormDiff A A' 0 0 2 (covD A (ex j) φ) (covD A' (ex j) φ')) +
      scaleNorm (Ioo 0 S) 2
        (parNormDiff A A' 0 (0 + 1) 2 (covD A (ex j) φ) (covD A' (ex j) φ')) ≤ C1 * Δ := by
    intro j
    have hSm : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
    refine (main X X' A A' φ φ' hx hx' hK S hSm j).trans ?_
    have hI : ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (σ * E r) ≤
        2 * (Eg * E0) * Δ := by
      calc ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (σ * E r)
          ≤ ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (σ * (Eg * (E0 * Δ))) :=
            setLIntegral_mono' measurableSet_Ioo fun r hr =>
              mul_le_mul_right (mul_le_mul_right (hGr r hr) _) _
        _ = (∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) * (σ * (Eg * (E0 * Δ))) :=
            lintegral_mul_const _ (by fun_prop)
        _ ≤ 2 * ρ * (σ * (Eg * (E0 * Δ))) := mul_le_mul_left (lintegral_rpow_neg_half_le hSm) _
        _ = 2 * (Eg * E0) * Δ * (σ * ρ) := by ring
        _ = 2 * (Eg * E0) * Δ := by rw [hσρ, mul_one]
    rw [hC1, mul_assoc (Cd : ℝ≥0∞)]
    refine mul_le_mul_right ?_ _
    refine (add_le_add (add_le_add hdD ((hsT S hSm j).trans
      (mul_le_mul_right (add_le_add le_rfl hI) _))) (mul_le_mul_right hdA _)).trans_eq ?_
    ring
  refine (Tn_bound_of_components 0 A A' φ φ' _ hfin).trans_eq ?_
  ring

/-- Higher orders: `∫_0^S r^{-1/2} T_b ≤ κ_b √S Δ` from the orders below `n`. -/
private theorem lintegral_rpow_Tn_le {lam S : ℝ} (hS : 0 < S) {K : ℝ≥0} {n : ℕ} (hn0 : 0 < n)
    {Ci : ℕ → ℝ≥0} (hCi : ∀ b < n, TnBound lam S K b (Ci b))
    {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ} (hx : IsSmoothExt lam S X A φ)
    (hx' : IsSmoothExt lam S X' A' φ')
    (hK : ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K)
    {b : ℕ} (hb : b ≤ n) :
    ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' b r ≤
      (if b = 0 then 2 * Ci 0 else Ci (b - 1) : ℝ≥0∞) * ENNReal.ofReal (√S) *
        (distDφ X X' + distA X X') := by
  set ρ : ℝ≥0∞ := ENNReal.ofReal (√S) with hρ
  set Δ := distDφ X X' + distA X X' with hΔ
  set κ : ℕ → ℝ≥0∞ := fun b => if b = 0 then 2 * Ci 0 else Ci (b - 1) with hκ
  change _ ≤ κ b * ρ * Δ
  have h := hx.toFlow
  have h' := hx'.toFlow
  have hmT : ∀ b, AEMeasurable (Tn A A' φ φ' b) (volume.restrict (Ioo 0 S)) := fun b =>
    aemeasurable_parNormDiff h.ym.smooth h'.ym.smooth h.smooth h'.smooth _ _ _
  have hSm : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  by_cases hb0 : b = 0
  · have h1 := hCi 0 hn0 X X' A A' φ φ' hx hx' hK
    calc ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' b r
        ≤ ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (Ci 0 * Δ) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr => mul_le_mul_right ?_ _
          rw [hb0]
          exact (le_supNorm hr).trans (le_self_add.trans h1)
      _ = (∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) * (Ci 0 * Δ) :=
          lintegral_mul_const _ (by fun_prop)
      _ ≤ 2 * ρ * (Ci 0 * Δ) := mul_le_mul_left (lintegral_rpow_neg_half_le hSm) _
      _ = κ b * ρ * Δ := by
          simp only [hκ, hb0, ite_true]
          ring
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h1 := le_add_self.trans (hCi c (by omega) X X' A A' φ φ' hx hx' hK)
    have e : ∀ r ∈ Ioo 0 S,
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' (c + 1) r =
          ENNReal.ofReal (√r) * Tn A A' φ φ' (c + 1) r * ENNReal.ofReal r⁻¹ := by
      intro r hr
      rw [← ofReal_sqrt_mul_inv hr.1]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo e]
    refine (lintegral_sqrt_mul_le hS.le (hmT _)).trans ?_
    refine (mul_le_mul_right h1 _).trans_eq ?_
    simp only [hκ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ← hρ]
    ring

/-- Higher orders: the source is controlled by the previous orders. -/
private theorem exists_TnBound_of_pos {lam S : ℝ} (hS : 0 < S) {K : ℝ≥0} {n : ℕ} (hn0 : 0 < n)
    {G Z : ℝ≥0∞} (hGt : G ≠ ⊤) (hZt : Z ≠ ⊤) {Cd : ℝ≥0} {Cs : ℕ → ℝ≥0}
    (main : DiffEst lam S K n Cd Z) (hsrc : SourceEst lam S n G Cs)
    (hprev : ∀ b < n, ∃ C : ℝ≥0, TnBound lam S K b C) : ∃ C : ℝ≥0, TnBound lam S K n C := by
  set σ : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hσ
  set ρ : ℝ≥0∞ := ENNReal.ofReal (√S) with hρ
  have hσρ : σ * ρ = 1 := ofReal_rpow_neg_half_mul_sqrt hS
  have hσt : σ ≠ ⊤ := ENNReal.ofReal_ne_top
  choose! Ci hCi using hprev
  set κ : ℕ → ℝ≥0∞ := fun b => if b = 0 then 2 * Ci 0 else Ci (b - 1) with hκ
  have hκt : ∀ b, κ b ≠ ⊤ := fun b => by
    simp only [hκ]
    split <;> finiteness
  set L : ℝ≥0∞ := ∑ m ∈ Finset.range (n + 1),
    Cs m * ∑ b ∈ Finset.range (m + 1), (2 * G + κ b) with hL
  have hLt : L ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun b _ =>
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hGt, hκt b⟩)
  set C1 : ℝ≥0∞ := Cd * (1 + L + Z) with hC1
  have hC1t : C1 ≠ ⊤ := by
    simp only [hC1]
    finiteness
  refine ⟨(4 * C1).toNNReal, fun X X' A A' φ φ' hx hx' hK => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by simp) hC1t)]
  set Δ := distDφ X X' + distA X X' with hΔ
  have hdA : distA X X' ≤ Δ := le_add_self
  have hdD : distDφ X X' ≤ Δ := le_self_add
  have hSm : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  have hint : ∀ b ≤ n,
      ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' b r ≤
        κ b * ρ * Δ := fun b hb => lintegral_rpow_Tn_le hS hn0 hCi hx hx' hK hb
  have hfin : ∀ j : Fin 2,
      supNorm (Ioo 0 S) (parNormDiff A A' 0 n 2 (covD A (ex j) φ) (covD A' (ex j) φ')) +
      scaleNorm (Ioo 0 S) 2
        (parNormDiff A A' 0 (n + 1) 2 (covD A (ex j) φ) (covD A' (ex j) φ')) ≤ C1 * Δ := by
    intro j
    refine (main X X' A A' φ φ' hx hx' hK S hSm j).trans ?_
    have hs : (∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 S) 1 (parNormDiff A A' 1 m 2
        (parOp A (covD A (ex j) φ)) (parOp A' (covD A' (ex j) φ')))) ≤ L * Δ := by
      rw [hL, Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_range] at hm
      refine (hsrc X X' A A' φ φ' hx hx' m (by omega) S hSm j).trans ?_
      rw [mul_assoc (Cs m : ℝ≥0∞)]
      refine mul_le_mul' le_rfl (le_trans ?_ (Finset.sum_mul _ _ _).symm.le)
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.mem_range] at hb
      have h1 : ∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
            (distA X X' * (G * σ) + σ * Tn A A' φ φ' b r) =
          (∫⁻ r in Ioo 0 S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) * (distA X X' * (G * σ)) +
            σ * ∫⁻ r in Ioo 0 S,
              ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * Tn A A' φ φ' b r := by
        simp only [mul_add]
        rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
          ← lintegral_const_mul' _ _ hσt]
        congr 1
        exact lintegral_congr fun r => by ring
      rw [h1]
      refine (add_le_add (mul_le_mul_left (lintegral_rpow_neg_half_le hSm) _)
        (mul_le_mul_right (hint b (by omega)) _)).trans ?_
      calc 2 * ρ * (distA X X' * (G * σ)) + σ * (κ b * ρ * Δ)
          = (2 * G * distA X X' + κ b * Δ) * (σ * ρ) := by ring
        _ ≤ (2 * G + κ b) * Δ := by
            rw [hσρ, mul_one, add_mul]
            exact add_le_add (mul_le_mul_right hdA _) le_rfl
    rw [hC1, mul_assoc (Cd : ℝ≥0∞)]
    refine mul_le_mul_right ?_ _
    refine (add_le_add (add_le_add hdD hs) (mul_le_mul_right hdA _)).trans_eq ?_
    ring
  refine (Tn_bound_of_components n A A' φ φ' _ hfin).trans_eq ?_
  ring

/-- The difference estimate on `(0, S)`, before the passage to `s = S`. -/
private theorem heat_lip_Ioo {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K →
    supNorm (Ioo 0 S) (Tn A A' φ φ' n) + scaleNorm (Ioo 0 S) 2 (Tn A A' φ φ' (n + 1)) ≤
      C * (distDφ X X' + distA X X') := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hS : 0 < S
  swap
  · refine ⟨0, fun X X' A A' φ φ' hx _ _ => absurd (hx.basic hlam).1 hS⟩
  -- Step 1: covariant smoothing for each extension
  obtain ⟨G, hGt, hsm⟩ := exists_smoothBd hlam hS n
  -- Step 2: the difference estimate of Section 2 for `δ𝐃_j φ`
  obtain ⟨Cd, Z, hZt, hdiff⟩ := exists_diffEst hlam K n hGt hsm
  -- Step 3: the source terms
  obtain ⟨Cs, hsrc⟩ := exists_sourceEst hlam n hsm
  -- Step 4: close the estimate
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- order zero: Grönwall
    exact exists_TnBound_zero hS hGt hZt hsm hdiff hsrc
  · -- higher orders: induction
    exact exists_TnBound_of_pos hS hn0 hGt hZt hdiff hsrc ih

/-- Parabolic smoothing for the differences of `𝐃φ` (`parabolic.tex`, the estimate for
`δ(s^{1/2}𝐃)^{(n)} 𝐃φ` in the proof that the caloric extension map is Lipschitz). -/
theorem heat_lip {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K →
    supNorm (Ioc 0 S) (parNormDiff A A' (-(1 / 2)) (n + 1) 2 φ φ') +
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (n + 2) 2 φ φ') ≤
      C * (distDφ X X' + distA X X') := by
  obtain ⟨C, hC⟩ := heat_lip_Ioo (S := S) hlam K n
  refine ⟨(Fintype.card (Fin (n + 1) → Fin 2) + 2) * C, fun X X' A A' φ φ' hx hx' hK => ?_⟩
  set N : ℕ := Fintype.card (Fin (n + 1) → Fin 2) with hN
  set Δ := distDφ X X' + distA X X' with hΔ
  have hS := (hx.basic hlam).1
  have h := hC X X' A A' φ φ' hx hx' hK
  have hend : Tn A A' φ φ' n S ≤ N * (C * Δ) := by
    obtain ⟨T1, hT1, hfl⟩ := hx.flow
    obtain ⟨T2, hT2, hfl'⟩ := hx'.flow
    set T := min T1 T2 with hT
    have hST : S < T := lt_min hT1 hT2
    have h1 := hfl.mono (min_le_left T1 T2)
    have h2 := hfl'.mono (min_le_right T1 T2)
    set β : ℝ := -(1 / 2) + ((n + 1 : ℕ) : ℝ) / 2 with hβ
    have hβ0 : 0 ≤ β := by
      rw [hβ]
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have key : ∀ J : Fin (n + 1) → Fin 2, ENNReal.ofReal (S ^ β) *
        eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (S, x) -
          iterCovD A' ex (List.ofFn J) φ' (S, x)) 2 volume ≤ C * Δ := by
      intro J
      set V : HPlane → ℂ := fun z => ((z.1 ^ β : ℝ) : ℂ) *
        (iterCovD A ex (List.ofFn J) φ z - iterCovD A' ex (List.ofFn J) φ' z) with hV
      have hVc : ContinuousOn V (slab T) := by
        refine ContinuousOn.mul ?_ ?_
        · exact (Complex.continuous_ofReal.comp
            ((Real.continuous_rpow_const hβ0).comp continuous_fst)).continuousOn
        · exact (contDiffOn_iterCovD (isOpen_slab T) h1.ym.smooth h1.smooth ex _).continuousOn.sub
            (contDiffOn_iterCovD (isOpen_slab T) h2.ym.smooth h2.smooth ex _).continuousOn
      have hnorm : ∀ s : ℝ, 0 ≤ s → eLpNorm (fun x : Plane => V (s, x)) 2 volume =
          ENNReal.ofReal (s ^ β) * eLpNorm (fun x : Plane =>
            iterCovD A ex (List.ofFn J) φ (s, x) - iterCovD A' ex (List.ofFn J) φ' (s, x))
              2 volume := by
        intro s hs
        have e : (fun x : Plane => V (s, x)) = ((s ^ β : ℝ) : ℂ) • fun x : Plane =>
            iterCovD A ex (List.ofFn J) φ (s, x) - iterCovD A' ex (List.ofFn J) φ' (s, x) := rfl
        rw [e, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hs _)]
      rw [← hnorm S hS.le]
      refine eLpNorm_slice_le_of_Ioo hS hST hVc fun s hs => ?_
      rw [hnorm s hs.1.le]
      have h3 : ENNReal.ofReal (s ^ β) * eLpNorm (fun x : Plane =>
          iterCovD A ex (List.ofFn J) φ (s, x) - iterCovD A' ex (List.ofFn J) φ' (s, x))
            2 volume ≤ Tn A A' φ φ' n s := by
        unfold Tn parNormDiff
        rw [← hβ]
        exact mul_le_mul_right (Finset.single_le_sum (f := fun J : Fin (n + 1) → Fin 2 =>
          eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (s, x) -
            iterCovD A' ex (List.ofFn J) φ' (s, x)) 2 volume) (fun _ _ => zero_le)
          (Finset.mem_univ J)) _
      exact h3.trans ((le_supNorm hs).trans (le_self_add.trans h))
    unfold Tn parNormDiff
    rw [← hβ, Finset.mul_sum]
    refine (Finset.sum_le_sum fun J _ => key J).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul]
  have hsup : supNorm (Ioc 0 S) (Tn A A' φ φ' n) ≤ (N + 1) * (C * Δ) := by
    refine supNorm_le fun s hs => ?_
    rcases hs.2.lt_or_eq with hlt | heq
    · refine (le_supNorm (show s ∈ Ioo 0 S from ⟨hs.1, hlt⟩)).trans
        ((le_self_add.trans h).trans ?_)
      exact le_mul_of_one_le_left' le_add_self
    · rw [heq]
      exact hend.trans (mul_le_mul_left le_self_add _)
  refine (add_le_add hsup (le_add_self.trans h)).trans_eq ?_
  push_cast
  ring

end Magnetic
