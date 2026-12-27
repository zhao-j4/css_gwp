module

public import css_gwp.Caloric.ExtDefs
public import css_gwp.Caloric.GeneralMetric.Mollify
public import css_gwp.Caloric.GeneralMetric.Transform
public import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.CoulombGauge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Smooth approximations of a general caloric extension

For `E : CaloricExt lam S` with gauge function `χ`, the mollifications `χ_n` give smooth extensions
`(B + dχ_n, e^{iχ_n} ψ)` (`CaloricExt.isSmoothExt_approx`) whose data converge to `E.X` in `dist_𝔈`,
and whose covariant derivatives differ from those of `E` by a factor `e^{i(χ_n - χ)}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Approximation of numbers -/

/-- `b n → a` with an additive error tending to zero, in `[0, ∞]`. -/
@[expose] def Near (a : ℝ≥0∞) (b : ℕ → ℝ≥0∞) : Prop :=
  ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ n, b n ≤ a + δ n ∧ a ≤ b n + δ n

theorem Near.refl (a : ℝ≥0∞) : Near a fun _ => a :=
  ⟨0, tendsto_const_nhds, fun _ => ⟨le_self_add, le_self_add⟩⟩

theorem Near.add {a a' : ℝ≥0∞} {b b' : ℕ → ℝ≥0∞} (h : Near a b) (h' : Near a' b') :
    Near (a + a') fun n => b n + b' n := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  refine ⟨fun n => δ n + δ' n, by simpa using hδ.add hδ', fun n => ⟨?_, ?_⟩⟩
  · exact (add_le_add (h n).1 (h' n).1).trans_eq (add_add_add_comm _ _ _ _)
  · exact (add_le_add (h n).2 (h' n).2).trans_eq (add_add_add_comm _ _ _ _)

theorem Near.sum {ι : Type*} (t : Finset ι) {a : ι → ℝ≥0∞} {b : ι → ℕ → ℝ≥0∞}
    (h : ∀ i ∈ t, Near (a i) (b i)) : Near (∑ i ∈ t, a i) fun n => ∑ i ∈ t, b i n := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Near.refl 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Near.const_mul {a c : ℝ≥0∞} {b : ℕ → ℝ≥0∞} (h : Near a b) (hc : c ≠ ⊤) :
    Near (c * a) fun n => c * b n := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨fun n => c * δ n, by simpa using ENNReal.Tendsto.const_mul hδ (Or.inr hc), fun n => ?_⟩
  simp only [← mul_add]
  exact ⟨mul_le_mul_right (h n).1 _, mul_le_mul_right (h n).2 _⟩

/-- A bound which holds for all large `n` up to a vanishing error passes to the limit. -/
theorem le_of_le_add_tendsto {a b : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, a ≤ b + δ n) : a ≤ b :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := b)).add hδ) h

/-- `a_n ≤ C c_n` passes to the limits of `a_n` and `c_n`. -/
theorem Near.le_const_mul {a c : ℝ≥0∞} {b d : ℕ → ℝ≥0∞} (h : Near a b) (h' : Near c d)
    (C : ℝ≥0) (hle : ∀ᶠ n in atTop, b n ≤ C * d n) : a ≤ C * c := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  refine le_of_le_add_tendsto (δ := fun n => C * δ' n + δ n) ?_ (hle.mono fun n hn => ?_)
  · simpa using (ENNReal.Tendsto.const_mul hδ' (Or.inr ENNReal.coe_ne_top)).add hδ
  · refine (h n).2.trans ?_
    rw [← add_assoc, ← mul_add]
    exact add_le_add_left (hn.trans (mul_le_mul_right (h' n).1 _)) _

/-! ### Norms -/

theorem near_eLpNorm {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Plane → F} {fn : ℕ → Plane → F}
    (h : Tendsto (fun n => eLpNorm (fn n - f) p volume) atTop (𝓝 0)) :
    Near (eLpNorm f p volume) fun n => eLpNorm (fn n) p volume := by
  refine ⟨_, h, fun n => ⟨?_, ?_⟩⟩
  · calc eLpNorm (fn n) p volume = eLpNorm (f + (fn n - f)) p volume := by
          rw [add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le hp
  · calc eLpNorm f p volume = eLpNorm (fn n - (fn n - f)) p volume := by rw [sub_sub_cancel]
      _ ≤ _ := eLpNorm_sub_le hp

/-- The norm of a difference converges if both terms converge in norm. -/
theorem near_eLpNorm_sub {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g f' g' : Plane → F} {fn gn : ℕ → Plane → F}
    (hf : Tendsto (fun n => eLpNorm (fn n - f) p volume) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (gn n - g) p volume) atTop (𝓝 0))
    (ef : f =ᵐ[volume] f') (eg : g =ᵐ[volume] g') :
    Near (eLpNorm (fun x => f' x - g' x) p volume)
      fun n => eLpNorm (fun x => fn n x - gn n x) p volume := by
  have e : eLpNorm (fun x => f' x - g' x) p volume = eLpNorm (f - g) p volume :=
    eLpNorm_congr_ae (by filter_upwards [ef, eg] with x h1 h2; simp [h1, h2])
  rw [e]
  refine near_eLpNorm hp (f := f - g) (fn := fun n => fn n - gn n) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hf.add hg) (fun _ => zero_le) fun n => ?_
  refine le_trans (le_of_eq (congrArg (fun k => eLpNorm k p volume) ?_)) (eLpNorm_sub_le hp)
  abel

theorem normL2Linf_congr_ae {f g : Plane → ℂ} (h : f =ᵐ[volume] g) :
    normL2Linf f = normL2Linf g := by
  unfold normL2Linf
  refine iInf_congr fun u => ?_
  congr 1
  exact eLpNorm_congr_ae (h.mono fun x hx => by simp [hx])

/-! ### The approximate gauge functions -/

/-- The size of `χ_n - χ`. -/
@[expose] noncomputable def Gauge.err (g : Gauge) (n : ℕ) : ℝ≥0∞ :=
  mollConst * ENNReal.ofReal ((mollifierBump Plane n).rOut ^ (1 / 2 : ℝ)) *
    ∑ k, eLpNorm (g.dχ k) 4 volume

theorem Gauge.err_ne_top (g : Gauge) (n : ℕ) : g.err n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top mollConst_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.sum_ne_top.2 fun k _ => (g.memLp_d k).eLpNorm_ne_top)

theorem Gauge.tendsto_err (g : Gauge) : Tendsto g.err atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal ((mollifierBump Plane n).rOut ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_rOut_mollifierBump (E := Plane)).rpow_const (p := (1 / 2 : ℝ))
      (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h
    simpa using ENNReal.tendsto_ofReal h
  have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr mollConst_ne_top)
  rw [mul_zero] at h2
  have h3 := ENNReal.Tendsto.mul_const (b := ∑ k, eLpNorm (g.dχ k) 4 volume) h2
    (Or.inr (ENNReal.sum_ne_top.2 fun k _ => (g.memLp_d k).eLpNorm_ne_top))
  rwa [zero_mul] at h3

private lemma ga_locInt (g : Gauge) : LocallyIntegrable g.χ :=
  locallyIntegrableOn_univ.1 (g.weak_d 0).1

private lemma ga_fderiv (g : Gauge) (n : ℕ) (k : Fin 2) :
    (fun x => fderiv ℝ (moll n g.χ) x (e k)) = moll n (g.dχ k) :=
  funext fun x => fderiv_moll_eq (g.weak_d k) n x

private lemma ga_fderiv₂ (g : Gauge) (n : ℕ) (j k : Fin 2) :
    (fun x => fderiv ℝ (fun y => fderiv ℝ (moll n g.χ) y (e k)) x (e j)) =
      moll n (g.ddχ j k) := by
  rw [ga_fderiv]
  exact funext fun x => fderiv_moll_eq (g.weak_dd j k) n x

theorem Gauge.isSmoothGauge_moll (g : Gauge) (n : ℕ) : IsSmoothGauge (moll n g.χ) where
  smooth := contDiff_moll n (ga_locInt g)
  memLp_d k := by
    rw [ga_fderiv]
    exact memLp_moll (by norm_num) (by norm_num) n (g.memLp_d k)
  memLp_dd j k := by
    rw [ga_fderiv₂]
    exact memLp_moll (by norm_num) (by norm_num) n (g.memLp_dd j k)

theorem Gauge.eLpNorm_phase_mul (g : Gauge) {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    (p : ℝ≥0∞) : eLpNorm (fun x => g.phase x * f x) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (g.aestronglyMeasurable_phase.mul hf) hf
    (Eventually.of_forall fun x => by rw [norm_mul, g.norm_phase, one_mul])

/-- `|e^{iχ_n} - e^{iχ}| ≤ |χ_n - χ|`. -/
theorem Gauge.ae_eNorm_cphase_sub_le (g : Gauge) (n : ℕ) :
    ∀ᵐ x, ‖cphase (moll n g.χ) x - g.phase x‖ₑ ≤ g.err n := by
  filter_upwards [ae_enorm_moll_sub_le g.weak_d g.memLp_d n] with x hx
  refine le_trans ?_ hx
  have e : cphase (moll n g.χ) x - g.phase x = g.phase x *
      (Complex.exp (Complex.I * ((moll n g.χ x - g.χ x : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, Gauge.phase, ← Complex.exp_add, cphase]
    congr 2
    push_cast
    ring
  rw [e, ← ofReal_norm, ← ofReal_norm, norm_mul, g.norm_phase, one_mul]
  exact ENNReal.ofReal_le_ofReal (Real.norm_exp_I_mul_ofReal_sub_one_le)

/-- Replacing the phase `e^{iχ}` by `e^{iχ_n}` costs `|χ_n - χ|`. -/
theorem Gauge.eLpNorm_cphase_sub_le (g : Gauge) (n : ℕ) {f : Plane → ℂ}
    (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => cphase (moll n g.χ) x * f x - g.phase x * f x) p volume ≤
      g.err n * eLpNorm f p volume := by
  have hc : Continuous (cphase (moll n g.χ)) :=
    (contDiff_cphase (g.isSmoothGauge_moll n).smooth).continuous
  have hm : AEStronglyMeasurable
      (fun x => cphase (moll n g.χ) x * f x - g.phase x * f x) volume :=
    (hc.aestronglyMeasurable.mul hf).sub (g.aestronglyMeasurable_phase.mul hf)
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := (g.err n).toNNReal) (g := f) hm
    (by
      filter_upwards [g.ae_eNorm_cphase_sub_le n] with x hx
      rw [← sub_mul, eNorm_mul, ENNReal.coe_toNNReal (g.err_ne_top n)]
      exact mul_le_mul_left hx _) p
  rwa [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (g.err_ne_top n)] at h

private lemma ga_tendsto_mul {g : Gauge} {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Tendsto (fun n => g.err n * c) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (b := c) g.tendsto_err (Or.inr hc)
  rwa [zero_mul] at h

/-! ### The approximate extensions -/

namespace CaloricExt

variable {lam S : ℝ} (E : CaloricExt lam S)

/-- The data `(A_Y + ∇χ_n, e^{iχ_n} φ_Y)`. -/
@[expose] noncomputable def approxX (n : ℕ) : FEConfig :=
  gaugeConfig E.Y (moll n E.g.χ) (E.g.isSmoothGauge_moll n)

/-- The connection `B + dχ_n`. -/
@[expose] noncomputable def approxB (n : ℕ) : HConn := gaugeA (lift (moll n E.g.χ)) E.B

/-- The scalar field `e^{iχ_n} ψ`. -/
@[expose] noncomputable def approxψ (n : ℕ) : HPlane → ℂ := gaugeΦ (lift (moll n E.g.χ)) E.ψ

theorem approx_pos (E : CaloricExt lam S) (hlam : 0 < lam) : 0 < S := (E.smoothExt.basic hlam).1

theorem isSmoothExt_approx (hlam : 0 < lam) (n : ℕ) :
    IsSmoothExt lam S (E.approxX n) (E.approxB n) (E.approxψ n) :=
  isSmoothExt_gauge _ (E.approx_pos hlam) E.smoothExt

/-- A time `T > S` up to which the smooth representative is a flow. -/
theorem approx_exists_flow (hlam : 0 < lam) : ∃ T, 0 < S ∧ S < T ∧ IsCaloricFlow T E.Y E.B E.ψ := by
  obtain ⟨T, hT, h⟩ := E.smoothExt.flow
  exact ⟨T, E.approx_pos hlam, hT, h⟩

theorem approx_aesm_Yφ : AEStronglyMeasurable E.Y.φ volume := by
  obtain ⟨-, hW⟩ := E.Y.weak_Dφ 0
  exact (locallyIntegrableOn_univ.1 hW.1).aestronglyMeasurable

/-- `‖a_n - a‖_{L⁴} → 0`. -/
theorem tendsto_a (k : Fin 2) :
    Tendsto (fun n => eLpNorm ((E.approxX n).a k - E.X.a k) 4 volume) atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_moll_sub (p := 4) (by norm_num) (by norm_num)
    (E.g.memLp_d k)).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [E.gauge.a k] with x hx
  simp only [Pi.sub_apply, approxX, gaugeConfig, hx, fderiv_moll_eq (E.g.weak_d k)]
  ring

theorem tendsto_da (j k : Fin 2) :
    Tendsto (fun n => eLpNorm ((E.approxX n).da j k - E.X.da j k) 2 volume) atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_moll_sub (p := 2) one_le_two (by norm_num)
    (E.g.memLp_dd j k)).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [E.gauge.fields.1 j k] with x hx
  have h : fderiv ℝ (fun y => fderiv ℝ (moll n E.g.χ) y (e k)) x (e j) =
      moll n (E.g.ddχ j k) x := congrFun (ga_fderiv₂ E.g n j k) x
  simp only [Pi.sub_apply, approxX, gaugeConfig, hx, h]
  ring

theorem tendsto_Dφ (j : Fin 2) :
    Tendsto (fun n => eLpNorm ((E.approxX n).Dφ j - E.X.Dφ j) 2 volume) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ga_tendsto_mul (g := E.g) (E.Y.memLp_Dφ j).eLpNorm_ne_top) (fun _ => zero_le) fun n => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (E.g.eLpNorm_cphase_sub_le n (E.Y.memLp_Dφ j).aestronglyMeasurable 2)
  filter_upwards [E.gauge.fields.2.2.2.2 j] with x hx
  simp only [Pi.sub_apply, approxX, gaugeConfig, hx]

theorem approxX_G (n : ℕ) : (E.approxX n).G =ᵐ[volume] E.X.G := by
  rw [approxX, gaugeConfig_G]
  exact E.gauge.fields.2.2.1.symm

theorem approxX_F (n : ℕ) : (E.approxX n).F =ᵐ[volume] E.X.F := by
  rw [approxX, gaugeConfig_F]
  exact E.gauge.fields.2.1.symm

theorem approxX_dG (n : ℕ) (j : Fin 2) : (E.approxX n).dG j =ᵐ[volume] E.X.dG j :=
  (E.gauge.fields.2.2.2.1 j).symm

private lemma ga_split (n : ℕ) : normL2Linf (fun x => (E.approxX n).φ x - E.X.φ x) ≤
    E.g.err n * (eLpNorm (fun x => 1 - ‖E.Y.φ x‖ ^ 2) 2 volume + 2) := by
  set f : Plane → ℂ := fun x =>
    cphase (moll n E.g.χ) x * E.Y.φ x - E.g.phase x * E.Y.φ x with hf
  have e : normL2Linf (fun x => (E.approxX n).φ x - E.X.φ x) = normL2Linf f := by
    refine normL2Linf_congr_ae ?_
    filter_upwards [E.gauge.scalar] with x hx
    simp only [hf, approxX, gaugeConfig, hx]
  have hY := E.approx_aesm_Yφ
  have hfm : AEStronglyMeasurable f volume :=
    ((contDiff_cphase (E.g.isSmoothGauge_moll n).smooth).continuous.aestronglyMeasurable.mul
      hY).sub (E.g.aestronglyMeasurable_phase.mul hY)
  set A : Set Plane := {x | 2 < ‖E.Y.φ x‖} with hA
  have hAm : NullMeasurableSet A volume :=
    nullMeasurableSet_lt aemeasurable_const hY.norm.aemeasurable
  have hbound : ∀ᵐ x, ‖f x‖ₑ ≤ E.g.err n * ‖E.Y.φ x‖ₑ := by
    filter_upwards [E.g.ae_eNorm_cphase_sub_le n] with x hx
    simp only [hf, ← sub_mul, eNorm_mul]
    exact mul_le_mul_left hx _
  have hc : ((E.g.err n).toNNReal : ℝ≥0∞) = E.g.err n := ENNReal.coe_toNNReal (E.g.err_ne_top n)
  have h1 : eLpNorm (A.indicator f) 2 volume ≤
      E.g.err n * eLpNorm (fun x => 1 - ‖E.Y.φ x‖ ^ 2) 2 volume := by
    have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := (E.g.err n).toNNReal)
      (f := A.indicator f) (g := fun x => 1 - ‖E.Y.φ x‖ ^ 2) (hfm.indicator₀ hAm) (by
        filter_upwards [hbound] with x hx
        rw [hc]
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA]
          refine hx.trans (mul_le_mul_right ?_ _)
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : 2 < ‖E.Y.φ x‖ := hxA
          rw [Real.norm_eq_abs, abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          nlinarith
        · simp [indicator_of_notMem hxA]) 2
    rwa [ENNReal.smul_def, smul_eq_mul, hc] at h
  have h2 : eLpNorm (fun x => f x - A.indicator f x) ⊤ volume ≤ E.g.err n * 2 := by
    have hm : AEStronglyMeasurable (fun x => f x - A.indicator f x) volume :=
      hfm.sub (hfm.indicator₀ hAm)
    rw [eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hbound] with x hx
    by_cases hxA : x ∈ A
    · simp [indicator_of_mem hxA]
    · rw [indicator_of_notMem hxA, sub_zero]
      refine hx.trans (mul_le_mul_right ?_ _)
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (not_lt.1 hxA)
  rw [e, mul_add]
  exact iInf_le_of_le (A.indicator f) (add_le_add h1 h2)

/-- `‖φ_n - φ‖_{L² + L^∞} → 0`. -/
theorem tendsto_phi :
    Tendsto (fun n => normL2Linf (fun x => (E.approxX n).φ x - E.X.φ x)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ga_tendsto_mul (g := E.g)
      (ENNReal.add_ne_top.2 ⟨E.Y.memLp_charge.eLpNorm_ne_top, by norm_num⟩))
    (fun _ => zero_le) E.ga_split

/-- `‖a_n‖₄ ≤ K + 1` for large `n`. -/
theorem eventually_approx_a {K : ℝ≥0} (hK : ∀ k, eLpNorm (E.X.a k) 4 volume ≤ K) :
    ∀ᶠ n in atTop, ∑ k, eLpNorm ((E.approxX n).a k) 4 volume ≤ 2 * ((K : ℝ≥0∞) + 1) := by
  have h : ∀ k : Fin 2, ∀ᶠ n in atTop, eLpNorm ((E.approxX n).a k) 4 volume ≤ (K : ℝ≥0∞) + 1 := by
    intro k
    filter_upwards [(E.tendsto_a k).eventually_le_const zero_lt_one] with n hn
    calc eLpNorm ((E.approxX n).a k) 4 volume
        = eLpNorm (E.X.a k + ((E.approxX n).a k - E.X.a k)) 4 volume := by rw [add_sub_cancel]
      _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans (add_le_add (hK k) hn)
  filter_upwards [h 0, h 1] with n h0 h1
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add h0 h1

end CaloricExt

end Magnetic
