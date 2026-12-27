module

public import css_gwp.Magnetic.Defs
import css_gwp.Picard.Energy.Basic
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Magnetic.Analysis.SobolevH1
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The time derivative of a squared `L⁴` norm

If `u(t) - u(t₀)` is `O(|t - t₀|)` in `L⁴` and `u(t) - u(t₀) - (t - t₀) v` is
`O(|t - t₀|^{3/2})`, then `‖u(t)‖²_{L⁴}` is differentiable at `t₀`.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.GaugeDiff

/-- The real `L⁴` norm. -/
@[expose] noncomputable def l4N (f : Plane → ℝ) : ℝ := (eLpNorm f 4 volume).toReal

/-- The real `L⁴` norm is nonnegative. -/
theorem l4N_nonneg (f : Plane → ℝ) : 0 ≤ l4N f := ENNReal.toReal_nonneg

private theorem holder442 : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]

private theorem memLp_mul_l2 {f g : Plane → ℝ} (hf : MemLp f 4 volume) (hg : MemLp g 4 volume) :
    MemLp (fun x => f x * g x) 2 volume ∧ l2N (fun x => f x * g x) ≤ l4N f * l4N g := by
  have := holder442
  have e : (fun x => f x * g x) = f • g := rfl
  have h := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure Plane)) (p := 4) (q := 4)
    (r := 2) hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [← e] at h
  have hm : MemLp (fun x => f x * g x) 2 volume := by
    unfold MemLp
    rw [inhmgELpNorm_eq_eLpNorm one_le_two]
    exact h.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
  refine ⟨hm, ?_⟩
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h
  rwa [ENNReal.toReal_mul] at h'

/-- Hölder's inequality for four functions in `L⁴`. -/
theorem integrable_abs_integral_four {f g p q : Plane → ℝ} (hf : MemLp f 4 volume)
    (hg : MemLp g 4 volume) (hp : MemLp p 4 volume) (hq : MemLp q 4 volume) :
    Integrable (fun x => f x * g x * (p x * q x)) ∧
      |∫ x, f x * g x * (p x * q x)| ≤ l4N f * l4N g * (l4N p * l4N q) := by
  obtain ⟨h1, b1⟩ := memLp_mul_l2 hf hg
  obtain ⟨h2, b2⟩ := memLp_mul_l2 hp hq
  refine ⟨h1.integrable_mul h2, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul (_ * _)]
  refine (integral_norm_mul_le_l2N h1 h2).trans ?_
  exact mul_le_mul b1 b2 (l2N_nonneg _) (mul_nonneg (l4N_nonneg _) (l4N_nonneg _))

private theorem l4N_pow {f : Plane → ℝ} (hf : MemLp f 4 volume) :
    l4N f ^ 4 = ∫ x, f x * f x * (f x * f x) := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
  have h0 : 0 ≤ ∫ x : Plane, ‖f x‖ ^ (4 : ℝ) :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  simp only [ENNReal.toReal_ofNat] at h
  rw [l4N, h, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul h0]
  norm_num only
  rw [Real.rpow_one]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Real.rpow_ofNat]
  rw [Even.pow_abs ⟨2, rfl⟩]
  ring

/-- The derivative of the squared `L⁴` norm. -/
theorem hasDerivAt_l4N_sq {u : ℝ → Plane → ℝ} {v : Plane → ℝ} {t₀ K : ℝ} (hK : 0 ≤ K)
    (hv : MemLp v 4 volume)
    (hu : ∀ᶠ t in 𝓝 t₀, MemLp (u t) 4 volume ∧
      l4N (fun x => u t x - u t₀ x) ≤ K * |t - t₀| ∧
      l4N (fun x => u t x - u t₀ x - (t - t₀) * v x) ^ 2 ≤ K * |t - t₀| ^ 3) :
    ∃ d : ℝ, HasDerivAt (fun t => l4N (u t) ^ 2) d t₀ ∧ |d| ≤ 2 * l4N (u t₀) * l4N v := by
  have h0 : MemLp (u t₀) 4 volume := hu.self_of_nhds.1
  set a := l4N (u t₀) with ha
  have ha0 : 0 ≤ a := l4N_nonneg _
  have hΔ : Tendsto (fun t => |t - t₀|) (𝓝 t₀) (𝓝 0) := by
    have := (tendsto_id.sub_const t₀).abs (α := ℝ) (l := 𝓝 t₀) (a := t₀ - t₀)
    simpa using this
  rcases ha0.eq_or_lt with hz | hpos
  · refine ⟨0, ?_, by rw [← hz]; simp⟩
    have hae : u t₀ =ᵐ[volume] 0 := by
      have h1 : eLpNorm (u t₀) 4 volume = 0 := by
        have := (ENNReal.toReal_eq_zero_iff _).1 (ha.symm.trans hz.symm)
        exact this.resolve_right h0.eLpNorm_ne_top
      exact (eLpNorm_eq_zero_iff (by norm_num)).1 h1
    rw [hasDerivAt_iff_isLittleO]
    have hN0 : l4N (u t₀) ^ 2 = 0 := by rw [← ha, ← hz]; ring
    have hbig : (fun t => l4N (u t) ^ 2 - l4N (u t₀) ^ 2 - (t - t₀) • (0 : ℝ))
        =O[𝓝 t₀] fun t => (t - t₀) ^ 2 := by
      refine IsBigO.of_bound (K ^ 2) ?_
      filter_upwards [hu] with t ht
      have e : l4N (u t) = l4N (fun x => u t x - u t₀ x) := by
        unfold l4N
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [hae] with x hx
        simp [hx]
      rw [hN0, smul_zero, sub_zero, sub_zero, e, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (t - t₀), ← mul_pow]
      exact pow_le_pow_left₀ (l4N_nonneg _) ht.2.1 2
    exact hbig.trans_isLittleO ((isLittleO_pow_sub_sub t₀ one_lt_two).congr_left fun x => by
      rw [Real.norm_eq_abs, sq_abs])
  set I := ∫ x, u t₀ x * u t₀ x * (u t₀ x * v x) with hI
  have hIb : |I| ≤ a * a * (a * l4N v) := (integrable_abs_integral_four h0 h0 h0 hv).2
  have hQ : HasDerivAt (fun t => l4N (u t) ^ 4) (4 * I) t₀ := by
    rw [hasDerivAt_iff_isLittleO]
    set C := 6 * a ^ 2 * K ^ 2 + 4 * a * K ^ 3 + K ^ 4 + 4 * a ^ 3 * Real.sqrt K with hC
    have hbig : (fun t => l4N (u t) ^ 4 - l4N (u t₀) ^ 4 - (t - t₀) • (4 * I))
        =O[𝓝 t₀] fun t => |t - t₀| * Real.sqrt |t - t₀| := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hu, hΔ.eventually_le_const one_pos] with t ht h1
      obtain ⟨hut, hb, hr⟩ := ht
      set w : Plane → ℝ := fun x => u t x - u t₀ x with hw
      set r : Plane → ℝ := fun x => u t x - u t₀ x - (t - t₀) * v x with hrd
      have hwm : MemLp w 4 volume := hut.sub h0
      have hrm : MemLp r 4 volume := hwm.sub (hv.const_mul _)
      set δ := |t - t₀| with hδ
      have hδ0 : 0 ≤ δ := abs_nonneg _
      set σ := Real.sqrt δ with hσ
      have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
      have hσ2 : σ ^ 2 = δ := Real.sq_sqrt hδ0
      have hσ1 : σ ≤ 1 := Real.sqrt_le_one.2 h1
      have hrb : l4N r ≤ Real.sqrt K * (δ * σ) := by
        refine (sq_le_sq₀ (l4N_nonneg _) (by positivity)).1 (hr.trans_eq ?_)
        rw [mul_pow, mul_pow, Real.sq_sqrt hK, hσ2]
        ring
      obtain ⟨i1, b1⟩ := integrable_abs_integral_four h0 h0 hwm hwm
      obtain ⟨i2, b2⟩ := integrable_abs_integral_four h0 hwm hwm hwm
      obtain ⟨i3, b3⟩ := integrable_abs_integral_four hwm hwm hwm hwm
      obtain ⟨i4, b4⟩ := integrable_abs_integral_four h0 h0 h0 hrm
      obtain ⟨i0, -⟩ := integrable_abs_integral_four h0 h0 h0 h0
      obtain ⟨iv, -⟩ := integrable_abs_integral_four h0 h0 h0 hv
      have hexp : l4N (u t) ^ 4 - l4N (u t₀) ^ 4 - (t - t₀) * (4 * I) =
          6 * (∫ x, u t₀ x * u t₀ x * (w x * w x)) +
          4 * (∫ x, u t₀ x * w x * (w x * w x)) +
          (∫ x, w x * w x * (w x * w x)) + 4 * (∫ x, u t₀ x * u t₀ x * (u t₀ x * r x)) := by
        have e : (fun x => u t x * u t x * (u t x * u t x)) = fun x =>
            u t₀ x * u t₀ x * (u t₀ x * u t₀ x) + (6 * (u t₀ x * u t₀ x * (w x * w x)) +
              4 * (u t₀ x * w x * (w x * w x)) + w x * w x * (w x * w x) +
              4 * (u t₀ x * u t₀ x * (u t₀ x * r x)) +
              (t - t₀) * 4 * (u t₀ x * u t₀ x * (u t₀ x * v x))) := by
          funext x
          simp only [hw, hrd]
          ring
        have j1 := i1.const_mul 6
        have j2 := i2.const_mul 4
        have j4 := i4.const_mul 4
        have jv := iv.const_mul ((t - t₀) * 4)
        rw [l4N_pow hut, l4N_pow h0, e, integral_add i0, integral_add, integral_add,
          integral_add, integral_add, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, ← hI]
        · ring
        all_goals first
          | exact j1
          | exact j2
          | exact i3
          | exact j4
          | exact jv
          | exact j1.add j2
          | exact (j1.add j2).add i3
          | exact ((j1.add j2).add i3).add j4
          | exact (((j1.add j2).add i3).add j4).add jv
      rw [smul_eq_mul, hexp, Real.norm_of_nonneg (mul_nonneg hδ0 hσ0), Real.norm_eq_abs]
      have hw0 : 0 ≤ l4N w := l4N_nonneg _
      have hδσ : δ ^ 2 ≤ δ * σ := by
        have : δ ≤ σ := by
          rw [← hσ2]; nlinarith only [hσ0, hσ1]
        rw [sq]; exact mul_le_mul_of_nonneg_left this hδ0
      have hδ1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 h1
      have p2 : l4N w ^ 2 ≤ K ^ 2 * (δ * σ) := by
        refine (pow_le_pow_left₀ hw0 hb 2).trans ?_
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hδσ (sq_nonneg _)
      have p3 : l4N w ^ 3 ≤ K ^ 3 * (δ * σ) := by
        refine (pow_le_pow_left₀ hw0 hb 3).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hδ0 h1 (by norm_num)).trans hδσ)
          (pow_nonneg hK _)
      have p4 : l4N w ^ 4 ≤ K ^ 4 * (δ * σ) := by
        refine (pow_le_pow_left₀ hw0 hb 4).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hδ0 h1 (by norm_num)).trans hδσ)
          (pow_nonneg hK _)
      have c1 : |∫ x, u t₀ x * u t₀ x * (w x * w x)| ≤ a ^ 2 * (K ^ 2 * (δ * σ)) :=
        b1.trans ((by ring : a * a * (l4N w * l4N w) = a ^ 2 * l4N w ^ 2).le.trans
          (mul_le_mul_of_nonneg_left p2 (sq_nonneg _)))
      have c2 : |∫ x, u t₀ x * w x * (w x * w x)| ≤ a * (K ^ 3 * (δ * σ)) :=
        b2.trans ((by ring : a * l4N w * (l4N w * l4N w) = a * l4N w ^ 3).le.trans
          (mul_le_mul_of_nonneg_left p3 ha0))
      have c3 : |∫ x, w x * w x * (w x * w x)| ≤ K ^ 4 * (δ * σ) :=
        b3.trans ((by ring : l4N w * l4N w * (l4N w * l4N w) = l4N w ^ 4).le.trans p4)
      have c4 : |∫ x, u t₀ x * u t₀ x * (u t₀ x * r x)| ≤ a ^ 3 * (Real.sqrt K * (δ * σ)) :=
        b4.trans ((by ring : a * a * (a * l4N r) = a ^ 3 * l4N r).le.trans
          (mul_le_mul_of_nonneg_left hrb (pow_nonneg ha0 _)))
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
        (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left c1 (by norm_num))
        (mul_le_mul_of_nonneg_left c2 (by norm_num))) c3)
        (mul_le_mul_of_nonneg_left c4 (by norm_num))).trans_eq ?_
      rw [hC]
      ring
    refine hbig.trans_isLittleO ?_
    have hs : (fun t => Real.sqrt |t - t₀|) =o[𝓝 t₀] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have := hΔ.sqrt
      rwa [Real.sqrt_zero] at this
    have hmul := (isBigO_abs_left.2 (isBigO_refl (fun t => t - t₀) (𝓝 t₀))).mul_isLittleO hs
    simpa only [mul_one] using hmul
  have e : (fun t => l4N (u t) ^ 2) = fun t => Real.sqrt (l4N (u t) ^ 4) := by
    funext t
    rw [show l4N (u t) ^ 4 = (l4N (u t) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hs4 : Real.sqrt (l4N (u t₀) ^ 4) = a ^ 2 := (congrFun e t₀).symm
  refine ⟨4 * I / (2 * a ^ 2), ?_, ?_⟩
  · rw [e, ← hs4]
    exact hQ.sqrt (by positivity)
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * a ^ 2), div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hIb (by norm_num)).trans_eq ?_
    ring

/-! ### Sobolev inequalities for smooth functions -/

private theorem hasWeakDeriv_of_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 2) :
    HasWeakDeriv univ (e j) f (fun x => fderiv ℝ f x (e j)) :=
  hasWeakDeriv_of_contDiffOn isOpen_univ
    (hf.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn _

/-- `H¹(ℝ²) ⊂ L⁴(ℝ²)` for smooth functions. -/
theorem sobolev_four : ∃ C : ℝ≥0, ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → MemLp f 2 volume →
    (∀ j, MemLp (fun x => fderiv ℝ f x (e j)) 2 volume) →
    MemLp f 4 volume ∧ eLpNorm f 4 volume ≤
      C * (eLpNorm f 2 volume + ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume) := by
  obtain ⟨C, hC⟩ := eLpNorm_four_le_of_weak
  exact ⟨C, fun f hf h2 hd => hC f _ h2 hd (hasWeakDeriv_of_smooth hf)⟩

/-- Ladyzhenskaya's inequality for smooth real functions. -/
theorem ladyzhenskaya_real : ∃ C : ℝ≥0, ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → MemLp f 2 volume →
    (∀ j, MemLp (fun x => fderiv ℝ f x (e j)) 2 volume) →
    eLpNorm f 4 volume ^ 2 ≤
      C * eLpNorm f 2 volume * ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume := by
  obtain ⟨C, hC⟩ := ladyzhenskaya_H1
  refine ⟨C, fun f hf h2 hd => ?_⟩
  set U : Plane → ℂ := fun x => (f x : ℂ) with hU
  set G : Fin 2 → Plane → ℂ := fun j x => (fderiv ℝ f x (e j) : ℂ) with hG
  have hUw : ∀ k, HasWeakPartial k U (G k) := by
    intro k
    rw [hasWeakPartial_iff]
    have hw := hasWeakDeriv_of_smooth hf k
    refine ⟨?_, ?_, fun ψ hψ hψs hψΩ => ?_⟩
    · exact (Complex.continuous_ofReal.comp hf.continuous).locallyIntegrable.locallyIntegrableOn _
    · exact (Complex.continuous_ofReal.comp ((hf.continuous_fderiv (by simp)).clm_apply
        continuous_const)).locallyIntegrable.locallyIntegrableOn _
    have h := hw.2.2 ψ hψ hψs hψΩ
    have e1 : (fun x => fderiv ℝ ψ x (e k) • U x) =
        fun x => ((fderiv ℝ ψ x (e k) * f x : ℝ) : ℂ) := by
      funext x
      simp [hU, Complex.real_smul]
    have e2 : (fun x => ψ x • G k x) =
        fun x => ((ψ x * fderiv ℝ f x (e k) : ℝ) : ℂ) := by
      funext x
      simp [hG, Complex.real_smul]
    simp only [smul_eq_mul] at h
    rw [e1, e2, integral_complex_ofReal, integral_complex_ofReal, h, Complex.ofReal_neg]
  have hnorm : ∀ {g : Plane → ℝ}, MemLp g 2 volume → ∀ p : ℝ≥0∞,
      eLpNorm (fun x => (g x : ℂ)) p volume = eLpNorm g p volume := by
    intro g hg p
    exact eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      hg.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
  have h := hC U G h2.ofReal (fun j => (hd j).ofReal) hUw
  rw [hnorm h2, hnorm h2] at h
  refine h.trans (mul_le_mul_right ?_ _)
  have e3 : (fun x => ‖G 0 x‖ + ‖G 1 x‖) =
      (fun x => ‖fderiv ℝ f x (e 0)‖) + fun x => ‖fderiv ℝ f x (e 1)‖ := by
    funext x
    simp [hG]
  rw [e3, Fin.sum_univ_two]
  refine (eLpNorm_add_le one_le_two).trans_eq ?_
  rw [eLpNorm_norm _ (hd 0).aestronglyMeasurable, eLpNorm_norm _ (hd 1).aestronglyMeasurable]

end Magnetic.GaugeDiff
