module

public import css_gwp.Strichartz.Defs
public import css_gwp.Paradifferential.Defs
public import css_gwp.Strichartz.Gronwall.Control
import css_gwp.Strichartz.Energy
import css_gwp.Picard.Growth.Basic
import css_gwp.Picard.Path.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The integrated energy estimate for the linear paradifferential equation

Section 8 of the paper: Gronwall's inequality applied to Proposition 8.1, (8.1):
`‖(s^{1/2}𝐃)^{(≤ n)} u(t)‖ ≤ C (‖(s^{1/2}𝐃)^{(≤ n)} u(0)‖ + ∫_0^t ‖(s^{1/2}𝐃)^{(≤ n)} N‖)
exp (C ∫_0^t 𝒞^♯)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.AffineBounds

/-- Gronwall's inequality with an integrable coefficient. -/
private theorem gronwall_var {t α : ℝ} (ht : 0 ≤ t) {y k : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 t)) (hk : IntervalIntegrable k volume 0 t)
    (hk0 : ∀ r, 0 ≤ k r) (h : ∀ r ∈ Icc 0 t, y r ≤ α + ∫ q in (0 : ℝ)..r, k q * y q) :
    y t ≤ α * Real.exp (∫ q in (0 : ℝ)..t, k q) := by
  have hyu : ContinuousOn y (uIcc 0 t) := by rwa [uIcc_of_le ht]
  have hky : IntervalIntegrable (fun q => k q * y q) volume 0 t := hk.mul_continuousOn hyu
  set Z : ℝ → ℝ := fun r => α + ∫ q in (0 : ℝ)..r, k q * y q with hZ
  set K : ℝ → ℝ := fun r => ∫ q in (0 : ℝ)..r, k q with hK
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hZa : AbsolutelyContinuousOnInterval Z 0 t := by
    have h1 : LipschitzOnWith 0 (fun _ : ℝ => α) (uIcc 0 t) :=
      (LipschitzWith.const α).lipschitzOnWith
    exact h1.absolutelyContinuousOnInterval.fun_add
      (hky.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hKa : AbsolutelyContinuousOnInterval K 0 t :=
    hk.absolutelyContinuousOnInterval_intervalIntegral h0
  have hEa : AbsolutelyContinuousOnInterval (fun r => Real.exp (-K r)) 0 t := by
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hKa.continuousOn
    have hl : LipschitzOnWith (Real.exp M).toNNReal (fun x => Real.exp (-x))
        (Metric.closedBall 0 M) := by
      refine (convex_closedBall (0 : ℝ) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun x => Real.exp (-x) * -1)
        (fun x _ => ((hasDerivAt_neg x).exp).hasDerivWithinAt) fun x hx => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_neg_one,
        norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      exact Real.exp_le_exp.2 ((neg_le_abs x).trans hx)
    exact hl.comp_absolutelyContinuousOnInterval
      (fun r hr => mem_closedBall_zero_iff.2 (hM r hr)) hKa
  have hW := hZa.fun_mul hEa
  have hFTC := hW.integral_deriv_eq_sub
  have hle : ∫ r in (0 : ℝ)..t, deriv (fun r => Z r * Real.exp (-K r)) r ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    refine integral_nonpos_of_ae ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hky.ae_hasDerivAt_integral, hk.ae_hasDerivAt_integral] with r h1 h2 hr
    have hru : r ∈ uIcc 0 t := by
      rw [uIcc_of_le ht]
      exact Ioc_subset_Icc_self hr
    have dZ : HasDerivAt Z (k r * y r) r := (h1 hru 0 h0).const_add α
    have dK : HasDerivAt K (k r) r := h2 hru 0 h0
    rw [(dZ.fun_mul dK.fun_neg.exp).deriv, Pi.zero_apply]
    have h3 : y r ≤ Z r := h r (Ioc_subset_Icc_self hr)
    have h4 : k r * (y r - Z r) * Real.exp (-K r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hk0 r) (sub_nonpos.2 h3)) (Real.exp_pos _).le
    linear_combination h4
  rw [hFTC] at hle
  have hZ0 : Z 0 = α := by simp [hZ]
  have hK0 : K 0 = 0 := by simp [hK]
  rw [hZ0, hK0, neg_zero, Real.exp_zero, mul_one, sub_nonpos] at hle
  have h1 : Z t ≤ α * Real.exp (K t) := by
    have h2 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (K t)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
  exact (h t ⟨ht, le_rfl⟩).trans h1

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} {u w : HPlane → ℂ}

/-- `‖(s^{1/2}𝐃)^{(m)} w(r)‖` as a real number. -/
private noncomputable def nrm (A : DConn) (s : ℝ) (w : HPlane → ℂ) (m : ℕ) (r : ℝ) : ℝ :=
  s ^ ((m : ℝ) / 2) * ∑ J : Fin m → Fin 2, l2N (fun x => covP (paraPot A s) w (List.ofFn J) (r, x))

private theorem nrm_nonneg (hs : 0 ≤ s) (m : ℕ) (r : ℝ) : 0 ≤ nrm A s w m r :=
  mul_nonneg (Real.rpow_nonneg hs _) (Finset.sum_nonneg fun _ _ => l2N_nonneg _)

private theorem continuousOn_nrm (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hw : HinfPath T w) (m : ℕ) : ContinuousOn (nrm A s w m) (Icc 0 T) :=
  continuousOn_const.mul (continuousOn_finsetSum _ fun _ _ =>
    HinfPath.continuousOn_l2N hT (h.hinfPath_covPara hT hS hs hw _))

private theorem scaledNormLe_eq_nrm (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hw : HinfPath T w) (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    scaledNormLe (A.slice r s) s n (sl w r) =
      ENNReal.ofReal (∑ m ∈ Finset.range (n + 1), nrm A s w m r) := by
  unfold scaledNormLe
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ => nrm_nonneg hs.1 m r]
  exact Finset.sum_congr rfl fun m _ => h.scaledNorm_eq hT hS hs hw m hr

/-- The energy of order `m` is bounded by the square of the norm, and conversely. -/
private theorem energy_le_nrm_sq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hw : HinfPath T w) (m : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    paraEnergy m A s w r ≤ nrm A s w m r ^ 2 ∧
      nrm A s w m r ≤ 2 ^ m * Real.sqrt (paraEnergy m A s w r) := by
  set l : (Fin m → Fin 2) → ℝ := fun J =>
    l2N (fun x => covP (paraPot A s) w (List.ofFn J) (r, x)) with hl
  have hl0 : ∀ J, 0 ≤ l J := fun J => l2N_nonneg _
  set q := s ^ ((m : ℝ) / 2) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hs.1 _
  have hq2 : q ^ 2 = s ^ m := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hs.1]
    norm_num
  have he : paraEnergy m A s w r = ∑ J, (q * l J) ^ 2 := by
    rw [h.paraEnergy_eq hT hS hs hw m hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_pow, hq2]
  have hn : nrm A s w m r = ∑ J, q * l J := by
    rw [nrm, Finset.mul_sum]
  rw [he, hn]
  refine ⟨Finset.sum_sq_le_sq_sum_of_nonneg fun J _ => mul_nonneg hq0 (hl0 J), ?_⟩
  have h1 : ∀ J, q * l J ≤ Real.sqrt (∑ J, (q * l J) ^ 2) := fun J =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun J => (q * l J) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ J))
  refine (Finset.sum_le_sum fun J _ => h1 J).trans (le_of_eq ?_)
  simp

/-- The integrated form of (8.1), by Gronwall's inequality. -/
theorem para_gronwall {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ) (t s : ℝ), 0 < T → 0 < S →
    IsSmoothDP lam T S A φ X → HinfPath T u → t ∈ Icc 0 T → s ∈ Ioc 0 S →
    scaledNormLe (A.slice t s) s n (sl u t) ≤
      C * (scaledNormLe (A.slice 0 s) s n (sl u 0) +
          ∫⁻ r in Ioo 0 t, scaledNormLe (A.slice r s) s n (sl (paraOp (A.atS s) u) r)) *
        ENNReal.ofReal (Real.exp (C * (∫⁻ r in Ioo 0 t, cSharp S X φ r s).toReal)) := by
  choose C hC using fun m : ℕ => para_energy hlam m
  set K1 : ℝ≥0 := ∑ m ∈ Finset.range (n + 1), 2 ^ m with hK1
  set K : ℝ≥0 := (∑ m ∈ Finset.range (n + 1), C m) * K1 ^ 2 with hK
  have hK11 : 1 ≤ K1 := by
    have := Finset.single_le_sum (f := fun m => (2 : ℝ≥0) ^ m) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.succ_pos n))
    simpa using this
  refine ⟨K1 * (K + 1), fun T S A φ X u t s hT hS h hu ht hs => ?_⟩
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have hs0 : 0 ≤ s := hs.1.le
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  -- the right side
  set g := paraPath T A s u [] with hg
  have hgP : HinfPath T g := h.hinfPath_paraPath hT hS hsI hu []
  have hgN : ∀ r ∈ Ioo 0 T, sl (paraOp (A.atS s) u) r = sl g r := fun r hr =>
    funext fun x => h.paraOp_eqOn_paraPath hT hS hsI hu [] ⟨hr, mem_univ x⟩
  set y : ℝ → ℝ := fun r => Real.sqrt (∑ m ∈ Finset.range (n + 1), paraEnergy m A s u r) with hy
  set F : ℝ → ℝ := fun r => ∑ m ∈ Finset.range (n + 1), nrm A s g m r with hF
  set Le : ℝ → ℝ := fun r => ∑ m ∈ Finset.range (n + 1), nrm A s u m r with hLe
  have hF0 : ∀ r, 0 ≤ F r := fun r => Finset.sum_nonneg fun m _ => nrm_nonneg hs0 m r
  have hFc : ContinuousOn F (Icc 0 T) :=
    continuousOn_finsetSum _ fun m _ => continuousOn_nrm h hT hS hsI hgP m
  have hEn : ∀ m r, 0 ≤ r → r ≤ T → 0 ≤ paraEnergy m A s u r := by
    intro m r h1 h2
    rw [h.paraEnergy_eq hT hS hsI hu m ⟨h1, h2⟩]
    exact mul_nonneg (pow_nonneg hs0 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hEsum : ∀ r ∈ Icc 0 T, 0 ≤ ∑ m ∈ Finset.range (n + 1), paraEnergy m A s u r :=
    fun r hr => Finset.sum_nonneg fun m _ => hEn m r hr.1 hr.2
  have hy0 : ∀ r, 0 ≤ y r := fun r => Real.sqrt_nonneg _
  have hyLe : ∀ r ∈ Icc 0 T, y r ≤ Le r := by
    intro r hr
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun m _ => nrm_nonneg hs0 m r, ?_⟩
    refine (Finset.sum_le_sum fun m _ => (energy_le_nrm_sq h hT hS hsI hu m hr).1).trans ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun m _ => nrm_nonneg hs0 m r
  have hLey : ∀ r ∈ Icc 0 T, Le r ≤ K1 * y r := by
    intro r hr
    rw [hK1]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (energy_le_nrm_sq h hT hS hsI hu m hr).2.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    exact Finset.single_le_sum (f := fun m => paraEnergy m A s u r)
      (fun k _ => hEn k r hr.1 hr.2) hm
  have hyc : ContinuousOn y (Icc 0 T) := by
    refine ContinuousOn.sqrt (continuousOn_finsetSum _ fun m _ => ?_)
    refine ContinuousOn.congr (f := fun r => s ^ m * ∑ J : Fin m → Fin 2,
      l2N (fun x => covP (paraPot A s) u (List.ofFn J) (r, x)) ^ 2) ?_
      fun r hr => h.paraEnergy_eq hT hS hsI hu m hr
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun J _ =>
      (HinfPath.continuousOn_l2N hT (h.hinfPath_covPara hT hS hsI hu _)).pow 2)
  -- the control parameter
  obtain ⟨c, M, hcm, hc⟩ := h.exists_cSharp_majorant hT hS hsI
  set cr : ℝ → ℝ := (Ioo 0 T).indicator (fun r => (c r).toReal) with hcr
  have hcr0 : ∀ r, 0 ≤ cr r := fun r => indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) r
  have hcrm : Measurable cr := hcm.ennreal_toReal.indicator measurableSet_Ioo
  have hcrb : ∀ r, ‖cr r‖ ≤ M := by
    intro r
    rw [Real.norm_of_nonneg (hcr0 r)]
    by_cases hr : r ∈ Ioo 0 T
    · rw [hcr, indicator_of_mem hr]
      exact ENNReal.toReal_le_coe_of_le_coe (hc r hr).2
    · rw [hcr, indicator_of_notMem hr]
      exact M.coe_nonneg
  have hcri : ∀ a b : ℝ, IntervalIntegrable cr volume a b := fun a b =>
    (intervalIntegrable_const (c := (M : ℝ))).mono_fun' hcrm.aestronglyMeasurable
      (Eventually.of_forall hcrb)
  have hcS : ∀ r ∈ Ioo 0 T, cSharp S X φ r s = ENNReal.ofReal (cr r) := by
    intro r hr
    rw [hcr, indicator_of_mem hr, ENNReal.ofReal_toReal, (hc r hr).1]
    exact ((hc r hr).2.trans_lt ENNReal.coe_lt_top).ne
  -- the differential inequality
  have hderiv : ∀ r ∈ Ioo 0 T, ∃ D : ℝ, HasDerivAt (fun r => y r ^ 2) D r ∧
      D ≤ K * y r * (F r + cr r * y r) := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have hd : ∀ m, DifferentiableAt ℝ (paraEnergy m A s u) r ∧
        |deriv (paraEnergy m A s u) r| ≤ C m * (nrm A s u m r * nrm A s g m r +
          cr r * (∑ k ∈ Finset.range (m + 1), nrm A s u k r) ^ 2) := by
      intro m
      obtain ⟨h1, h2⟩ := hC m T S A φ X u r s hS h hu hr hs
      refine ⟨h1, ?_⟩
      have hsum : 0 ≤ ∑ k ∈ Finset.range (m + 1), nrm A s u k r :=
        Finset.sum_nonneg fun k _ => nrm_nonneg hs0 k r
      have hu0 := nrm_nonneg (A := A) (w := u) hs0 m r
      have hg0 := nrm_nonneg (A := A) (w := g) hs0 m r
      have hpos : 0 ≤ nrm A s u m r * nrm A s g m r +
          cr r * (∑ k ∈ Finset.range (m + 1), nrm A s u k r) ^ 2 :=
        add_nonneg (mul_nonneg hu0 hg0) (mul_nonneg (hcr0 r) (sq_nonneg _))
      rw [hgN r hr, h.scaledNorm_eq hT hS hsI hu m hr', h.scaledNorm_eq hT hS hsI hgP m hr',
        scaledNormLe_eq_nrm h hT hS hsI hu m hr', hcS r hr] at h2
      change _ ≤ (C m : ℝ≥0∞) * (ENNReal.ofReal (nrm A s u m r) * ENNReal.ofReal (nrm A s g m r)
        + ENNReal.ofReal (cr r) *
          ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), nrm A s u k r) ^ 2) at h2
      rw [← ENNReal.ofReal_pow hsum, ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul (hcr0 r),
        ← ENNReal.ofReal_add (mul_nonneg hu0 hg0) (mul_nonneg (hcr0 r) (sq_nonneg _)),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (C m).coe_nonneg] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (C m).coe_nonneg hpos)).1 h2
    refine ⟨∑ m ∈ Finset.range (n + 1), deriv (paraEnergy m A s u) r, ?_, ?_⟩
    · refine (HasDerivAt.fun_sum fun m (_ : m ∈ Finset.range (n + 1)) =>
        (hd m).1.hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
      exact Real.sq_sqrt (hEsum q (Ioo_subset_Icc_self hq))
    · have hK1' : (1 : ℝ) ≤ K1 := by exact_mod_cast hK11
      have hbound : ∀ m ∈ Finset.range (n + 1), deriv (paraEnergy m A s u) r ≤
          C m * ((K1 : ℝ) ^ 2 * y r * (F r + cr r * y r)) := by
        intro m hm
        refine (le_abs_self _).trans ((hd m).2.trans
          (mul_le_mul_of_nonneg_left ?_ (C m).coe_nonneg))
        have h1 : ∑ k ∈ Finset.range (m + 1), nrm A s u k r ≤ K1 * y r :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hm)))
            fun k _ _ => nrm_nonneg hs0 k r).trans (hLey r hr')
        have h2 : nrm A s u m r ≤ K1 * y r :=
          (Finset.single_le_sum (f := fun k => nrm A s u k r) (fun k _ => nrm_nonneg hs0 k r)
            hm).trans (hLey r hr')
        have h3 : nrm A s g m r ≤ F r :=
          Finset.single_le_sum (f := fun k => nrm A s g k r) (fun k _ => nrm_nonneg hs0 k r) hm
        have h4 : (K1 : ℝ) ≤ K1 ^ 2 := by nlinarith
        have h5 : nrm A s u m r * nrm A s g m r ≤ (K1 : ℝ) ^ 2 * y r * F r :=
          mul_le_mul (h2.trans (mul_le_mul_of_nonneg_right h4 (hy0 r))) h3 (nrm_nonneg hs0 m r)
            (mul_nonneg (sq_nonneg _) (hy0 r))
        have h6 : cr r * (∑ k ∈ Finset.range (m + 1), nrm A s u k r) ^ 2 ≤
            cr r * (K1 * y r) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.sum_nonneg fun k _ => nrm_nonneg hs0 k r) h1 2) (hcr0 r)
        linear_combination h5 + h6
      refine (Finset.sum_le_sum hbound).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, hK]
      push_cast
      ring
  choose! D hD hDle using hderiv
  -- the integrated inequality
  set H : ℝ → ℝ := fun r => (K : ℝ) * (F r + cr r * y r) with hH
  have hH0 : ∀ r, 0 ≤ H r := fun r =>
    mul_nonneg K.coe_nonneg (add_nonneg (hF0 r) (mul_nonneg (hcr0 r) (hy0 r)))
  have hFi : ∀ r ∈ Icc 0 T, IntervalIntegrable F volume 0 r := fun r hr =>
    (hFc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  have hyu : ∀ r ∈ Icc 0 T, ContinuousOn y (uIcc 0 r) := fun r hr => by
    rw [uIcc_of_le hr.1]
    exact hyc.mono (Icc_subset_Icc_right hr.2)
  have hHi : ∀ r ∈ Icc 0 T, IntervalIntegrable H volume 0 r := fun r hr =>
    ((hFi r hr).add ((hcri 0 r).mul_continuousOn (hyu r hr))).const_mul _
  have hHm : AEMeasurable (fun r => ENNReal.ofReal (H r)) (volume.restrict (Ioo 0 T)) := by
    refine AEMeasurable.ennreal_ofReal (AEMeasurable.const_mul (AEMeasurable.add ?_
      (hcrm.aemeasurable.mul ?_)) _)
    · exact (hFc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
    · exact (hyc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hlin : ∀ (f : ℝ → ℝ) (r : ℝ), 0 ≤ r → IntervalIntegrable f volume 0 r →
      (∀ q, q ∈ Ioo 0 r → 0 ≤ f q) →
      ∫⁻ q in Ioo 0 r, ENNReal.ofReal (f q) = ENNReal.ofReal (∫ q in (0 : ℝ)..r, f q) := by
    intro f r hr hf hf0
    rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).1 hf
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hf0)
  have hint : ∀ r ∈ Icc 0 T, y r ≤ y 0 + ∫ q in (0 : ℝ)..r, H q := by
    intro r hr
    have key := energy_sqrt_le (T := T) (N := y) (D := D) (H := fun r => ENNReal.ofReal (H r))
      hyc (fun q _ => hy0 q) hD hHm (fun q _ => ENNReal.ofReal_ne_top) (fun q hq => by
        rw [ENNReal.toReal_ofReal (hH0 q)]
        refine (hDle q hq).trans ?_
        have h1 : 0 ≤ (K : ℝ) * y q * (F q + cr q * y q) :=
          mul_nonneg (mul_nonneg K.coe_nonneg (hy0 q))
            (add_nonneg (hF0 q) (mul_nonneg (hcr0 q) (hy0 q)))
        rw [hH]
        linear_combination h1) (s := 0) (t := r) ⟨le_rfl, hT.le⟩ hr
    rw [hlin H r hr.1 (hHi r hr) fun q _ => hH0 q,
      ← ENNReal.ofReal_add (hy0 0) (intervalIntegral.integral_nonneg hr.1 fun q _ => hH0 q)] at key
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hy0 0)
      (intervalIntegral.integral_nonneg hr.1 fun q _ => hH0 q))).1 key
  -- Gronwall
  set α : ℝ := y 0 + K * ∫ q in (0 : ℝ)..t, F q with hα
  have hIF : 0 ≤ ∫ q in (0 : ℝ)..t, F q :=
    intervalIntegral.integral_nonneg ht.1 fun q _ => hF0 q
  have hIc : 0 ≤ ∫ q in (0 : ℝ)..t, cr q :=
    intervalIntegral.integral_nonneg ht.1 fun q _ => hcr0 q
  have hgr : y t ≤ α * Real.exp (∫ q in (0 : ℝ)..t, K * cr q) := by
    refine gronwall_var ht.1 (hyc.mono (Icc_subset_Icc_right ht.2)) ((hcri 0 t).const_mul _)
      (fun r => mul_nonneg K.coe_nonneg (hcr0 r)) fun r hr => ?_
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    refine (hint r hrT).trans ?_
    have h1 : ∫ q in (0 : ℝ)..r, H q =
        K * (∫ q in (0 : ℝ)..r, F q) + ∫ q in (0 : ℝ)..r, K * cr q * y q := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((hFi r hrT).const_mul _)]
      · refine intervalIntegral.integral_congr fun q _ => ?_
        simp only [hH]
        ring
      · exact ((hcri 0 r).const_mul _).mul_continuousOn (hyu r hrT)
    have h2 : ∫ q in (0 : ℝ)..r, F q ≤ ∫ q in (0 : ℝ)..t, F q :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall hF0) (hFi t ht)
    have h3 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    rw [h1, hα]
    linarith
  rw [intervalIntegral.integral_const_mul] at hgr
  -- translation
  have hcI : (∫⁻ r in Ioo 0 t, cSharp S X φ r s).toReal = ∫ q in (0 : ℝ)..t, cr q := by
    have h1 : ∫⁻ r in Ioo 0 t, cSharp S X φ r s = ∫⁻ r in Ioo 0 t, ENNReal.ofReal (cr r) :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr =>
        hcS r ⟨hr.1, hr.2.trans_le ht.2⟩
    rw [h1, hlin cr t ht.1 (hcri 0 t) fun q _ => hcr0 q, ENNReal.toReal_ofReal hIc]
  have hFI : ∫⁻ r in Ioo 0 t, scaledNormLe (A.slice r s) s n (sl (paraOp (A.atS s) u) r) =
      ENNReal.ofReal (∫ q in (0 : ℝ)..t, F q) := by
    rw [← hlin F t ht.1 (hFi t ht) fun q _ => hF0 q]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
    rw [hgN r hrT]
    exact scaledNormLe_eq_nrm h hT hS hsI hgP n (Ioo_subset_Icc_self hrT)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [scaledNormLe_eq_nrm h hT hS hsI hu n ht, scaledNormLe_eq_nrm h hT hS hsI hu n h0T, hFI,
    hcI, ← ENNReal.ofReal_add (Finset.sum_nonneg fun m _ => nrm_nonneg hs0 m 0) hIF,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun m _ => nrm_nonneg hs0 m 0) hIF))]
  refine ENNReal.ofReal_le_ofReal ?_
  change Le t ≤ ((K1 * (K + 1) : ℝ≥0) : ℝ) * (Le 0 + ∫ q in (0 : ℝ)..t, F q) *
    Real.exp (((K1 * (K + 1) : ℝ≥0) : ℝ) * ∫ q in (0 : ℝ)..t, cr q)
  have hK1' : (1 : ℝ) ≤ K1 := by exact_mod_cast hK11
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hLe0 : 0 ≤ Le 0 := Finset.sum_nonneg fun m _ => nrm_nonneg hs0 m 0
  have hα1 : α ≤ (K + 1) * (Le 0 + ∫ q in (0 : ℝ)..t, F q) := by
    have h1 := hyLe 0 h0T
    have h2 := mul_nonneg hK0 hLe0
    rw [hα]
    linear_combination h1 + h2 + hIF
  have hexp : Real.exp (K * ∫ q in (0 : ℝ)..t, cr q) ≤
      Real.exp (((K1 * (K + 1) : ℝ≥0) : ℝ) * ∫ q in (0 : ℝ)..t, cr q) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hIc)
    push_cast
    nlinarith
  push_cast at hexp ⊢
  calc Le t ≤ K1 * y t := hLey t ht
    _ ≤ K1 * (α * Real.exp (K * ∫ q in (0 : ℝ)..t, cr q)) :=
      mul_le_mul_of_nonneg_left hgr (by positivity)
    _ ≤ K1 * (((K + 1) * (Le 0 + ∫ q in (0 : ℝ)..t, F q)) *
        Real.exp (K1 * (K + 1) * ∫ q in (0 : ℝ)..t, cr q)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hα1 hexp (Real.exp_pos _).le ?_) (by positivity)
      exact mul_nonneg (by positivity) (add_nonneg hLe0 hIF)
    _ = _ := by ring

end Magnetic
