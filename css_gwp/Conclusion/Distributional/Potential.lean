module

public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Caloric.GeneralMetric
import css_gwp.Conclusion.Distributional.Ampere
import css_gwp.Conclusion.Distributional.HeatDivPot.Pairing
import css_gwp.Conclusion.Distributional.Potential.Basic
import css_gwp.Conclusion.Distributional.Potential.Flux
import css_gwp.Conclusion.Distributional.Potential.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.L2Space
import css_gwp.Conclusion.Distributional.Limit.Pairings

/-!
# The electric potential of a solution in caloric-temporal gauge

In a finite-energy solution of (CSS) in caloric-temporal gauge, `A_t` is the function
`FEConfig.elecPot` of the configuration at time `t`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace Magnetic

/-- A function on the plane which is continuous on an open set and vanishes off a compact subset of
it is integrable. -/
private lemma pot_integrable {g : ℝ × ℝ → ℝ} {K U : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hg : ContinuousOn g U) (h0 : ∀ p ∉ K, g p = 0) :
    Integrable g (volume.prod volume) := by
  have hs : tsupport g ⊆ K :=
    closure_minimal (fun p hp => by_contra fun h => hp (h0 p h)) hK.isClosed
  exact (hg.continuous_of_tsupport_subset hU (hs.trans hKU)).integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport g) hs)

/-- A test function in time times a function continuous on `[0, T]` is integrable. -/
private lemma pot_integrable_time {T : ℝ} {g w : ℝ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T) (hw : ContinuousOn w (Ioo 0 T)) :
    Integrable fun t => g t * w t :=
  ((hg.continuousOn.mul hw).continuous_of_tsupport_subset isOpen_Ioo
    (tsupport_mul_subset_left.trans hs)).integrable_of_hasCompactSupport hc.mul_right

/-- `∫ a(t) w(t, s) dt` is continuous in `s`. -/
private lemma pot_continuousOn_integral {T : ℝ} (hT : 0 < T) {J : Set ℝ} {a : ℝ → ℝ}
    (ha : Continuous a) (has : tsupport a ⊆ Ioo 0 T) {w : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc 0 T ×ˢ J)) :
    ContinuousOn (fun s => ∫ t, a t * w t s) J := by
  set c : ℝ → ℝ := fun t => max 0 (min t T) with hc
  have hcc : Continuous c := by fun_prop
  have hcm : ∀ t, c t ∈ Icc 0 T := fun t => ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have h0 : ∀ t ∉ Icc 0 T, a t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (Ioo_subset_Icc_self (has h))
  have e : ∀ s t, a t * w t s = a t * w (c t) s := by
    intro s t
    by_cases ht : t ∈ Icc 0 T
    · have h1 : c t = t := by simp only [hc, min_eq_left ht.2, max_eq_right ht.1]
      rw [h1]
    · rw [h0 t ht, zero_mul, zero_mul]
  simp only [e]
  refine continuousOn_integral_of_compact_support (k := Icc 0 T) isCompact_Icc ?_
    (fun s t _ ht => by rw [h0 t ht, zero_mul])
  refine (ha.comp continuous_snd).continuousOn.mul ?_
  exact hw.comp ((hcc.comp continuous_snd).prodMk continuous_fst).continuousOn
    fun p hp => mk_mem_prod (hcm p.2) hp.1

/-- The integrand of the weak form of `∂_sA_t = ΔA_t - ΔA_t(0) + Z`. -/
private noncomputable def potG (a b Z : ℝ → ℝ) (F1 F2 : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  a t * (deriv b s * F1 t s + b s * (F2 t s - F2 t 0 + Z t))

private lemma pot_integrable_potG {T S : ℝ} (hS : 0 < S) {a b Z : ℝ → ℝ} {F1 F2 : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (has : tsupport a ⊆ Ioo 0 T)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ioo 0 S)
    (hZ : ContinuousOn Z (Ioo 0 T))
    (h1 : ContinuousOn (fun p : ℝ × ℝ => F1 p.1 p.2) (Icc 0 T ×ˢ Icc 0 S))
    (h2 : ContinuousOn (fun p : ℝ × ℝ => F2 p.1 p.2) (Icc 0 T ×ˢ Icc 0 S)) :
    Integrable (Function.uncurry (potG a b Z F1 F2)) (volume.prod volume) := by
  have hsub : Ioo 0 T ×ˢ Ioo 0 S ⊆ Icc 0 T ×ˢ Icc 0 S :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hfst : MapsTo Prod.fst (Ioo 0 T ×ˢ Ioo 0 S) (Ioo 0 T) := fun p hp => hp.1
  refine pot_integrable (hac.prod hbc) (isOpen_Ioo.prod isOpen_Ioo)
    (prod_mono has hbs) ?_ fun p hp => ?_
  · have h20 : ContinuousOn (fun p : ℝ × ℝ => F2 p.1 0) (Ioo 0 T ×ˢ Ioo 0 S) :=
      h2.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp => mk_mem_prod (Ioo_subset_Icc_self hp.1) (left_mem_Icc.2 hS.le)
    refine (ha.continuous.comp continuous_fst).continuousOn.mul ?_
    refine (((hb.continuous_deriv (by simp)).comp continuous_snd).continuousOn.mul
      (h1.mono hsub)).add ?_
    exact (hb.continuous.comp continuous_snd).continuousOn.mul
      (((h2.mono hsub).sub h20).add (hZ.comp continuous_fst.continuousOn hfst))
  · rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
    · simp [Function.uncurry, potG, image_eq_zero_of_notMem_tsupport h]
    · have h0 : b p.2 = 0 := image_eq_zero_of_notMem_tsupport h
      have h0' : deriv b p.2 = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_deriv_subset h')
      simp [Function.uncurry, potG, h0, h0']

/-- The weak equation for the difference of the two potentials, from the weak equation for `A_t`
(`F1A`, `F2A` are the pairings of `A_t` with `φ` and `Δφ`, and `∂_tQ = Z - F2A(t, 0)`) and the
equation for `FEConfig.elecPot` (`F1P`, `F2P`). -/
private lemma pot_weak {T S : ℝ} (hS : 0 < S) {a b Z Q : ℝ → ℝ} {F1A F2A F1P F2P : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (has : tsupport a ⊆ Ioo 0 T)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ioo 0 S)
    (hZc : ContinuousOn Z (Ioo 0 T))
    (c1A : ContinuousOn (fun p : ℝ × ℝ => F1A p.1 p.2) (Icc 0 T ×ˢ Icc 0 S))
    (c2A : ContinuousOn (fun p : ℝ × ℝ => F2A p.1 p.2) (Icc 0 T ×ˢ Icc 0 S))
    (c1P : ContinuousOn (fun p : ℝ × ℝ => F1P p.1 p.2) (Icc 0 T ×ˢ Icc 0 S))
    (c2P : ContinuousOn (fun p : ℝ × ℝ => F2P p.1 p.2) (Icc 0 T ×ˢ Icc 0 S))
    (hQd : ∀ t ∈ Ioo 0 T, HasDerivAt Q (Z t - F2A t 0) t)
    (hA0 : ∫ t, ∫ s, (a t * deriv b s * F1A t s + a t * b s * F2A t s -
      deriv a t * b s * Q t) = 0)
    (hP : ∀ t ∈ Ioo 0 T, ∫ s, (deriv b s * F1P t s + b s * (F2P t s - F2P t 0 + Z t)) = 0) :
    ∫ s, (deriv b s * (∫ t, a t * ((F1A t s - F1P t s) - (F1A t 0 - F1P t 0))) +
      b s * ∫ t, a t * ((F2A t s - F2P t s) - (F2A t 0 - F2P t 0))) = 0 := by
  have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  have hsl : ∀ (F : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Icc 0 T ×ˢ Icc 0 S) → ∀ r ∈ Icc 0 S, ContinuousOn (fun t => F t r) (Ioo 0 T) :=
    fun F hF r hr => ContinuousOn.comp (g := fun p : ℝ × ℝ => F p.1 p.2)
      (f := fun t => (t, r)) hF (by fun_prop : Continuous fun t : ℝ => (t, r)).continuousOn
      fun t ht => mk_mem_prod (Ioo_subset_Icc_self ht) hr
  have ha0 : ∀ t ∉ Ioo 0 T, a t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (has h')
  have hsub : Ioo 0 T ×ˢ Ioo 0 S ⊆ Icc 0 T ×ˢ Icc 0 S :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hb' : Continuous (deriv b) := hb.continuous_deriv (by simp)
  have ha' : Continuous (deriv a) := ha.continuous_deriv (by simp)
  have cA0 : ContinuousOn (fun t => F2A t 0) (Ioo 0 T) := hsl F2A c2A 0 h0S
  set HA : ℝ → ℝ → ℝ := fun t s => a t * deriv b s * F1A t s +
    a t * b s * F2A t s - deriv a t * b s * Q t with hHA
  have hHAi : Integrable (Function.uncurry HA) (volume.prod volume) := by
    refine pot_integrable (hac.prod hbc) (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono has hbs) ?_ fun p hp => ?_
    · have hQc : ContinuousOn Q (Ioo 0 T) := fun t ht =>
        (hQd t ht).continuousAt.continuousWithinAt
      refine (((((ha.continuous.comp continuous_fst).mul
        (hb'.comp continuous_snd)).continuousOn.mul (c1A.mono hsub))).add
        (((ha.continuous.comp continuous_fst).mul
          (hb.continuous.comp continuous_snd)).continuousOn.mul
          (c2A.mono hsub))).sub ?_
      exact ((ha'.comp continuous_fst).mul
        (hb.continuous.comp continuous_snd)).continuousOn.mul
        (hQc.comp continuous_fst.continuousOn fun p hp => hp.1)
    · rcases not_and_or.1 (mem_prod.not.1 hp) with h' | h'
      · have h0 : a p.1 = 0 := image_eq_zero_of_notMem_tsupport h'
        have h0' : deriv a p.1 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h'' => h' (tsupport_deriv_subset h'')
        simp [Function.uncurry, hHA, h0, h0']
      · have h0 : b p.2 = 0 := image_eq_zero_of_notMem_tsupport h'
        have h0' : deriv b p.2 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h'' => h' (tsupport_deriv_subset h'')
        simp [Function.uncurry, hHA, h0, h0']
  set GA := potG a b Z F1A F2A with hGA
  set GP := potG a b Z F1P F2P with hGP
  have hGAi : Integrable (Function.uncurry GA) (volume.prod volume) :=
    pot_integrable_potG hS ha hac has hb hbc hbs hZc c1A c2A
  have hGPi : Integrable (Function.uncurry GP) (volume.prod volume) :=
    pot_integrable_potG hS ha hac has hb hbc hbs hZc c1P c2P
  have hswap : ∀ s, ∫ t, HA t s = ∫ t, GA t s := by
    intro s
    by_cases hs : s ∈ Ioo 0 S
    swap
    · have h0 : b s = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (hbs h')
      have h0' : deriv b s = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hs (hbs (tsupport_deriv_subset h'))
      simp [hHA, hGA, potG, h0, h0']
    have hsI := Ioo_subset_Icc_self hs
    have ibp := elecPot_line_ibp ha hac has hQd (hZc.sub cA0)
    have hQc : ContinuousOn Q (Ioo 0 T) := fun t ht =>
      (hQd t ht).continuousAt.continuousWithinAt
    have i1 : Integrable fun t => deriv a t * Q t :=
      pot_integrable_time ha' hac.deriv (tsupport_deriv_subset.trans has) hQc
    have i2 : Integrable fun t => a t * (Z t - F2A t 0) :=
      pot_integrable_time ha.continuous hac has (hZc.sub cA0)
    have i12 : Integrable fun t => deriv a t * Q t + a t * (Z t - F2A t 0) :=
      i1.add i2
    have iG : Integrable fun t => GA t s := by
      refine pot_integrable_time ha.continuous hac has ?_
      exact (continuousOn_const.mul (hsl _ c1A s hsI)).add
        (continuousOn_const.mul (((hsl _ c2A s hsI).sub cA0).add hZc))
    have e1 : (fun t => HA t s) = fun t => GA t s -
        b s * (deriv a t * Q t + a t * (Z t - F2A t 0)) := by
      funext t
      simp only [hHA, hGA, potG]
      ring
    rw [e1, integral_sub iG (i12.const_mul _), integral_const_mul, ibp, mul_zero, sub_zero]
  have hGA0 : ∫ s, ∫ t, GA t s = 0 := by
    rw [← hA0, integral_integral_swap hHAi]
    exact integral_congr_ae (Eventually.of_forall fun s => (hswap s).symm)
  -- the same equation for `FEConfig.elecPot`
  have hGP0 : ∫ s, ∫ t, GP t s = 0 := by
    rw [← integral_integral_swap hGPi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    change ∫ s, GP t s = 0
    by_cases ht : t ∈ Ioo 0 T
    swap
    · simp [hGP, potG, ha0 t ht]
    simp only [hGP, potG]
    rw [integral_const_mul, hP t ht, mul_zero]
  have hsum : ∫ s, ((∫ t, GA t s) - ∫ t, GP t s) = 0 := by
    have i1 : Integrable (fun s => ∫ t, GA t s) volume := hGAi.integral_prod_right
    have i2 : Integrable (fun s => ∫ t, GP t s) volume := hGPi.integral_prod_right
    rw [integral_sub i1 i2, hGA0, hGP0, sub_zero]
  -- the difference
  set d1 : ℝ → ℝ → ℝ := fun t s => F1A t s - F1P t s with hd1
  set d2 : ℝ → ℝ → ℝ := fun t s => F2A t s - F2P t s with hd2
  have c1d : ContinuousOn (fun p : ℝ × ℝ => d1 p.1 p.2) (Icc 0 T ×ˢ Icc 0 S) := c1A.sub c1P
  have c2d : ContinuousOn (fun p : ℝ × ℝ => d2 p.1 p.2) (Icc 0 T ×ˢ Icc 0 S) := c2A.sub c2P
  change ∫ s, (deriv b s * (∫ t, a t * (d1 t s - d1 t 0)) +
    b s * ∫ t, a t * (d2 t s - d2 t 0)) = 0
  set U1 : ℝ → ℝ := fun s => ∫ t, a t * (d1 t s - d1 t 0) with hU1
  set U2 : ℝ → ℝ := fun s => ∫ t, a t * (d2 t s - d2 t 0) with hU2
  have hUc : ∀ (d : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2)
      (Icc 0 T ×ˢ Icc 0 S) → ContinuousOn (fun s => ∫ t, a t * (d t s - d t 0)) (Ioo 0 S) := by
    intro d hd
    rcases le_or_gt T 0 with hT | hT
    · have h0 : ∀ t, a t = 0 := fun t => ha0 t fun h => (h.1.trans h.2).not_ge hT
      simp only [h0, zero_mul]
      exact continuousOn_const
    refine (pot_continuousOn_integral (w := fun t s => d t s - d t 0) hT ha.continuous has
      ?_).mono Ioo_subset_Icc_self
    exact hd.sub (ContinuousOn.comp (g := fun p : ℝ × ℝ => d p.1 p.2)
      (f := fun p : ℝ × ℝ => (p.1, (0 : ℝ))) hd
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ))).continuousOn
      fun p hp => mk_mem_prod hp.1 h0S)
  set κ : ℝ := ∫ t, a t * d1 t 0 with hκ
  have hpt : ∀ s, (∫ t, GA t s) - ∫ t, GP t s =
      (deriv b s * U1 s + b s * U2 s) + deriv b s * κ := by
    intro s
    by_cases hs : s ∈ Ioo 0 S
    swap
    · have h0 : b s = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (hbs h')
      have h0' : deriv b s = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hs (hbs (tsupport_deriv_subset h'))
      simp [hGA, hGP, potG, h0, h0']
    have hsI := Ioo_subset_Icc_self hs
    have iG : ∀ (F1 F2 : ℝ → ℝ → ℝ),
        ContinuousOn (fun p : ℝ × ℝ => F1 p.1 p.2) (Icc 0 T ×ˢ Icc 0 S) →
        ContinuousOn (fun p : ℝ × ℝ => F2 p.1 p.2) (Icc 0 T ×ˢ Icc 0 S) →
        Integrable fun t => potG a b Z F1 F2 t s := by
      intro F1 F2 h1 h2
      refine pot_integrable_time ha.continuous hac has ?_
      exact (continuousOn_const.mul (hsl F1 h1 s hsI)).add
        (continuousOn_const.mul (((hsl F2 h2 s hsI).sub (hsl F2 h2 0 h0S)).add hZc))
    have j1 : Integrable fun t => a t * (d1 t s - d1 t 0) :=
      pot_integrable_time ha.continuous hac has ((hsl d1 c1d s hsI).sub (hsl d1 c1d 0 h0S))
    have j2 : Integrable fun t => a t * (d2 t s - d2 t 0) :=
      pot_integrable_time ha.continuous hac has ((hsl d2 c2d s hsI).sub (hsl d2 c2d 0 h0S))
    have j3 : Integrable fun t => a t * d1 t 0 :=
      pot_integrable_time ha.continuous hac has (hsl d1 c1d 0 h0S)
    have k1 : Integrable fun t => deriv b s * (a t * (d1 t s - d1 t 0)) := j1.const_mul _
    have k2 : Integrable fun t => b s * (a t * (d2 t s - d2 t 0)) := j2.const_mul _
    have k3 : Integrable fun t => deriv b s * (a t * d1 t 0) := j3.const_mul _
    have k12 : Integrable fun t =>
        deriv b s * (a t * (d1 t s - d1 t 0)) + b s * (a t * (d2 t s - d2 t 0)) := k1.add k2
    rw [hGA, hGP, ← integral_sub (iG F1A F2A c1A c2A) (iG F1P F2P c1P c2P), hU1, hU2, hκ]
    simp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add k1 k2, ← integral_add k12 k3]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [potG, hd1, hd2]
    ring
  have hmul : ∀ (g w : ℝ → ℝ), Continuous g → HasCompactSupport g → tsupport g ⊆ Ioo 0 S →
      ContinuousOn w (Ioo 0 S) → Integrable fun s => g s * w s := fun g w hg hgc hgs hw =>
    pot_integrable_time hg hgc hgs hw
  have l1 : Integrable fun s => deriv b s * U1 s :=
    hmul _ _ hb' hbc.deriv (tsupport_deriv_subset.trans hbs) (hUc d1 c1d)
  have l2 : Integrable fun s => b s * U2 s := hmul _ _ hb.continuous hbc hbs (hUc d2 c2d)
  have l3 : Integrable fun s => deriv b s * κ :=
    (hb'.integrable_of_hasCompactSupport hbc.deriv).mul_const _
  have l12 : Integrable fun s => deriv b s * U1 s + b s * U2 s := l1.add l2
  have hb0 : ∫ s, deriv b s = 0 := by
    have h1 := elecPot_line_ibp (V := fun _ => 1) (V' := fun _ => 0) hb hbc hbs
      (fun s _ => hasDerivAt_const s 1) continuousOn_const
    simpa using h1
  simp only [hpt] at hsum
  rwa [integral_add l12 l3, integral_mul_const, hb0, zero_mul, add_zero] at hsum

/-- Uniqueness for the difference of the two potentials: an `L²` valued function `D` whose averages
`∫ a(t) (D(t, s) - D(t, 0)) dt` solve the heat equation weakly in `(0, S)` vanishes. -/
private lemma pot_vanish {T S M : ℝ} (hT : 0 < T) (hS : 0 < S) (hM0 : 0 ≤ M)
    {D : ℝ → ℝ → Lp ℝ 2 (volume : Measure Plane)}
    (hDc : ∀ f : Lp ℝ 2 (volume : Measure Plane),
      ContinuousOn (fun p : ℝ × ℝ => ⟪D p.1 p.2, f⟫_ℝ) (Icc 0 T ×ˢ Icc 0 S))
    (hM : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ‖D t s‖ ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (has : tsupport a ⊆ Ioo 0 T)
    (hweak : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ (hφ : MemLp φ 2 volume)
      (hΔ : MemLp (planeLap φ) 2 volume), ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ Ioo 0 S →
      ∫ s, (deriv b s * (∫ t, a t * ⟪D t s - D t 0, hφ.toLp φ⟫_ℝ) +
        b s * ∫ t, a t * ⟪D t s - D t 0, hΔ.toLp _⟫_ℝ) = 0)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hψ2 : MemLp ψ 2 volume)
    {σ : ℝ} (hσ : σ ∈ Icc 0 S) : ∫ t, a t * ⟪D t σ - D t 0, hψ2.toLp ψ⟫_ℝ = 0 := by
  have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  have hDc0 : ∀ f : Lp ℝ 2 (volume : Measure Plane),
      ContinuousOn (fun p : ℝ × ℝ => ⟪D p.1 0, f⟫_ℝ) (Icc 0 T ×ˢ Icc 0 S) := fun f =>
    ContinuousOn.comp (g := fun p : ℝ × ℝ => ⟪D p.1 p.2, f⟫_ℝ)
      (f := fun p : ℝ × ℝ => (p.1, (0 : ℝ))) (hDc f)
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ))).continuousOn
      fun p hp => mk_mem_prod hp.1 h0S
  have ha0 : ∀ t ∉ Ioo 0 T, a t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h' => ht (has h')
  have hcd : ∀ (f : Lp ℝ 2 (volume : Measure Plane)), ∀ s ∈ Icc 0 S,
      ContinuousOn (fun t => ⟪D t s - D t 0, f⟫_ℝ) (Ioo 0 T) := by
    intro f s hs
    have h1 : ∀ r ∈ Icc 0 S, ContinuousOn (fun t => ⟪D t r, f⟫_ℝ) (Ioo 0 T) := fun r hr =>
      (hDc f).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => mk_mem_prod (Ioo_subset_Icc_self ht) hr
    simp only [inner_sub_left]
    exact (h1 s hs).sub (h1 0 h0S)
  have hint : ∀ (f : Lp ℝ 2 (volume : Measure Plane)), ∀ s ∈ Icc 0 S,
      Integrable fun t => a t * ⟪D t s - D t 0, f⟫_ℝ := fun f s hs =>
    pot_integrable_time ha.continuous hac has (hcd f s hs)
  have hbd : ∀ s ∈ Icc 0 S, ∀ f : Lp ℝ 2 (volume : Measure Plane),
      ‖∫ t, a t * ⟪D t s - D t 0, f⟫_ℝ‖ ≤ (∫ t, ‖a t‖) * (2 * M) * ‖f‖ := by
    intro s hs f
    have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hac
    rw [← integral_mul_const, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hai.norm.mul_const _).mul_const _)
      (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioo 0 T
    swap
    · simp [ha0 t ht]
    have htI := Ioo_subset_Icc_self ht
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [two_mul]
    exact add_le_add (hM t htI s hs) (hM t htI 0 h0S)
  let Ulin : (s : ℝ) → s ∈ Icc 0 S → Lp ℝ 2 (volume : Measure Plane) →ₗ[ℝ] ℝ := fun s hs =>
    { toFun := fun f => ∫ t, a t * ⟪D t s - D t 0, f⟫_ℝ
      map_add' := fun f g => by
        simp only [inner_add_right, mul_add]
        exact integral_add (hint f s hs) (hint g s hs)
      map_smul' := fun c f => by
        simp only [inner_smul_right, mul_left_comm _ c, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul _ _ }
  set U : ℝ → Lp ℝ 2 (volume : Measure Plane) →L[ℝ] ℝ := fun s =>
    if hs : s ∈ Icc 0 S then (Ulin s hs).mkContinuous _ (hbd s hs) else 0 with hU
  have hUa : ∀ s ∈ Icc 0 S, ∀ f, U s f = ∫ t, a t * ⟪D t s - D t 0, f⟫_ℝ := by
    intro s hs f
    simp only [hU, dite_eq_left hs]
    rfl
  have hUn : ∀ s ∈ Icc 0 S, ‖U s‖ ≤ (∫ t, ‖a t‖) * (2 * M) := by
    intro s hs
    simp only [hU, dite_eq_left hs]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (mul_nonneg zero_le_two hM0)) _
  have hUc : ∀ f, ContinuousOn (fun s => U s f) (Icc 0 S) := by
    intro f
    have h1 : ContinuousOn (fun s => ∫ t, a t * ⟪D t s - D t 0, f⟫_ℝ) (Icc 0 S) := by
      refine pot_continuousOn_integral hT ha.continuous has ?_
      simp only [inner_sub_left]
      exact (hDc f).sub (hDc0 f)
    exact h1.congr fun s hs => hUa s hs f
  have hU0 : U 0 = 0 := by
    refine ContinuousLinearMap.ext fun f => ?_
    rw [hUa 0 h0S]
    simp
  have heq : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ (hφ : MemLp φ 2 volume)
      (hΔ : MemLp (planeLap φ) 2 volume), ∀ σ ∈ Icc 0 S,
      U σ (hφ.toLp φ) = ∫ r in (0 : ℝ)..σ, U r (hΔ.toLp _) := by
    intro φ hφ hφc hφ2 hΔ
    refine elecPot_line_duBois hS (hUc _) (hUc _) (by rw [hU0]; rfl) fun b hb hbc hbs => ?_
    rw [← hweak φ hφ hφc hφ2 hΔ b hb hbc hbs]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioo 0 S
    · simp only [hUa s (Ioo_subset_Icc_self hs)]
    · have h0 : b s = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (hbs h')
      have h0' : deriv b s = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hs (hbs (tsupport_deriv_subset h'))
      simp only [h0, h0', zero_mul]
  have hz := elecPot_weakHeat_unique hUn hUc hU0 heq hψ hc hψ2 hσ
  rwa [hUa σ hσ] at hz

/-- **The electric potential of a solution in caloric-temporal gauge** is determined by the
solution: `A_t(t, s) = ∫_s^S ∂^j e^{rΔ}F_{tj}(0) dr`, that is, `FEConfig.elecPot`. -/
public theorem IsSolutionCT.elecPot_ae {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {E : ℝ → CaloricExt lam S} {At : ℝ → ℝ → Plane → ℝ}
    (h : IsSolutionCT lam S (Icc 0 T) E At) :
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, At t s =ᵐ[volume] (E t).X.elecPot S s := by
  have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  -- `X` is continuous for `dist_𝔈`
  have hdist : ∀ t ∈ Icc 0 T, Tendsto (fun r => distE (E r).X (E t).X) (𝓝[Icc 0 T] t) (𝓝 0) := by
    intro t ht
    obtain ⟨C, hC⟩ := CaloricExt.distE_le_dist1 (S := S) hlam (le_refl 2) 0
    have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (h.continuous 2 0 t ht)
      (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun r => (hC (E r) (E t)).trans (mul_le_mul_right le_self_add _)
  -- the two pairings, and their difference
  set VA : (Plane → ℝ) → ℝ → ℝ → ℝ := fun φ t s => ∫ x, At t s x * φ x with hVA
  set VP : (Plane → ℝ) → ℝ → ℝ → ℝ := fun φ t s => ∫ x, (E t).X.elecPot S s x * φ x with hVP
  have cA : ∀ φ, MemLp φ 2 volume →
      ContinuousOn (fun p : ℝ × ℝ => VA φ p.1 p.2) (Icc 0 T ×ˢ Icc 0 S) :=
    fun φ hφ => h.weak_continuous φ hφ
  have cP : ∀ φ, MemLp φ 2 volume →
      ContinuousOn (fun p : ℝ × ℝ => VP φ p.1 p.2) (Icc 0 T ×ˢ Icc 0 S) :=
    fun φ hφ => elecPot_continuousOn_pairing hS (X := fun t => (E t).X) hdist hφ
  classical
  set D : ℝ → ℝ → Lp ℝ 2 (volume : Measure Plane) := fun t s =>
    if hp : t ∈ Icc 0 T ∧ s ∈ Icc 0 S then
      (h.memLp t hp.1 s hp.2).toLp _ - (elecPot_memLp hS (E t).X hp.2).toLp _ else 0 with hD
  have hDae : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
      D t s =ᵐ[volume] fun x => At t s x - (E t).X.elecPot S s x := by
    intro t ht s hs
    simp only [hD, dite_eq_left (And.intro ht hs)]
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [(h.memLp t ht s hs).coeFn_toLp,
      (elecPot_memLp hS (E t).X hs).coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
  have hDin : ∀ (f : Lp ℝ 2 (volume : Measure Plane)), ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
      ⟪D t s, f⟫_ℝ = VA f t s - VP f t s := by
    intro f t ht s hs
    have hi : ∀ u : Plane → ℝ, MemLp u 2 volume → Integrable (fun x => u x * f x) volume :=
      fun u hu => hu.integrable_mul (Lp.memLp f)
    simp only [hVA, hVP]
    rw [L2.inner_def, ← integral_sub (hi _ (h.memLp t ht s hs))
      (hi _ (elecPot_memLp hS (E t).X hs))]
    refine integral_congr_ae ((hDae t ht s hs).mono fun x hx => ?_)
    change f x * D t s x = _
    rw [hx]
    ring
  have hDc : ∀ f : Lp ℝ 2 (volume : Measure Plane),
      ContinuousOn (fun p : ℝ × ℝ => ⟪D p.1 p.2, f⟫_ℝ) (Icc 0 T ×ˢ Icc 0 S) := fun f =>
    ((cA f (Lp.memLp f)).sub (cP f (Lp.memLp f))).congr fun p hp => hDin f _ hp.1 _ hp.2
  have hDc0 : ∀ f : Lp ℝ 2 (volume : Measure Plane),
      ContinuousOn (fun p : ℝ × ℝ => ⟪D p.1 0, f⟫_ℝ) (Icc 0 T ×ˢ Icc 0 S) := fun f =>
    ContinuousOn.comp (g := fun p : ℝ × ℝ => ⟪D p.1 p.2, f⟫_ℝ)
      (f := fun p : ℝ × ℝ => (p.1, (0 : ℝ))) (hDc f)
      (continuous_fst.prodMk continuous_const).continuousOn fun p hp => mk_mem_prod hp.1 h0S
  -- uniform boundedness
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ‖D t s‖ ≤ M := by
    have hb : ∀ f : Lp ℝ 2 (volume : Measure Plane), ∃ C, ∀ p : ↥(Icc 0 T ×ˢ Icc 0 S),
        ‖innerSL ℝ (D p.1.1 p.1.2) f‖ ≤ C := by
      intro f
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hDc f)
      exact ⟨C, fun p => by simpa only [innerSL_apply_apply] using hC p.1 p.2⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hb
    refine ⟨max C 0, le_max_right _ _, fun t ht s hs => le_trans ?_ (le_max_left _ _)⟩
    have h1 := hC ⟨(t, s), mk_mem_prod ht hs⟩
    rwa [innerSL_apply_norm] at h1
  -- the difference vanishes, tested against test functions in time and space
  have main : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ioo 0 T →
      ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ (hψ : MemLp ψ 2 volume),
      ∀ σ ∈ Icc 0 S, ∫ t, a t * ⟪D t σ - D t 0, hψ.toLp ψ⟫_ℝ = 0 := by
    intro a ha hac has ψ hψ hc hψ2 σ hσ
    refine pot_vanish hT hS hM0 hDc hM ha hac has (fun φ hφ hφc hφ2 hΔ b hb hbc hbs => ?_)
      hψ hc hψ2 hσ
    have hdφ : ∀ l, ContDiff ℝ ∞ fun x => fderiv ℝ φ x (e l) := fun l =>
      contDiff_dirDeriv hφ (e l)
    have hdφc : ∀ l, HasCompactSupport fun x => fderiv ℝ φ x (e l) := fun l =>
      hφc.fderiv_apply ℝ (e l)
    set Z : ℝ → ℝ := fun t => ∑ j, ∫ x, (E t).X.elecField j x * fderiv ℝ φ x (e j) with hZ
    set Q : ℝ → ℝ := fun t => ∑ l, ∫ x, (E t).X.a l x * fderiv ℝ φ x (e l) with hQ
    have hIoo : ∀ t ∈ Ioo 0 T, Icc 0 T ∈ 𝓝 t := fun t ht => Icc_mem_nhds ht.1 ht.2
    have hZc : ContinuousOn Z (Ioo 0 T) := by
      intro t ht
      have hd := hdist t (Ioo_subset_Icc_self ht)
      rw [nhdsWithin_eq_nhds.2 (hIoo t ht)] at hd
      refine (tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ =>
        tendsto_distE_elecField_weight hd j (hdφ j).continuous (hdφc j)).mono_left
        nhdsWithin_le_nhds
    have cA0 : ContinuousOn (fun t => VA (planeLap φ) t 0) (Ioo 0 T) :=
      (cA _ hΔ).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => mk_mem_prod (Ioo_subset_Icc_self ht) h0S
    have hQd : ∀ t ∈ Ioo 0 T, HasDerivAt Q (Z t - VA (planeLap φ) t 0) t := by
      intro t ht
      have h1 : ∀ l, HasDerivAt (fun r => ∫ x, (E r).X.a l x * fderiv ℝ φ x (e l))
          ((∫ x, (E t).X.elecField l x * fderiv ℝ φ x (e l)) -
            ∫ x, At t 0 x * fderiv ℝ (fun y => fderiv ℝ φ y (e l)) x (e l)) t := by
        intro l
        have h2 := h.ampere l _ (hdφ l) (hdφc l) t (by rwa [interior_Icc])
        rwa [FEConfig.amperePair_eq _ l (hdφ l) (hdφc l)] at h2
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => h1 l).congr_deriv ?_
      have hi : ∀ l : Fin 2, Integrable (fun x => At t 0 x *
          fderiv ℝ (fun y => fderiv ℝ φ y (e l)) x (e l)) volume := by
        intro l
        have hm : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (e l)) x (e l)) 2 volume :=
          (contDiff_dirDeriv (hdφ l) (e l)).continuous.memLp_of_hasCompactSupport
            ((hdφc l).fderiv_apply ℝ (e l))
        exact (h.memLp t (Ioo_subset_Icc_self ht) 0 h0S).integrable_mul hm
      rw [Finset.sum_sub_distrib, ← integral_finsetSum _ fun l _ => hi l]
      simp only [hZ, hVA, planeLap, Finset.mul_sum]
    have hHA0 : ∫ t, ∫ s, (a t * deriv b s * VA φ t s +
        a t * b s * VA (planeLap φ) t s - deriv a t * b s * Q t) = 0 := by
      rw [← h.heat_t φ hφ hφc a ha hac (by rwa [interior_Icc]) b hb hbc hbs]
      refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae
        (Eventually.of_forall fun s => ?_))
      by_cases hs : s ∈ Ioo 0 S
      · simp only [hVA, hQ,
          (E t).sum_integral_conn_mul_fderiv hφ hφc (Ioo_subset_Ioc_self hs)]
      · have h0 : b s = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (hbs h')
        simp only [hVA, h0, mul_zero, zero_mul]
    have hP : ∀ t ∈ Ioo 0 T, ∫ s, (deriv b s * VP φ t s +
        b s * (VP (planeLap φ) t s - VP (planeLap φ) t 0 + Z t)) = 0 := by
      intro t ht
      have c1 : ∀ χ, MemLp χ 2 volume → ContinuousOn (fun s => VP χ t s) (Icc 0 S) :=
        fun χ hχ => ContinuousOn.comp (g := fun p : ℝ × ℝ => VP χ p.1 p.2)
          (f := fun s : ℝ => (t, s)) (cP χ hχ) (Continuous.prodMk_right t).continuousOn
          fun s hs => mk_mem_prod (Ioo_subset_Icc_self ht) hs
      have cW : ContinuousOn (fun s => VP (planeLap φ) t s - VP (planeLap φ) t 0 + Z t)
          (Ioo 0 S) :=
        (((c1 _ hΔ).mono Ioo_subset_Icc_self).sub continuousOn_const).add continuousOn_const
      refine elecPot_line_ibp hb hbc hbs (fun s hs => ?_) cW
      refine (elecPot_hasDerivAt hs (E t).X hφ hφc).congr_deriv ?_
      simp only [hVP, hZ, elecPot_zero_planeLap hS (E t).X hφ hφc]
      ring
    have h1 := pot_weak hS ha hac has hb hbc hbs hZc (cA φ hφ2) (cA _ hΔ) (cP φ hφ2)
      (cP _ hΔ) hQd hHA0 hP
    refine Eq.trans ?_ h1
    have hin : ∀ (χ : Plane → ℝ) (hχ : MemLp χ 2 volume), ∀ s ∈ Icc 0 S,
        ∫ t, a t * ⟪D t s - D t 0, hχ.toLp χ⟫_ℝ =
          ∫ t, a t * ((VA χ t s - VP χ t s) - (VA χ t 0 - VP χ t 0)) := by
      intro χ hχ s hs
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioo 0 T
      swap
      · simp [show a t = 0 from image_eq_zero_of_notMem_tsupport fun h' => ht (has h')]
      have key : ∀ r ∈ Icc 0 S, ⟪D t r, hχ.toLp χ⟫_ℝ = VA χ t r - VP χ t r := by
        intro r hr
        rw [hDin _ t (Ioo_subset_Icc_self ht) r hr]
        simp only [hVA, hVP]
        congr 1 <;>
          exact integral_congr_ae (hχ.coeFn_toLp.mono fun x hx => by simp only [hx])
      simp only [inner_sub_left, key s hs, key 0 h0S]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioo 0 S
    · simp only [hin φ hφ2 s (Ioo_subset_Icc_self hs), hin _ hΔ s (Ioo_subset_Icc_self hs)]
    · have h0 : b s = 0 := image_eq_zero_of_notMem_tsupport fun h' => hs (hbs h')
      have h0' : deriv b s = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hs (hbs (tsupport_deriv_subset h'))
      simp only [h0, h0', zero_mul]
  -- conclusion
  have hD0 : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, D t s = D t 0 := by
    intro t ht s hs
    have key : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, ψ x • ((D t s - D t 0 : Lp ℝ 2 (volume : Measure Plane)) x) = 0 := by
      intro ψ hψ hc
      have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
      set w : ℝ → ℝ := fun t => ⟪D t s - D t 0, hψ2.toLp ψ⟫_ℝ with hw
      have hwc : ContinuousOn w (Icc 0 T) := by
        have h1 : ∀ r ∈ Icc 0 S, ContinuousOn (fun t => ⟪D t r, hψ2.toLp ψ⟫_ℝ) (Icc 0 T) :=
          fun r hr => ContinuousOn.comp (g := fun p : ℝ × ℝ => ⟪D p.1 p.2, hψ2.toLp ψ⟫_ℝ)
            (f := fun t : ℝ => (t, r)) (hDc (hψ2.toLp ψ))
            (continuous_id.prodMk continuous_const).continuousOn fun t ht => mk_mem_prod ht hr
        simp only [hw, inner_sub_left]
        exact (h1 s hs).sub (h1 0 h0S)
      have hae : ∀ᵐ t, t ∈ Ioo 0 T → w t = 0 :=
        isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          ((hwc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
          fun a ha hac has => main a ha hac has ψ hψ hc hψ2 s hs
      have hIoo : EqOn w (fun _ => 0) (Ioo 0 T) := by
        refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
          (hwc.mono Ioo_subset_Icc_self) continuousOn_const
        exact (ae_restrict_iff' measurableSet_Ioo).2 hae
      have h0 : w t = 0 := hIoo.of_subset_closure hwc continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hT.ne).symm.subset ht
      refine Eq.trans ?_ h0
      simp only [hw]
      rw [L2.inner_def]
      refine integral_congr_ae (hψ2.coeFn_toLp.mono fun x hx => ?_)
      simp only [hx]
      rfl
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp (D t s - D t 0)).locallyIntegrable one_le_two) key
    refine sub_eq_zero.1 ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    exact hae
  intro t ht s hs
  have hSS : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have hzero : D t 0 =ᵐ[volume] 0 := by
    rw [← hD0 t ht S hSS]
    filter_upwards [hDae t ht S hSS, h.temporal t ht] with x h1 h2
    rw [h1, h2]
    simp [FEConfig.elecPot, heatDivPot]
  rw [← hD0 t ht s hs] at hzero
  filter_upwards [hDae t ht s hs, hzero] with x h1 h2
  rw [h1] at h2
  exact sub_eq_zero.1 h2

end Magnetic
