module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Parabolic.DiffTerms
import css_gwp.Magnetic.Parabolic.DiffSource
import css_gwp.Magnetic.Parabolic.DiffConnection
import css_gwp.Magnetic.Parabolic.Commuted
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.ParabolicEnergy
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.DifferenceIdentities
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Data.Set.Finite.List

/-!
# Difference estimate for the covariant heat equation

Paper: `lem:diff-smooth`. Two solutions of the abelian Yang–Mills heat flow in caloric
gauge, and two solutions `U`, `U'` of the corresponding covariant heat equations: the difference
of the covariant derivatives of `U` and `U'` is controlled by the differences of the data.

## Main statements

* `parabolic_difference`: the difference estimate.

The fixed-time bounds of the terms of the difference equation are in
`css_gwp.Magnetic.Parabolic.DiffTerms` and `css_gwp.Magnetic.Parabolic.DiffSource`, the bounds
for `δA` in `css_gwp.Magnetic.Parabolic.DiffConnection`, and the commuted equation
`parOp_iterCovD_diff` in `css_gwp.Magnetic.Parabolic.Commuted`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The data at order zero -/

private lemma memLp_slab_of_bound {S : ℝ} (hS : 0 < S) {A : HPlane → HPlane →L[ℝ] ℝ}
    {U : HPlane → ℂ} (hU : ContDiffOn ℝ ∞ U (slab S)) {K : ℝ≥0}
    (hK : ∀ s ∈ Ioo 0 S, parNorm A (1 / 8) 0 2 U s ≤ K) :
    MemLp U 2 (volume.restrict (slab S)) := by
  have hm := aestronglyMeasurable_of_continuousOn_slab hU.continuousOn
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  have h2 : eLpNorm U 2 (volume.restrict (slab S)) ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq hm, volume_restrict_slab, lintegral_prod]
    swap
    · rw [← volume_restrict_slab]
      exact hm.eNorm.pow_const 2
    have hb : ∀ s ∈ Ioo 0 S, ∫⁻ x, ‖U (s, x)‖ₑ ^ 2 ≤
        (K : ℝ≥0∞) ^ 2 * ENNReal.ofReal (s ^ (-(1 / 4) : ℝ)) := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs.1
      rw [← eLpNorm_two_sq
        (continuous_slice_of_continuousOn_slab hU.continuousOn hs).aestronglyMeasurable]
      have h := hK s hs
      rw [parNorm_order_zero] at h
      have h1 : eLpNorm (fun x => U (s, x)) 2 volume ≤
          K * ENNReal.ofReal (s ^ (-(1 / 8) : ℝ)) := by
        have e1 : ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * ENNReal.ofReal (s ^ (-(1 / 8) : ℝ)) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs0, add_neg_cancel,
            Real.rpow_zero, ENNReal.ofReal_one]
        calc _ = (ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * eLpNorm (fun x => U (s, x)) 2 volume) *
              ENNReal.ofReal (s ^ (-(1 / 8) : ℝ)) := by rw [mul_right_comm, e1, one_mul]
          _ ≤ _ := mul_le_mul' h le_rfl
      refine (pow_le_pow_left' h1 2).trans (le_of_eq ?_)
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast (s ^ (-(1 / 8) : ℝ)),
        ← Real.rpow_mul hs0.le]
      norm_num
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hb)).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    refine ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_
    have hint : IntegrableOn (fun s : ℝ => s ^ (-(1 / 4) : ℝ)) (Ioo 0 S) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hS.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    exact hint.lintegral_lt_top
  have h3 : eLpNorm U 2 (volume.restrict (slab S)) ≠ ⊤ := fun h => by
    rw [h] at h2
    simp at h2
  exact lt_top_iff_ne_top.2 h3

private lemma hasTrace_sub {U U' : HPlane → ℂ} {U₀ U₀' : Plane → ℂ} (h : HasTrace 2 U U₀)
    (h' : HasTrace 2 U' U₀') :
    HasTrace 2 (fun z => U z - U' z) (fun x => U₀ x - U₀' x) := by
  intro K hK
  have h2 := (h K hK).add (h' K hK)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun s => ?_
  have e1 : (fun x => U (s, x) - U' (s, x) - (U₀ x - U₀' x)) =
      (fun x => U (s, x) - U₀ x) - fun x => U' (s, x) - U₀' x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [e1]
  exact eLpNorm_sub_le one_le_two

/-! ### The induction -/

/-- The right side of the difference estimate at order `n`, without the constant. -/
private noncomputable abbrev diffRHS (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (U₀ U₀' : Plane → ℂ) (N N' : HPlane → ℂ) (R : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  eLpNorm (fun x => U₀ x - U₀' x) 2 volume +
    ∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 S) 1 (parNormDiff A A' 1 m 2 N N') + R

private lemma diffRHS_mono (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ) (U₀ U₀' : Plane → ℂ)
    (N N' : HPlane → ℂ) (R : ℝ≥0∞) {m n : ℕ} (h : m ≤ n) :
    diffRHS S A A' U₀ U₀' N N' R m ≤ diffRHS S A A' U₀ U₀' N N' R n :=
  add_le_add (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))))
    le_rfl

/-- The data of the difference estimate at order `n`: two abelian heat flows and two solutions of
the covariant heat equations, with `δA`, `div δA` and `δF₀` bounded by abstract quantities `Θ`,
`G`, and `R` controlling `Θ` and `G + Θ²` after multiplication by powers of `S` and by `K`. -/
private structure DiffData (c₀ : ℝ≥0) (n : ℕ) (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ F₀' : Plane → ℝ) (U U' N N' : HPlane → ℂ) (U₀ U₀' : Plane → ℂ) (K : ℝ≥0)
    (Θ G R : ℝ≥0∞) : Prop where
  hS : 0 < S
  hA : IsYMHeatFlow S A
  hA' : IsYMHeatFlow S A'
  hcal : IsCaloric S A
  hcal' : IsCaloric S A'
  hF : HasMagneticData S A F₀
  hF' : HasMagneticData S A' F₀'
  hF₀ : eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))
  hF₀m : MemLp F₀ 2 volume
  hF₀m' : MemLp F₀' 2 volume
  hU : ContDiffOn ℝ ∞ U (slab S)
  hU' : ContDiffOn ℝ ∞ U' (slab S)
  hN : ∀ z ∈ slab S, parOp A U z = N z
  hN' : ∀ z ∈ slab S, parOp A' U' z = N' z
  htr : HasTrace 2 U U₀
  htr' : HasTrace 2 U' U₀'
  hK : ∀ m ≤ n + 2, ∀ s ∈ Ioo 0 S, parNorm A (1 / 8) m 2 U s ≤ K
  hK' : ∀ m ≤ n + 2, ∀ s ∈ Ioo 0 S, parNorm A' (1 / 8) m 2 U' s ≤ K
  hΘ : ∀ s ∈ Ioo 0 S, ∀ l,
    eLpNorm (fun x => A (s, x) (ex l) - A' (s, x) (ex l)) 4 volume ≤ Θ
  hG : ∀ s ∈ Ioo 0 S, eLpNorm (fun x =>
    ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l)) 2 volume ≤ G
  hG' : eLpNorm (fun x => F₀ x - F₀' x) 2 volume ≤ G
  hΘt : Θ ≠ ⊤
  hGt : G ≠ ⊤
  hR1 : ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * K * Θ ≤ c₀ * R
  hR2 : ENNReal.ofReal (S ^ (3 / 8 : ℝ)) * K * (G + Θ ^ 2) ≤ c₀ * R

private lemma DiffData.of_succ {c₀ : ℝ≥0} {n : ℕ} {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {F₀ F₀' : Plane → ℝ} {U U' N N' : HPlane → ℂ} {U₀ U₀' : Plane → ℂ} {K : ℝ≥0}
    {Θ G R : ℝ≥0∞} (h : DiffData c₀ (n + 1) S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R) :
    DiffData c₀ n S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R :=
  { h with
    hK := fun m hm => h.hK m (by omega)
    hK' := fun m hm => h.hK' m (by omega) }

/-- Fixed-time bounds of order `n`: covariant derivatives of `U'` in `L⁴` and `L^∞`, and the
derivatives of the magnetic field and of its difference in `L^∞`. -/
private structure SliceBounds (n : ℕ) (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (U' : HPlane → ℂ) (M4 Mt : ℝ≥0∞) (Md Mf : ℕ → ℝ≥0∞) : Prop where
  four : ∀ s ∈ Ioo 0 S, ∀ J : List (Fin 2), J.length ≤ n + 1 →
    ENNReal.ofReal (s ^ (1 / 8 + (J.length : ℝ) / 2 + 1 / 4)) *
      eLpNorm (fun x => iterCovD A' ex J U' (s, x)) 4 volume ≤ M4
  top : ∀ s ∈ Ioo 0 S, ∀ J : List (Fin 2), J.length = n →
    ENNReal.ofReal (s ^ (1 / 8 + (n : ℝ) / 2 + 1 / 2)) *
      eLpNorm (fun x => iterCovD A' ex J U' (s, x)) ⊤ volume ≤ Mt
  diff : ∀ a : List (Fin 2), ∀ s ∈ Ioo 0 S,
    ENNReal.ofReal (s ^ (1 / 2 + (a.length : ℝ) / 2)) *
      eLpNorm (fun x => ((iterD ex a (magField A) (s, x) -
        iterD ex a (magField A') (s, x) : ℝ) : ℂ)) ⊤ volume ≤ Md a.length
  mag : ∀ a : List (Fin 2), ∀ s ∈ Ioo 0 S,
    ENNReal.ofReal (s ^ (1 / 2 + (a.length : ℝ) / 2)) *
      eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume ≤ Mf a.length

/-- The difference of the covariant derivatives of `U` and `U'` along the word `J`. -/
private noncomputable def wordDiff {n : ℕ} (A A' : HPlane → HPlane →L[ℝ] ℝ) (U U' : HPlane → ℂ)
    (J : Fin n → Fin 2) : HPlane → ℂ :=
  fun w => iterCovD A ex (List.ofFn J) U w - iterCovD A' ex (List.ofFn J) U' w

private lemma contDiffOn_wordDiff {n : ℕ} {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {U U' : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S))
    (hU : ContDiffOn ℝ ∞ U (slab S)) (hU' : ContDiffOn ℝ ∞ U' (slab S)) (J : Fin n → Fin 2) :
    ContDiffOn ℝ ∞ (wordDiff A A' U U' J) (slab S) :=
  (contDiffOn_iterCovD (isOpen_slab S) hA hU ex _).sub
    (contDiffOn_iterCovD (isOpen_slab S) hA' hU' ex _)

/-- The source term of size `s^{1/8}`, coming from `δA · 𝐃U'`. -/
private lemma scaleNorm_source_first {c₀ C4 K : ℝ≥0} {S : ℝ} {Θ R : ℝ≥0∞} (hS : 0 < S)
    (hΘt : Θ ≠ ⊤) (hR1 : ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * K * Θ ≤ c₀ * R) :
    scaleNorm (Ioo 0 S) 1
        (fun s => 4 * Θ * (C4 * K) * ENNReal.ofReal (s ^ (1 / 8 : ℝ))) ≤
      (4 * C4 * c₀ * 8 : ℝ≥0) * R := by
  have hX : 4 * Θ * (C4 * K) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hΘt)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
  refine (scaleNorm_const_mul_le_of_ne_top hX (diff_aemeasurable_rpow S _)).trans ?_
  refine (mul_le_mul' le_rfl (scaleNorm_one_rpow_le hS (by norm_num))).trans ?_
  have e1 : ENNReal.ofReal (S ^ (1 / 8 : ℝ) / (1 / 8)) =
      ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * 8 := by
    rw [div_div_eq_mul_div, div_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  rw [e1]
  have e2 : 4 * Θ * (C4 * K) * (ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * 8) =
      4 * C4 * 8 * (ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * K * Θ) := by
    ring
  rw [e2]
  refine (mul_le_mul' le_rfl hR1).trans (le_of_eq ?_)
  push_cast
  ring

/-- The source terms of size `s^{3/8}`, which are quadratic in the differences. -/
private lemma scaleNorm_source_second {c₀ c K : ℝ≥0} {S : ℝ} {X Θ G R : ℝ≥0∞} (hS : 0 < S)
    (hΘt : Θ ≠ ⊤) (hGt : G ≠ ⊤) (hX : X ≤ c * (K * (G + Θ ^ 2)))
    (hR2 : ENNReal.ofReal (S ^ (3 / 8 : ℝ)) * K * (G + Θ ^ 2) ≤ c₀ * R) :
    scaleNorm (Ioo 0 S) 1 (fun s => X * ENNReal.ofReal (s ^ (3 / 8 : ℝ))) ≤
      (c * c₀ * 3 : ℝ≥0) * R := by
  have hXt : X ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨hGt, ENNReal.pow_ne_top hΘt⟩))) hX
  refine (scaleNorm_const_mul_le_of_ne_top hXt (diff_aemeasurable_rpow S _)).trans ?_
  refine (mul_le_mul' le_rfl (scaleNorm_one_rpow_le hS (by norm_num))).trans ?_
  have e1 : ENNReal.ofReal (S ^ (3 / 8 : ℝ) / (3 / 8)) ≤
      ENNReal.ofReal (S ^ (3 / 8 : ℝ)) * 3 := by
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ S ^ (3 / 8 : ℝ) := by positivity
    linarith
  refine (mul_le_mul' hX e1).trans ?_
  have e4 : c * (K * (G + Θ ^ 2)) * (ENNReal.ofReal (S ^ (3 / 8 : ℝ)) * 3) =
      c * 3 * (ENNReal.ofReal (S ^ (3 / 8 : ℝ)) * K * (G + Θ ^ 2)) := by ring
  rw [e4]
  refine (mul_le_mul' le_rfl hR2).trans (le_of_eq ?_)
  push_cast
  ring

/-- The quadratic source terms are bounded by a constant times `K (G + Θ²)`. -/
private lemma quadratic_source_le (T : Finset (List (Fin 2) × List (Fin 2)))
    (c : List (Fin 2) → List (Fin 2) → ℂ) (Cd : ℕ → ℝ≥0) (Ct K : ℝ≥0) (Θ G : ℝ≥0∞) :
    G * (Ct * K) + 2 * (Θ * (Θ * (Ct * K))) +
        ∑ ab ∈ T, ‖c ab.1 ab.2‖ₑ * ((Cd ab.1.length * G) * K) ≤
      (Ct + 2 * Ct + ∑ ab ∈ T, ‖c ab.1 ab.2‖₊ * Cd ab.1.length : ℝ≥0) *
        (K * (G + Θ ^ 2)) := by
  have hsum : ∑ ab ∈ T, ‖c ab.1 ab.2‖ₑ * ((Cd ab.1.length * G) * K) =
      (∑ ab ∈ T, ‖c ab.1 ab.2‖₊ * Cd ab.1.length : ℝ≥0) * (K * G) := by
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [eNorm_eq_nnNorm, ENNReal.coe_mul]
    ring
  rw [hsum, ENNReal.coe_add, add_mul, ENNReal.coe_add]
  refine add_le_add ?_ (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_self_add))
  have e3 : G * (Ct * K) + 2 * (Θ * (Θ * (Ct * K))) =
      Ct * (K * G) + 2 * Ct * (K * Θ ^ 2) := by
    ring
  rw [e3, ENNReal.coe_mul, ENNReal.coe_ofNat, add_mul (Ct : ℝ≥0∞)]
  exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_self_add))
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self))

/-- The linear source terms: the magnetic field, small in the scale invariant sense, times a
difference of lower order, which is controlled by the induction hypothesis. -/
private lemma scaleNorm_source_magnetic {S : ℝ} (hS : 0 < S) {F₀ : Plane → ℝ}
    (hF₀ : eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)))
    {d : ℕ → ℝ → ℝ≥0∞} (hd : ∀ l, AEMeasurable (d l) (volume.restrict (Ioo 0 S))) {n : ℕ}
    {D : ℝ≥0} {Rn : ℝ≥0∞} (hIH : ∀ l ≤ n, 1 ≤ l → scaleNorm (Ioo 0 S) 2 (d l) ≤ D * Rn)
    (T : Finset (List (Fin 2) × List (Fin 2))) (c : List (Fin 2) → List (Fin 2) → ℂ)
    (Cf : ℕ → ℝ≥0) (hc : ∀ a b, c a b ≠ 0 → a.length + b.length = n ∧ b ≠ []) :
    scaleNorm (Ioo 0 S) 1 (fun s => ∑ ab ∈ T,
        if c ab.1 ab.2 = 0 then 0 else ‖c ab.1 ab.2‖ₑ * ((Cf ab.1.length *
          eLpNorm F₀ 2 volume) * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * d ab.2.length s))) ≤
      (∑ ab ∈ T, ‖c ab.1 ab.2‖₊ * (Cf ab.1.length * D) : ℝ≥0) * Rn := by
  set g : List (Fin 2) × List (Fin 2) → ℝ → ℝ≥0∞ := fun ab s =>
    ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * d ab.2.length s with hg
  have hgm : ∀ ab, AEMeasurable (g ab) (volume.restrict (Ioo 0 S)) := fun ab =>
    (diff_aemeasurable_rpow S _).mul (hd ab.2.length)
  set t : List (Fin 2) × List (Fin 2) → ℝ → ℝ≥0∞ := fun ab s =>
    if c ab.1 ab.2 = 0 then 0 else
      (‖c ab.1 ab.2‖₊ * Cf ab.1.length : ℝ≥0) * (eLpNorm F₀ 2 volume * g ab s) with ht
  have e : (fun s => ∑ ab ∈ T, if c ab.1 ab.2 = 0 then 0 else ‖c ab.1 ab.2‖ₑ *
      ((Cf ab.1.length * eLpNorm F₀ 2 volume) * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        d ab.2.length s))) = fun s => ∑ ab ∈ T, t ab s := by
    funext s
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp only [ht, hg, eNorm_eq_nnNorm, ENNReal.coe_mul]
    split_ifs
    · rfl
    · ring
  rw [e]
  refine (scaleNorm_sum_le le_rfl T t).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ab _ => ?_
  by_cases h0 : c ab.1 ab.2 = 0
  · have : t ab = 0 := by
      funext s
      simp [ht, h0]
    rw [this]
    simp [scaleNorm]
  · have h := hc ab.1 ab.2 h0
    have hb1 : 1 ≤ ab.2.length := List.length_pos_iff.2 h.2
    have : t ab = fun s => ((‖c ab.1 ab.2‖₊ * Cf ab.1.length : ℝ≥0) : ℝ≥0∞) *
        (eLpNorm F₀ 2 volume * g ab s) := by
      funext s
      simp only [ht, ite_eq_right h0]
    rw [this]
    have hFt : eLpNorm F₀ 2 volume ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF₀
    refine (scaleNorm_const_mul_le _ ((hgm ab).const_mul _)).trans ?_
    rw [← mul_assoc (‖c ab.1 ab.2‖₊), ENNReal.coe_mul _ D, mul_assoc]
    refine mul_le_mul' le_rfl ((scaleNorm_const_mul_le_of_ne_top hFt (hgm ab)).trans ?_)
    exact (mul_scaleNorm_one_le_of_small hS hF₀ (hd ab.2.length)).trans
      (hIH ab.2.length (by omega) hb1)

/-- The source of the equation for `δ(𝐃_J U)` is controlled by the right side of the estimate. -/
private lemma exists_source_bound (c₀ : ℝ≥0) {n : ℕ} (J : Fin n → Fin 2) (C4 Ct D : ℝ≥0)
    (Cf Cd : ℕ → ℝ≥0) : ∃ cs : ℝ≥0, ∀ (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ F₀' : Plane → ℝ) (U U' N N' : HPlane → ℂ) (U₀ U₀' : Plane → ℂ) (K : ℝ≥0) (Θ G R : ℝ≥0∞),
    DiffData c₀ n S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R →
    SliceBounds n S A A' U' (C4 * K) (Ct * K) (fun m => Cd m * G)
      (fun m => Cf m * eLpNorm F₀ 2 volume) →
    (∀ l ≤ n, 1 ≤ l → scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 l 2 U U') ≤
      D * diffRHS S A A' U₀ U₀' N N' R n) →
    scaleNorm (Ioo 0 S) 1
        (parNorm A ((n : ℝ) / 2 + 1) 0 2 (parOp A (wordDiff A A' U U' J))) ≤
      cs * diffRHS S A A' U₀ U₀' N N' R n := by
  obtain ⟨c, hc, hceq⟩ := parOp_iterCovD_diff (List.ofFn J)
  set T : Finset (List (Fin 2) × List (Fin 2)) :=
    (List.finite_length_le (Fin 2) n).toFinset ×ˢ (List.finite_length_le (Fin 2) n).toFinset
    with hTdef
  have hT : ∀ a b : List (Fin 2), a.length + b.length = n → (a, b) ∈ T := by
    intro a b hab
    simp only [hTdef, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  set c2 : ℝ≥0 := Ct + 2 * Ct + ∑ ab ∈ T, ‖c ab.1 ab.2‖₊ * Cd ab.1.length with hc2
  refine ⟨4 * C4 * c₀ * 8 + c2 * c₀ * 3 +
    (∑ ab ∈ T, ‖c ab.1 ab.2‖₊ * (Cf ab.1.length * D)) + 1,
    fun S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h hsl hIH => ?_⟩
  set Rn := diffRHS S A A' U₀ U₀' N N' R n with hRn
  have hRR : R ≤ Rn := le_add_self
  have hlen : (List.ofFn J).length = n := List.length_ofFn
  have hV := contDiffOn_wordDiff h.hA.smooth h.hA'.smooth h.hU h.hU' J
  have hW := contDiffOn_parOp (isOpen_slab S) h.hA.smooth hV
  have hmd : ∀ l : ℕ,
      AEMeasurable (parNormDiff A A' 0 l 2 U U') (volume.restrict (Ioo 0 S)) := fun l =>
    aemeasurable_parNormDiff h.hA.smooth h.hA'.smooth h.hU h.hU' 0 l 2
  set X1 : ℝ≥0∞ := 4 * Θ * (C4 * K) with hX1
  set X2 : ℝ≥0∞ := G * (Ct * K) + 2 * (Θ * (Θ * (Ct * K))) +
    ∑ ab ∈ T, ‖c ab.1 ab.2‖ₑ * ((Cd ab.1.length * G) * K) with hX2
  set t : ℝ → ℝ≥0∞ := fun s => ∑ ab ∈ T,
    if c ab.1 ab.2 = 0 then 0 else ‖c ab.1 ab.2‖ₑ * ((Cf ab.1.length * eLpNorm F₀ 2 volume) *
      (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * parNormDiff A A' 0 ab.2.length 2 U U' s)) with ht
  -- the bound at a fixed time
  have hpt : ∀ s ∈ Ioo 0 S,
      parNorm A ((n : ℝ) / 2 + 1) 0 2 (parOp A (wordDiff A A' U U' J)) s ≤
      X1 * ENNReal.ofReal (s ^ (1 / 8 : ℝ)) + X2 * ENNReal.ofReal (s ^ (3 / 8 : ℝ)) +
        t s + parNormDiff A A' 1 n 2 N N' s := by
    intro s hs
    have hb := diff_source_bound (n := n) hs h.hA.smooth h.hA'.smooth h.hU'
      (List.ofFn J) hlen c hc
      (fun x => hceq S A A' U U' N N' h.hA h.hA' h.hcal h.hcal' h.hU h.hU' h.hN h.hN' (s, x)
        (mem_slab.2 hs)) T hT (Θ := Θ) (G := G) (M4 := C4 * K) (Mt := Ct * K) (K := K)
      (fun ab => Cd ab.1.length * G) (fun ab => Cf ab.1.length * eLpNorm F₀ 2 volume)
      (h.hΘ s hs) (h.hG s hs)
      (fun l => by
        have h4 := hsl.four s hs (l :: List.ofFn J) (by simp)
        rwa [List.length_cons, hlen] at h4)
      (hsl.top s hs (List.ofFn J) hlen)
      (fun ab _ => hsl.diff ab.1 s hs)
      (fun ab _ => hsl.mag ab.1 s hs)
      (fun m hm => h.hK' m (by omega) s hs)
    rw [parNorm_order_zero]
    refine hb.trans (le_of_eq ?_)
    rw [mul_comm X1, mul_comm X2]
  have htm : AEMeasurable t (volume.restrict (Ioo 0 S)) := by
    refine Finset.aemeasurable_fun_sum _ fun ab _ => ?_
    split_ifs
    · exact aemeasurable_const
    · exact (((diff_aemeasurable_rpow S _).mul (hmd _)).const_mul _).const_mul _
  -- the four groups of terms
  refine (scaleNorm_mono measurableSet_Ioo (aemeasurable_parNorm h.hA.smooth hW _ _ _)
    hpt).trans ?_
  refine (scaleNorm_add_le le_rfl _ _).trans ?_
  refine (add_le_add (scaleNorm_add_le le_rfl _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (scaleNorm_add_le le_rfl _ _) le_rfl) le_rfl).trans ?_
  have h1 : scaleNorm (Ioo 0 S) 1 (fun s => X1 * ENNReal.ofReal (s ^ (1 / 8 : ℝ))) ≤
      (4 * C4 * c₀ * 8 : ℝ≥0) * R := scaleNorm_source_first h.hS h.hΘt h.hR1
  have h2 : scaleNorm (Ioo 0 S) 1 (fun s => X2 * ENNReal.ofReal (s ^ (3 / 8 : ℝ))) ≤
      (c2 * c₀ * 3 : ℝ≥0) * R :=
    scaleNorm_source_second h.hS h.hΘt h.hGt (quadratic_source_le T c Cd Ct K Θ G) h.hR2
  have h3 : scaleNorm (Ioo 0 S) 1 t ≤
      (∑ ab ∈ T, ‖c ab.1 ab.2‖₊ * (Cf ab.1.length * D) : ℝ≥0) * Rn :=
    scaleNorm_source_magnetic h.hS h.hF₀ hmd hIH T c Cf (hlen ▸ hc)
  have h4 : scaleNorm (Ioo 0 S) 1 (parNormDiff A A' 1 n 2 N N') ≤ (1 : ℝ≥0) * Rn := by
    rw [ENNReal.coe_one, one_mul]
    refine le_trans ?_ (le_self_add (b := R))
    refine le_add_self.trans' (Finset.single_le_sum
      (f := fun m => scaleNorm (Ioo 0 S) 1 (parNormDiff A A' 1 m 2 N N')) (fun _ _ => zero_le)
      (Finset.self_mem_range_succ n))
  refine (add_le_add (add_le_add (add_le_add (h1.trans (mul_le_mul' le_rfl hRR))
    (h2.trans (mul_le_mul' le_rfl hRR))) h3) h4).trans (le_of_eq ?_)
  simp only [ENNReal.coe_add, add_mul]

/-- The energy estimate for `δ(𝐃_J U)`: at order zero the basic estimate, with the initial data;
at positive order the weighted one, whose lower order term is the induction hypothesis. -/
private lemma exists_energy_bound (c₀ : ℝ≥0) (n : ℕ) (D cs : ℝ≥0) :
    ∃ ce : ℝ≥0, ∀ (J : Fin n → Fin 2) (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ F₀' : Plane → ℝ) (U U' N N' : HPlane → ℂ) (U₀ U₀' : Plane → ℂ) (K : ℝ≥0) (Θ G R : ℝ≥0∞),
    DiffData c₀ n S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R →
    scaleNorm (Ioo 0 S) 1
        (parNorm A ((n : ℝ) / 2 + 1) 0 2 (parOp A (wordDiff A A' U U' J))) ≤
      cs * diffRHS S A A' U₀ U₀' N N' R n →
    (∀ l ≤ n, 1 ≤ l → scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 l 2 U U') ≤
      D * diffRHS S A A' U₀ U₀' N N' R n) →
    supNorm (Ioo 0 S) (parNorm A ((n : ℝ) / 2) 0 2 (wordDiff A A' U U' J)) +
        scaleNorm (Ioo 0 S) 2 (parNorm A ((n : ℝ) / 2) 1 2 (wordDiff A A' U U' J)) ≤
      ce * diffRHS S A A' U₀ U₀' N N' R n := by
  obtain ⟨Ce, hCe⟩ := parabolic_energy
  obtain ⟨Cw, hCw⟩ := parabolic_weighted_energy
  set γ : ℝ := (n : ℝ) / 2 with hγ
  set γc : ℝ≥0 := (ENNReal.ofReal (γ ^ (1 / 2 : ℝ))).toNNReal with hγc
  refine ⟨Ce * (1 + cs) + Cw * (γc * D + cs),
    fun J S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h hsrc hIH => ?_⟩
  set Rn := diffRHS S A A' U₀ U₀' N N' R n with hRn
  have hV := contDiffOn_wordDiff h.hA.smooth h.hA'.smooth h.hU h.hU' J
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have hγ0 : γ = 0 := by rw [hγ, hn0]; simp
    have hVJ : wordDiff A A' U U' J = fun w => U w - U' w := by
      have hnil : List.ofFn J = [] := by
        rw [← List.length_eq_zero_iff, List.length_ofFn]
        exact hn0
      funext w
      simp only [wordDiff, hnil, iterCovD]
    have hmem : MemLp (wordDiff A A' U U' J) 2 (volume.restrict (slab S)) := by
      rw [hVJ]
      exact (memLp_slab_of_bound h.hS h.hU (h.hK 0 (by omega))).sub
        (memLp_slab_of_bound h.hS h.hU' (h.hK' 0 (by omega)))
    have htrV : HasTrace 2 (wordDiff A A' U U' J) (fun x => U₀ x - U₀' x) := by
      rw [hVJ]
      exact hasTrace_sub h.htr h.htr'
    have hb := hCe S A _ (parOp A (wordDiff A A' U U' J)) _ h.hA.smooth hV (fun _ _ => rfl)
      hmem htrV
    rw [hγ0, zero_add] at hsrc
    rw [hγ0]
    refine hb.trans ?_
    refine le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2
      (le_self_add (a := Ce * (1 + cs)) (b := Cw * (γc * D + cs)))) le_rfl)
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    exact add_le_add (le_self_add.trans (le_self_add (b := R))) hsrc
  · have hγ0 : 0 < γ := by
      rw [hγ]
      have : (0 : ℝ) < n := by exact_mod_cast hn0
      positivity
    refine (hCw γ S A _ _ hγ0 h.hA.smooth hV (fun _ _ => rfl)).trans ?_
    refine le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2
      (le_add_self (a := Cw * (γc * D + cs)) (b := Ce * (1 + cs)))) le_rfl)
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.coe_add (γc * D), add_mul]
    refine add_le_add ?_ hsrc
    rw [ENNReal.coe_mul, mul_assoc, hγc, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    refine le_trans (scaleNorm_mono measurableSet_Ioo
      (aemeasurable_parNorm h.hA.smooth hV _ _ _) fun s _ => ?_) (hIH n le_rfl hn0)
    rw [parNorm_order_zero, parNormDiff, zero_add]
    exact mul_le_mul' le_rfl (Finset.single_le_sum
      (f := fun J : Fin n → Fin 2 => eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) U (s, x) - iterCovD A' ex (List.ofFn J) U' (s, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ J))

/-- Summing the bounds of the words `J` of length `n` gives the estimate at order `n`; the order
`n + 1` norm is `Σ_J ‖𝐃 δ(𝐃_J U)‖` up to the error `δA · 𝐃_J U'`. -/
private lemma diff_le_of_words {c₀ C4 : ℝ≥0} {n : ℕ} {S : ℝ}
    {A A' : HPlane → HPlane →L[ℝ] ℝ} {F₀ F₀' : Plane → ℝ} {U U' N N' : HPlane → ℂ}
    {U₀ U₀' : Plane → ℂ} {K : ℝ≥0} {Θ G R Mt : ℝ≥0∞} {Md Mf : ℕ → ℝ≥0∞}
    (h : DiffData c₀ n S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R)
    (hsl : SliceBounds n S A A' U' (C4 * K) Mt Md Mf) (ce : (Fin n → Fin 2) → ℝ≥0)
    (hce : ∀ J, supNorm (Ioo 0 S) (parNorm A ((n : ℝ) / 2) 0 2 (wordDiff A A' U U' J)) +
        scaleNorm (Ioo 0 S) 2 (parNorm A ((n : ℝ) / 2) 1 2 (wordDiff A A' U U' J)) ≤
      ce J * diffRHS S A A' U₀ U₀' N N' R n) :
    supNorm (Ioo 0 S) (parNormDiff A A' 0 n 2 U U') +
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (n + 1) 2 U U') ≤
      (∑ J : Fin n → Fin 2, (ce J + (ce J + 4 * C4 * c₀)) : ℝ≥0) *
        diffRHS S A A' U₀ U₀' N N' R n := by
  set γ : ℝ := (n : ℝ) / 2 with hγ
  set Rn := diffRHS S A A' U₀ U₀' N N' R n with hRn
  have hRR : R ≤ Rn := le_add_self
  have h1 : supNorm (Ioo 0 S) (parNormDiff A A' 0 n 2 U U') ≤
      ∑ J : Fin n → Fin 2, supNorm (Ioo 0 S) (parNorm A γ 0 2 (wordDiff A A' U U' J)) := by
    refine supNorm_le fun s hs => ?_
    have he : parNormDiff A A' 0 n 2 U U' s =
        ∑ J : Fin n → Fin 2, parNorm A γ 0 2 (wordDiff A A' U U' J) s := by
      simp only [parNorm_order_zero]
      rw [parNormDiff, zero_add, Finset.mul_sum]
      rfl
    rw [he]
    exact Finset.sum_le_sum fun J _ => le_supNorm hs
  set E : ℝ≥0∞ := 2 * (Θ * (C4 * K)) with hEdef
  have hEt : E ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top h.hΘt
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
  have hextra : scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * E) ≤
      (4 * C4 * c₀ : ℝ≥0) * Rn := by
    have he : (fun s : ℝ => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * E) =
        fun s => E * ENNReal.ofReal (s ^ (1 / 8 : ℝ)) := funext fun s => mul_comm _ _
    rw [he]
    refine (scaleNorm_const_mul_le_of_ne_top hEt (diff_aemeasurable_rpow S _)).trans ?_
    refine (mul_le_mul' le_rfl (scaleNorm_two_rpow_le h.hS)).trans ?_
    have e2 : E * ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ)) =
        4 * C4 * (ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * K * Θ) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hEdef]
      ring
    rw [e2]
    refine (mul_le_mul' le_rfl (h.hR1.trans (mul_le_mul' le_rfl hRR))).trans (le_of_eq ?_)
    push_cast
    ring
  have h2 : scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (n + 1) 2 U U') ≤
      ∑ J : Fin n → Fin 2, (scaleNorm (Ioo 0 S) 2 (parNorm A γ 1 2 (wordDiff A A' U U' J)) +
        (4 * C4 * c₀ : ℝ≥0) * Rn) := by
    have hpt : ∀ s ∈ Ioo 0 S, parNormDiff A A' 0 (n + 1) 2 U U' s ≤
        ∑ J : Fin n → Fin 2, (parNorm A γ 1 2 (wordDiff A A' U U' J) s +
          ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * E) := by
      intro s hs
      refine parNormDiff_succ_le hs n h.hA.smooth h.hA'.smooth h.hU h.hU' (h.hΘ s hs) fun J => ?_
      have h4 := hsl.four s hs (List.ofFn J) (by rw [List.length_ofFn]; omega)
      rwa [List.length_ofFn] at h4
    refine (scaleNorm_mono measurableSet_Ioo
      (aemeasurable_parNormDiff h.hA.smooth h.hA'.smooth h.hU h.hU' _ _ 2) hpt).trans ?_
    refine (scaleNorm_sum_le one_le_two _ _).trans (Finset.sum_le_sum fun J _ => ?_)
    exact (scaleNorm_add_le one_le_two _ _).trans (add_le_add le_rfl hextra)
  refine (add_le_add h1 h2).trans ?_
  rw [← Finset.sum_add_distrib, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [ENNReal.coe_add, ENNReal.coe_add (ce J), add_mul, add_mul]
  exact add_le_add (le_self_add.trans (hce J)) (add_le_add (le_add_self.trans (hce J)) le_rfl)

/-- The difference estimate at all orders `m ≤ n`, with `δA`, `div δA` and `δF₀` bounded by
abstract quantities `Θ`, `G`. -/
private lemma diff_upto (c₀ : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (A A' : HPlane → HPlane →L[ℝ] ℝ) (F₀ F₀' : Plane → ℝ) (U U' N N' : HPlane → ℂ)
    (U₀ U₀' : Plane → ℂ) (K : ℝ≥0) (Θ G R : ℝ≥0∞),
    DiffData c₀ n S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R → ∀ m ≤ n,
    supNorm (Ioo 0 S) (parNormDiff A A' 0 m 2 U U') +
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 U U') ≤
      C * diffRHS S A A' U₀ U₀' N N' R m := by
  -- Step 1: the orders `m < n`, by induction
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ (S : ℝ)
      (A A' : HPlane → HPlane →L[ℝ] ℝ) (F₀ F₀' : Plane → ℝ) (U U' N N' : HPlane → ℂ)
      (U₀ U₀' : Plane → ℂ) (K : ℝ≥0) (Θ G R : ℝ≥0∞),
      DiffData c₀ n S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R → ∀ m < n,
      supNorm (Ioo 0 S) (parNormDiff A A' 0 m 2 U U') +
          scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 U U') ≤
        D * diffRHS S A A' U₀ U₀' N N' R m := by
    cases n with
    | zero => exact ⟨0, by intros; omega⟩
    | succ k =>
      obtain ⟨D, hD⟩ := diff_upto c₀ k
      exact ⟨D, fun S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h m hm =>
        hD S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h.of_succ m (by omega)⟩
  -- Step 2: the constants of the fixed-time bounds, of the source and of the energy estimate
  obtain ⟨C4, hC4⟩ := exists_slice_L4 n
  obtain ⟨Ct, hCt⟩ := exists_slice_top n
  choose Cf hCf using magField_word_bound
  choose Cd hCd using exists_magField_diff
  choose cs hcs using fun J : Fin n → Fin 2 => exists_source_bound c₀ J C4 Ct D Cf Cd
  choose ce hce using fun J : Fin n → Fin 2 => exists_energy_bound c₀ n D (cs J)
  set Ctot : ℝ≥0 := ∑ J : Fin n → Fin 2, (ce J + (ce J + 4 * C4 * c₀)) with hCtot
  refine ⟨D + Ctot, fun S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h m hm => ?_⟩
  have hDb := hD S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h
  rcases Nat.lt_or_ge m n with hmn | hmn
  · refine (hDb m hmn).trans ?_
    gcongr
    exact le_self_add
  obtain rfl : m = n := le_antisymm hm hmn
  refine le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2 (le_add_self (a := Ctot) (b := D))) le_rfl)
  have hIH : ∀ l ≤ m, 1 ≤ l → scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 l 2 U U') ≤
      D * diffRHS S A A' U₀ U₀' N N' R m := by
    intro l hl hl1
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    refine le_add_self.trans ((hDb j (by omega)).trans ?_)
    exact mul_le_mul' le_rfl (diffRHS_mono S A A' U₀ U₀' N N' R (by omega))
  have hsl : SliceBounds m S A A' U' (C4 * K) (Ct * K) (fun l => Cd l * G)
      (fun l => Cf l * eLpNorm F₀ 2 volume) :=
    { four := fun s hs => hC4 S A' U' s K h.hA'.smooth h.hU' hs fun l hl => h.hK' l hl s hs
      top := fun s hs => hCt S A' U' s K h.hA'.smooth h.hU' hs fun l hl => h.hK' l hl s hs
      diff := fun a s hs => (hCd _ S A A' F₀ F₀' h.hA h.hA' h.hF h.hF' h.hF₀m h.hF₀m' a rfl
        s hs).trans (mul_le_mul' le_rfl h.hG')
      mag := fun a s hs => hCf _ S A F₀ h.hA h.hF a rfl s hs }
  -- Step 3: the energy estimate for each word of length `m`, and summation
  exact diff_le_of_words h hsl ce fun J => hce J J S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h
    (hcs J S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R h hsl hIH) hIH
termination_by n

/-- **Difference estimate** (paper: `lem:diff-smooth`). -/
theorem parabolic_difference (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ F₀' : Plane → ℝ) (a a' : Fin 2 → Plane → ℝ) (g : Fin 2 → Fin 2 → Plane → ℝ)
    (U U' N N' : HPlane → ℂ) (U₀ U₀' : Plane → ℂ) (K : ℝ≥0), 0 < S → 0 < K →
    IsYMHeatFlow S A → IsYMHeatFlow S A' → IsCaloric S A → IsCaloric S A' →
    HasMagneticData S A F₀ → HasMagneticData S A' F₀' →
    eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    eLpNorm F₀' 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    (∀ k, HasTrace 1 (fun z => A z (ex k)) (a k)) → (∀ k, HasTrace 1 (fun z => A' z (ex k)) (a' k)) →
    (∀ j k, HasWeakDeriv univ (e j) (fun x => a k x - a' k x) (g j k)) →
    ContDiffOn ℝ ∞ U (slab S) → ContDiffOn ℝ ∞ U' (slab S) →
    (∀ z ∈ slab S, parOp A U z = N z) → (∀ z ∈ slab S, parOp A' U' z = N' z) →
    HasTrace 2 U U₀ → HasTrace 2 U' U₀' →
    (∀ m ≤ n + 2, supNorm (Ioo 0 S) (parNorm A (1 / 8) m 2 U) +
      supNorm (Ioo 0 S) (parNorm A' (1 / 8) m 2 U') ≤ K) →
    supNorm (Ioo 0 S) (parNormDiff A A' 0 n 2 U U') +
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (n + 1) 2 U U') ≤
      C * (eLpNorm (fun x => U₀ x - U₀' x) 2 volume +
        ∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 S) 1 (parNormDiff A A' 1 m 2 N N') +
        ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * K *
          (∑ k, eLpNorm (fun x => a k x - a' k x) 4 volume +
            ENNReal.ofReal (S ^ (1 / 4 : ℝ)) *
              (∑ k, (eLpNorm (a k) 4 volume + eLpNorm (a' k) 4 volume)) *
              ∑ k, eLpNorm (fun x => a k x - a' k x) 4 volume +
            ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * ∑ j, ∑ k, eLpNorm (g j k) 2 volume)) := by
  obtain ⟨C₀, hC₀⟩ := diff_connection_bounds
  set c₀ : ℝ≥0 := (1 + C₀) + (3 + 4 * C₀ ^ 2) with hc₀
  obtain ⟨C, hC⟩ := diff_upto c₀ n
  refine ⟨C + 1, fun S A A' F₀ F₀' a a' g U U' N N' U₀ U₀' K hS hK0 hA hA' hcal hcal' hF hF'
    hF₀ hF₀' htra htra' hg hU hU' hN hN' htr htr' hK => ?_⟩
  set α : ℝ≥0∞ := ∑ k, eLpNorm (fun x => a k x - a' k x) 4 volume with hα
  set β : ℝ≥0∞ := ∑ k, (eLpNorm (a k) 4 volume + eLpNorm (a' k) 4 volume) with hβ
  set G : ℝ≥0∞ := ∑ j, ∑ k, eLpNorm (g j k) 2 volume with hG
  set q : ℝ≥0∞ := ENNReal.ofReal (S ^ (1 / 4 : ℝ)) with hq
  set p : ℝ≥0∞ := ENNReal.ofReal (S ^ (1 / 8 : ℝ)) with hp
  set R : ℝ≥0∞ := p * K * (α + q * β * α + q * G) with hR
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hS _
  have hq0 : q ≠ 0 := by
    rw [hq, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hS _
  have hpK : p * K ≠ 0 := mul_ne_zero hp0 (by exact_mod_cast hK0.ne')
  by_cases hbad : α = ⊤ ∨ G = ⊤ ∨ β * α = ⊤
  · have hRt : R = ⊤ := by
      have h : α + q * β * α + q * G = ⊤ := by
        rcases hbad with h | h | h
        · simp [h]
        · simp [h, ENNReal.mul_top hq0]
        · rw [mul_assoc, h, ENNReal.mul_top hq0]
          simp
      rw [hR, h, ENNReal.mul_top hpK]
    rw [hRt, add_top, ENNReal.mul_top (by simp)]
    exact le_top
  obtain ⟨hαt, hGt, hβt⟩ : α ≠ ⊤ ∧ G ≠ ⊤ ∧ β * α ≠ ⊤ := by
    simp only [not_or] at hbad
    exact hbad
  have hmem : ∀ F : Plane → ℝ, ∀ B : HPlane → HPlane →L[ℝ] ℝ, IsYMHeatFlow S B →
      HasMagneticData S B F → eLpNorm F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
      MemLp F 2 volume := fun F _ _ _ h =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt ENNReal.ofReal_lt_top)
  have hF₀m : MemLp F₀ 2 volume := hmem F₀ A hA hF hF₀
  have hF₀m' : MemLp F₀' 2 volume := hmem F₀' A' hA' hF' hF₀'
  obtain ⟨hdF, hdA⟩ := hC₀ S A A' F₀ F₀' a a' g hS hA hA' hcal hcal' hF hF' hF₀m hF₀m' htra
    htra' hg
  set G' : ℝ≥0∞ := eLpNorm (fun x => F₀ x - F₀' x) 2 volume with hG'
  set Θ : ℝ≥0∞ := α + C₀ * q * G' with hΘ
  have hG't : G' ≠ ⊤ := ne_top_of_le_ne_top hGt hdF
  have hΘt : Θ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hαt, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hG't⟩
  have hαβ : α ≤ β := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact eLpNorm_sub_le (by norm_num)
  have hsm : q ^ 2 * G' ≤ 2 := by
    have h1 : G' ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) +
        ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) :=
      (eLpNorm_sub_le (f := F₀) (g := F₀') one_le_two).trans (add_le_add hF₀ hF₀')
    have h2 : q ^ 2 * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) = 1 := by
      rw [hq, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_natCast (S ^ (1 / 4 : ℝ)), ← Real.rpow_mul hS.le, ← Real.rpow_add hS]
      norm_num
    refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
    rw [mul_add, h2, one_add_one_eq_two]
  obtain ⟨hI1, hI2⟩ := data_ineq_ennreal C₀ (q := q) ENNReal.ofReal_ne_top hαt hGt hβt hαβ
    hdF hsm
  have hR1 : p * K * Θ ≤ c₀ * R := by
    refine (mul_le_mul' le_rfl hI1).trans ?_
    rw [hR, mul_left_comm]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact le_self_add
  have hR2 : ENNReal.ofReal (S ^ (3 / 8 : ℝ)) * K * (G + Θ ^ 2) ≤ c₀ * R := by
    have e1 : ENNReal.ofReal (S ^ (3 / 8 : ℝ)) = p * q := by
      rw [hp, hq, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hS]
      norm_num
    have e2 : p * q * K * (G + Θ ^ 2) = p * K * (q * (G + Θ ^ 2)) := by ring
    rw [e1, e2]
    refine (mul_le_mul' le_rfl hI2).trans ?_
    rw [hR, mul_left_comm]
    refine mul_le_mul' ?_ le_rfl
    have e3 : (3 + 4 * (C₀ : ℝ≥0∞) ^ 2) = ((3 + 4 * C₀ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      ring
    rw [e3, ENNReal.coe_le_coe]
    exact le_add_self
  have h := hC S A A' F₀ F₀' U U' N N' U₀ U₀' K Θ G R
    ⟨hS, hA, hA', hcal, hcal', hF, hF', hF₀, hF₀m, hF₀m', hU, hU', hN, hN', htr, htr',
    (fun m hm s hs => (le_supNorm hs).trans (le_self_add.trans (hK m hm))),
    (fun m hm s hs => (le_supNorm hs).trans (le_add_self.trans (hK m hm))),
    (fun s hs l => by
      refine ((hdA s hs).1 l).trans (add_le_add ?_ ?_)
      · exact Finset.single_le_sum (f := fun k => eLpNorm (fun x => a k x - a' k x) 4 volume)
          (fun _ _ => zero_le) (Finset.mem_univ l)
      · refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl
        exact Real.rpow_le_rpow hs.1.le hs.2.le (by norm_num)),
    (fun s hs => (hdA s hs).2), hdF, hΘt, hGt, hR1, hR2⟩ n le_rfl
  refine h.trans (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl)

end Magnetic
