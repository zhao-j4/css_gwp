module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.PicardStep.Bounds
import css_gwp.Caloric.PicardStep.Sup
import css_gwp.Caloric.PicardStep.Weights
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Heat.Smoothing
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One step of the Picard iteration for the covariant heat equation

For `B = e^{sΔ} a` with `a ∈ L⁴`, `div a = 0`, the Duhamel integral of the lower order terms
`-2i B^j ∂_j U - |B|² U` is smooth, solves the heat equation with these terms as source, gains
`μ^{-1/4}` in the iteration norm, and is `O(s^{1/4})` in `L^p`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat PicardStep

variable {a : Fin 2 → Plane → ℝ} {S : ℝ} {p : ℝ≥0∞} {U : HPlane → ℂ}

/-! ### The norm of `U` -/

lemma picardNorm_le_zero {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    picardNorm S μ k p U ≤ picardNorm S 0 k p U := by
  refine iSup₂_mono fun s hs => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  refine Real.exp_le_exp.2 ?_
  have := mul_nonneg hμ hs.1.le
  linarith

private lemma sliceHyp_of_picardNorm (hU : ContDiffOn ℝ ∞ U (slab S)) {μ : ℝ} {k : ℕ}
    (h : picardNorm S μ k p U ≠ ⊤) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    SliceHyp p k r (Real.exp (μ * r) * (picardNorm S μ k p U).toReal) (fun y => U (r, y)) := by
  intro K hK
  set Y := picardNorm S μ k p U with hY
  have hr0 := hr.1
  have h1 : ENNReal.ofReal (Real.exp (-(μ * r))) *
      ∑ m ∈ Finset.range (k + 1), parNorm 0 0 m p U r ≤ Y := by
    rw [hY, picardNorm, supNorm]
    exact le_iSup₂ (f := fun s _ => ENNReal.ofReal (Real.exp (-(μ * s))) *
      ∑ m ∈ Finset.range (k + 1), parNorm 0 0 m p U s) r hr
  have h2 : ENNReal.ofReal (r ^ ((K.length : ℝ) / 2)) *
      eLpNorm (iterD e K fun y => U (r, y)) p volume ≤
      ∑ m ∈ Finset.range (k + 1), parNorm 0 0 m p U r := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun m => parNorm 0 0 m p U r)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
    rw [parNorm, zero_add]
    refine mul_le_mul_right ?_ _
    have heq : ∀ J : List (Fin 2), (fun x : Plane => iterCovD 0 ex J U (r, x)) =
        iterD e J fun y => U (r, y) := by
      intro J
      funext x
      rw [iterCovD_zero]
      exact iterD_slice hU hr J x
    have := Finset.single_le_sum (f := fun J : Fin K.length → Fin 2 =>
      eLpNorm (fun x : Plane => iterCovD 0 ex (List.ofFn J) U (r, x)) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ K.get)
    simpa only [List.ofFn_get, heq] using this
  have h3 := (mul_le_mul_right h2 (ENNReal.ofReal (Real.exp (-(μ * r))))).trans h1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h3
  set c := Real.exp (-(μ * r)) * r ^ ((K.length : ℝ) / 2) with hc
  have hc0 : 0 < c := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr0 _)
  have e1 : c * (Real.exp (μ * r) * Y.toReal * r ^ (-(K.length : ℝ) / 2)) = Y.toReal := by
    have he : Real.exp (-(μ * r)) * Real.exp (μ * r) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hp' : r ^ ((K.length : ℝ) / 2) * r ^ (-(K.length : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hr0, show (K.length : ℝ) / 2 + -(K.length : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    calc c * (Real.exp (μ * r) * Y.toReal * r ^ (-(K.length : ℝ) / 2))
        = (Real.exp (-(μ * r)) * Real.exp (μ * r)) *
            (r ^ ((K.length : ℝ) / 2) * r ^ (-(K.length : ℝ) / 2)) * Y.toReal := by
          rw [hc]; ring
      _ = Y.toReal := by rw [he, hp', one_mul, one_mul]
  have h4 : ENNReal.ofReal c * eLpNorm (iterD e K fun y => U (r, y)) p volume ≤
      ENNReal.ofReal c *
        ENNReal.ofReal (Real.exp (μ * r) * Y.toReal * r ^ (-(K.length : ℝ) / 2)) := by
    rw [← ENNReal.ofReal_mul hc0.le, e1, ENNReal.ofReal_toReal h]
    exact h3
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top).1 h4

/-- The hypotheses of the three parts of `picard_step` on `U`. -/
private structure Adm (S : ℝ) (p : ℝ≥0∞) (U : HPlane → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ U (slab S)
  fin : ∀ k, picardNorm S 0 k p U < ⊤

private lemma Adm.slice (h : Adm S p U) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    ContDiff ℝ ∞ (fun y => U (r, y)) :=
  h.smooth.comp_contDiff (contDiff_prodMk_right r) fun _ => ⟨hr, mem_univ _⟩

private lemma Adm.hyp (h : Adm S p U) (k : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    SliceHyp p k r (picardNorm S 0 k p U).toReal (fun y => U (r, y)) := by
  have := sliceHyp_of_picardNorm h.smooth (h.fin k).ne hr
  simpa only [zero_mul, Real.exp_zero, one_mul] using this

private lemma Adm.finite (h : Adm S p U) {r : ℝ} (hr : r ∈ Ioo 0 S) (I : List (Fin 2)) :
    eLpNorm (iterD e I fun y => U (r, y)) p volume < ⊤ :=
  (h.hyp I.length hr I le_rfl).trans_lt ENNReal.ofReal_lt_top

/-! ### The source is admissible -/

private lemma contDiffOn_picardSource (ha : ∀ k, MemLp (a k) 4 volume)
    (hU : ContDiffOn ℝ ∞ U (slab S)) :
    ContDiffOn ℝ ∞ (picardSource (heatConn a) U) (slab S) := by
  have hΩ : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hb : ∀ j, ContDiffOn ℝ ∞ (fun z : HPlane => heatConn a z (ex j)) (slab S) := by
    intro j
    have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
    refine ((contDiffOn_heat (heatAdm_of_memLp h4 (ha j))).mono
      (prod_mono Ioo_subset_Ioi_self Subset.rfl)).congr fun z _ => ?_
    exact heatConn_apply_ex a z j
  have hd : ∀ j, ContDiffOn ℝ ∞ (fun z => fderiv ℝ U z (ex j)) (slab S) := fun j =>
    contDiffOn_iterD hΩ hU ex [j]
  refine ContDiffOn.sum fun j _ => ?_
  have hbc : ContDiffOn ℝ ∞ (fun z : HPlane => ((heatConn a z (ex j) : ℝ) : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hb j)
  exact ((contDiffOn_const.mul hbc).mul (hd j)).neg.sub
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((hb j).pow 2)).mul hU)

private lemma srcData (ha : ∀ k, MemLp (a k) 4 volume) (hdiv : HasWeakDiv a 0) (hp : 1 ≤ p)
    (h : Adm S p U) : SrcData S p (picardSource (heatConn a) U) := by
  have hNs := contDiffOn_picardSource ha h.smooth
  have hsl : ∀ r ∈ Ioo 0 S, (fun y => picardSource (heatConn a) U (r, y)) =
      srcSlice a r fun y => U (r, y) := fun r hr =>
    funext fun y => picardSource_eq_srcSlice ha hdiv h.smooth hr y
  -- the bound on the words of the source
  have hb : ∀ I : List (Fin 2), ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo 0 S,
      eLpNorm (iterD e I (srcSlice a r fun y => U (r, y))) p volume ≤
        ENNReal.ofReal (C * (r ^ (-(3 / 4) - (I.length : ℝ) / 2) +
          r ^ (-(1 / 2) - (I.length : ℝ) / 2))) := by
    intro I
    obtain ⟨C, hC0, hC⟩ := eLpNorm_iterD_srcSlice_le ha hp I
    refine ⟨C * (picardNorm S 0 (I.length + 1) p U).toReal,
      mul_nonneg hC0 ENNReal.toReal_nonneg, fun r hr => ?_⟩
    exact hC r hr.1 _ _ ENNReal.toReal_nonneg (h.slice hr) (h.hyp _ hr)
  refine ⟨hNs, fun T hT0 hT => ?_, fun J s₁ T hs₁ hT => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hb []
    refine ⟨C * (1 + T ^ (1 / 4 : ℝ)), mul_nonneg hC0 (add_nonneg zero_le_one
      (Real.rpow_nonneg hT0.le _)), fun r hr => ?_⟩
    have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans_lt hT⟩
    have h1 := hC r hrS
    simp only [List.length_nil, Nat.cast_zero, zero_div, sub_zero] at h1
    change eLpNorm (srcSlice a r fun y => U (r, y)) p volume ≤ _ at h1
    have h2 : C * (r ^ (-(3 / 4) : ℝ) + r ^ (-(1 / 2) : ℝ)) ≤
        C * (1 + T ^ (1 / 4 : ℝ)) * r ^ (-(3 / 4) : ℝ) := by
      have e1 : r ^ (-(1 / 2) : ℝ) = r ^ (1 / 4 : ℝ) * r ^ (-(3 / 4) : ℝ) := by
        rw [← Real.rpow_add hr.1]; norm_num
      have e2 : r ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hr.1.le hr.2 (by norm_num)
      rw [e1, mul_assoc, add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg hr.1.le _))) hC0
    have h3 := h1.trans (ENNReal.ofReal_le_ofReal h2)
    rw [hsl r hrS]
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      (h3.trans_lt ENNReal.ofReal_lt_top), h3⟩
  · obtain ⟨CS, hCS⟩ := exists_enorm_le_sum_eLpNorm_iterD hp
    have hu : ∀ I : List (Fin 2), ∃ B : ℝ, ∀ r ∈ Icc s₁ T,
        eLpNorm (iterD e I (srcSlice a r fun y => U (r, y))) p volume ≤ ENNReal.ofReal B := by
      intro I
      obtain ⟨C, hC0, hC⟩ := hb I
      refine ⟨C * (s₁ ^ (-(3 / 4) - (I.length : ℝ) / 2) +
        s₁ ^ (-(1 / 2) - (I.length : ℝ) / 2)), fun r hr => ?_⟩
      have hrS : r ∈ Ioo 0 S := ⟨hs₁.trans_le hr.1, hr.2.trans_lt hT⟩
      refine (hC r hrS).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add ?_ ?_) hC0))
      all_goals
        refine Real.rpow_le_rpow_of_nonpos hs₁ hr.1 ?_
        have : (0 : ℝ) ≤ (I.length : ℝ) / 2 := by positivity
        linarith
    choose B hB using hu
    set M : ℝ≥0∞ := CS * (ENNReal.ofReal (B J) + ENNReal.ofReal (B (0 :: J)) +
      ENNReal.ofReal (B (1 :: J)) + ENNReal.ofReal (B (1 :: 0 :: J))) with hM
    have hMt : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩,
        ENNReal.ofReal_ne_top⟩)
    refine ⟨M.toReal, fun r hr x => ?_⟩
    have hrS : r ∈ Ioo 0 S := ⟨hs₁.trans_le hr.1, hr.2.trans_lt hT⟩
    rw [iterD_slice hNs hrS J x, hsl r hrS]
    set w := srcSlice a r fun y => U (r, y) with hw
    have hws : ContDiff ℝ ∞ w := contDiff_srcSlice ha hrS.1 (h.slice hrS)
    have hwJ : ContDiff ℝ ∞ (iterD e J w) :=
      contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hws.contDiffOn e J)
    have e0 : ∀ I : List (Fin 2), iterD e I (iterD e J w) = iterD e (I ++ J) w := fun I =>
      (iterD_append e I J w).symm
    have h1 : ‖iterD e J w x‖ₑ ≤ M := by
      have h2 := hCS _ hwJ x
      simp only [e0, List.cons_append, List.nil_append] at h2
      refine h2.trans (mul_le_mul_right ?_ _)
      exact add_le_add (add_le_add (add_le_add (hB J r hr) (hB (0 :: J) r hr))
        (hB (1 :: J) r hr)) (hB (1 :: 0 :: J) r hr)
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hMt] at h1
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1

/-! ### The words of the Duhamel integral -/

private lemma eLpNorm_iterD_duhamel_le (ha : ∀ k, MemLp (a k) 4 volume)
    (hdiv : HasWeakDiv a 0) (hp : 1 ≤ p) (h : Adm S p U) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) {g : ℝ → ℝ≥0∞}
    (hg : ∀ r ∈ Ioo 0 s, eLpNorm (heat (s - r)
      (iterD e J (srcSlice a r fun y => U (r, y)))) p volume ≤ g r) :
    eLpNorm (iterD e J fun y => duhamel (picardSource (heatConn a) U) (s, y)) p volume ≤
      ∫⁻ r in Ioo 0 s, g r := by
  have hN := srcData ha hdiv hp h
  set N := picardSource (heatConn a) U with hNdef
  have hDs : ContDiff ℝ ∞ fun y => duhamel N (s, y) :=
    (duhamel_smooth hN hp).1.comp_contDiff (contDiff_prodMk_right s) fun _ => ⟨hs, mem_univ _⟩
  have hf : Continuous (iterD e J fun y => duhamel N (s, y)) :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hDs.contDiffOn e J)).continuous
  refine eLpNorm_le_lintegral_of_slices hp (W := wD N J s) hf (continuousOn_wD hN hs J)
    (fun x => ?_) (fun r hr => ?_)
  · rw [iterD_duhamel hN hp hs J]
    change ‖∫ r in (0 : ℝ)..s, wD N J s r x‖ₑ ≤ _
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    exact eNorm_integral_le_lintegral_eNorm _
  · have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
    have : wD N J s r = heat (s - r) (iterD e J (srcSlice a r fun y => U (r, y))) := by
      have e1 : (fun y => iterD ex J N (r, y)) =
          iterD e J (srcSlice a r fun y => U (r, y)) := by
        funext y
        rw [iterD_slice hN.smooth hrS J y]
        congr 2
        exact funext fun y => picardSource_eq_srcSlice ha hdiv h.smooth hrS y
      funext x
      rw [wD, e1]
    rw [this]
    exact hg r hr

/-! ### The two estimates -/

/-- The weighted estimate for one word. -/
private lemma word_weighted (ha : ∀ k, MemLp (a k) 4 volume) (hdiv : HasWeakDiv a 0)
    (hS : 0 < S) (hp : 1 ≤ p) (J : List (Fin 2)) {k : ℕ} (hJ : J.length ≤ k) :
    ∃ C : ℝ≥0, ∀ U : HPlane → ℂ, ∀ μ : ℝ, 1 ≤ μ → Adm S p U → ∀ s ∈ Ioo 0 S,
      ENNReal.ofReal (Real.exp (-(μ * s)) * s ^ ((J.length : ℝ) / 2)) *
        eLpNorm (iterD e J fun y => duhamel (picardSource (heatConn a) U) (s, y)) p volume ≤
      C * ENNReal.ofReal (μ ^ (-(1 / 4) : ℝ)) * picardNorm S μ k p U := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_heat_iterD_srcSlice_le ha hp J
  set m : ℝ := (J.length : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set D : ℝ := C * (4 * 2 ^ (m / 2)) with hD
  have hD0 : 0 ≤ D := mul_nonneg hC0 (mul_nonneg (by norm_num) (Real.rpow_nonneg zero_le_two _))
  set E : ℝ := D * (6 + 4 * S ^ (1 / 4 : ℝ)) with hE
  have hE0 : 0 ≤ E := mul_nonneg hD0 (by have := Real.rpow_nonneg hS.le (1 / 4); linarith)
  refine ⟨E.toNNReal, fun U μ hμ h s hs => ?_⟩
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  set Y := picardNorm S μ k p U with hY
  have hYt : Y ≠ ⊤ := ((picardNorm_le_zero hμ0.le k).trans_lt (h.fin k)).ne
  set y := Y.toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hs0 := hs.1
  set w : ℝ := Real.exp (-(μ * s)) * s ^ (m / 2) with hw
  have hw0 : 0 < w := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hs0 _)
  set c : ℝ := D * y * μ ^ (-(1 / 4) : ℝ) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hD0 hy0) (Real.rpow_nonneg hμ0.le _)
  set H : ℝ → ℝ := fun r => s ^ (-(3 / 4) : ℝ) * r ^ (-(1 / 4) : ℝ) +
    s ^ (-(1 / 4) : ℝ) * r ^ (-(1 / 2) : ℝ) +
    s ^ (-(1 / 4) : ℝ) * (s - r) ^ (-(3 / 4) : ℝ) +
    s ^ (-(1 / 2) : ℝ) * (s - r) ^ (-(1 / 4) : ℝ) with hH
  have hHpos : ∀ r ∈ Ioo 0 s, 0 ≤ H r := by
    intro r hr
    have p1 : ∀ z : ℝ, 0 ≤ (s - r) ^ z := fun z => Real.rpow_nonneg (sub_pos.2 hr.2).le z
    have p2 : ∀ z : ℝ, 0 ≤ r ^ z := fun z => Real.rpow_nonneg hr.1.le z
    have p3 : ∀ z : ℝ, 0 ≤ s ^ z := fun z => Real.rpow_nonneg hs0.le z
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (p3 _) (p2 _))
      (mul_nonneg (p3 _) (p2 _))) (mul_nonneg (p3 _) (p1 _))) (mul_nonneg (p3 _) (p1 _))
  have i1 : IntervalIntegrable (fun r => s ^ (-(3 / 4) : ℝ) * r ^ (-(1 / 4) : ℝ)) volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have i2 : IntervalIntegrable (fun r => s ^ (-(1 / 4) : ℝ) * r ^ (-(1 / 2) : ℝ)) volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have i3 : IntervalIntegrable (fun r => s ^ (-(1 / 4) : ℝ) * (s - r) ^ (-(3 / 4) : ℝ))
      volume 0 s := (integrable_sub_rpow (by norm_num)).const_mul _
  have i4 : IntervalIntegrable (fun r => s ^ (-(1 / 2) : ℝ) * (s - r) ^ (-(1 / 4) : ℝ))
      volume 0 s := (integrable_sub_rpow (by norm_num)).const_mul _
  have hHi : IntervalIntegrable H volume 0 s := ((i1.add i2).add i3).add i4
  have hHint : ∫ r in (0 : ℝ)..s, H r ≤ 6 + 4 * S ^ (1 / 4 : ℝ) := by
    have hv : ∫ r in (0 : ℝ)..s, H r = 16 / 3 + 10 / 3 * s ^ (1 / 4 : ℝ) := by
      have q : ∀ x y : ℝ, s ^ x * s ^ y = s ^ (x + y) := fun x y => (Real.rpow_add hs0 x y).symm
      simp only [hH]
      rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
      simp only [intervalIntegral.integral_const_mul]
      rw [integral_rpow_neg (by norm_num : (1 / 4 : ℝ) < 1),
        integral_rpow_neg (by norm_num : (1 / 2 : ℝ) < 1),
        integral_sub_rpow_neg (by norm_num : (3 / 4 : ℝ) < 1),
        integral_sub_rpow_neg (by norm_num : (1 / 4 : ℝ) < 1)]
      simp only [← mul_div_assoc, q]
      norm_num
      ring
    rw [hv]
    have h1 : s ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hs0.le hs.2.le (by norm_num)
    have h2 := Real.rpow_nonneg hS.le (1 / 4)
    linarith
  have hint : eLpNorm (iterD e J fun y => duhamel (picardSource (heatConn a) U) (s, y)) p volume ≤
      ∫⁻ r in Ioo 0 s, ENNReal.ofReal (c / w * H r) := by
    refine eLpNorm_iterD_duhamel_le ha hdiv hp h hs J fun r hr => ?_
    have hr0 := hr.1
    have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
    have ht : 0 < s - r := sub_pos.2 hr.2
    set M := Real.exp (μ * r) * y with hM
    have hM0 : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hy0
    have hyp : SliceHyp p J.length r M (fun y => U (r, y)) := fun K hK =>
      sliceHyp_of_picardNorm h.smooth hYt hrS K (hK.trans hJ)
    obtain ⟨hn, hf⟩ := hC r (s - r) hr.1 ht _ M hM0 (h.slice hrS) (h.finite hrS) hyp
    have hexp : Real.exp (-(μ * s)) * Real.exp (μ * r) = Real.exp (-(μ * (s - r))) := by
      rw [← Real.exp_add]; congr 1; ring
    have p1 : ∀ z : ℝ, 0 ≤ (s - r) ^ z := fun z => Real.rpow_nonneg ht.le z
    have p2 : ∀ z : ℝ, 0 ≤ r ^ z := fun z => Real.rpow_nonneg hr.1.le z
    have p3 : ∀ z : ℝ, 0 ≤ s ^ z := fun z => Real.rpow_nonneg hs0.le z
    have pμ : 0 ≤ μ ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hμ0.le _
    have p2m : (0 : ℝ) ≤ 2 ^ (m / 2) := Real.rpow_nonneg zero_le_two _
    have fin : ∀ X : ℝ, eLpNorm (heat (s - r) (iterD e J (srcSlice a r fun y => U (r, y))))
          p volume ≤ ENNReal.ofReal (C * M * X) →
        s ^ (m / 2) * Real.exp (-(μ * (s - r))) * X ≤
          4 * 2 ^ (m / 2) * μ ^ (-(1 / 4) : ℝ) * H r →
        eLpNorm (heat (s - r) (iterD e J (srcSlice a r fun y => U (r, y)))) p volume ≤
          ENNReal.ofReal (c / w * H r) := by
      intro X h1 h2
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hw0]
      have e1 : C * M * X * w =
          C * y * (s ^ (m / 2) * Real.exp (-(μ * (s - r))) * X) := by
        rw [hM, hw, ← hexp]; ring
      rw [e1]
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hy0)).trans_eq ?_
      rw [hc, hD]; ring
    rcases le_or_gt r (s / 2) with hr2 | hr2
    · refine fin _ hf ((weight_far hr0 hr2 hμ0 hm0).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) p2m) pμ)
      have := mul_nonneg (p3 (-(1 / 4))) (p1 (-(3 / 4)))
      have := mul_nonneg (p3 (-(1 / 2))) (p1 (-(1 / 4)))
      simp only [hH]
      linarith
    · refine fin _ hn ((weight_near hr0 hr.2 hr2.le hμ0 hm0).trans ?_)
      refine mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) p2m) pμ) ?_
        (add_nonneg (mul_nonneg (p3 _) (p1 _)) (mul_nonneg (p3 _) (p1 _)))
        (mul_nonneg (mul_nonneg (by norm_num) p2m) pμ)
      have := mul_nonneg (p3 (-(3 / 4))) (p2 (-(1 / 4)))
      have := mul_nonneg (p3 (-(1 / 4))) (p2 (-(1 / 2)))
      simp only [hH]
      linarith
  have hcw : 0 ≤ c / w := div_nonneg hc0 hw0.le
  have h5 := hint.trans (lintegral_le_of_integral hs0.le (hHi.const_mul (c / w))
    (fun r hr => mul_nonneg hcw (hHpos r hr)) (I := c / w * (6 + 4 * S ^ (1 / 4 : ℝ)))
    (by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hHint hcw))
  refine (mul_le_mul_right h5 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hw0.le, show (E.toNNReal : ℝ≥0∞) = ENNReal.ofReal E from rfl,
    show Y = ENNReal.ofReal y from (ENNReal.ofReal_toReal hYt).symm,
    ← ENNReal.ofReal_mul hE0, ← ENNReal.ofReal_mul (mul_nonneg hE0 (Real.rpow_nonneg hμ0.le _))]
  congr 1
  rw [← mul_assoc, mul_div_cancel₀ _ hw0.ne', hc, hE]
  ring

/-- The `O(s^{1/4})` estimate. -/
private lemma zero_bound (ha : ∀ k, MemLp (a k) 4 volume) (hdiv : HasWeakDiv a 0)
    (hS : 0 < S) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ U : HPlane → ℂ, Adm S p U → ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => duhamel (picardSource (heatConn a) U) (s, x)) p volume ≤
        C * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * picardNorm S 0 1 p U := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_heat_iterD_srcSlice_le ha hp []
  set E : ℝ := C * (7 + 2 * S ^ (1 / 4 : ℝ)) with hE
  have hE0 : 0 ≤ E := mul_nonneg hC0 (by have := Real.rpow_nonneg hS.le (1 / 4); linarith)
  refine ⟨E.toNNReal, fun U h s hs => ?_⟩
  set Y := picardNorm S 0 1 p U with hY
  have hYt : Y ≠ ⊤ := (h.fin 1).ne
  set y := Y.toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hs0 := hs.1
  set H : ℝ → ℝ := fun r => 2 * s ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ) +
    2 * s ^ (-(1 / 4) : ℝ) * (s - r) ^ (-(1 / 2) : ℝ) + r ^ (-(1 / 2) : ℝ) with hH
  have i1 : IntervalIntegrable (fun r => 2 * s ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ))
      volume 0 s := (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have i2 : IntervalIntegrable (fun r => 2 * s ^ (-(1 / 4) : ℝ) * (s - r) ^ (-(1 / 2) : ℝ))
      volume 0 s := (integrable_sub_rpow (by norm_num)).const_mul _
  have i3 : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hHi : IntervalIntegrable H volume 0 s := (i1.add i2).add i3
  have hHpos : ∀ r ∈ Ioo 0 s, 0 ≤ H r := by
    intro r hr
    have p1 : ∀ z : ℝ, 0 ≤ (s - r) ^ z := fun z => Real.rpow_nonneg (sub_pos.2 hr.2).le z
    have p2 : ∀ z : ℝ, 0 ≤ r ^ z := fun z => Real.rpow_nonneg hr.1.le z
    have p3 : ∀ z : ℝ, 0 ≤ s ^ z := fun z => Real.rpow_nonneg hs0.le z
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (p3 _)) (p2 _))
      (mul_nonneg (mul_nonneg zero_le_two (p3 _)) (p1 _))) (p2 _)
  have hHint : ∫ r in (0 : ℝ)..s, H r ≤ (7 + 2 * S ^ (1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ) := by
    have hv : ∫ r in (0 : ℝ)..s, H r = (8 / 3 + 4) * s ^ (1 / 4 : ℝ) + 2 * s ^ (1 / 2 : ℝ) := by
      have q : ∀ x y : ℝ, s ^ x * s ^ y = s ^ (x + y) := fun x y => (Real.rpow_add hs0 x y).symm
      simp only [hH]
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
      simp only [intervalIntegral.integral_const_mul]
      rw [integral_rpow_neg (by norm_num : (1 / 4 : ℝ) < 1),
        integral_rpow_neg (by norm_num : (1 / 2 : ℝ) < 1),
        integral_sub_rpow_neg (by norm_num : (1 / 2 : ℝ) < 1)]
      simp only [mul_assoc, ← mul_div_assoc, q]
      norm_num
      ring
    rw [hv]
    have h1 : s ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hs0.le hs.2.le (by norm_num)
    have h2 : s ^ (1 / 2 : ℝ) = s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hs0]; norm_num
    have h3 := Real.rpow_nonneg hs0.le (1 / 4)
    have h4 := mul_le_mul_of_nonneg_right h1 h3
    rw [h2]
    linarith
  have hint : eLpNorm (iterD e [] fun y => duhamel (picardSource (heatConn a) U) (s, y))
      p volume ≤ ∫⁻ r in Ioo 0 s, ENNReal.ofReal (C * y * H r) := by
    refine eLpNorm_iterD_duhamel_le ha hdiv hp h hs [] fun r hr => ?_
    have hr0 := hr.1
    have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
    have ht : 0 < s - r := sub_pos.2 hr.2
    have hyp : SliceHyp p ([] : List (Fin 2)).length r y (fun y => U (r, y)) := fun K hK =>
      h.hyp 1 hrS K (hK.trans (Nat.zero_le _))
    obtain ⟨hn, -⟩ := hC r (s - r) hr.1 ht _ y hy0 (h.slice hrS) (h.finite hrS) hyp
    refine hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hC0 hy0)))
    simp only [List.length_nil, Nat.cast_zero, zero_div, sub_zero, hH]
    have p1 : ∀ z : ℝ, 0 ≤ (s - r) ^ z := fun z => Real.rpow_nonneg ht.le z
    have p2 : ∀ z : ℝ, 0 ≤ r ^ z := fun z => Real.rpow_nonneg hr.1.le z
    have p3 : ∀ z : ℝ, 0 ≤ s ^ z := fun z => Real.rpow_nonneg hs0.le z
    refine add_le_add ?_ le_rfl
    rcases le_or_gt r (s / 2) with hr2 | hr2
    · have h1 := rpow_neg_le_two (x := s - r) (c := 1 / 2) hs0 (by linarith) (by norm_num)
        (by norm_num)
      refine (mul_le_mul_of_nonneg_right h1 (p2 _)).trans (le_add_of_nonneg_right ?_)
      exact mul_nonneg (mul_nonneg zero_le_two (p3 _)) (p1 _)
    · have h1 := rpow_neg_le_two (x := r) (c := 1 / 4) hs0 hr2.le (by norm_num) (by norm_num)
      refine (mul_le_mul_of_nonneg_left h1 (p1 _)).trans ?_
      refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg zero_le_two (p3 _)) (p2 _))
        (le_of_eq ?_)
      ring
  have hcw : 0 ≤ C * y := mul_nonneg hC0 hy0
  have h5 := hint.trans (lintegral_le_of_integral hs0.le (hHi.const_mul (C * y))
    (fun r hr => mul_nonneg hcw (hHpos r hr))
    (I := C * y * ((7 + 2 * S ^ (1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ)))
    (by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hHint hcw))
  refine h5.trans_eq ?_
  rw [show (E.toNNReal : ℝ≥0∞) = ENNReal.ofReal E from rfl,
    show Y = ENNReal.ofReal y from (ENNReal.ofReal_toReal hYt).symm,
    ← ENNReal.ofReal_mul hE0, ← ENNReal.ofReal_mul (mul_nonneg hE0 (Real.rpow_nonneg hs0.le _))]
  congr 1
  rw [hE]
  ring

/-- One step of the iteration: the Duhamel integral of the lower order terms is smooth, solves the
heat equation with these terms as source, gains `μ^{-1/4}` in the iteration norm, and is
`O(s^{1/4})` in `L^p`. -/
theorem picard_step {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLp (a k) 4 volume)
    (hdiv : HasWeakDiv a 0) {S : ℝ} (hS : 0 < S) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∀ U : HPlane → ℂ, ContDiffOn ℝ ∞ U (slab S) → (∀ k, picardNorm S 0 k p U < ⊤) →
      ContDiffOn ℝ ∞ (duhamel (picardSource (heatConn a) U)) (slab S) ∧
      ∀ z ∈ slab S, fderiv ℝ (duhamel (picardSource (heatConn a) U)) z es -
        lap ex (duhamel (picardSource (heatConn a) U)) z = picardSource (heatConn a) U z) ∧
    (∀ k, ∃ C : ℝ≥0, ∀ U : HPlane → ℂ, ∀ μ : ℝ, 1 ≤ μ → ContDiffOn ℝ ∞ U (slab S) →
      (∀ k, picardNorm S 0 k p U < ⊤) →
      picardNorm S μ k p (duhamel (picardSource (heatConn a) U)) ≤
        C * ENNReal.ofReal (μ ^ (-(1 / 4) : ℝ)) * picardNorm S μ k p U) ∧
    ∃ C : ℝ≥0, ∀ U : HPlane → ℂ, ContDiffOn ℝ ∞ U (slab S) →
      (∀ k, picardNorm S 0 k p U < ⊤) → ∀ s ∈ Ioo 0 S,
        eLpNorm (fun x : Plane => duhamel (picardSource (heatConn a) U) (s, x)) p volume ≤
          C * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * picardNorm S 0 1 p U := by
  refine ⟨fun U hU hfin => duhamel_smooth (srcData ha hdiv hp ⟨hU, hfin⟩) hp, fun k => ?_, ?_⟩
  · have hw := fun (m : ℕ) (J : Fin m → Fin 2) (hm : m ≤ k) =>
      word_weighted ha hdiv hS hp (List.ofFn J) (k := k) (by simpa using hm)
    have hw' : ∀ (m : ℕ) (J : Fin m → Fin 2), ∃ C : ℝ≥0, m ≤ k → ∀ U : HPlane → ℂ, ∀ μ : ℝ,
        1 ≤ μ → Adm S p U → ∀ s ∈ Ioo 0 S,
        ENNReal.ofReal (Real.exp (-(μ * s)) * s ^ ((m : ℝ) / 2)) *
          eLpNorm (iterD e (List.ofFn J) fun y => duhamel (picardSource (heatConn a) U) (s, y))
            p volume ≤
        C * ENNReal.ofReal (μ ^ (-(1 / 4) : ℝ)) * picardNorm S μ k p U := by
      intro m J
      by_cases hm : m ≤ k
      · obtain ⟨C, hC⟩ := hw m J hm
        rw [List.length_ofFn] at hC
        exact ⟨C, fun _ => hC⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose C hC using hw'
    refine ⟨∑ m ∈ Finset.range (k + 1), ∑ J : Fin m → Fin 2, C m J,
      fun U μ hμ hU hfin => ?_⟩
    have h : Adm S p U := ⟨hU, hfin⟩
    have hD := (duhamel_smooth (srcData ha hdiv hp h) hp).1
    conv_lhs => rw [picardNorm, supNorm]
    refine iSup₂_le fun s hs => ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [parNorm, zero_add, ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    have e1 : (fun x : Plane => iterCovD 0 ex (List.ofFn J)
          (duhamel (picardSource (heatConn a) U)) (s, x)) =
        iterD e (List.ofFn J) fun y => duhamel (picardSource (heatConn a) U) (s, y) := by
      funext x
      rw [iterCovD_zero]
      exact iterD_slice hD hs _ x
    rw [e1]
    exact hC m J hmk U μ hμ h s hs
  · obtain ⟨C, hC⟩ := zero_bound ha hdiv hS hp
    exact ⟨C, fun U hU hfin s hs => hC U ⟨hU, hfin⟩ s hs⟩

end Magnetic
