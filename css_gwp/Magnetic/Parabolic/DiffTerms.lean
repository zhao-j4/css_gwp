module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.HeatPropagator
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.MagneticJet
import css_gwp.Magnetic.Analysis.MagneticJet.Tools
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Heat.HeatBounds

/-!
# Fixed-time bounds for the terms of the difference equation

Weighted bounds, at a single heat time, for the products which occur in the commuted equation for
the difference of two solutions of the covariant heat equation.

## Main statements

* `exists_slice_L4`, `exists_slice_top`: `L⁴` and `L^∞` bounds for the covariant derivatives of
  a solution with `s^{1/8} (s^{1/2} 𝐃)^{(m)} U` bounded in `L²`.
* `exists_magField_diff`: the `L^∞` bound for the derivatives of the difference of the magnetic
  fields.
* `scaleNorm_one_rpow_le`, `scaleNorm_two_rpow_le`: norms of powers of `s` in `ds/s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Powers of `s` in `L^q_{ds/s}(0, S)` -/

private lemma lintegral_rpow_Ioo {S β : ℝ} (hS : 0 < S) (hβ : 0 < β) :
    ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (β - 1)) = ENNReal.ofReal (S ^ β / β) := by
  have hint : IntegrableOn (fun s : ℝ => s ^ (β - 1)) (Ioo 0 S) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := S) (r := β - 1) (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hS.le).1 h)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 S)] fun s : ℝ => s ^ (β - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => Real.rpow_nonneg hs.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hS.le, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

private lemma aemeasurable_rpowWeight (S β : ℝ) :
    AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ β)) (volume.restrict (Ioo 0 S)) :=
  (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ β)).aemeasurable

/-- `∫₀^S s^β ds/s = S^β / β`. -/
lemma scaleNorm_one_rpow_le {S β : ℝ} (hS : 0 < S) (hβ : 0 < β) :
    scaleNorm (Ioo 0 S) 1 (fun s => ENNReal.ofReal (s ^ β)) ≤ ENNReal.ofReal (S ^ β / β) := by
  rw [scaleNorm_one_eq (aemeasurable_rpowWeight S β), ← lintegral_rpow_Ioo hS hβ]
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_)
  have hs0 : (0 : ℝ) < s := hs.1
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hs0.ne', div_eq_mul_inv]

/-- `‖s^{1/8}‖_{L²_{ds/s}(0, S)} = 2 S^{1/8}`. -/
lemma scaleNorm_two_rpow_le {S : ℝ} (hS : 0 < S) :
    scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ))) ≤
      ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ)) := by
  rw [scaleNorm_two_eq (aemeasurable_rpowWeight S _)]
  have h : ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (1 / 8 : ℝ)) ^ 2 * ENNReal.ofReal s⁻¹ =
      ENNReal.ofReal (S ^ (1 / 4 : ℝ) / (1 / 4)) := by
    rw [← lintegral_rpow_Ioo hS (by norm_num : (0 : ℝ) < 1 / 4)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs.1
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_sub_one hs0.ne', div_eq_mul_inv, pow_two, ← Real.rpow_add hs0]
    norm_num [div_eq_mul_inv]
  have he : S ^ (1 / 4 : ℝ) / (1 / 4) = (2 * S ^ (1 / 8 : ℝ)) ^ (2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hS.le]
    norm_num
    ring
  rw [h, he, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.rpow_mul]
  norm_num

/-! ### Splitting powers of `s` -/

/-- Bounds with weights `s^p` and `s^q` give a bound of the product with weight `s^t`. -/
lemma weight_mul_le {s p q r t : ℝ} (hs : 0 < s) (h : t = p + q + r) {x y X Y : ℝ≥0∞}
    (hx : ENNReal.ofReal (s ^ p) * x ≤ X) (hy : ENNReal.ofReal (s ^ q) * y ≤ Y) :
    ENNReal.ofReal (s ^ t) * (x * y) ≤ X * Y * ENNReal.ofReal (s ^ r) := by
  rw [h, Real.rpow_add hs, Real.rpow_add hs, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  calc _ = (ENNReal.ofReal (s ^ p) * x) * (ENNReal.ofReal (s ^ q) * y) *
        ENNReal.ofReal (s ^ r) := by ring
    _ ≤ _ := by gcongr

/-- A bound with weight `s^p`, moved to the right side. -/
private lemma le_of_weight_le {s p : ℝ} (hs : 0 < s) {x X : ℝ≥0∞}
    (hx : ENNReal.ofReal (s ^ p) * x ≤ X) : x ≤ X * ENNReal.ofReal (s ^ (-p)) := by
  have h1 : ENNReal.ofReal (s ^ p) * ENNReal.ofReal (s ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  calc x = (ENNReal.ofReal (s ^ p) * x) * ENNReal.ofReal (s ^ (-p)) := by
        rw [mul_right_comm, h1, one_mul]
    _ ≤ _ := mul_le_mul' hx le_rfl

/-! ### Slices of a bounded solution -/

private lemma memLpLoc_sliceA {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hs : s ∈ Ioo 0 S) : MemLpLoc (sliceA A s) 2 := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hc := (contDiff_sliceA hA hs).continuous
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M
    (ae_restrict_of_forall_mem hK.measurableSet hM)

/-- The jet of a slice of `U`, and the bounds of its `L²` norms. -/
private lemma slice_jet {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S)) (hs : s ∈ Ioo 0 S)
    (N : ℕ) {K : ℝ≥0} (hK : ∀ m ≤ N, parNorm A (1 / 8) m 2 U s ≤ K) :
    IsCovJet (sliceA A s) N (fun y => U (s, y))
        (fun J x => iterCovD A ex J U (s, x)) ∧
      ∀ m ≤ N, jetNorm (fun J x => iterCovD A ex J U (s, x)) m 2 ≤
        K * ENNReal.ofReal (s ^ (-(1 / 8 + (m : ℝ) / 2))) := by
  have he : (fun J x => iterCovD A ex J U (s, x)) =
      fun J => iterCovD (sliceA A s) e J (fun y => U (s, y)) := by
    funext J x
    exact iterCovD_slice hA hU hs J x
  constructor
  · rw [he]
    exact isCovJet_of_contDiff (contDiff_sliceA hA hs) (contDiff_slice hU hs) N
  · exact fun m hm => le_of_weight_le hs.1 (hK m hm)

/-- `L⁴` bound of the covariant derivatives of order at most `n + 1`. -/
lemma exists_slice_L4 (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (U : HPlane → ℂ) (s : ℝ) (K : ℝ≥0), ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ U (slab S) →
    s ∈ Ioo 0 S → (∀ m ≤ n + 2, parNorm A (1 / 8) m 2 U s ≤ K) →
    ∀ J : List (Fin 2), J.length ≤ n + 1 →
      ENNReal.ofReal (s ^ (1 / 8 + (J.length : ℝ) / 2 + 1 / 4)) *
        eLpNorm (fun x => iterCovD A ex J U (s, x)) 4 volume ≤ C * K := by
  obtain ⟨C, hC⟩ := gn_covariant (p := 4) (by norm_num)
  refine ⟨C * 2, fun S A U s K hA hU hs hK J hJ => ?_⟩
  have hs0 : (0 : ℝ) < s := hs.1
  obtain ⟨hjet, hb⟩ := slice_jet hA hU hs (n + 2) hK
  set W : List (Fin 2) → Plane → ℂ := fun J x => iterCovD A ex J U (s, x) with hW
  set m := J.length with hm
  have hfin : ∀ l ≤ n + 2, jetNorm W l 2 < ⊤ := fun l hl =>
    (hb l hl).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hcons : ∀ k : Fin 2, HasWeakCovD univ (sliceA A s) (e k) (W J) (W (k :: J)) :=
    fun k => hjet.cons k J (by omega)
  have h0 : MemLp (W J) 2 := memLp_of_jetNorm two_ne_zero hm.symm (hfin m (by omega))
  have h1 : ∀ k : Fin 2, MemLp (W (k :: J)) 2 := fun k =>
    memLp_of_jetNorm two_ne_zero (by simp [hm]) (hfin (m + 1) (by omega))
  have h := hC (sliceA A s) (W J) (fun k => W (k :: J)) hcons h0 h1
  rw [show ENNReal.ofReal 4 = 4 by norm_num, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  set a : ℝ := s ^ (-(1 / 8 + (m : ℝ) / 2)) with ha
  set b : ℝ := s ^ (-(1 / 8 + ((m + 1 : ℕ) : ℝ) / 2)) with hbdef
  have h2 : eLpNorm (W J) 2 volume ≤ K * ENNReal.ofReal a :=
    (hm ▸ eLpNorm_le_jetNorm W J 2).trans (hb m (by omega))
  have h3 : ∑ k : Fin 2, eLpNorm (W (k :: J)) 2 volume ≤ 2 * (K * ENNReal.ofReal b) := by
    rw [Fin.sum_univ_two, two_mul]
    have hk : ∀ k : Fin 2, eLpNorm (W (k :: J)) 2 volume ≤ K * ENNReal.ofReal b := by
      intro k
      have := eLpNorm_le_jetNorm W (k :: J) 2
      rw [List.length_cons, ← hm] at this
      exact this.trans (hb (m + 1) (by omega))
    exact add_le_add (hk 0) (hk 1)
  have h4 : eLpNorm (W J) 4 volume ≤
      C * 2 * K * ENNReal.ofReal (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
    refine h.trans ?_
    refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 (by norm_num)))
      (ENNReal.rpow_le_rpow h3 (by norm_num))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hKK : (K : ℝ≥0∞) ^ (1 / 2 : ℝ) * (K : ℝ≥0∞) ^ (1 / 2 : ℝ) = K := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have h22 : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 := by
      conv_rhs => rw [← ENNReal.rpow_one 2]
      exact ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc _ = (C : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          ((K : ℝ≥0∞) ^ (1 / 2 : ℝ) * (K : ℝ≥0∞) ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal a ^ (1 / 2 : ℝ) * ENNReal.ofReal b ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := by rw [hKK]; gcongr
  have hab : s ^ (1 / 8 + (m : ℝ) / 2 + 1 / 4) * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) = 1 := by
    rw [ha, hbdef, ← Real.rpow_mul hs0.le, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0,
      ← Real.rpow_add hs0]
    convert Real.rpow_zero s using 2
    push_cast
    ring
  refine (mul_le_mul' le_rfl h4).trans (le_of_eq ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), hab, ENNReal.ofReal_one, mul_one,
    ENNReal.coe_mul, ENNReal.coe_ofNat]

/-- `L^∞` bound of the covariant derivatives of order `n`. -/
lemma exists_slice_top (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (U : HPlane → ℂ) (s : ℝ) (K : ℝ≥0), ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ U (slab S) →
    s ∈ Ioo 0 S → (∀ m ≤ n + 2, parNorm A (1 / 8) m 2 U s ≤ K) →
    ∀ J : List (Fin 2), J.length = n →
      ENNReal.ofReal (s ^ (1 / 8 + (n : ℝ) / 2 + 1 / 2)) *
        eLpNorm (fun x => iterCovD A ex J U (s, x)) ⊤ volume ≤ C * K := by
  obtain ⟨C, hC⟩ := magnetic_Lp_interpolation
  refine ⟨C, fun S A U s K hA hU hs hK J hJ => ?_⟩
  have hs0 : (0 : ℝ) < s := hs.1
  obtain ⟨hjet, hb⟩ := slice_jet hA hU hs (n + 2) hK
  set W : List (Fin 2) → Plane → ℂ := fun J x => iterCovD A ex J U (s, x) with hW
  have hfin : ∀ l, n ≤ l → l ≤ n + 2 → jetNorm W l 2 < ⊤ := fun l _ hl =>
    (hb l hl).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have h := hC (sliceA A s) (fun y => U (s, y)) W n ⊤ (memLpLoc_sliceA hA hs) hjet le_top hfin
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero, sub_zero] at h
  set a : ℝ := s ^ (-(1 / 8 + (n : ℝ) / 2)) with ha
  set b : ℝ := s ^ (-(1 / 8 + ((n + 2 : ℕ) : ℝ) / 2)) with hbdef
  have h4 : eLpNorm (W J) ⊤ volume ≤
      C * K * ENNReal.ofReal (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
    have h0 : eLpNorm (W J) ⊤ volume ≤ jetNorm W n ⊤ := hJ ▸ eLpNorm_le_jetNorm W J ⊤
    refine (h0.trans h).trans ?_
    refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hb n (by omega)) (by norm_num)))
      (ENNReal.rpow_le_rpow (hb (n + 2) le_rfl) (by norm_num))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hKK : (K : ℝ≥0∞) ^ (1 / 2 : ℝ) * (K : ℝ≥0∞) ^ (1 / 2 : ℝ) = K := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine le_of_eq ?_
    conv_rhs => rw [← hKK]
    ring
  have hab : s ^ (1 / 8 + (n : ℝ) / 2 + 1 / 2) * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) = 1 := by
    rw [ha, hbdef, ← Real.rpow_mul hs0.le, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0,
      ← Real.rpow_add hs0]
    convert Real.rpow_zero s using 2
    push_cast
    ring
  refine (mul_le_mul' le_rfl h4).trans (le_of_eq ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), hab, ENNReal.ofReal_one, mul_one]

/-! ### The difference of the magnetic fields -/

/-- `s^{(1+m)/2} ‖∂_a δF₁₂(s)‖_∞ ≤ C ‖F₀ - F₀'‖₂`. -/
lemma exists_magField_diff (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ F₀' : Plane → ℝ), IsYMHeatFlow S A → IsYMHeatFlow S A' → HasMagneticData S A F₀ →
    HasMagneticData S A' F₀' → MemLp F₀ 2 volume → MemLp F₀' 2 volume →
    ∀ a : List (Fin 2), a.length = m → ∀ s ∈ Ioo 0 S,
    ENNReal.ofReal (s ^ (1 / 2 + (m : ℝ) / 2)) *
        eLpNorm (fun x => ((iterD ex a (magField A) (s, x) -
          iterD ex a (magField A') (s, x) : ℝ) : ℂ)) ⊤ volume ≤
      C * eLpNorm (fun x => F₀ x - F₀' x) 2 volume := by
  obtain ⟨C, hC⟩ := heat_smoothing m
  refine ⟨C, fun S A A' F₀ F₀' hA hA' hF hF' h2 h2' a ha s hs => ?_⟩
  set f : Plane → ℂ := fun x => ((F₀ x - F₀' x : ℝ) : ℂ) with hf
  have hfm : MemLp f 2 volume := (h2.sub h2').ofReal
  have hfn : eLpNorm f 2 volume = eLpNorm (fun x => F₀ x - F₀' x) 2 volume :=
    eLpNorm_congr_norm_ae hfm.aestronglyMeasurable (h2.sub h2').aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real (F₀ x - F₀' x))
  have hΩ := isOpen_slab S
  have hM := contDiffOn_magField hΩ hA.smooth
  have hM' := contDiffOn_magField hΩ hA'.smooth
  set G : HPlane → ℝ := fun z => magField A z - magField A' z with hG
  have hGs : ContDiffOn ℝ ∞ G (slab S) := hM.sub hM'
  have hsub : ∀ b : List (Fin 2), EqOn (iterD ex b G)
      (fun z => iterD ex b (magField A) z - iterD ex b (magField A') z) (slab S) := by
    intro b
    induction b with
    | nil => exact fun _ _ => rfl
    | cons j b ih =>
      intro z hz
      have hz' := hΩ.mem_nhds hz
      have h1 := (((contDiffOn_iterD hΩ hM ex b).contDiffAt hz').differentiableAt (by simp))
      have h1' := (((contDiffOn_iterD hΩ hM' ex b).contDiffAt hz').differentiableAt (by simp))
      change fderiv ℝ (iterD ex b G) z (ex j) =
        fderiv ℝ (iterD ex b (magField A)) z (ex j) -
          fderiv ℝ (iterD ex b (magField A')) z (ex j)
      rw [(ih.eventuallyEq_of_mem hz').fderiv_eq, fderiv_fun_sub h1 h1', sub_apply]
  have hheat : (fun y => (G (s, y) : ℂ)) = heat s f := by
    funext y
    have e1 := magField_eq_heat hA hF h2 hs y
    have e2 := magField_eq_heat hA' hF' h2' hs y
    have e3 : heat s (F₀ - F₀') y = heat s F₀ y - heat s F₀' y :=
      Heat.heat_sub (Heat.heatAdm_of_memLp one_le_two h2)
        (Heat.heatAdm_of_memLp one_le_two h2') hs.1 y
    have e4 : heat s f y = ((heat s (F₀ - F₀') y : ℝ) : ℂ) := by
      simp only [heat]
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [hf]
    rw [e4, e3, ← e1, ← e2]
  have hkey : (fun x => ((iterD ex a (magField A) (s, x) -
      iterD ex a (magField A') (s, x) : ℝ) : ℂ)) = iterD e a (heat s f) := by
    funext x
    have hz : (s, x) ∈ slab S := mem_slab.2 hs
    rw [← hheat, ← iterD_slice (f := fun z => (G z : ℂ))
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hGs) hs a x,
      iterD_ofReal hΩ hGs ex a hz]
    exact congrArg _ (hsub a hz).symm
  rw [hkey, ← hfn]
  have h := hC ⊤ 2 f s one_le_two le_top hfm hs.1
  rw [show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp, ENNReal.inv_top, ENNReal.toReal_zero,
    sub_zero] at h
  refine le_trans (mul_le_mul' le_rfl ?_) h
  have hw := Finset.single_le_sum (s := Finset.univ) (a := a.get)
    (f := fun J : Fin a.length → Fin 2 => eLpNorm (iterD e (List.ofFn J) (heat s f)) ⊤ volume)
    (fun _ _ => zero_le) (Finset.mem_univ _)
  rw [List.ofFn_get] at hw
  subst ha
  exact hw

/-! ### Products in `L²` -/

private lemma holder_442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

private lemma eLpNorm_ofReal_slice {f : Plane → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm (fun x => (f x : ℂ)) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
    hf.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real (f x))

/-- `‖f g‖₂ ≤ ‖f‖₄ ‖g‖₄` for a real and a complex function. -/
lemma eLpNorm_real_mul_44 {f : Plane → ℝ} {g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => (f x : ℂ) * g x) 2 volume ≤ eLpNorm f 4 volume * eLpNorm g 4 volume := by
  have := holder_442
  rw [← eLpNorm_ofReal_slice hf 4]
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) (μ := volume)
    (f := g) (φ := fun x => (f x : ℂ))
    (Complex.continuous_ofReal.comp hf).aestronglyMeasurable hg.aestronglyMeasurable
  exact h

/-- `‖f g‖₂ ≤ ‖f‖₂ ‖g‖_∞` for a real and a complex function. -/
lemma eLpNorm_real_mul_2top {f : Plane → ℝ} {g : Plane → ℂ} (hf : Continuous f)
    (hg : Continuous g) :
    eLpNorm (fun x => (f x : ℂ) * g x) 2 volume ≤ eLpNorm f 2 volume * eLpNorm g ⊤ volume := by
  rw [← eLpNorm_ofReal_slice hf 2]
  have h : eLpNorm ((fun x => (f x : ℂ)) • g) 2 volume ≤
      eLpNorm (fun x => (f x : ℂ)) 2 volume * eLpNorm g ⊤ volume :=
    eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (φ := fun x => (f x : ℂ)) hg.aestronglyMeasurable
  exact h

/-- `‖f² g‖₂ ≤ ‖f‖₄² ‖g‖_∞`. -/
lemma eLpNorm_real_sq_mul {f : Plane → ℝ} {g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => ((f x ^ 2 : ℝ) : ℂ) * g x) 2 volume ≤
      eLpNorm f 4 volume * (eLpNorm f 4 volume * eLpNorm g ⊤ volume) := by
  have e : (fun x => ((f x ^ 2 : ℝ) : ℂ) * g x) = fun x => (f x : ℂ) * ((f x : ℂ) * g x) := by
    funext x
    push_cast
    ring
  have hfg : Continuous fun x => (f x : ℂ) * g x := (Complex.continuous_ofReal.comp hf).mul hg
  rw [e]
  refine (eLpNorm_real_mul_44 hf hfg).trans (mul_le_mul' le_rfl ?_)
  rw [← eLpNorm_ofReal_slice hf 4]
  have h : eLpNorm ((fun x => (f x : ℂ)) • g) 4 volume ≤
      eLpNorm (fun x => (f x : ℂ)) 4 volume * eLpNorm g ⊤ volume :=
    eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 4 (φ := fun x => (f x : ℂ)) hg.aestronglyMeasurable
  exact h

end Magnetic
