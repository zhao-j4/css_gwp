module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Parabolic.DiffTerms
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.DifferenceIdentities
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The right side of the commuted difference equation

Bounds at a single heat time, and in `ds/s`, for the terms which occur in the proof of the
difference estimate (paper: `lem:diff-smooth`).

## Main statements

* `diff_source_bound`: the `L²` norm of `(𝐃_s - 𝐃^ℓ 𝐃_ℓ)(𝐃_J U - 𝐃'_J U')`.
* `parNormDiff_succ_le`: `δ(s^{1/2}𝐃)^{(n+1)} U` in terms of the derivatives of `𝐃_J U - 𝐃'_J U'`.
* `mul_scaleNorm_one_le_of_small`: absorbing the factor `‖F₀‖₂` of the terms with the
  magnetic field.
* `data_ineq_ennreal`: the elementary inequalities for the data term.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The commutator terms with the magnetic field of `A` -/

/-- `s^{(1+m)/2}‖∂_a F₁₂(s)‖_∞ ≤ C ‖F₀‖₂` for every word `a` of length `m`. -/
lemma magField_word_bound (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (A : HPlane → HPlane →L[ℝ] ℝ) (F₀ : Plane → ℝ), IsYMHeatFlow S A → HasMagneticData S A F₀ →
    ∀ a : List (Fin 2), a.length = m → ∀ s ∈ Ioo 0 S,
    ENNReal.ofReal (s ^ (1 / 2 + (m : ℝ) / 2)) *
        eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume ≤
      C * eLpNorm F₀ 2 volume := by
  obtain ⟨C, hC⟩ := magField_smoothing m
  refine ⟨C, fun S A F₀ hA hF a ha s hs => ?_⟩
  have h := (le_supNorm (g := parNorm 0 (1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal) m ⊤
    (fun z => (magField A z : ℂ))) hs).trans (hC ⊤ S A F₀ le_top hA hF)
  refine le_trans ?_ h
  subst ha
  have hw := eLpNorm_iterCovD_le_parNorm 0 (1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal) ⊤
    (fun z => (magField A z : ℂ)) s a
  have he : (fun x : Plane => iterCovD 0 ex a (fun z => (magField A z : ℂ)) (s, x)) =
      fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) := by
    funext x
    rw [iterCovD_zero]
    exact iterD_ofReal (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) hA.smooth) ex a
      (mem_slab.2 hs : (s, x) ∈ slab S)
  rw [he] at hw
  simpa using hw

/-! ### The weight `s^{1/2}` -/

/-- The weights `s^β` are measurable on `(0, S)`. -/
lemma diff_aemeasurable_rpow (S β : ℝ) :
    AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ β)) (volume.restrict (Ioo 0 S)) :=
  (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ β)).aemeasurable

/-- `‖F₀‖₂ ‖s^{1/2} g‖_{L¹_{ds/s}(0, S)} ≤ ‖g‖_{L²_{ds/s}(0, S)}` if `‖F₀‖₂ ≤ S^{-1/2}`. -/
lemma mul_scaleNorm_one_le_of_small {S : ℝ} (hS : 0 < S) {M : ℝ≥0∞}
    (hM : M ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioo 0 S))) :
    M * scaleNorm (Ioo 0 S) 1 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * g s) ≤
      scaleNorm (Ioo 0 S) 2 g := by
  have hw : scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ))) ≤
      ENNReal.ofReal (S ^ (1 / 2 : ℝ)) := by
    rw [scaleNorm_two_eq (diff_aemeasurable_rpow S _)]
    have h : ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) ^ 2 * ENNReal.ofReal s⁻¹ =
        ENNReal.ofReal S := by
      have h1 : ∀ s ∈ Ioo (0 : ℝ) S,
          ENNReal.ofReal (s ^ (1 / 2 : ℝ)) ^ 2 * ENNReal.ofReal s⁻¹ = 1 := by
        intro s hs
        have hs0 : (0 : ℝ) < s := hs.1
        rw [← ENNReal.ofReal_pow (by positivity), ← Real.sqrt_eq_rpow, Real.sq_sqrt hs0.le,
          ← ENNReal.ofReal_mul hs0.le, mul_inv_cancel₀ hs0.ne', ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_Ioo h1]
      simp
    rw [h, ENNReal.ofReal_rpow_of_nonneg hS.le (by norm_num)]
  have h := (scaleNorm_one_mul_le (diff_aemeasurable_rpow S _) hg).trans (mul_le_mul' hw le_rfl)
  refine (mul_le_mul' hM h).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hS]
  norm_num

/-- A finite constant comes out of `‖·‖_{L^q_{ds/s}(I)}`. -/
lemma scaleNorm_const_mul_le_of_ne_top {I : Set ℝ} {q : ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict I)) :
    scaleNorm I q (fun s => c * g s) ≤ c * scaleNorm I q g := by
  have h := scaleNorm_const_mul_le (I := I) (q := q) c.toNNReal hg
  rwa [ENNReal.coe_toNNReal hc] at h

/-! ### The constants of the data -/

/-- The elementary inequalities between the last term of the estimate and the terms produced by
the difference equation. -/
private lemma data_ineq {q a b g g' c : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hg' : 0 ≤ g') (hc : 0 ≤ c) (hab : a ^ 2 ≤ b) (hgg : g' ≤ g) (hsm : q ^ 2 * g' ≤ 2) :
    a + c * q * g' ≤ (1 + c) * (a + q * b + q * g) ∧
      q * (g + (a + c * q * g') ^ 2) ≤ (3 + 4 * c ^ 2) * (a + q * b + q * g) := by
  have hqb : 0 ≤ q * b := mul_nonneg hq hb
  have hqg : 0 ≤ q * g := mul_nonneg hq hg
  have hqg' : q * g' ≤ q * g := mul_le_mul_of_nonneg_left hgg hq
  constructor
  · have h1 : c * q * g' ≤ c * (q * g) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hqg' hc
    nlinarith [mul_nonneg hc ha, mul_nonneg hc hqb]
  · have h1 : (a + c * q * g') ^ 2 ≤ 2 * a ^ 2 + 2 * (c * q * g') ^ 2 := by
      nlinarith [sq_nonneg (a - c * q * g')]
    have h2 : q * (c * q * g') ^ 2 ≤ 2 * c ^ 2 * (q * g) := by
      have e : q * (c * q * g') ^ 2 = c ^ 2 * (q * g') * (q ^ 2 * g') := by ring
      rw [e]
      calc c ^ 2 * (q * g') * (q ^ 2 * g') ≤ c ^ 2 * (q * g) * 2 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hqg' (sq_nonneg c)) hsm
              (mul_nonneg (sq_nonneg q) hg') (mul_nonneg (sq_nonneg c) hqg)
        _ = _ := by ring
    have h3 : q * a ^ 2 ≤ q * b := mul_le_mul_of_nonneg_left hab hq
    have h4 := mul_le_mul_of_nonneg_left h1 hq
    nlinarith [mul_nonneg (sq_nonneg c) hqg, mul_nonneg (sq_nonneg c) ha,
      mul_nonneg (sq_nonneg c) hqb]

/-- The same inequalities in `ℝ≥0∞`. -/
lemma data_ineq_ennreal {q α β G G' : ℝ≥0∞} (c : ℝ≥0) (hq : q ≠ ⊤) (hα : α ≠ ⊤)
    (hG : G ≠ ⊤) (hβ : β * α ≠ ⊤) (hαβ : α ≤ β) (hGG : G' ≤ G) (hsm : q ^ 2 * G' ≤ 2) :
    α + c * q * G' ≤ (1 + c) * (α + q * β * α + q * G) ∧
      q * (G + (α + c * q * G') ^ 2) ≤ (3 + 4 * c ^ 2) * (α + q * β * α + q * G) := by
  have hG' : G' ≠ ⊤ := ne_top_of_le_ne_top hG hGG
  have hαα : α ^ 2 ≤ β * α := by
    rw [sq]
    exact mul_le_mul' hαβ le_rfl
  lift q to ℝ≥0 using hq
  lift α to ℝ≥0 using hα with a
  lift G to ℝ≥0 using hG with g
  lift G' to ℝ≥0 using hG' with g'
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (b : ℝ≥0∞) = β * a := ⟨_, ENNReal.coe_toNNReal hβ⟩
  rw [mul_assoc (q : ℝ≥0∞) β, ← hb]
  rw [← hb] at hαα
  norm_cast at hαα hGG hsm ⊢
  have h := data_ineq (q := q) (a := a) (b := b) (g := g) (g' := g') (c := c) q.2 a.2 b.2 g.2
    g'.2 c.2 (by exact_mod_cast hαα) (by exact_mod_cast hGG) (by exact_mod_cast hsm)
  exact_mod_cast h

/-! ### The right side of the difference equation -/

private lemma continuous_slice_iterCovD {S s : ℝ} (hs : s ∈ Ioo 0 S)
    {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hU : ContDiffOn ℝ ∞ U (slab S)) (b : List (Fin 2)) :
    Continuous fun x : Plane => iterCovD A ex b U (s, x) :=
  continuous_slice_of_continuousOn_slab
    (contDiffOn_iterCovD (isOpen_slab S) hA hU ex b).continuousOn hs

private lemma continuous_slice_delta {S s : ℝ} (hs : s ∈ Ioo 0 S)
    {A A' : HPlane → HPlane →L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hA' : ContDiffOn ℝ ∞ A' (slab S)) (l : Fin 2) :
    Continuous fun x : Plane => A (s, x) (ex l) - A' (s, x) (ex l) :=
  continuous_slice_of_continuousOn_slab (f := fun z => A z (ex l) - A' z (ex l))
    ((hA.continuousOn.clm_apply continuousOn_const).sub
      (hA'.continuousOn.clm_apply continuousOn_const)) hs

private lemma continuous_slice_div {S s : ℝ} (hs : s ∈ Ioo 0 S)
    {A A' : HPlane → HPlane →L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hA' : ContDiffOn ℝ ∞ A' (slab S)) :
    Continuous fun x : Plane =>
      ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l) := by
  refine continuous_finsetSum _ fun l _ => continuous_slice_of_continuousOn_slab
    (f := fun z => fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) z (ex l)) ?_ hs
  have h : ContDiffOn ℝ ∞ (fun w => A w (ex l) - A' w (ex l)) (slab S) :=
    (hA.clm_apply contDiffOn_const).sub (hA'.clm_apply contDiffOn_const)
  exact ((h.continuousOn_fderiv_of_isOpen (isOpen_slab S) (by simp)).clm_apply
    continuousOn_const)

/-- The three terms of the difference equation which contain `δA`. -/
private lemma delta_terms_bound {S s : ℝ} (hs : s ∈ Ioo 0 S) {n : ℕ}
    {A A' : HPlane → HPlane →L[ℝ] ℝ} {U' : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hA' : ContDiffOn ℝ ∞ A' (slab S)) (hU' : ContDiffOn ℝ ∞ U' (slab S))
    {J : List (Fin 2)} {Θ G M4 Mt : ℝ≥0∞}
    (hΘ : ∀ l, eLpNorm (fun x => A (s, x) (ex l) - A' (s, x) (ex l)) 4 volume ≤ Θ)
    (hG : eLpNorm (fun x => ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l))
      2 volume ≤ G)
    (h4 : ∀ l, ENNReal.ofReal (s ^ (1 / 8 + ((n + 1 : ℕ) : ℝ) / 2 + 1 / 4)) *
      eLpNorm (fun x => iterCovD A' ex (l :: J) U' (s, x)) 4 volume ≤ M4)
    (ht : ENNReal.ofReal (s ^ (1 / 8 + (n : ℝ) / 2 + 1 / 2)) *
      eLpNorm (fun x => iterCovD A' ex J U' (s, x)) ⊤ volume ≤ Mt) :
    ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) *
        eLpNorm (fun x => -2 * Complex.I * (∑ l, ((A (s, x) (ex l) - A' (s, x) (ex l) : ℝ) : ℂ) *
              covD A' (ex l) (iterCovD A' ex J U') (s, x))
            - Complex.I *
              ((∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l) : ℝ) : ℂ) *
                iterCovD A' ex J U' (s, x)
            - ((∑ l, (A (s, x) (ex l) - A' (s, x) (ex l)) ^ 2 : ℝ) : ℂ) *
              iterCovD A' ex J U' (s, x)) 2 volume ≤
      ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (4 * Θ * M4) +
        ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (G * Mt + 2 * (Θ * (Θ * Mt))) := by
  have hs0 : (0 : ℝ) < s := hs.1
  set δ : Fin 2 → Plane → ℝ := fun l x => A (s, x) (ex l) - A' (s, x) (ex l) with hδdef
  set dv : Plane → ℝ := fun x =>
    ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l) with hdvdef
  set V : Plane → ℂ := fun x => iterCovD A' ex J U' (s, x) with hVdef
  set D : Fin 2 → Plane → ℂ := fun l x => iterCovD A' ex (l :: J) U' (s, x) with hDdef
  have hδ : ∀ l, Continuous (δ l) := fun l => continuous_slice_delta hs hA hA' l
  have hdv : Continuous dv := continuous_slice_div hs hA hA'
  have hV : Continuous V := continuous_slice_iterCovD hs hA' hU' J
  have hD : ∀ l, Continuous (D l) := fun l => continuous_slice_iterCovD hs hA' hU' (l :: J)
  set f1 : Plane → ℂ := ∑ l, fun x => (δ l x : ℂ) * D l x with hf1
  set f2 : Plane → ℂ := fun x => (dv x : ℂ) * V x with hf2
  set f3 : Plane → ℂ := ∑ l, fun x => ((δ l x ^ 2 : ℝ) : ℂ) * V x with hf3
  have hfun : (fun x => -2 * Complex.I * (∑ l, ((A (s, x) (ex l) - A' (s, x) (ex l) : ℝ) : ℂ) *
          covD A' (ex l) (iterCovD A' ex J U') (s, x))
        - Complex.I *
          ((∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l) : ℝ) : ℂ) *
            iterCovD A' ex J U' (s, x)
        - ((∑ l, (A (s, x) (ex l) - A' (s, x) (ex l)) ^ 2 : ℝ) : ℂ) *
          iterCovD A' ex J U' (s, x)) =
      (-2 * Complex.I) • f1 - Complex.I • f2 - f3 := by
    funext x
    simp only [hf1, hf2, hf3, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      hδdef, hdvdef, hVdef, hDdef, iterCovD]
    rw [Complex.ofReal_sum (f := fun l => (A (s, x) (ex l) - A' (s, x) (ex l)) ^ 2),
      Finset.sum_mul, mul_assoc Complex.I]
  have hw : ∀ t : ℝ, ENNReal.ofReal (s ^ t) * eLpNorm ((-2 * Complex.I) • f1 - Complex.I • f2 - f3)
      2 volume ≤ ENNReal.ofReal (s ^ t) *
        (2 * eLpNorm f1 2 volume + eLpNorm f2 2 volume + eLpNorm f3 2 volume) := by
    intro t
    refine mul_le_mul' le_rfl ?_
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul]
      refine mul_le_mul' (le_of_eq ?_) le_rfl
      rw [← ofReal_norm]
      simp
    · rw [eLpNorm_const_smul]
      refine le_of_eq ?_
      rw [← ofReal_norm]
      simp
  rw [hfun]
  refine (hw _).trans ?_
  have h0 : ∀ l, ENNReal.ofReal (s ^ (0 : ℝ)) * eLpNorm (δ l) 4 volume ≤ Θ := fun l => by
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact hΘ l
  have h1 : ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) * eLpNorm f1 2 volume ≤
      ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (2 * (Θ * M4)) := by
    refine (mul_le_mul' le_rfl (eLpNorm_sum_le one_le_two)).trans ?_
    rw [Fin.sum_univ_two, mul_add, two_mul (Θ * M4), mul_add]
    have h : ∀ l, ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) *
        eLpNorm (fun x => (δ l x : ℂ) * D l x) 2 volume ≤
          ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (Θ * M4) := by
      intro l
      refine (mul_le_mul' le_rfl (eLpNorm_real_mul_44 (hδ l) (hD l))).trans ?_
      rw [mul_comm (ENNReal.ofReal (s ^ (1 / 8 : ℝ)))]
      exact weight_mul_le hs0 (by push_cast; ring) (h0 l) (h4 l)
    exact add_le_add (h 0) (h 1)
  have h2 : ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) * eLpNorm f2 2 volume ≤
      ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (G * Mt) := by
    refine (mul_le_mul' le_rfl (eLpNorm_real_mul_2top hdv hV)).trans ?_
    rw [mul_comm (ENNReal.ofReal (s ^ (3 / 8 : ℝ)))]
    refine weight_mul_le (p := 0) hs0 (by ring) ?_ ht
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact hG
  have h3 : ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) * eLpNorm f3 2 volume ≤
      ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (2 * (Θ * (Θ * Mt))) := by
    refine (mul_le_mul' le_rfl (eLpNorm_sum_le one_le_two)).trans ?_
    rw [Fin.sum_univ_two, mul_add, two_mul (Θ * (Θ * Mt)), mul_add]
    have h : ∀ l, ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) *
        eLpNorm (fun x => ((δ l x ^ 2 : ℝ) : ℂ) * V x) 2 volume ≤
          ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (Θ * (Θ * Mt)) := by
      intro l
      refine (mul_le_mul' le_rfl (eLpNorm_real_sq_mul (hδ l) hV)).trans ?_
      rw [← mul_assoc (eLpNorm (δ l) 4 volume), ← mul_assoc Θ Θ,
        mul_comm (ENNReal.ofReal (s ^ (3 / 8 : ℝ)))]
      refine weight_mul_le (p := 0) hs0 (by ring) ?_ ht
      rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact mul_le_mul' (hΘ l) (hΘ l)
    exact add_le_add (h 0) (h 1)
  rw [mul_add, mul_add, mul_left_comm]
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl h1) h2) h3).trans (le_of_eq ?_)
  ring

/-- The terms `∂_a δF₁₂ · 𝐃'_b U'`. -/
private lemma magDiff_term_bound {S s : ℝ} (hs : s ∈ Ioo 0 S) {n : ℕ}
    {A A' : HPlane → HPlane →L[ℝ] ℝ} {U' : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hA' : ContDiffOn ℝ ∞ A' (slab S)) (hU' : ContDiffOn ℝ ∞ U' (slab S))
    {a b : List (Fin 2)} (hab : a.length + b.length = n) {M K : ℝ≥0∞}
    (hM : ENNReal.ofReal (s ^ (1 / 2 + (a.length : ℝ) / 2)) *
      eLpNorm (fun x => ((iterD ex a (magField A) (s, x) -
        iterD ex a (magField A') (s, x) : ℝ) : ℂ)) ⊤ volume ≤ M)
    (hK : parNorm A' (1 / 8) b.length 2 U' s ≤ K) :
    ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) *
        eLpNorm (fun x => ((iterD ex a (magField A) (s, x) -
          iterD ex a (magField A') (s, x) : ℝ) : ℂ) * iterCovD A' ex b U' (s, x)) 2 volume ≤
      ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (M * K) := by
  have hs0 : (0 : ℝ) < s := hs.1
  have hFc : ∀ B : HPlane → HPlane →L[ℝ] ℝ, ContDiffOn ℝ ∞ B (slab S) →
      Continuous fun x : Plane => iterD ex a (magField B) (s, x) := fun B hB =>
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) hB)
        ex a).continuousOn hs
  have hf : Continuous fun x : Plane =>
      iterD ex a (magField A) (s, x) - iterD ex a (magField A') (s, x) :=
    (hFc A hA).sub (hFc A' hA')
  have hg := continuous_slice_iterCovD hs hA' hU' b
  have h : eLpNorm (fun x => ((iterD ex a (magField A) (s, x) -
        iterD ex a (magField A') (s, x) : ℝ) : ℂ) * iterCovD A' ex b U' (s, x)) 2 volume ≤
      eLpNorm (fun x => ((iterD ex a (magField A) (s, x) -
        iterD ex a (magField A') (s, x) : ℝ) : ℂ)) ⊤ volume *
        eLpNorm (fun x => iterCovD A' ex b U' (s, x)) 2 volume :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2
      (φ := fun x => ((iterD ex a (magField A) (s, x) -
        iterD ex a (magField A') (s, x) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [mul_comm (ENNReal.ofReal (s ^ (3 / 8 : ℝ)))]
  refine weight_mul_le (q := 1 / 8 + (b.length : ℝ) / 2) hs0 ?_ hM
    ((eLpNorm_iterCovD_le_parNorm A' (1 / 8) 2 U' s b).trans hK)
  have : (a.length : ℝ) + b.length = n := by exact_mod_cast hab
  linarith

/-- The terms `∂_a F₁₂ · δ𝐃_b U`. -/
private lemma magField_term_bound {S s : ℝ} (hs : s ∈ Ioo 0 S) {n : ℕ}
    {A A' : HPlane → HPlane →L[ℝ] ℝ} {U U' : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab S))
    {a b : List (Fin 2)} (hab : a.length + b.length = n)
    {M : ℝ≥0∞}
    (hM : ENNReal.ofReal (s ^ (1 / 2 + (a.length : ℝ) / 2)) *
      eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume ≤ M) :
    ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) *
        eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) *
          (iterCovD A ex b U (s, x) - iterCovD A' ex b U' (s, x))) 2 volume ≤
      M * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * parNormDiff A A' 0 b.length 2 U U' s) := by
  have hs0 : (0 : ℝ) < s := hs.1
  have hF : Continuous fun x : Plane => iterD ex a (magField A) (s, x) :=
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab S) (contDiffOn_magField (isOpen_slab S) hA)
        ex a).continuousOn hs
  have h : eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ) *
        (iterCovD A ex b U (s, x) - iterCovD A' ex b U' (s, x))) 2 volume ≤
      eLpNorm (fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume *
        eLpNorm (fun x => iterCovD A ex b U (s, x) - iterCovD A' ex b U' (s, x)) 2 volume :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2
      (φ := fun x => ((iterD ex a (magField A) (s, x) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hF).aestronglyMeasurable
  have hb : ENNReal.ofReal (s ^ ((b.length : ℝ) / 2)) *
      eLpNorm (fun x => iterCovD A ex b U (s, x) - iterCovD A' ex b U' (s, x)) 2 volume ≤
        parNormDiff A A' 0 b.length 2 U U' s := by
    have h := Finset.single_le_sum (s := Finset.univ) (a := b.get)
      (f := fun J : Fin b.length → Fin 2 => eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) U (s, x) - iterCovD A' ex (List.ofFn J) U' (s, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ _)
    rw [List.ofFn_get] at h
    rw [parNormDiff, zero_add]
    exact mul_le_mul' le_rfl h
  refine (mul_le_mul' le_rfl h).trans ?_
  have h2 := weight_mul_le (t := (n : ℝ) / 2 + 1) (r := 1 / 2) hs0
    (by
      have : (a.length : ℝ) + b.length = n := by exact_mod_cast hab
      linarith) hM hb
  refine h2.trans (le_of_eq ?_)
  ring

/-- The `L²` norm of the right side of the commuted difference equation. -/
lemma diff_source_bound {S s : ℝ} (hs : s ∈ Ioo 0 S) {n : ℕ}
    {A A' : HPlane → HPlane →L[ℝ] ℝ} {U U' N N' : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S))
    (hU' : ContDiffOn ℝ ∞ U' (slab S))
    (J : List (Fin 2)) (hJ : J.length = n) (c : List (Fin 2) → List (Fin 2) → ℂ)
    (hc : ∀ a b, c a b ≠ 0 → a.length + b.length = J.length ∧ b ≠ [])
    (heq : ∀ x : Plane,
      parOp A (fun w => iterCovD A ex J U w - iterCovD A' ex J U' w) (s, x) =
        (-2 * Complex.I * ∑ l, ((A (s, x) (ex l) - A' (s, x) (ex l) : ℝ) : ℂ) *
              covD A' (ex l) (iterCovD A' ex J U') (s, x)
            - Complex.I *
              ((∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l) : ℝ) : ℂ) *
              iterCovD A' ex J U' (s, x)
            - ((∑ l, (A (s, x) (ex l) - A' (s, x) (ex l)) ^ 2 : ℝ) : ℂ) *
              iterCovD A' ex J U' (s, x))
        + (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
            ((iterD ex ab.1 (magField A) (s, x) - iterD ex ab.1 (magField A') (s, x) : ℝ) : ℂ) *
              iterCovD A' ex ab.2 U' (s, x))
        + (∑ᶠ ab : List (Fin 2) × List (Fin 2), c ab.1 ab.2 *
            ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) *
              (iterCovD A ex ab.2 U (s, x) - iterCovD A' ex ab.2 U' (s, x)))
        + (iterCovD A ex J N (s, x) - iterCovD A' ex J N' (s, x)))
    (T : Finset (List (Fin 2) × List (Fin 2)))
    (hT : ∀ a b : List (Fin 2), a.length + b.length = n → (a, b) ∈ T)
    {Θ G M4 Mt K : ℝ≥0∞} (Md Mf : List (Fin 2) × List (Fin 2) → ℝ≥0∞)
    (hΘ : ∀ l, eLpNorm (fun x => A (s, x) (ex l) - A' (s, x) (ex l)) 4 volume ≤ Θ)
    (hG : eLpNorm (fun x => ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l))
      2 volume ≤ G)
    (h4 : ∀ l, ENNReal.ofReal (s ^ (1 / 8 + ((n + 1 : ℕ) : ℝ) / 2 + 1 / 4)) *
      eLpNorm (fun x => iterCovD A' ex (l :: J) U' (s, x)) 4 volume ≤ M4)
    (ht : ENNReal.ofReal (s ^ (1 / 8 + (n : ℝ) / 2 + 1 / 2)) *
      eLpNorm (fun x => iterCovD A' ex J U' (s, x)) ⊤ volume ≤ Mt)
    (hMd : ∀ ab : List (Fin 2) × List (Fin 2), ab.1.length + ab.2.length = n →
      ENNReal.ofReal (s ^ (1 / 2 + (ab.1.length : ℝ) / 2)) *
        eLpNorm (fun x => ((iterD ex ab.1 (magField A) (s, x) -
          iterD ex ab.1 (magField A') (s, x) : ℝ) : ℂ)) ⊤ volume ≤ Md ab)
    (hMf : ∀ ab : List (Fin 2) × List (Fin 2), ab.1.length + ab.2.length = n →
      ENNReal.ofReal (s ^ (1 / 2 + (ab.1.length : ℝ) / 2)) *
        eLpNorm (fun x => ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ)) ⊤ volume ≤ Mf ab)
    (hK : ∀ m ≤ n, parNorm A' (1 / 8) m 2 U' s ≤ K) :
    ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) *
        eLpNorm (fun x =>
          parOp A (fun w => iterCovD A ex J U w - iterCovD A' ex J U' w) (s, x)) 2 volume ≤
      ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (4 * Θ * M4) +
        ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (G * Mt + 2 * (Θ * (Θ * Mt)) +
          ∑ ab ∈ T, ‖c ab.1 ab.2‖ₑ * (Md ab * K)) +
        (∑ ab ∈ T, if c ab.1 ab.2 = 0 then 0 else ‖c ab.1 ab.2‖ₑ *
          (Mf ab * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
            parNormDiff A A' 0 ab.2.length 2 U U' s))) +
        parNormDiff A A' 1 n 2 N N' s := by
  set X : Plane → ℂ := fun x =>
    -2 * Complex.I * (∑ l, ((A (s, x) (ex l) - A' (s, x) (ex l) : ℝ) : ℂ) *
              covD A' (ex l) (iterCovD A' ex J U') (s, x))
            - Complex.I *
              ((∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l) : ℝ) : ℂ) *
              iterCovD A' ex J U' (s, x)
            - ((∑ l, (A (s, x) (ex l) - A' (s, x) (ex l)) ^ 2 : ℝ) : ℂ) *
              iterCovD A' ex J U' (s, x) with hX
  set Y : List (Fin 2) × List (Fin 2) → Plane → ℂ := fun ab x => c ab.1 ab.2 *
    (((iterD ex ab.1 (magField A) (s, x) - iterD ex ab.1 (magField A') (s, x) : ℝ) : ℂ) *
      iterCovD A' ex ab.2 U' (s, x)) with hY
  set Z : List (Fin 2) × List (Fin 2) → Plane → ℂ := fun ab x => c ab.1 ab.2 *
    (((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) *
      (iterCovD A ex ab.2 U (s, x) - iterCovD A' ex ab.2 U' (s, x))) with hZ
  set W : Plane → ℂ := fun x => iterCovD A ex J N (s, x) - iterCovD A' ex J N' (s, x) with hW
  have hsupp : ∀ a b, c a b ≠ 0 → (a, b) ∈ T := fun a b h =>
    hT a b ((hc a b h).1.trans hJ)
  have hsum : (fun x : Plane =>
      parOp A (fun w => iterCovD A ex J U w - iterCovD A' ex J U' w) (s, x)) =
      X + (∑ ab ∈ T, Y ab) + (∑ ab ∈ T, Z ab) + W := by
    funext x
    rw [heq x]
    simp only [Pi.add_apply, Finset.sum_apply, hX, hW]
    congr 1
    congr 1
    congr 1
    · rw [finsum_eq_sum_of_support_subset]
      · exact Finset.sum_congr rfl fun ab _ => by rw [hY, mul_assoc]
      · intro ab hab
        exact hsupp ab.1 ab.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hab))
    · rw [finsum_eq_sum_of_support_subset]
      · exact Finset.sum_congr rfl fun ab _ => by rw [hZ, mul_assoc]
      · intro ab hab
        exact hsupp ab.1 ab.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hab))
  have htri : eLpNorm (fun x =>
      parOp A (fun w => iterCovD A ex J U w - iterCovD A' ex J U' w) (s, x)) 2 volume ≤
      eLpNorm X 2 volume + (∑ ab ∈ T, eLpNorm (Y ab) 2 volume) +
        (∑ ab ∈ T, eLpNorm (Z ab) 2 volume) + eLpNorm W 2 volume := by
    rw [hsum]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ (eLpNorm_sum_le one_le_two))
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (eLpNorm_sum_le one_le_two))
  have hXb : ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) * eLpNorm X 2 volume ≤
      ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (4 * Θ * M4) +
        ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (G * Mt + 2 * (Θ * (Θ * Mt))) :=
    delta_terms_bound hs hA hA' hU' hΘ hG h4 ht
  have hYb : ∀ ab ∈ T, ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) * eLpNorm (Y ab) 2 volume ≤
      ENNReal.ofReal (s ^ (3 / 8 : ℝ)) * (‖c ab.1 ab.2‖ₑ * (Md ab * K)) := by
    intro ab _
    by_cases h0 : c ab.1 ab.2 = 0
    · have : Y ab = 0 := by
        funext x
        simp [hY, h0]
      simp [this]
    have hlen : ab.1.length + ab.2.length = n := (hc _ _ h0).1.trans hJ
    have hn : eLpNorm (Y ab) 2 volume = ‖c ab.1 ab.2‖ₑ * eLpNorm (fun x =>
        ((iterD ex ab.1 (magField A) (s, x) - iterD ex ab.1 (magField A') (s, x) : ℝ) : ℂ) *
          iterCovD A' ex ab.2 U' (s, x)) 2 volume :=
      eLpNorm_const_smul (c ab.1 ab.2) (fun x : Plane =>
        ((iterD ex ab.1 (magField A) (s, x) - iterD ex ab.1 (magField A') (s, x) : ℝ) : ℂ) *
          iterCovD A' ex ab.2 U' (s, x)) 2 volume
    rw [hn, mul_left_comm, mul_left_comm (ENNReal.ofReal (s ^ (3 / 8 : ℝ)))]
    exact mul_le_mul' le_rfl (magDiff_term_bound hs hA hA' hU' hlen (hMd ab hlen)
      (hK _ (by omega)))
  have hZb : ∀ ab ∈ T, ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) * eLpNorm (Z ab) 2 volume ≤
      if c ab.1 ab.2 = 0 then 0 else ‖c ab.1 ab.2‖ₑ *
          (Mf ab * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
            parNormDiff A A' 0 ab.2.length 2 U U' s)) := by
    intro ab _
    split_ifs with h0
    · have : Z ab = 0 := by
        funext x
        simp [hZ, h0]
      simp [this]
    have hlen : ab.1.length + ab.2.length = n := (hc _ _ h0).1.trans hJ
    have hn : eLpNorm (Z ab) 2 volume = ‖c ab.1 ab.2‖ₑ * eLpNorm (fun x =>
        ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) *
          (iterCovD A ex ab.2 U (s, x) - iterCovD A' ex ab.2 U' (s, x))) 2 volume :=
      eLpNorm_const_smul (c ab.1 ab.2) (fun x : Plane =>
        ((iterD ex ab.1 (magField A) (s, x) : ℝ) : ℂ) *
          (iterCovD A ex ab.2 U (s, x) - iterCovD A' ex ab.2 U' (s, x))) 2 volume
    rw [hn, mul_left_comm]
    exact mul_le_mul' le_rfl (magField_term_bound hs hA hlen (hMf ab hlen))
  have hWb : ENNReal.ofReal (s ^ ((n : ℝ) / 2 + 1)) * eLpNorm W 2 volume ≤
      parNormDiff A A' 1 n 2 N N' s := by
    have h := Finset.single_le_sum (s := Finset.univ) (a := J.get)
      (f := fun K : Fin J.length → Fin 2 => eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn K) N (s, x) - iterCovD A' ex (List.ofFn K) N' (s, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ _)
    rw [List.ofFn_get] at h
    subst hJ
    rw [parNormDiff, add_comm (1 : ℝ)]
    exact mul_le_mul' le_rfl h
  refine (mul_le_mul' le_rfl htri).trans ?_
  rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
    mul_add (ENNReal.ofReal (s ^ (3 / 8 : ℝ))) (G * Mt + 2 * (Θ * (Θ * Mt))),
    Finset.mul_sum, ← add_assoc (ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (4 * Θ * M4))]
  exact add_le_add (add_le_add (add_le_add hXb (Finset.sum_le_sum hYb))
    (Finset.sum_le_sum hZb)) hWb

/-! ### The norms of order `n + 1` -/

/-- `δ(s^{1/2}𝐃)^{(n+1)} U` in terms of `(s^{1/2}𝐃)(𝐃_J U - 𝐃'_J U')` and `δA · 𝐃'_J U'`. -/
lemma parNormDiff_succ_le {S s : ℝ} (hs : s ∈ Ioo 0 S) (n : ℕ)
    {A A' : HPlane → HPlane →L[ℝ] ℝ} {U U' : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S))
    (hU : ContDiffOn ℝ ∞ U (slab S)) (hU' : ContDiffOn ℝ ∞ U' (slab S)) {Θ M4 : ℝ≥0∞}
    (hΘ : ∀ l, eLpNorm (fun x => A (s, x) (ex l) - A' (s, x) (ex l)) 4 volume ≤ Θ)
    (h4 : ∀ J : Fin n → Fin 2,
      ENNReal.ofReal (s ^ (1 / 8 + (n : ℝ) / 2 + 1 / 4)) *
        eLpNorm (fun x => iterCovD A' ex (List.ofFn J) U' (s, x)) 4 volume ≤ M4) :
    parNormDiff A A' 0 (n + 1) 2 U U' s ≤
      ∑ J : Fin n → Fin 2, (parNorm A (n / 2) 1 2 (fun w =>
          iterCovD A ex (List.ofFn J) U w - iterCovD A' ex (List.ofFn J) U' w) s +
        ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (2 * (Θ * M4))) := by
  have hs0 : (0 : ℝ) < s := hs.1
  have hre : ∑ K : Fin (n + 1) → Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn K) U (s, x) - iterCovD A' ex (List.ofFn K) U' (s, x)) 2 volume =
      ∑ J : Fin n → Fin 2, ∑ l : Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex (l :: List.ofFn J) U (s, x) -
          iterCovD A' ex (l :: List.ofFn J) U' (s, x)) 2 volume := by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun l _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]
  rw [parNormDiff, hre, zero_add, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  set V : HPlane → ℂ := fun w =>
    iterCovD A ex (List.ofFn J) U w - iterCovD A' ex (List.ofFn J) U' w with hVdef
  have hVs : ContDiffOn ℝ ∞ V (slab S) :=
    (contDiffOn_iterCovD (isOpen_slab S) hA hU ex _).sub
      (contDiffOn_iterCovD (isOpen_slab S) hA' hU' ex _)
  have hpar : parNorm A (n / 2) 1 2 V s = ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) / 2)) *
      ∑ l : Fin 2, eLpNorm (fun x => covD A (ex l) V (s, x)) 2 volume := by
    rw [parNorm, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    congr 2
    push_cast
    ring_nf
  have hl : ∀ l : Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex (l :: List.ofFn J) U (s, x) -
          iterCovD A' ex (l :: List.ofFn J) U' (s, x)) 2 volume ≤
      eLpNorm (fun x => covD A (ex l) V (s, x)) 2 volume +
        eLpNorm (fun x => A (s, x) (ex l) - A' (s, x) (ex l)) 4 volume *
          eLpNorm (fun x => iterCovD A' ex (List.ofFn J) U' (s, x)) 4 volume := by
    intro l
    have hδ := continuous_slice_delta hs hA hA' l
    have hD' := continuous_slice_iterCovD hs hA' hU' (List.ofFn J)
    have he : (fun x : Plane => iterCovD A ex (l :: List.ofFn J) U (s, x) -
          iterCovD A' ex (l :: List.ofFn J) U' (s, x)) =
        (fun x => covD A (ex l) V (s, x)) - Complex.I • fun x =>
          ((A (s, x) (ex l) - A' (s, x) (ex l) : ℝ) : ℂ) *
            iterCovD A' ex (List.ofFn J) U' (s, x) := by
      funext x
      have hz : slab S ∈ 𝓝 ((s, x) : HPlane) := (isOpen_slab S).mem_nhds (mem_slab.2 hs)
      have h1 := ((contDiffOn_iterCovD (isOpen_slab S) hA hU ex
        (List.ofFn J)).contDiffAt hz).differentiableAt (by simp)
      have h2 := ((contDiffOn_iterCovD (isOpen_slab S) hA' hU' ex
        (List.ofFn J)).contDiffAt hz).differentiableAt (by simp)
      have h := diff_covD_commutator (A := A) (A' := A') h1 h2 (ex l)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, iterCovD, hVdef]
      linear_combination h
    rw [he]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl ?_)
    rw [eLpNorm_const_smul, show ‖Complex.I‖ₑ = 1 by
      rw [← ofReal_norm]; simp, one_mul]
    exact eLpNorm_real_mul_44 hδ hD'
  have hex : ∀ l : Fin 2, ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) / 2)) *
      (eLpNorm (fun x => A (s, x) (ex l) - A' (s, x) (ex l)) 4 volume *
        eLpNorm (fun x => iterCovD A' ex (List.ofFn J) U' (s, x)) 4 volume) ≤
      ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * (Θ * M4) := by
    intro l
    rw [mul_comm (ENNReal.ofReal (s ^ (1 / 8 : ℝ)))]
    refine weight_mul_le (p := 0) hs0 (by push_cast; ring) ?_ (h4 J)
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact hΘ l
  rw [hpar]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ => hl l)).trans ?_
  rw [Finset.sum_add_distrib, mul_add]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun l _ => hex l).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two]
  ring

end Magnetic
