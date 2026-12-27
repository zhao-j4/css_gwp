module

public import css_gwp.Caloric.FrequencyEnvelope.Basic
public import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.SmoothExt
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The heat-time derivative of the components `s^{1/2} 𝐃_J φ(s)`

`L²_{ds/s}` bounds for `s^{1/2} 𝐃_J φ` and `s ∂_s (s^{1/2} 𝐃_J φ)`, `|J| = 2`, and the pointwise
bounds for differences used in the stability of the frequency envelope.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace FreqEnv

variable {S T s : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}

/-- `s^{1/2} ‖F̄‖₂ ≤ (s/S)^{1/2}` for an `𝔈`-caloric extension. -/
theorem weight_F_le {lam : ℝ} (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) (hs : 0 < s) :
    ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm X.F 2 volume ≤
      ENNReal.ofReal ((s / S) ^ (1 / 2 : ℝ)) := by
  obtain ⟨hS, _, hF, _, _⟩ := h.basic hlam
  refine (mul_le_mul' le_rfl hF).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), Real.rpow_neg hS.le, ← div_eq_mul_inv,
    Real.div_rpow hs.le hS.le]

private theorem rpow_three_halves_le_parNormDiff (h4 : List (Fin 2)) (hK : h4.length = 4) :
    ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
        eLpNorm (fun x : Plane => iterCovD A ex h4 φ (s, x) - iterCovD A' ex h4 φ' (s, x))
          2 volume ≤
      parNormDiff A A' (-(1 / 2)) 4 2 φ φ' s := by
  have h := word_diff_le_parNormDiff (A := A) (A' := A') (φ := φ) (φ' := φ') h4 hK s
  have he : (-(1 / 2) + ((4 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) := by norm_num
  rwa [he] at h

private theorem rpow_three_halves_le_parNorm (h4 : List (Fin 2)) (hK : h4.length = 4) :
    ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
        eLpNorm (fun x : Plane => iterCovD A ex h4 φ (s, x)) 2 volume ≤
      parNorm A (-(1 / 2)) 4 2 φ s := by
  have h := word_le_parNorm (A := A) (φ := φ) h4 hK s
  have he : (-(1 / 2) + ((4 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) := by norm_num
  rwa [he] at h

/-- `s^{3/2} ‖∂_s 𝐃_a 𝐃_b φ(s)‖` in terms of norms of `φ`. -/
theorem sds_word_le (h : IsCaloricFlow T X A φ) (hs : s ∈ Ioo 0 T) (a b : Fin 2) (Q : ℝ≥0∞)
    (hQ : ∑ l, eLpNorm (fun x : Plane => covD A (ex l) φ (s, x)) 2 volume ≤ Q) :
    ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
        eLpNorm (fun x : Plane => fderiv ℝ (iterCovD A ex [a, b] φ) (s, x) es) 2 volume ≤
      2 * parNorm A (-(1 / 2)) 4 2 φ s +
        (8 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm X.F 2 volume) *
            parNorm A (-(1 / 2)) 2 2 φ s +
          4 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm X.F 2 volume) * Q) := by
  have hF : MemLp X.F 2 volume := (X.memLp_da 0 1).sub (X.memLp_da 1 0)
  set P := ∑ J : Fin 2 → Fin 2,
    eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (s, x)) 2 volume with hP
  have hPn : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * P = parNorm A (-(1 / 2)) 2 2 φ s := by
    have he : (-(1 / 2) + ((2 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
    rw [parNorm, he]
  have hw : ∀ c d : Fin 2,
      eLpNorm (fun x : Plane => iterCovD A ex [c, d] φ (s, x)) 2 volume ≤ P := by
    intro c d
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
      eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (s, x)) 2 volume)
      (a := ![c, d]) (fun _ _ => zero_le) (Finset.mem_univ ![c, d]))
    simp [List.ofFn_succ]
  have heq : (fun x : Plane => fderiv ℝ (iterCovD A ex [a, b] φ) (s, x) es) =
      (∑ l, fun x : Plane => iterCovD A ex [l, l, a, b] φ (s, x)) +
        fun x => -2 * Complex.I * ∑ i, (srcC s X.F a b i x : ℂ) * srcU A φ s a b i x := by
    funext x
    rw [Pi.add_apply, Finset.sum_apply]
    exact fderiv_es_word h hs x a b
  rw [heq]
  refine (mul_le_mul' le_rfl (eLpNorm_add_le one_le_two)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' le_rfl (eLpNorm_sum_le one_le_two)).trans ?_
    rw [Finset.mul_sum, Fin.sum_univ_two, two_mul]
    exact add_le_add (rpow_three_halves_le_parNorm _ rfl) (rpow_three_halves_le_parNorm _ rfl)
  · rw [← hPn]
    exact srcNorm_le hF hs.1 a b (srcU A φ s a b) P Q (fun l => hw l b) (fun l => hw a l) hQ

/-- The difference version of `sds_word_le`. -/
theorem sds_word_sub_le (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ')
    (hs : s ∈ Ioo 0 T) (a b : Fin 2) (Q' : ℝ≥0∞)
    (hQ' : ∑ l, eLpNorm (fun x : Plane => covD A' (ex l) φ' (s, x)) 2 volume ≤ Q') :
    ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
        eLpNorm (fun x : Plane => fderiv ℝ (fun z => iterCovD A ex [a, b] φ z -
          iterCovD A' ex [a, b] φ' z) (s, x) es) 2 volume ≤
      2 * parNormDiff A A' (-(1 / 2)) 4 2 φ φ' s +
        (8 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm X.F 2 volume) *
            parNormDiff A A' (-(1 / 2)) 2 2 φ φ' s +
          4 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm X.F 2 volume) *
            jetDiff A A' 1 2 φ φ' s) +
        (8 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (X.F - X'.F) 2 volume) *
            parNorm A' (-(1 / 2)) 2 2 φ' s +
          4 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (X.F - X'.F) 2 volume) * Q') := by
  have hF : MemLp X.F 2 volume := (X.memLp_da 0 1).sub (X.memLp_da 1 0)
  have hF' : MemLp X'.F 2 volume := (X'.memLp_da 0 1).sub (X'.memLp_da 1 0)
  set P := ∑ J : Fin 2 → Fin 2, eLpNorm (fun x : Plane =>
    iterCovD A ex (List.ofFn J) φ (s, x) - iterCovD A' ex (List.ofFn J) φ' (s, x))
      2 volume with hP
  set P' := ∑ J : Fin 2 → Fin 2,
    eLpNorm (fun x : Plane => iterCovD A' ex (List.ofFn J) φ' (s, x)) 2 volume with hP'
  have he : (-(1 / 2) + ((2 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
  have hPn : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * P = parNormDiff A A' (-(1 / 2)) 2 2 φ φ' s := by
    rw [parNormDiff, he]
  have hPn' : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * P' = parNorm A' (-(1 / 2)) 2 2 φ' s := by
    rw [parNorm, he]
  have hw : ∀ c d : Fin 2, eLpNorm (fun x : Plane =>
      iterCovD A ex [c, d] φ (s, x) - iterCovD A' ex [c, d] φ' (s, x)) 2 volume ≤ P := by
    intro c d
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
      eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (s, x) -
        iterCovD A' ex (List.ofFn J) φ' (s, x)) 2 volume)
      (a := ![c, d]) (fun _ _ => zero_le) (Finset.mem_univ ![c, d]))
    simp [List.ofFn_succ]
  have hw' : ∀ c d : Fin 2,
      eLpNorm (fun x : Plane => iterCovD A' ex [c, d] φ' (s, x)) 2 volume ≤ P' := by
    intro c d
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
      eLpNorm (fun x : Plane => iterCovD A' ex (List.ofFn J) φ' (s, x)) 2 volume)
      (a := ![c, d]) (fun _ _ => zero_le) (Finset.mem_univ ![c, d]))
    simp [List.ofFn_succ]
  have hd : ∀ {Y : FEConfig} {B : HConn} {ψ : HPlane → ℂ}, IsCaloricFlow T Y B ψ →
      ∀ x : Plane, DifferentiableAt ℝ (iterCovD B ex [a, b] ψ) (s, x) := fun hf x =>
    ((contDiffOn_word hf _).contDiffAt
      ((isOpen_slab T).mem_nhds (mem_slab.2 hs))).differentiableAt (by simp)
  have heq : (fun x : Plane => fderiv ℝ (fun z => iterCovD A ex [a, b] φ z -
        iterCovD A' ex [a, b] φ' z) (s, x) es) =
      (∑ l, fun x : Plane => iterCovD A ex [l, l, a, b] φ (s, x) -
          iterCovD A' ex [l, l, a, b] φ' (s, x)) +
        ((fun x => -2 * Complex.I * ∑ i, (srcC s X.F a b i x : ℂ) *
            (srcU A φ s a b i x - srcU A' φ' s a b i x)) +
          fun x => -2 * Complex.I * ∑ i, (srcC s (X.F - X'.F) a b i x : ℂ) *
            srcU A' φ' s a b i x) := by
    funext x
    rw [fderiv_fun_sub (hd h x) (hd h' x), _root_.sub_apply, fderiv_es_word h hs x a b,
      fderiv_es_word h' hs x a b]
    simp only [Pi.add_apply, Finset.sum_apply, srcC_sub hF hF' hs.1, Complex.ofReal_sub]
    rw [Finset.sum_sub_distrib]
    have hsum : ∑ i, (srcC s X.F a b i x : ℂ) * srcU A φ s a b i x -
        ∑ i, (srcC s X'.F a b i x : ℂ) * srcU A' φ' s a b i x =
        ∑ i, (srcC s X.F a b i x : ℂ) * (srcU A φ s a b i x - srcU A' φ' s a b i x) +
        ∑ i, ((srcC s X.F a b i x : ℂ) - (srcC s X'.F a b i x : ℂ)) * srcU A' φ' s a b i x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linear_combination (-2 * Complex.I) * hsum
  rw [heq]
  refine (mul_le_mul' le_rfl ((eLpNorm_add_le one_le_two).trans
    (add_le_add le_rfl (eLpNorm_add_le one_le_two)))).trans ?_
  rw [mul_add, mul_add, ← add_assoc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (mul_le_mul' le_rfl (eLpNorm_sum_le one_le_two)).trans ?_
    rw [Finset.mul_sum, Fin.sum_univ_two, two_mul]
    exact add_le_add (rpow_three_halves_le_parNormDiff _ rfl)
      (rpow_three_halves_le_parNormDiff _ rfl)
  · rw [← hPn]
    refine srcNorm_le hF hs.1 a b (fun i x => srcU A φ s a b i x - srcU A' φ' s a b i x) P _
      (fun l => hw l b) (fun l => hw a l) ?_
    rw [jetDiff_one]
    exact le_rfl
  · rw [← hPn']
    exact srcNorm_le (hF.sub hF') hs.1 a b (srcU A' φ' s a b) P' Q' (fun l => hw' l b)
      (fun l => hw' a l) hQ'

/-- `(a + b + c)² ≤ 3 (a² + b² + c²)`. -/
theorem sq_add_three_le (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h := sq_sum_le ![a, b, c]
  simpa [Fin.sum_univ_three] using h

/-- `L²_{ds/s}` bounds for `s^{1/2} 𝐃_J φ` and its `s ∂_s`-derivative. -/
theorem lintegral_pU_le : ∃ K : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ),
    0 < lam → IsSmoothExt lam S X A φ → ∀ J : Fin 2 → Fin 2,
    ∫⁻ s in Ioo 0 S,
        (eLpNorm (fun x : Plane => pU A φ J (s, x)) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => s • fderiv ℝ (pU A φ J) (s, x) es) 2 volume ^ 2) *
            ENNReal.ofReal s⁻¹ ≤
      1000 * K ^ 2 * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 := by
  obtain ⟨K, hK⟩ := phi_smoothing
  refine ⟨K, fun lam S X A φ hlam h J => ?_⟩
  obtain ⟨_, hsc2, hsc4, hD1⟩ := hK lam S X A φ hlam h
  obtain ⟨hS, _, _, _, _⟩ := h.basic hlam
  have hfl := h.toFlow
  set D := (K : ℝ≥0∞) * ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set p2 := parNorm A (-(1 / 2)) 2 2 φ with hp2
  set p4 := parNorm A (-(1 / 2)) 4 2 φ with hp4
  have hJ : List.ofFn J = [J 0, J 1] := by simp [List.ofFn_succ]
  have hv : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => pU A φ J (s, x)) 2 volume ≤ p2 s := by
    intro s hs
    rw [hp2, ← sum_eLpNorm_pU hs.1]
    exact Finset.single_le_sum (f := fun J => eLpNorm (fun x : Plane => pU A φ J (s, x))
      2 volume) (fun _ _ => zero_le) (Finset.mem_univ J)
  have hpt : ∀ s ∈ Ioo 0 S,
      (eLpNorm (fun x : Plane => pU A φ J (s, x)) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => s • fderiv ℝ (pU A φ J) (s, x) es) 2 volume ^ 2) *
            ENNReal.ofReal s⁻¹ ≤
        244 * (p2 s ^ 2 * ENNReal.ofReal s⁻¹) + 244 * (p4 s ^ 2 * ENNReal.ofReal s⁻¹) +
          244 * D ^ 2 * (ENNReal.ofReal ((s / S) ^ (1 : ℝ)) * ENNReal.ofReal s⁻¹) := by
    intro s hs
    have hx : 0 ≤ s / S := (div_pos hs.1 hS).le
    set v := ENNReal.ofReal ((s / S) ^ (1 / 2 : ℝ)) with hvdef
    have hv1 : v ≤ 1 := ENNReal.ofReal_le_one.2
      (Real.rpow_le_one hx ((div_le_one hS).2 hs.2.le) (by norm_num))
    have hv2 : v ^ 2 = ENNReal.ofReal ((s / S) ^ (1 : ℝ)) := by
      rw [hvdef, ← ENNReal.ofReal_pow (Real.rpow_nonneg hx _), ← Real.rpow_natCast,
        ← Real.rpow_mul hx]
      norm_num
    have hwF := weight_F_le hlam h hs.1
    have hword := sds_word_le hfl hs (J 0) (J 1) D (hD1 s hs)
    have hX : eLpNorm (fun x : Plane => s • fderiv ℝ (pU A φ J) (s, x) es) 2 volume ≤
        9 * p2 s + 2 * p4 s + 4 * v * D := by
      have h1 := eLpNorm_sds_wt_le (contDiffOn_word hfl (List.ofFn J)) hs
      refine h1.trans ?_
      have h2 : eLpNorm (fun x : Plane => wt (iterCovD A ex (List.ofFn J) φ) (s, x)) 2 volume ≤
          p2 s := hv s hs
      rw [hJ] at h2 ⊢
      refine (add_le_add h2 (hword.trans (add_le_add le_rfl (add_le_add
        (mul_le_mul' (mul_le_mul' le_rfl (hwF.trans hv1)) le_rfl)
        (mul_le_mul' (mul_le_mul' le_rfl hwF) le_rfl))))).trans_eq ?_
      rw [← hp2, ← hp4]
      ring
    have hsq : eLpNorm (fun x : Plane => pU A φ J (s, x)) 2 volume ^ 2 +
        eLpNorm (fun x : Plane => s • fderiv ℝ (pU A φ J) (s, x) es) 2 volume ^ 2 ≤
        244 * p2 s ^ 2 + 244 * p4 s ^ 2 + 244 * D ^ 2 * v ^ 2 := by
      refine (add_le_add (pow_le_pow_left' (hv s hs) 2)
        ((pow_le_pow_left' hX 2).trans (sq_add_three_le _ _ _))).trans ?_
      have e : p2 s ^ 2 + 3 * ((9 * p2 s) ^ 2 + (2 * p4 s) ^ 2 + (4 * v * D) ^ 2) =
          244 * p2 s ^ 2 + 12 * p4 s ^ 2 + 48 * D ^ 2 * v ^ 2 := by ring
      rw [e]
      gcongr <;> norm_num
    refine (mul_le_mul' hsq le_rfl).trans_eq ?_
    rw [hv2]
    ring
  have hwm : AEMeasurable (fun s : ℝ => ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) :=
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable
  have hm2 : AEMeasurable p2 (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNorm hfl.ym.smooth hfl.smooth _ _ _
  have hm4 : AEMeasurable p4 (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNorm hfl.ym.smooth hfl.smooth _ _ _
  have hf2 : AEMeasurable (fun s => 244 * (p2 s ^ 2 * ENNReal.ofReal s⁻¹))
      (volume.restrict (Ioo 0 S)) := ((hm2.pow_const 2).mul hwm).const_mul _
  have hf4 : AEMeasurable (fun s => 244 * (p4 s ^ 2 * ENNReal.ofReal s⁻¹))
      (volume.restrict (Ioo 0 S)) := ((hm4.pow_const 2).mul hwm).const_mul _
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  rw [lintegral_add_left' (f := fun s => 244 * (p2 s ^ 2 * ENNReal.ofReal s⁻¹) +
      244 * (p4 s ^ 2 * ENNReal.ofReal s⁻¹)) (hf2.add hf4),
    lintegral_add_left' hf2, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul'' _ (by fun_prop), lintegral_weight hS one_pos, inv_one,
    ENNReal.ofReal_one, mul_one]
  have i2 := lintegral_sq_le_of_scaleNorm hm2 hsc2
  have i4 := lintegral_sq_le_of_scaleNorm hm4 hsc4
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl i2) (mul_le_mul' le_rfl i4)) le_rfl).trans ?_
  have e : 244 * D ^ 2 + 244 * D ^ 2 + 244 * D ^ 2 = 732 * D ^ 2 := by ring
  have e' : 1000 * (K : ℝ≥0∞) ^ 2 * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 = 1000 * D ^ 2 := by
    rw [hD]
    ring
  rw [e, e']
  exact mul_le_mul' (by norm_num) le_rfl

end FreqEnv

end Magnetic
