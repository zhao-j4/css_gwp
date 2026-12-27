module

public import css_gwp.Caloric.TraceMap.Steps
public import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.TraceMap.PairingMeasurable
public import css_gwp.Caloric.MetricDefs
public import css_gwp.Caloric.Orthogonality
public import css_gwp.Caloric.GradientSmoothing
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.TraceMap.Square
import css_gwp.Caloric.HigherEnergy.Slices
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarData
import css_gwp.Magnetic.Parabolic.DiffConnection
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Almost orthogonality and the pairing, for `∫_σ^S δ(𝐃^ℓ𝐃_ℓ 𝐃_j φ) dr`

The weighted functions `U = t W`, `Ṽ_l = t^{1/2} V_l`, the almost orthogonality bound for the main
term, and the pointwise bound of `⟨∫_r^S W, W(r)⟩`. Notation as in
`css_gwp.Caloric.TraceMap.Steps`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic.TraceIntegral

variable {S T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}

/-! ### The weighted functions `U = t W` and `Ṽ_l = t^{1/2} V_l` -/

/-- `U = t W`. -/
def weightLap (A A' : HConn) (φ φ' : HPlane → ℂ) (j : Fin 2) (z : HPlane) : ℂ :=
  ((z.1 : ℝ) : ℂ) * diffLap A A' φ φ' j z

/-- `Ṽ_l = t^{1/2} V_l`. -/
def weightWord (A A' : HConn) (φ φ' : HPlane → ℂ) (j l : Fin 2) (z : HPlane) : ℂ :=
  ((z.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * diffWord A A' φ φ' [l, j] z

/-- `U` is smooth on the slab of height `S`. -/
theorem FlowPair.smoothWeightLap (hp : FlowPair S T X X' A A' φ φ') (j : Fin 2) :
    ContDiffOn ℝ ∞ (weightLap A A' φ φ' j) (slab S) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_fst).mul
    ((hp.smoothDiffLap j).mono (prod_mono hp.sub Subset.rfl))

/-- `Ṽ_l` is smooth on the slab of height `S`. -/
theorem FlowPair.smoothWeightWord (hp : FlowPair S T X X' A A' φ φ') (j l : Fin 2) :
    ContDiffOn ℝ ∞ (weightWord A A' φ φ' j l) (slab S) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_fst.rpow_const_of_ne
    fun _ hz => (mem_slab.1 hz).1.ne')).mul
    ((hp.smoothDiffWord [l, j]).mono (prod_mono hp.sub Subset.rfl))

/-- A real multiple of a slice has the multiplied norm. -/
theorem eLpNorm_ofReal_mul {c : ℝ} (hc : 0 ≤ c) (f : Plane → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (c : ℂ) * f x) p volume = ENNReal.ofReal c * eLpNorm f p volume := by
  rw [show (fun x => (c : ℂ) * f x) = (c : ℂ) • f from rfl, eLpNorm_const_smul, ← ofReal_norm,
    Complex.norm_real, Real.norm_of_nonneg hc]

/-- `‖U‖ ≤ N` in `L²_{dr/r} L²`. -/
theorem FlowPair.scaleNorm_weightLap_le (hp : FlowPair S T X X' A A' φ φ') (j : Fin 2) {σ : ℝ}
    (hσ0 : 0 < σ) :
    scaleNorm (Ioo σ S) 2 (parNorm A 0 0 2 (weightLap A A' φ φ' j)) ≤ normN S A A' φ φ' := by
  have hsub : Ioo σ S ⊆ Ioo 0 S := Ioo_subset_Ioo hσ0.le le_rfl
  refine (scaleNorm_mono measurableSet_Ioo
    ((aemeasurable_parNorm (hp.smoothA.mono (prod_mono hp.sub Subset.rfl))
      (hp.smoothWeightLap j) _ _ _).mono_set hsub) fun t ht => ?_).trans
    ((scaleNorm_mono_set hsub _ _).trans
      (scaleNorm_parNormDiff_le_normN S A A' φ φ' (Or.inr (Or.inl rfl))))
  have ht0 : 0 < t := hσ0.trans ht.1
  have h3 : parNorm A 0 0 2 (weightLap A A' φ φ' j) t =
      eLpNorm (fun x : Plane => weightLap A A' φ φ' j (t, x)) 2 volume := by
    simp [parNorm]
  rw [h3, parNormDiff_half_eq A A' φ φ' (e := 1) (by norm_num), Real.rpow_one]
  unfold weightLap
  rw [eLpNorm_ofReal_mul ht0.le]
  exact mul_le_mul_right (eLpNorm_diffLap_le A A' φ φ' j t) _

/-- `‖Ṽ_l‖ ≤ N` in `L²_{dr/r} L²`. -/
theorem FlowPair.scaleNorm_weightWord_le (hp : FlowPair S T X X' A A' φ φ') (j l : Fin 2) {σ : ℝ}
    (hσ0 : 0 < σ) :
    scaleNorm (Ioo σ S) 2 (parNorm A 0 0 2 (weightWord A A' φ φ' j l)) ≤ normN S A A' φ φ' := by
  have hsub : Ioo σ S ⊆ Ioo 0 S := Ioo_subset_Ioo hσ0.le le_rfl
  refine (scaleNorm_mono measurableSet_Ioo
    ((aemeasurable_parNorm (hp.smoothA.mono (prod_mono hp.sub Subset.rfl))
      (hp.smoothWeightWord j l) _ _ _).mono_set hsub) fun t ht => ?_).trans
    ((scaleNorm_mono_set hsub _ _).trans
      (scaleNorm_parNormDiff_le_normN S A A' φ φ' (Or.inl rfl)))
  have ht0 : 0 < t := hσ0.trans ht.1
  have h3 : parNorm A 0 0 2 (weightWord A A' φ φ' j l) t =
      eLpNorm (fun x : Plane => weightWord A A' φ φ' j l (t, x)) 2 volume := by
    simp [parNorm]
  rw [h3, parNormDiff_half_eq A A' φ φ' (e := 1 / 2) (by norm_num)]
  unfold weightWord
  rw [eLpNorm_ofReal_mul (Real.rpow_nonneg ht0.le _)]
  refine mul_le_mul_right ?_ _
  exact HigherEnergyAux.le_sum_word (L := [l, j]) (fun L =>
    eLpNorm (fun x : Plane => diffWord A A' φ φ' L (t, x)) 2 volume) rfl

/-- `𝐃_m W = Σ_l (δ𝐃_m 𝐃_l 𝐃_l 𝐃_j φ + i δA_m 𝐃'_l 𝐃'_l 𝐃'_j φ')`. -/
theorem FlowPair.covD_diffLap (hp : FlowPair S T X X' A A' φ φ') (j m : Fin 2) {z : HPlane}
    (hz : z ∈ slab T) :
    covD A (ex m) (diffLap A A' φ φ' j) z = ∑ l : Fin 2, (diffWord A A' φ φ' [m, l, l, j] z +
      Complex.I * ((A z (ex m) - A' z (ex m) : ℝ) : ℂ) * iterCovD A' ex [l, l, j] φ' z) := by
  have hY : ∀ l : Fin 2, DifferentiableAt ℝ (iterCovD A ex [l, l, j] φ) z := fun l =>
    differentiableAt_slab (hp.smoothWord _) hz
  have hY' : ∀ l : Fin 2, DifferentiableAt ℝ (iterCovD A' ex [l, l, j] φ') z := fun l =>
    differentiableAt_slab (hp.smoothWord' _) hz
  have h2 : covD A (ex m) (diffLap A A' φ φ' j) z = ∑ l : Fin 2,
      (covD A (ex m) (iterCovD A ex [l, l, j] φ) z -
        covD A (ex m) (iterCovD A' ex [l, l, j] φ') z) := by
    have he : diffLap A A' φ φ' j =
        fun w => ∑ l, (iterCovD A ex [l, l, j] φ w - iterCovD A' ex [l, l, j] φ' w) :=
      funext (diffLap_eq_sum A A' φ φ' j)
    have hf : fderiv ℝ (fun w => ∑ l, (iterCovD A ex [l, l, j] φ w -
          iterCovD A' ex [l, l, j] φ' w)) z =
        ∑ l, (fderiv ℝ (iterCovD A ex [l, l, j] φ) z -
          fderiv ℝ (iterCovD A' ex [l, l, j] φ') z) := by
      rw [fderiv_fun_sum fun l _ => (hY l).fun_sub (hY' l)]
      exact Finset.sum_congr rfl fun l _ => fderiv_fun_sub (hY l) (hY' l)
    rw [he]
    simp only [covD, hf, sum_apply, sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [covD_eq_covD_sub A A' (ex m) (iterCovD A' ex [l, l, j] φ')]
  simp only [diffWord, iterCovD]
  ring

/-- `‖𝐃_m U(t)‖₂ ≤ t Σ_l (‖δ𝐃_m 𝐃_l 𝐃_l 𝐃_j φ‖₂ + CA D ‖𝐃'_l 𝐃'_l 𝐃'_j φ'‖₄)`. -/
theorem FlowPair.eLpNorm_covD_weightLap_le (hp : FlowPair S T X X' A A' φ φ') {CA : ℝ≥0}
    (hCA : ConnBound CA) (j m : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 S) :
    eLpNorm (fun x : Plane => covD A (ex m) (weightLap A A' φ φ' j) (t, x)) 2 volume ≤
      ENNReal.ofReal t * ∑ l : Fin 2,
        (eLpNorm (fun x : Plane => diffWord A A' φ φ' [m, l, l, j] (t, x)) 2 volume +
          CA * distA X X' *
            eLpNorm (fun x : Plane => iterCovD A' ex [l, l, j] φ' (t, x)) 4 volume) := by
  have htT : ∀ x : Plane, ((t, x) : HPlane) ∈ slab T := fun x => mem_slab.2 (hp.sub ht)
  have hDU : (fun x : Plane => covD A (ex m) (weightLap A A' φ φ' j) (t, x)) =
      fun x => (t : ℂ) * (∑ l : Fin 2, fun x : Plane =>
        diffWord A A' φ φ' [m, l, l, j] (t, x) +
          Complex.I * ((A (t, x) (ex m) - A' (t, x) (ex m) : ℝ) : ℂ) *
            iterCovD A' ex [l, l, j] φ' (t, x)) x := by
    funext x
    have h1 := covD_ofReal_time_mul A (V := diffLap A A' φ φ' j) (g := fun s => s) (z := (t, x))
      differentiableAt_fun_id (differentiableAt_slab (hp.smoothDiffLap j) (htT x)) m
    refine h1.trans ?_
    rw [hp.covD_diffLap j m (htT x), Finset.sum_apply]
  rw [hDU, eLpNorm_ofReal_mul ht.1.le]
  refine mul_le_mul_right ((eLpNorm_sum_le (by norm_num)).trans
    (Finset.sum_le_sum fun l _ => ?_)) _
  refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
  exact hp.eLpNorm_connDiff_mul_le hCA ht m (hp.slice (hp.smoothWord' _).continuousOn ht)

/-- The order `1` norm of `U` at one time:
`‖t^{1/2}𝐃 U(t)‖₂ ≤ ‖·‖_4(t) + 2 CA D ‖t^{5/4}…‖_{L⁴}`. -/
theorem FlowPair.parNorm_one_weightLap_le (hp : FlowPair S T X X' A A' φ φ') {CA : ℝ≥0}
    (hCA : ConnBound CA) (j : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 S) :
    parNorm A 0 1 2 (weightLap A A' φ φ' j) t ≤
      parNormDiff A A' (-(1 / 2)) 4 2 φ φ' t +
        CA * distA X X' * 2 * parNorm A' (-((4 : ℝ≥0∞)⁻¹).toReal) 3 4 φ' t := by
  have ht0 : 0 < t := ht.1
  set U := weightLap A A' φ φ' j with hU
  set c : ℝ≥0∞ := CA * distA X X' * 2 with hc
  set w : List (Fin 2) → ℝ≥0∞ := fun L =>
    eLpNorm (fun x : Plane => diffWord A A' φ φ' L (t, x)) 2 volume with hw
  set z3 : Fin 2 → ℝ≥0∞ := fun l =>
    eLpNorm (fun x : Plane => iterCovD A' ex [l, l, j] φ' (t, x)) 4 volume with hz3
  have hsum4 : ∑ m : Fin 2, ∑ l : Fin 2, w [m, l, l, j] ≤
      ∑ J : Fin 4 → Fin 2, w (List.ofFn J) := sum_words_four_le j w
  have hsum3 : ∑ l : Fin 2, z3 l ≤ ∑ J : Fin 3 → Fin 2,
      eLpNorm (fun x : Plane => iterCovD A' ex (List.ofFn J) φ' (t, x)) 4 volume :=
    sum_words_three_le j (fun L => eLpNorm (fun x : Plane => iterCovD A' ex L φ' (t, x)) 4 volume)
  have h1 : parNorm A 0 1 2 U t = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
      ∑ m : Fin 2, eLpNorm (fun x : Plane => covD A (ex m) U (t, x)) 2 volume := by
    unfold parNorm
    rw [sum_word_cons 0 (fun L => eLpNorm (fun x : Plane => iterCovD A ex L U (t, x)) 2 volume)]
    norm_num [iterCovD]
  have h2 : ∑ m : Fin 2, eLpNorm (fun x : Plane => covD A (ex m) U (t, x)) 2 volume ≤
      ENNReal.ofReal t * ((∑ J : Fin 4 → Fin 2, w (List.ofFn J)) + c * ∑ J : Fin 3 → Fin 2,
        eLpNorm (fun x : Plane => iterCovD A' ex (List.ofFn J) φ' (t, x)) 4 volume) := by
    refine (Finset.sum_le_sum fun m _ => hp.eLpNorm_covD_weightLap_le hCA j m ht).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    simp only [Finset.sum_add_distrib]
    refine add_le_add hsum4 ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, hc,
      nsmul_eq_mul, Nat.cast_ofNat]
    refine le_trans (le_of_eq (by ring : (2 : ℝ≥0∞) * (CA * distA X X' * ∑ l, z3 l) =
      CA * distA X X' * 2 * ∑ l, z3 l)) (mul_le_mul_right hsum3 _)
  have h32 : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ENNReal.ofReal t =
      ENNReal.ofReal (t ^ (3 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), ← Real.rpow_add_one ht0.ne']
    norm_num
  have h54 : ENNReal.ofReal (t ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal (t ^ (5 / 4 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht0 (ht.2.trans hp.lt_one).le
      (by norm_num))
  have he54 : -((4 : ℝ≥0∞)⁻¹).toReal + ((3 : ℕ) : ℝ) / 2 = 5 / 4 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [h1]
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← mul_assoc, h32, mul_add, parNormDiff_half_eq A A' φ φ' (e := 3 / 2) (by norm_num),
    parNorm, he54]
  refine add_le_add le_rfl ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (mul_le_mul_left h54 _) _

/-- `‖𝐃U‖ ≤ N + 2 CA D C1 d` in `L²_{dr/r} L²`. -/
theorem FlowPair.scaleNorm_one_weightLap_le (hp : FlowPair S T X X' A A' φ φ') {CA C1 : ℝ≥0}
    (hCA : ConnBound CA) (hC1 : SmoothBound 1 C1) (j : Fin 2) {σ : ℝ} (hσ0 : 0 < σ) :
    scaleNorm (Ioo σ S) 2 (parNorm A 0 1 2 (weightLap A A' φ φ' j)) ≤
      normN S A A' φ φ' + CA * distA X X' * (C1 * dBound S) * 2 := by
  have hsub : Ioo σ S ⊆ Ioo 0 S := Ioo_subset_Ioo hσ0.le le_rfl
  set c : ℝ≥0∞ := CA * distA X X' * 2 with hc
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (distA_ne_top' X X')) ENNReal.ofNat_ne_top
  have hq : AEMeasurable (parNorm A' (-((4 : ℝ≥0∞)⁻¹).toReal) 3 4 φ') (volume.restrict
      (Ioo σ S)) :=
    (aemeasurable_parNorm hp.smoothA' hp.flow'.smooth _ _ _).mono_set (hsub.trans hp.sub)
  refine (scaleNorm_mono measurableSet_Ioo
    ((aemeasurable_parNorm (hp.smoothA.mono (prod_mono hp.sub Subset.rfl))
      (hp.smoothWeightLap j) _ _ _).mono_set hsub)
    fun t ht => hp.parNorm_one_weightLap_le hCA j (hsub ht)).trans
    ((scaleNorm_add_le one_le_two _ _).trans (add_le_add
      ((scaleNorm_mono_set hsub _ _).trans
        (scaleNorm_parNormDiff_le_normN S A A' φ φ' (Or.inr (Or.inr rfl)))) ?_))
  have h3 : scaleNorm (Ioo σ S) 2 (parNorm A' (-((4 : ℝ≥0∞)⁻¹).toReal) 3 4 φ') ≤
      C1 * dBound S := by
    refine (scaleNorm_mono_set hsub _ _).trans ?_
    exact (le_add_self.trans (hC1 S X' A' φ' 4 hp.pos (hp.flow'.mono hp.lt.le) hp.normF'
      (by norm_num))).trans (mul_le_mul_right hp.normDφ' _)
  have h4 : scaleNorm (Ioo σ S) 2 (fun t => c * parNorm A' (-((4 : ℝ≥0∞)⁻¹).toReal) 3 4 φ' t) ≤
      c * (C1 * dBound S) := by
    have := scaleNorm_const_mul_le (q := 2) c.toNNReal hq
    rw [ENNReal.coe_toNNReal hct] at this
    exact this.trans (mul_le_mul_right h3 _)
  refine h4.trans (le_of_eq ?_)
  rw [hc]
  ring

/-! ### Almost orthogonality -/

/-- `P_l(r) = ∫_r^S |⟨W(t), 𝐃_l V_l(r)⟩| dt`. -/
def pairInt (S : ℝ) (A A' : HConn) (φ φ' : HPlane → ℂ) (j l : Fin 2) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo r S, ‖∫ x : Plane, conj (diffLap A A' φ φ' j (t, x)) *
    covD A (ex l) (diffWord A A' φ φ' [l, j]) (r, x)‖ₑ

/-- Removing the weights: `r⁻¹ t⁻¹ |⟨U(t), r^{1/2} 𝐃_l Ṽ_l(r)⟩| = |⟨W(t), 𝐃_l V_l(r)⟩|`. -/
theorem FlowPair.pairInt_eq (hp : FlowPair S T X X' A A' φ φ') (j l : Fin 2) {σ : ℝ}
    (hσ0 : 0 < σ) :
    ∫⁻ r in Ioo σ S, pairInt S A A' φ φ' j l r =
      ∫⁻ r in Ioo σ S, ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioo r S, ENNReal.ofReal s⁻¹ *
        ‖∫ x : Plane, conj (weightLap A A' φ φ' j (s, x)) *
          ((r ^ (1 / 2 : ℝ) : ℝ) * covD A (ex l) (weightWord A A' φ φ' j l) (r, x))‖ₑ := by
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hσ0.trans hr.1
  have hrS : r ∈ Ioo 0 S := ⟨hr0, hr.2⟩
  rw [pairInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := hr0.trans ht.1
  have he : ∫ x : Plane, conj (weightLap A A' φ φ' j (t, x)) *
        (((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * covD A (ex l) (weightWord A A' φ φ' j l) (r, x)) =
      ((t * r : ℝ) : ℂ) * ∫ x : Plane, conj (diffLap A A' φ φ' j (t, x)) *
        covD A (ex l) (diffWord A A' φ φ' [l, j]) (r, x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h2 : covD A (ex l) (weightWord A A' φ φ' j l) (r, x) =
        ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * covD A (ex l) (diffWord A A' φ φ' [l, j]) (r, x) :=
      covD_ofReal_time_mul A (V := diffWord A A' φ φ' [l, j])
        (g := fun s => s ^ (1 / 2 : ℝ)) (z := (r, x))
        (Real.differentiableAt_rpow_const_of_ne _ hr0.ne')
        (differentiableAt_slab (hp.smoothDiffWord _) (mem_slab.2 (hp.sub hrS))) l
    have h3 : (r ^ (1 / 2 : ℝ)) * (r ^ (1 / 2 : ℝ)) = r := by
      rw [← Real.rpow_add hr0]
      norm_num
    have h4 : ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, h3]
    simp only [weightLap]
    rw [h2, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination ((t : ℂ) * conj (diffLap A A' φ φ' j (t, x)) *
      covD A (ex l) (diffWord A A' φ φ' [l, j]) (r, x)) * h4
  symm
  rw [he, eNorm_mul, ← ofReal_norm (((t * r : ℝ)) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg ht0.le hr0.le), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le), ← ENNReal.ofReal_mul (by positivity),
    show r⁻¹ * t⁻¹ * (t * r) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- Almost orthogonality: `∫_σ^S P_l ≤ Co (N + N + 2 CA D C1 d) N`. -/
theorem FlowPair.lintegral_pairInt_le (hp : FlowPair S T X X' A A' φ φ') {Co CA C1 : ℝ≥0}
    (hCo : ∀ (S s₁ s₂ : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (F₀ : Plane → ℝ) (U V : HPlane → ℂ)
      (j : Fin 2), 0 < S → IsYMHeatFlow S A → IsCaloric S A → HasMagneticData S A F₀ →
      eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
      ContDiffOn ℝ 1 U (slab S) → ContDiffOn ℝ 1 V (slab S) → 0 ≤ s₁ → s₂ ≤ S →
      ∫⁻ r in Ioo s₁ s₂, ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioo r s₂, ENNReal.ofReal s⁻¹ *
          ‖∫ x : Plane, conj (U (s, x)) * ((r ^ (1 / 2 : ℝ) : ℝ) * covD A (ex j) V (r, x))‖ₑ ≤
        Co * (scaleNorm (Ioo s₁ s₂) 2 (parNorm A 0 0 2 U) +
            scaleNorm (Ioo s₁ s₂) 2 (parNorm A 0 1 2 U)) *
          scaleNorm (Ioo s₁ s₂) 2 (parNorm A 0 0 2 V))
    (hCA : ConnBound CA) (hC1 : SmoothBound 1 C1) (j l : Fin 2) {σ : ℝ} (hσ0 : 0 < σ) :
    ∫⁻ r in Ioo σ S, pairInt S A A' φ φ' j l r ≤
      Co * (normN S A A' φ φ' +
          (normN S A A' φ φ' + CA * distA X X' * (C1 * dBound S) * 2)) *
        normN S A A' φ φ' := by
  have hf := hp.flow.mono hp.lt.le
  have h1 := hCo S σ S A X.F (weightLap A A' φ φ' j) (weightWord A A' φ φ' j l) l hp.pos hf.ym
    hf.caloric hf.mag hp.normF ((hp.smoothWeightLap j).of_le (by exact_mod_cast le_top))
    ((hp.smoothWeightWord j l).of_le (by exact_mod_cast le_top)) hσ0.le le_rfl
  rw [hp.pairInt_eq j l hσ0]
  exact h1.trans (mul_le_mul' (mul_le_mul_right
    (add_le_add (hp.scaleNorm_weightLap_le j hσ0)
      (hp.scaleNorm_one_weightLap_le hCA hC1 j hσ0)) _) (hp.scaleNorm_weightWord_le j l hσ0))

/-- `P_l` is measurable on `(σ, S)`. -/
theorem FlowPair.aemeasurable_pairInt (hp : FlowPair S T X X' A A' φ φ') (j l : Fin 2) {σ : ℝ}
    (hσ0 : 0 < σ) :
    AEMeasurable (pairInt S A A' φ φ' j l) (volume.restrict (Ioo σ S)) :=
  aemeasurable_lintegral_eNorm_pairing (hp.smoothDiffLap j).continuousOn
    (contDiffOn_covD (isOpen_slab T) hp.smoothA (hp.smoothDiffWord _) _).continuousOn hσ0 hp.lt.le

/-! ### The pairing of `∫_r^S W` with `W(r)` -/

/-- `g(r) = 2 S^{1/8} N CA D C1 d r^{-7/8}`. -/
def errWeight (S : ℝ) (N δA cd : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ)) * N * (δA * cd) * ENNReal.ofReal (r ^ (-(7 / 8) : ℝ))

/-- The error term: `|⟨∫_r^S W, E_l(r)⟩| ≤ g(r)`. -/
theorem FlowPair.eNorm_pairing_connErr_le (hp : FlowPair S T X X' A A' φ φ') {CA C1 : ℝ≥0}
    (hCA : ConnBound CA) (hC1 : SmoothBound 1 C1) (j l : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    ‖∫ x : Plane, conj (∫ t in r..S, diffLap A A' φ φ' j (t, x)) *
        connErr A A' φ' j l (r, x)‖ₑ ≤
      errWeight S (normN S A A' φ φ') (CA * distA X X') (C1 * dBound S) r := by
  have hr0 : 0 < r := hr.1
  have hZc : Continuous fun x : Plane => ∫ t in r..S, diffLap A A' φ φ' j (t, x) :=
    continuous_intervalIntegral_slab (hp.smoothDiffLap j).continuousOn hr0 hr.2.le hp.lt
  have hEc : Continuous fun x : Plane => connErr A A' φ' j l (r, x) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (hp.slice (hp.contConnDiff l) hr))).mul (hp.slice (hp.smoothWord' [l, j]).continuousOn hr)
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h4 : ∫⁻ x : Plane, ‖conj (∫ t in r..S, diffLap A A' φ φ' j (t, x)) *
        connErr A A' φ' j l (r, x)‖ₑ ≤
      eLpNorm (fun x : Plane => ∫ t in r..S, diffLap A A' φ φ' j (t, x)) 2 volume *
        eLpNorm (fun x : Plane => connErr A A' φ' j l (r, x)) 2 volume := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (lintegral_enorm_mul_le_two hZc.aestronglyMeasurable hEc.aestronglyMeasurable)
    rw [eNorm_mul, RCLike.eNorm_conj]
  refine h4.trans ((mul_le_mul' (hp.eLpNorm_integral_diffLap_le j hr0 hr.2.le)
    (hp.eLpNorm_connErr_le hCA hC1 j l hr)).trans_eq ?_)
  have h5 : ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ) * r ^ (-(1 / 8) : ℝ)) *
      ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) =
      ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ)) * ENNReal.ofReal (r ^ (-(7 / 8) : ℝ)) := by
    have : 0 ≤ S ^ (1 / 8 : ℝ) := Real.rpow_nonneg hp.pos.le _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← Real.rpow_add hr0]
    norm_num
  rw [errWeight]
  calc _ = (ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ) * r ^ (-(1 / 8) : ℝ)) *
        ENNReal.ofReal (r ^ (-(3 / 4) : ℝ))) * normN S A A' φ φ' *
          (CA * distA X X' * (C1 * dBound S)) := by ring
    _ = _ := by rw [h5]; ring

/-- The pointwise bound `|⟨∫_r^S W, W(r)⟩| ≤ Σ_l P_l(r) + 2 g(r)`, from
`W = Σ_l (𝐃_l V_l - E_l)`. -/
theorem FlowPair.eNorm_pairing_le (hp : FlowPair S T X X' A A' φ φ') {CA C1 C2 : ℝ≥0}
    (hCA : ConnBound CA) (hC1 : SmoothBound 1 C1) (hC2 : SmoothBound 2 C2) (j : Fin 2) {r : ℝ}
    (hr : r ∈ Ioo 0 S) (hNt : normN S A A' φ φ' ≠ ⊤)
    (hpair : ∀ Y : Plane → ℂ, Continuous Y → eLpNorm Y 2 volume ≠ ⊤ →
      ‖∫ x : Plane, conj (∫ t in r..S, diffLap A A' φ φ' j (t, x)) * Y x‖ₑ ≤
        ∫⁻ t in Ioo r S, ‖∫ x : Plane, conj (diffLap A A' φ φ' j (t, x)) * Y x‖ₑ) :
    ‖∫ x : Plane, conj (∫ t in r..S, diffLap A A' φ φ' j (t, x)) *
        diffLap A A' φ φ' j (r, x)‖ₑ ≤
      (∑ l, pairInt S A A' φ φ' j l r) +
        2 * errWeight S (normN S A A' φ φ') (CA * distA X X') (C1 * dBound S) r := by
  have hr0 : 0 < r := hr.1
  set Z : Plane → ℂ := fun x => ∫ t in r..S, diffLap A A' φ φ' j (t, x) with hZd
  set DV : Fin 2 → Plane → ℂ := fun l x =>
    covD A (ex l) (diffWord A A' φ φ' [l, j]) (r, x) with hDVd
  set E : Fin 2 → Plane → ℂ := fun l x => connErr A A' φ' j l (r, x) with hEd
  have hZc : Continuous Z :=
    continuous_intervalIntegral_slab (hp.smoothDiffLap j).continuousOn hr0 hr.2.le hp.lt
  have hDVc : ∀ l, Continuous (DV l) := fun l => hp.slice
    (contDiffOn_covD (isOpen_slab T) hp.smoothA (hp.smoothDiffWord _) _).continuousOn hr
  have hZ2 : MemLp Z 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((hp.eLpNorm_integral_diffLap_le j hr0 hr.2.le).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hNt)))
  have hZs : MemLp (fun x => conj (Z x)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by
      rw [eLpNorm_congr_norm_ae (f := fun x => conj (Z x)) (g := Z)
        (Complex.continuous_conj.comp hZc).aestronglyMeasurable hZc.aestronglyMeasurable
        (Eventually.of_forall fun x => RCLike.norm_conj _)]
      exact hZ2.eLpNorm_lt_top)
  have hDV2 : ∀ l, eLpNorm (DV l) 2 volume ≠ ⊤ := fun l =>
    hp.eLpNorm_covD_diffWord_ne_top hCA hC1 hC2 j l hr
  have hm1 : ∀ l, MemLp (DV l) 2 volume := fun l =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 (hDV2 l))
  have hm2 : ∀ l, MemLp (E l) 2 volume := fun l =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_top_iff_ne_top.2 (hp.eLpNorm_connErr_ne_top hCA hC1 j l hr))
  have hi1 : ∀ l, Integrable (fun x => conj (Z x) * DV l x) volume :=
    fun l => hZs.integrable_mul (hm1 l)
  have hi2 : ∀ l, Integrable (fun x => conj (Z x) * E l x) volume :=
    fun l => hZs.integrable_mul (hm2 l)
  have he : ∫ x, conj (Z x) * diffLap A A' φ φ' j (r, x) =
      ∑ l, ((∫ x, conj (Z x) * DV l x) - ∫ x, conj (Z x) * E l x) := by
    have h1 : (fun x => conj (Z x) * diffLap A A' φ φ' j (r, x)) = fun x => ∑ l,
        (conj (Z x) * DV l x - conj (Z x) * E l x) := by
      funext x
      rw [hp.diffLap_eq j (mem_slab.2 (hp.sub hr)), Finset.mul_sum]
      simp only [mul_sub, hDVd, hEd]
    rw [h1, integral_finsetSum]
    · exact Finset.sum_congr rfl fun l _ => integral_sub (hi1 l) (hi2 l)
    · exact fun l _ => (hi1 l).sub (hi2 l)
  change ‖∫ x, conj (Z x) * diffLap A A' φ φ' j (r, x)‖ₑ ≤ _
  rw [he]
  have h2 : ∀ l, ‖∫ x, conj (Z x) * DV l x‖ₑ ≤ pairInt S A A' φ φ' j l r := fun l =>
    hpair _ (hDVc l) (hDV2 l)
  refine (eNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ => eNorm_sub_le.trans
    (add_le_add (h2 l) (hp.eNorm_pairing_connErr_le hCA hC1 j l hr))).trans_eq ?_
  rw [Finset.sum_add_distrib]
  simp

/-- `∫_σ^S g ≤ 16 N CA D C1 d`. -/
theorem lintegral_errWeight_le (hS : 0 < S) (hS1 : S < 1) {σ : ℝ} (hσ0 : 0 < σ)
    (N δA cd : ℝ≥0∞) :
    ∫⁻ r in Ioo σ S, errWeight S N δA cd r ≤ N * (δA * cd) * 16 := by
  have h1 : ∫⁻ r in Ioo σ S, ENNReal.ofReal (r ^ (-(7 / 8) : ℝ)) ≤
      ENNReal.ofReal (8 * S ^ (1 / 8 : ℝ)) := by
    refine (lintegral_mono_set (Ioo_subset_Ioo hσ0.le le_rfl)).trans_eq ?_
    rw [lintegral_Ioo_rpow_neg hS.le (by norm_num)]
    congr 1
    norm_num
    ring
  have h2 : ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ)) * ENNReal.ofReal (8 * S ^ (1 / 8 : ℝ)) ≤
      16 := by
    have h3 : S ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hS.le hS1.le (by norm_num)
    have h4 : 0 ≤ S ^ (1 / 8 : ℝ) := Real.rpow_nonneg hS.le _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 16]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  simp only [errWeight]
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right h1 _).trans ?_
  calc _ = (ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ)) * ENNReal.ofReal (8 * S ^ (1 / 8 : ℝ))) *
        (N * (δA * cd)) := by ring
    _ ≤ 16 * (N * (δA * cd)) := mul_le_mul_left h2 _
    _ = _ := by ring

/-- From the square bound to the linear one: `x² ≤ K R²` gives `x ≤ (K + 1) R`. -/
theorem le_of_sq_le_mul_sq {x R : ℝ≥0∞} {K : ℝ≥0} (h : x ^ 2 ≤ (K : ℝ≥0∞) * R ^ 2) :
    x ≤ ((K + 1 : ℝ≥0) : ℝ≥0∞) * R := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans ?_)
  rw [mul_pow]
  refine mul_le_mul_left ?_ _
  have h1 : K ≤ (K + 1) ^ 2 := by
    rw [sq]
    exact le_self_add.trans (le_mul_of_one_le_left' le_add_self)
  exact_mod_cast h1

end Magnetic.TraceIntegral
