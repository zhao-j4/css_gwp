module

public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.MagneticJet
import css_gwp.Magnetic.Analysis.SobolevScalar
import css_gwp.Configurations.ConnSmooth.Sobolev

/-!
# A sup bound for differences of covariant derivatives on the plane

For `δ_J = 𝐃_J u - 𝐃'_J u'` one has `𝐃_kδ_J = δ_{kJ} + i(A_k - A'_k)𝐃'_J u'`. With the
diamagnetic inequality and the Sobolev inequalities `H¹ ⊂ L⁴`, `W^{1,4} ⊂ L^∞`, this bounds
`‖δ_J‖_∞` by `‖δ_{KJ}‖₂`, `|K| ≤ 2`, and `‖δA‖_{L⁴}`. No derivative of `δA` occurs.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `‖f‖_{L⁴} ≤ C (‖f‖_{L²} + ‖𝐃f‖_{L²})` and `‖f‖_{L^∞} ≤ C (‖f‖_{L⁴} + ‖𝐃f‖_{L⁴})`. -/
private theorem exists_cov_sobolev : ∃ C : ℝ≥0, ∀ (a : Plane → Plane →L[ℝ] ℝ) (f : Plane → ℂ),
    ContDiff ℝ ∞ a → ContDiff ℝ ∞ f →
    (eLpNorm f 2 volume < ⊤ → (∀ k, eLpNorm (covD a (e k) f) 2 volume < ⊤) →
      eLpNorm f 4 volume ≤ C * (eLpNorm f 2 volume + ∑ k, eLpNorm (covD a (e k) f) 2 volume)) ∧
    (eLpNorm f 4 volume < ⊤ → (∀ k, eLpNorm (covD a (e k) f) 4 volume < ⊤) →
      eLpNorm f ⊤ volume ≤ C * (eLpNorm f 4 volume + ∑ k, eLpNorm (covD a (e k) f) 4 volume)) := by
  obtain ⟨C4, h4⟩ := eLpNorm_four_le_of_weak
  obtain ⟨Ct, ht⟩ := sobolev_scalar_Linfty
  refine ⟨C4 + Ct, fun a f ha hf => ?_⟩
  have hjet := isCovJet_of_contDiff ha hf 1
  have hW : ∀ k, HasWeakCovD univ a (e k) f (covD a (e k) f) := fun k =>
    hjet.cons k [] (by simp)
  obtain ⟨g, hg, hle, hm⟩ := exists_weakDeriv_norm hW
  have hfm : AEStronglyMeasurable (fun x => ‖f x‖) volume :=
    hf.continuous.norm.aestronglyMeasurable
  have hgle : ∀ (p : ℝ≥0∞) k, eLpNorm (g k) p volume ≤ eLpNorm (covD a (e k) f) p volume :=
    fun p k => eLpNorm_mono (hm k) (hle k)
  have en : ∀ p : ℝ≥0∞, eLpNorm (fun x => ‖f x‖) p volume = eLpNorm f p volume := fun p =>
    eLpNorm_norm f hf.continuous.aestronglyMeasurable
  have hmem : ∀ p : ℝ≥0∞, p ≠ 0 → eLpNorm f p volume < ⊤ → MemLp (fun x => ‖f x‖) p volume :=
    fun p hp h => (memLp_iff_eLpNorm_of_ne_zero hp).2 ((en p).trans_lt h)
  have hmemg : ∀ p : ℝ≥0∞, p ≠ 0 → (∀ k, eLpNorm (covD a (e k) f) p volume < ⊤) →
      ∀ k, MemLp (g k) p volume := fun p hp h k =>
    (memLp_iff_eLpNorm_of_ne_zero hp).2 ((hgle p k).trans_lt (h k))
  refine ⟨fun h2 hd => ?_, fun h2 hd => ?_⟩
  · have h := (h4 _ g (hmem 2 two_ne_zero h2) (hmemg 2 two_ne_zero hd) hg).2
    rw [en, en] at h
    exact h.trans (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add)
      (add_le_add le_rfl (Finset.sum_le_sum fun k _ => hgle 2 k)))
  · have h := ht _ g (hmem 4 (by norm_num) h2) hg (hmemg 4 (by norm_num) hd)
    rw [en, en] at h
    refine h.trans ?_
    set A := eLpNorm f 4 volume
    set B := ∑ k, eLpNorm (covD a (e k) f) 4 volume with hB
    have hAB : A ^ (1 / 2 : ℝ) * (∑ j, eLpNorm (g j) 4 volume) ^ (1 / 2 : ℝ) ≤ A + B := by
      have h1 : ∑ j, eLpNorm (g j) 4 volume ≤ B := Finset.sum_le_sum fun k _ => hgle 4 k
      calc A ^ (1 / 2 : ℝ) * (∑ j, eLpNorm (g j) 4 volume) ^ (1 / 2 : ℝ)
          ≤ (A + B) ^ (1 / 2 : ℝ) * (A + B) ^ (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow le_self_add (by norm_num))
              (ENNReal.rpow_le_rpow (h1.trans le_add_self) (by norm_num))
        _ = A + B := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
            norm_num
    rw [mul_assoc]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) hAB

/-- **Sup bound for `δ𝐃_J u`**: if `‖δ𝐃_{KJ}u‖₂ ≤ E` for `|K| ≤ 2`, if `𝐃'_J u'` and its first
derivatives are bounded by `B` in `L⁴`, `𝐃'_J u'` is bounded by `B` in `L^∞`, and
`‖δA‖_{L⁴} ≤ α`, then `‖δ𝐃_J u‖_∞ ≤ C (E + α B)`. -/
theorem exists_eLpNorm_top_iterCovD_sub_le : ∃ C : ℝ≥0, ∀ (a a' : Plane → Plane →L[ℝ] ℝ)
    (u u' : Plane → ℂ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ a' → ContDiff ℝ ∞ u → ContDiff ℝ ∞ u' →
    ∀ (J : List (Fin 2)) (E B α : ℝ≥0∞),
    (∀ K : List (Fin 2), K.length ≤ 2 → eLpNorm (fun x =>
      iterCovD a e (K ++ J) u x - iterCovD a' e (K ++ J) u' x) 2 volume ≤ E) →
    (∀ K : List (Fin 2), K.length ≤ 1 → eLpNorm (iterCovD a' e (K ++ J) u') 4 volume ≤ B) →
    eLpNorm (iterCovD a' e J u') ⊤ volume ≤ B →
    ∑ k, eLpNorm (fun x => a x (e k) - a' x (e k)) 4 volume ≤ α →
    eLpNorm (fun x => iterCovD a e J u x - iterCovD a' e J u' x) ⊤ volume ≤ C * (E + α * B) := by
  obtain ⟨C, hC⟩ := exists_cov_sobolev
  set M : ℝ≥0 := C * (3 * (C * 5) + 2 * (C * 5) + 2) + 1 with hM
  refine ⟨M, fun a a' u u' ha ha' hu hu' J E B α hE hB4 hBt hα => ?_⟩
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero, hM]
    positivity
  rcases eq_or_ne (E + α * B) ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top hM0]
    exact le_top
  obtain ⟨hEt, hαB⟩ := ENNReal.add_ne_top.1 htop
  have hsm : ∀ {c : Plane → Plane →L[ℝ] ℝ} {v : Plane → ℂ}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ v →
      ∀ K, ContDiff ℝ ∞ (iterCovD c e K v) := fun hc hv K =>
    contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ hc.contDiffOn hv.contDiffOn e K)
  set δ : List (Fin 2) → Plane → ℂ := fun K x => iterCovD a e K u x - iterCovD a' e K u' x with hδ
  have hδs : ∀ K, ContDiff ℝ ∞ (δ K) := fun K => (hsm ha hu K).sub (hsm ha' hu' K)
  set b : Fin 2 → Plane → ℂ := fun k x => Complex.I * ((a x (e k) - a' x (e k) : ℝ) : ℂ) with hb
  have hbm : ∀ k, AEStronglyMeasurable (b k) volume := fun k => by
    have : Continuous (b k) := continuous_const.mul (Complex.continuous_ofReal.comp
      ((ha.continuous.clm_apply continuous_const).sub
        (ha'.continuous.clm_apply continuous_const)))
    exact this.aestronglyMeasurable
  have hb4 : ∀ k, eLpNorm (b k) 4 volume ≤ α := by
    intro k
    refine le_trans (le_of_eq ?_) ((Finset.single_le_sum
      (f := fun k => eLpNorm (fun x => a x (e k) - a' x (e k)) 4 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans hα)
    refine eLpNorm_congr_norm_ae (hbm k)
      ((ha.continuous.clm_apply continuous_const).sub
        (ha'.continuous.clm_apply continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [hb, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  -- `𝐃_kδ_K = δ_{kK} + b_k 𝐃'_K u'`
  have hD : ∀ (k : Fin 2) K, covD a (e k) (δ K) =
      fun x => δ (k :: K) x + b k x * iterCovD a' e K u' x := by
    intro k K
    funext x
    have h1 : DifferentiableAt ℝ (iterCovD a e K u) x :=
      (hsm ha hu K).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (iterCovD a' e K u') x :=
      (hsm ha' hu' K).differentiable (by simp) x
    simp only [hδ, hb, iterCovD_cons, covD, fderiv_fun_sub h1 h2,
      sub_apply, Complex.ofReal_sub]
    ring
  have hDle : ∀ (p q : ℝ≥0∞) [ENNReal.HolderTriple 4 q p] (k : Fin 2) K, 1 ≤ p →
      eLpNorm (covD a (e k) (δ K)) p volume ≤
        eLpNorm (δ (k :: K)) p volume + α * eLpNorm (iterCovD a' e K u') q volume := by
    intro p q _ k K hp
    rw [hD k K]
    refine (eLpNorm_add_le hp).trans (add_le_add le_rfl ?_)
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := q) (r := p) (μ := volume)
      (hbm k) (hsm ha' hu' K).continuous.aestronglyMeasurable
    exact h.trans (mul_le_mul' (hb4 k) le_rfl)
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  have h4t : ENNReal.HolderTriple 4 ⊤ 4 := ⟨by simp⟩
  set Z : ℝ≥0∞ := E + α * B with hZ
  have hEZ : E ≤ Z := le_self_add
  -- the `L⁴` bounds of `δ_{KJ}`, `|K| ≤ 1`
  have hfour : ∀ K : List (Fin 2), K.length ≤ 1 →
      eLpNorm (δ (K ++ J)) 4 volume ≤ (C * 5 : ℝ≥0) * Z := by
    intro K hK
    have h2 : eLpNorm (δ (K ++ J)) 2 volume ≤ E := hE K (hK.trans one_le_two)
    have hd : ∀ k, eLpNorm (covD a (e k) (δ (K ++ J))) 2 volume ≤ E + α * B := by
      intro k
      refine (hDle 2 4 k (K ++ J) one_le_two).trans (add_le_add ?_ (mul_le_mul' le_rfl (hB4 K hK)))
      exact hE (k :: K) (by simpa using Nat.succ_le_succ hK)
    refine ((hC a _ ha (hδs (K ++ J))).1 (h2.trans_lt hEt.lt_top)
      fun k => (hd k).trans_lt htop.lt_top).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [Fin.sum_univ_two]
    refine (add_le_add (h2.trans hEZ) (add_le_add (hd 0) (hd 1))).trans ?_
    have e : Z + (Z + Z) = 3 * Z := by ring
    rw [← hZ, e, ENNReal.coe_ofNat]
    exact mul_le_mul' (by norm_num) le_rfl
  have h0 : eLpNorm (δ J) 4 volume ≤ (C * 5 : ℝ≥0) * Z := by
    simpa using hfour [] (by simp)
  have hd : ∀ k, eLpNorm (covD a (e k) (δ J)) 4 volume ≤ (C * 5 : ℝ≥0) * Z + Z := by
    intro k
    refine (hDle 4 ⊤ k J (by norm_num)).trans (add_le_add ?_ ?_)
    · simpa using hfour [k] (by simp)
    · exact (mul_le_mul' le_rfl hBt).trans le_add_self
  have hfin : ((C * 5 : ℝ≥0) : ℝ≥0∞) * Z < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top htop.lt_top
  refine ((hC a _ ha (hδs J)).2 (h0.trans_lt hfin)
    fun k => (hd k).trans_lt (ENNReal.add_lt_top.2 ⟨hfin, htop.lt_top⟩)).trans ?_
  rw [Fin.sum_univ_two]
  refine (mul_le_mul' le_rfl (add_le_add h0 (add_le_add (hd 0) (hd 1)))).trans ?_
  have e1 : (C : ℝ≥0∞) * (((C * 5 : ℝ≥0) : ℝ≥0∞) * Z +
      ((((C * 5 : ℝ≥0) : ℝ≥0∞) * Z + Z) + (((C * 5 : ℝ≥0) : ℝ≥0∞) * Z + Z))) =
      ((C * (3 * (C * 5) + 2) : ℝ≥0) : ℝ≥0∞) * Z := by
    push_cast
    ring
  rw [e1]
  refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
  rw [hM]
  exact le_add_right (mul_le_mul' le_rfl (add_le_add le_self_add le_rfl))

end Magnetic
