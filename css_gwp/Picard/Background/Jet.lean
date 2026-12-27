module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Configurations.SmoothRep
import css_gwp.Magnetic.CovariantIdentities
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.IterD

/-!
# Derivatives of products of covariant derivatives

For a smooth configuration `(a, φ)` on `ℝ²` the partial derivatives of `conj (𝐃_K φ) 𝐃_M φ` are
sums of products of the same kind. Together with the magnetic Gagliardo–Nirenberg inequality this
bounds `‖∇^{(n)} (½(1 - |φ|²))‖_{L²}` by the covariant derivatives of `φ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {a : Fin 2 → Plane → ℝ} {φ : Plane → ℂ}

/-- The connection `conn a` of smooth components is smooth. -/
theorem contDiff_conn_of (ha : ∀ k, ContDiff ℝ ∞ (a k)) : ContDiff ℝ ∞ (conn a) :=
  ContDiff.sum fun k _ => (ha k).smul contDiff_const

/-- Covariant derivatives of a smooth field are smooth. -/
theorem contDiff_iterCovD_conn (ha : ∀ k, ContDiff ℝ ∞ (a k)) (hφ : ContDiff ℝ ∞ φ)
    (J : List (Fin 2)) : ContDiff ℝ ∞ (iterCovD (conn a) e J φ) :=
  contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ (contDiff_conn_of ha).contDiffOn
    hφ.contDiffOn e J)

/-- `∂_J ∂_j` is the derivative along the word `J j`. -/
theorem iterD_concat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F)
    (J : List (Fin 2)) (j : Fin 2) :
    iterD e (J ++ [j]) f = iterD e J (fun x => fderiv ℝ f x (e j)) := by
  rw [iterD_append]; rfl

/-- The `L²` bound of `∂_J (conj (𝐃_K φ) 𝐃_M φ)` from bounds of the products of the same kind. -/
theorem eLpNorm_iterD_pair_le (ha : ∀ k, ContDiff ℝ ∞ (a k)) (hφ : ContDiff ℝ ∞ φ) {c : ℝ≥0∞}
    (J K M : List (Fin 2))
    (h : ∀ K' M' : List (Fin 2), K'.length + M'.length = J.length + K.length + M.length →
      M.length ≤ M'.length → eLpNorm (fun x => conj (iterCovD (conn a) e K' φ x) *
        iterCovD (conn a) e M' φ x) 2 volume ≤ c) :
    eLpNorm (iterD e J fun x => conj (iterCovD (conn a) e K φ x) * iterCovD (conn a) e M φ x)
      2 volume ≤ 2 ^ J.length * c := by
  induction J using List.reverseRecOn generalizing K M with
  | nil => simpa using h K M (by simp) le_rfl
  | append_singleton J j ih =>
    have hs : ∀ K M : List (Fin 2), ContDiff ℝ ∞ fun x =>
        conj (iterCovD (conn a) e K φ x) * iterCovD (conn a) e M φ x := fun K M =>
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
        (contDiff_iterCovD_conn ha hφ K)).mul (contDiff_iterCovD_conn ha hφ M)
    have hd : (fun x => fderiv ℝ (fun y => conj (iterCovD (conn a) e K φ y) *
        iterCovD (conn a) e M φ y) x (e j)) = fun x =>
        conj (iterCovD (conn a) e (j :: K) φ x) * iterCovD (conn a) e M φ x +
          conj (iterCovD (conn a) e K φ x) * iterCovD (conn a) e (j :: M) φ x := by
      funext x
      exact covD_product_rule ((contDiff_iterCovD_conn ha hφ K).differentiable (by simp) x)
        ((contDiff_iterCovD_conn ha hφ M).differentiable (by simp) x) (e j)
    rw [iterD_concat, hd, iterD_fun_add (hs _ _) (hs _ _)]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    have h1 := ih (j :: K) M fun K' M' hl hM => h K' M' (by simp at hl ⊢; omega) hM
    have h2 := ih K (j :: M) fun K' M' hl hM =>
      h K' M' (by simp at hl ⊢; omega) (by simp at hM; omega)
    refine (add_le_add h1 h2).trans_eq ?_
    rw [List.length_append, List.length_singleton, pow_succ]
    ring

/-- `‖𝐃_K φ‖_{L⁴} ≤ C M` for `K ≠ []`, if all `‖𝐃_I φ‖_{L²}`, `1 ≤ |I| ≤ |K| + 1`, are at
most `M`. -/
theorem eLpNorm_four_iterCovD : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ) (φ : Plane → ℂ) (M : ℝ≥0)
    (k : Fin 2) (K : List (Fin 2)), (∀ i, ContDiff ℝ ∞ (a i)) → ContDiff ℝ ∞ φ →
    (∀ I : List (Fin 2), 1 ≤ I.length → I.length ≤ K.length + 2 →
      eLpNorm (iterCovD (conn a) e I φ) 2 volume ≤ M) →
    eLpNorm (iterCovD (conn a) e (k :: K) φ) 4 volume ≤ (C * M : ℝ≥0) := by
  obtain ⟨Cg, hg⟩ := magnetic_gagliardo_nirenberg (n := 2) (j := 1) le_rfl one_le_two
  refine ⟨Cg * 4, fun a φ M k K ha hφ h => ?_⟩
  set Φ := iterCovD (conn a) e K φ with hΦ
  set U : List (Fin 2) → Plane → ℂ := fun I => iterCovD (conn a) e I Φ with hU
  have hUI : ∀ I, U I = iterCovD (conn a) e (I ++ K) φ := fun I => by
    simp only [hU, hΦ, iterCovD_append]
  have hjet : IsCovJet (conn a) 2 Φ U :=
    isCovJet_of_contDiff (contDiff_conn_of ha) (contDiff_iterCovD_conn ha hφ K) 2
  have hA : MemLpLoc (conn a) 2 := by
    intro S hS
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
      (contDiff_conn_of ha).continuous.continuousOn
    exact MemLp.of_bound (contDiff_conn_of ha).continuous.aestronglyMeasurable B
      (ae_restrict_of_forall_mem hS.measurableSet hB)
  have hb : ∀ m, 1 ≤ m → m ≤ 2 → jetNorm U m 2 ≤ (4 * M : ℝ≥0) := by
    intro m h1 h2
    have h3 : jetNorm U m 2 ≤ ∑ _J : Fin m → Fin 2, (M : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun J _ => ?_
      rw [hUI]
      exact h _ (by simp; omega) (by simp; omega)
    refine h3.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul]
    refine mul_le_mul_left ?_ _
    have : (2 : ℕ) ^ m ≤ 4 := (Nat.pow_le_pow_right (by norm_num) h2).trans (by norm_num)
    exact_mod_cast this
  have h4 := hg (conn a) Φ U hA hjet fun m h1 h2 => (hb m h1 h2).trans_lt ENNReal.coe_lt_top
  have e4 : ENNReal.ofReal (2 * ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 4 := by norm_num
  have e5 : (1 - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have e6 : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [e4, e5, e6] at h4
  have h5 : eLpNorm (iterCovD (conn a) e (k :: K) φ) 4 volume ≤ jetNorm U 1 4 := by
    have := Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 => eLpNorm (U (List.ofFn J)) 4 volume)
      (a := fun _ => k) (fun _ _ => zero_le) (Finset.mem_univ (fun _ => k))
    simpa [jetNorm, List.ofFn_succ, hUI] using this
  refine h5.trans (h4.trans ?_)
  have hr : ((4 * M : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) * ((4 * M : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) =
      (4 * M : ℝ≥0) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  calc (Cg : ℝ≥0∞) * jetNorm U 1 2 ^ (1 / 2 : ℝ) * jetNorm U 2 2 ^ (1 / 2 : ℝ)
      ≤ Cg * (((4 * M : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          ((4 * M : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ)) := by
        rw [mul_assoc]
        gcongr
        exacts [hb 1 le_rfl one_le_two, hb 2 one_le_two le_rfl]
    _ = ((Cg * 4 * M : ℝ≥0) : ℝ≥0∞) := by rw [hr, ← ENNReal.coe_mul, ← mul_assoc]

/-- `∂_j ½(1 - |φ|²) = -Re (φ̄ 𝐃_j φ)`. -/
theorem fderiv_charge_eq (hφ : ContDiff ℝ ∞ φ) (j : Fin 2) :
    (fun x => fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) x (e j)) = fun x =>
      -(Complex.reCLM (conj (iterCovD (conn a) e [] φ x) * iterCovD (conn a) e [j] φ x)) := by
  funext x
  have hd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have h1 := covD_product_rule (A := conn a) hd hd (e j)
  have hs : DifferentiableAt ℝ (fun y => conj (φ y) * φ y) x :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x hd).mul hd
  have h2 : (fun y => (1 - ‖φ y‖ ^ 2) / 2) = fun y =>
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Complex.reCLM (conj (φ y) * φ y) := by
    funext y
    rw [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  have h3 : HasFDerivAt (fun y => (1 / 2 : ℝ) - (1 / 2 : ℝ) * Complex.reCLM (conj (φ y) * φ y))
      (-((1 / 2 : ℝ) • Complex.reCLM.comp (fderiv ℝ (fun y => conj (φ y) * φ y) x))) x :=
    ((Complex.reCLM.hasFDerivAt.comp x hs.hasFDerivAt).const_mul (1 / 2 : ℝ)).const_sub _
  rw [h2, h3.fderiv]
  change -((1 / 2 : ℝ) * Complex.reCLM (fderiv ℝ (fun y => conj (φ y) * φ y) x (e j))) =
    -(Complex.reCLM (conj (φ x) * covD (conn a) (e j) φ x))
  rw [h1]
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- `‖∂_J ½(1 - |φ|²)‖_{L²}`, `1 ≤ |J| ≤ N`, is bounded by `‖φ‖_{L^∞} ≤ S` and the covariant
derivatives of orders `1, …, N`, all at most `M`. -/
theorem eLpNorm_iterD_charge_le (N : ℕ) : ∃ C : ℝ≥0 → ℝ≥0 → ℝ≥0,
    ∀ (a : Fin 2 → Plane → ℝ) (φ : Plane → ℂ) (M S : ℝ≥0), (∀ i, ContDiff ℝ ∞ (a i)) →
    ContDiff ℝ ∞ φ → eLpNorm φ ⊤ volume ≤ S →
    (∀ I : List (Fin 2), 1 ≤ I.length → I.length ≤ N →
      eLpNorm (iterCovD (conn a) e I φ) 2 volume ≤ M) →
    ∀ J : List (Fin 2), 1 ≤ J.length → J.length ≤ N →
      eLpNorm (iterD e J fun x => (1 - ‖φ x‖ ^ 2) / 2) 2 volume ≤ C M S := by
  obtain ⟨C4, h4⟩ := eLpNorm_four_iterCovD
  refine ⟨fun M S => 2 ^ N * (S * M + (C4 * M) * (C4 * M)),
    fun a φ M S ha hφ hS h J hJ1 hJ => ?_⟩
  obtain ⟨J', j, rfl⟩ : ∃ J' j, J = J' ++ [j] :=
    (List.eq_nil_or_concat' J).resolve_left (List.ne_nil_of_length_pos hJ1)
  simp only [List.length_append, List.length_singleton] at hJ
  have hsm : ∀ K, AEStronglyMeasurable (iterCovD (conn a) e K φ) volume := fun K =>
    (contDiff_iterCovD_conn ha hφ K).continuous.aestronglyMeasurable
  have hpair : ∀ K' M' : List (Fin 2), K'.length + M'.length = J'.length + 0 + 1 →
      1 ≤ M'.length → eLpNorm (fun x => conj (iterCovD (conn a) e K' φ x) *
        iterCovD (conn a) e M' φ x) 2 volume ≤ (S * M + (C4 * M) * (C4 * M) : ℝ≥0) := by
    intro K' M' hl hM
    have hc : AEStronglyMeasurable (fun x => conj (iterCovD (conn a) e K' φ x)) volume :=
      Complex.continuous_conj.comp_aestronglyMeasurable (hsm K')
    have hn : ∀ p, eLpNorm (fun x => conj (iterCovD (conn a) e K' φ x)) p volume =
        eLpNorm (iterCovD (conn a) e K' φ) p volume := fun p =>
      eLpNorm_congr_norm_ae hc (hsm K') (Eventually.of_forall fun x => RCLike.norm_conj _)
    have hprod : ∀ p q : ℝ≥0∞, ENNReal.HolderTriple p q 2 →
        eLpNorm (fun x => conj (iterCovD (conn a) e K' φ x) *
          iterCovD (conn a) e M' φ x) 2 volume ≤
        eLpNorm (iterCovD (conn a) e K' φ) p volume *
          eLpNorm (iterCovD (conn a) e M' φ) q volume := by
      intro p q hpq
      have := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 2)
        (f := iterCovD (conn a) e M' φ) (φ := fun x => conj (iterCovD (conn a) e K' φ x))
        hc (hsm M')
      rw [hn] at this
      exact this
    rw [ENNReal.coe_add]
    cases K' with
    | nil =>
      refine le_trans ?_ (le_self_add)
      refine (hprod ⊤ 2 inferInstance).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul' hS (h M' hM (by simp at hl; omega))
    | cons i K₁ =>
      refine le_trans ?_ (le_add_self)
      obtain ⟨m, M₁, rfl⟩ := List.exists_cons_of_length_pos hM
      simp only [List.length_cons] at hl
      have h44 : ENNReal.HolderTriple 4 4 2 := by
        refine ⟨?_⟩
        rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      refine (hprod 4 4 h44).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul' (h4 a φ M i K₁ ha hφ fun I h1 h2 => h I h1 (by omega))
        (h4 a φ M m M₁ ha hφ fun I h1 h2 => h I h1 (by omega))
  have hd : ContDiff ℝ ∞ fun x => conj (iterCovD (conn a) e [] φ x) *
      iterCovD (conn a) e [j] φ x :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      (contDiff_iterCovD_conn ha hφ [])).mul (contDiff_iterCovD_conn ha hφ [j])
  have hlin := iterD_clm_comp e (-Complex.reCLM) hd J'
  have he : iterD e (J' ++ [j]) (fun x => (1 - ‖φ x‖ ^ 2) / 2) = fun x =>
      (-Complex.reCLM) (iterD e J' (fun x => conj (iterCovD (conn a) e [] φ x) *
        iterCovD (conn a) e [j] φ x) x) := by
    rw [iterD_concat, fderiv_charge_eq hφ j, ← hlin]
    rfl
  rw [he]
  have hcont := (contDiff_iterD (d := e) hd J').continuous
  have h1 := eLpNorm_iterD_pair_le ha hφ J' [] [j] hpair
  refine (eLpNorm_mono (((-Complex.reCLM).continuous.comp hcont).aestronglyMeasurable)
    fun x => ?_).trans (h1.trans ?_)
  · rw [Function.comp_apply, neg_apply, norm_neg]
    exact Complex.abs_re_le_norm _
  · rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
    exact mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _

end Magnetic
