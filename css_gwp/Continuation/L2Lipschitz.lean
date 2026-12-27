module

public import css_gwp.Continuation.L2Lipschitz.Basic
public import css_gwp.Continuation.L2Lipschitz.Bounds
import css_gwp.Continuation.L2Lipschitz.Classes
public import css_gwp.Continuation.Comparable
import css_gwp.Continuation.AbstractEnergy
import css_gwp.Continuation.Commutator
import css_gwp.Picard.Path.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuity in time of the fields of a smooth solution

Facts on a smooth solution `(A, φ)` of (CSS), used for Lemma 4.5, Proposition 4.7 and
Proposition 4.8 of the paper.

## Main statements

* `eLpNorm_sub_le_of_deriv_le` (file `L2Lipschitz.Basic`): `‖∂_t w‖_{L²} ≤ M` implies
  `‖w(s) - w(t)‖_{L²} ≤ |s - t| M`.
* `IsSmoothSolution.exists_norm_iterCovD_le`, `IsSmoothSolution.exists_norm_iterD_slG_le` (file
  `L2Lipschitz.Bounds`): pointwise bounds, uniform on `[0, T]`, for `𝐃_J φ` and `∂_J G`.
* `IsSmoothSolution.exists_lipschitz_iterCovD`: `𝐃_J φ(t) - 𝐃_J φ(s)` is in `L²` and Lipschitz in
  `(s, t)`, for every word `J` (including the empty one).
* `IsSmoothSolution.hasDerivAt_integral_iterCovD`: Lemma 4.5 applied to `u = 𝐃_J φ`, `J ≠ []`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-! ### Continuity of `𝐃_J φ` in `L²` -/

/-- At interior times the space-time derivatives `𝐃_J φ` are those of the time slices. -/
private theorem IsSmoothSolution.iterCovD_eq_slice (h : IsSmoothSolution lam T A φ X) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (J : List (Fin 2)) (x : Plane) :
    iterCovD A ex J φ (t, x) = iterCovD (sliceA A t) e J (sl φ t) x := by
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  exact iterCovD_slice (h.smooth_A.mono hK) (h.smooth_φ.mono hK) ht J x

private theorem IsSmoothSolution.small_iterCovD (h : IsSmoothSolution lam T A φ X)
    {J : List (Fin 2)} (hJ : J ≠ []) :
    TimeL2Bdd T fun t x => iterCovD (sliceA A t) e J (sl φ t) x := by
  obtain ⟨M, hM⟩ := h.exists_slice_bounds J.length
  exact ⟨M, ENNReal.coe_ne_top, fun t ht => (hM t (Ioo_subset_Icc_self ht)).2.2 J hJ le_rfl⟩

/-- `(lam/2)(1 - |φ|²) 𝐃_J φ` is bounded in `L²`. -/
private theorem IsSmoothSolution.small_potential_mul (h : IsSmoothSolution lam T A φ X)
    (J : List (Fin 2)) : TimeL2Bdd T fun t x =>
      ((lam / 2 * (1 - ‖sl φ t x‖ ^ 2) : ℝ) : ℂ) * iterCovD (sliceA A t) e J (sl φ t) x := by
  obtain ⟨M, hM⟩ := h.exists_slice_bounds 0
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterCovD_le J
  have hg : TimeL2Bdd T fun t x => ((1 - ‖sl φ t x‖ ^ 2 : ℝ) : ℂ) := by
    refine ⟨M, ENNReal.coe_ne_top, fun t ht => le_trans ?_ (hM t (Ioo_subset_Icc_self ht)).1⟩
    have hc : Continuous fun x => 1 - ‖sl φ t x‖ ^ 2 :=
      continuous_const.sub ((h.contDiff_sl (Ioo_subset_Icc_self ht)).continuous.norm.pow 2)
    exact eLpNorm_mono (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      fun x => (Complex.norm_real _).le
  refine hg.of_le_mul (B := |lam / 2| * B) (fun t ht => ?_) fun t ht x => ?_
  · have hs := (h.contDiff_sl (Ioo_subset_Icc_self ht)).continuous
    exact (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_const.sub (hs.norm.pow 2)))).mul
      (h.contDiff_iterCovD_sl (Ioo_subset_Icc_self ht) J).continuous
  · rw [norm_mul, Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hB t (Ioo_subset_Icc_self ht) x) (abs_nonneg _)) (norm_nonneg _)

/-- The left side of the equation for `𝐃_J φ` in Lemma 4.6. -/
private noncomputable def resOp (lam : ℝ) (A : HConn) (φ : HPlane → ℂ) (J : List (Fin 2))
    (z : HPlane) : ℂ :=
  Complex.I * covD A es (iterCovD A ex J φ) z + covLap A ex (iterCovD A ex J φ) z +
    ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * iterCovD A ex J φ z

private theorem IsSmoothSolution.bdd_iterCovD (h : IsSmoothSolution lam T A φ X)
    (J : List (Fin 2)) : TimeBdd T fun t x => iterCovD (sliceA A t) e J (sl φ t) x := by
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterCovD_le J
  exact ⟨fun t ht => (h.contDiff_iterCovD_sl (Ioo_subset_Icc_self ht) J).continuous,
    B, hB0, fun t ht x => hB t (Ioo_subset_Icc_self ht) x⟩

/-- The space-time derivatives of the Gauss tension field are those of its time slices. -/
private theorem IsSmoothSolution.iterD_gauss_eq_slice (h : IsSmoothSolution lam T A φ X) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (K : List (Fin 2)) (x : Plane) :
    iterD ex K (gaussTension φ (magField A)) (t, x) = iterD e K (slG A φ t) x := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hF : ContDiffOn ℝ ∞ (magField A) (slab T) := fun z hz =>
    (contDiffAt_curv (m := ∞) (hA.contDiffAt (hopen.mem_nhds hz)) le_rfl _ _).contDiffWithinAt
  have hG : ContDiffOn ℝ ∞ (gaussTension φ (magField A)) (slab T) :=
    ((contDiffOn_const.sub ((h.smooth_φ.mono hK).norm_sq ℝ)).div_const 2).sub hF
  have heq : (fun y : Plane => gaussTension φ (magField A) (t, y)) = slG A φ t := by
    funext y
    rw [slG, gaussTension, gaussTension, curv_sliceA_eq_magField
      ((hA.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ y⟩)).differentiableAt (by simp))]
    rfl
  rw [iterD_slice hG ht K x, heq]

/-- On `(0, T)` the Gauss tension field of the slices does not depend on time. -/
private theorem IsSmoothSolution.slG_eq (h : IsSmoothSolution lam T A φ X) {s t : ℝ}
    (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) : slG A φ s = slG A φ t := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hF : ContDiffOn ℝ ∞ (magField A) (slab T) := fun z hz =>
    (contDiffAt_curv (m := ∞) (hA.contDiffAt (hopen.mem_nhds hz)) le_rfl _ _).contDiffWithinAt
  have hG : ContDiffOn ℝ ∞ (gaussField A φ) (slab T) :=
    ((contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2).sub hF
  have h0 := transport_gauss hopen (hA.of_le (WithTop.coe_le_coe.2 le_top))
    (hφ.of_le (WithTop.coe_le_coe.2 le_top)) h.eq
  have heq : ∀ r ∈ Ioo 0 T, slG A φ r = fun y => gaussField A φ (r, y) := by
    intro r hr
    funext y
    rw [gaussField, slG, gaussTension, gaussTension, curv_sliceA_eq_magField
      ((hA.contDiffAt (hopen.mem_nhds ⟨hr, mem_univ y⟩)).differentiableAt (by simp))]
    rfl
  rw [heq s hs, heq t ht]
  funext x
  have hd : ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => gaussField A φ (r, x)) 0 r := by
    intro r hr
    have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
    have h1 := ((hG.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => ((r, x) : HPlane)) es r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
    have h3 := h1.comp_hasDerivAt r h2
    rwa [h0 _ hz] at h3
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

/-- The right side of the equation for `𝐃_J φ` is bounded in `L²`. -/
private theorem IsSmoothSolution.small_resOp (h : IsSmoothSolution lam T A φ X)
    (J : List (Fin 2)) : TimeL2Bdd T fun t x => resOp lam A φ J (t, x) := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  rcases eq_or_ne J [] with rfl | hJ
  · refine ⟨0, ENNReal.zero_ne_top, fun t ht => ?_⟩
    have h0 : (fun x : Plane => resOp lam A φ [] (t, x)) = 0 := by
      funext x
      exact (h.eq (t, x) ⟨ht, mem_univ x⟩).schrodinger
    change eLpNorm (fun x : Plane => resOp lam A φ [] (t, x)) 2 volume ≤ 0
    rw [h0, eLpNorm_zero]
  have hpos : 0 < J.length := List.length_pos_iff.2 hJ
  obtain ⟨c₁, c₂, c₃, h1, h2, h3, heq⟩ := higher_schrodinger lam J
  have hD := h.bdd_iterCovD
  have hG : ∀ K, TimeBdd T (fun t x => ((iterD e K (slG A φ t) x : ℝ) : ℂ)) ∧
      TimeL2Bdd T fun t x => ((iterD e K (slG A φ t) x : ℝ) : ℂ) := by
    intro K
    obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterD_slG_le K
    obtain ⟨M, hM⟩ := h.exists_slice_bounds K.length
    have hc : ∀ t ∈ Ioo 0 T, Continuous fun x => ((iterD e K (slG A φ t) x : ℝ) : ℂ) :=
      fun t ht => Complex.continuous_ofReal.comp
        (h.contDiff_iterD_slG (Ioo_subset_Icc_self ht) K).continuous
    refine ⟨⟨hc, B, hB0, fun t ht x => ?_⟩, M, ENNReal.coe_ne_top, fun t ht => ?_⟩
    · rw [Complex.norm_real]
      exact hB t (Ioo_subset_Icc_self ht) x
    · exact (eLpNorm_mono (hc t ht).aestronglyMeasurable fun x => (Complex.norm_real _).le).trans
        ((hM t (Ioo_subset_Icc_self ht)).2.1 K le_rfl)
  have s1 := TimeL2Bdd.finsupp_sum (T := T) c₁ (fun K t x => iterCovD (sliceA A t) e K (sl φ t) x)
    fun K hK' => h.small_iterCovD (List.length_pos_iff.1 (by rw [h1 K hK']; exact hpos))
  have s2 := TimeL2Bdd.finsupp_sum (T := T) c₂ (fun τ t x =>
    conj (iterCovD (sliceA A t) e τ.1 (sl φ t) x) * iterCovD (sliceA A t) e τ.2.1 (sl φ t) x *
      iterCovD (sliceA A t) e τ.2.2 (sl φ t) x) fun τ hτ => by
    have hlen := h2 τ hτ
    have ha := (hD τ.1).conj
    by_cases hc : τ.2.2 = []
    · refine TimeL2Bdd.mul_right (ha.mul (hD τ.2.1)) (hD τ.2.2) ?_
      by_cases hb : τ.2.1 = []
      · refine TimeL2Bdd.mul_right ha (hD τ.2.1) (TimeL2Bdd.conj (hD τ.1) (h.small_iterCovD ?_))
        refine List.length_pos_iff.1 ?_
        rw [hb, hc, List.length_nil] at hlen
        omega
      · exact TimeL2Bdd.mul_left ha (hD τ.2.1) (h.small_iterCovD hb)
    · exact TimeL2Bdd.mul_left (ha.mul (hD τ.2.1)) (hD τ.2.2) (h.small_iterCovD hc)
  have s3 := TimeL2Bdd.finsupp_sum (T := T) c₃ (fun τ t x =>
    ((iterD e τ.1 (slG A φ t) x : ℝ) : ℂ) * iterCovD (sliceA A t) e τ.2 (sl φ t) x)
    fun τ _ => TimeL2Bdd.mul_right (hG τ.1).1 (hD τ.2) (hG τ.1).2
  obtain ⟨M, hM, hb⟩ := (s1.add s2).add s3
  refine ⟨M, hM, fun t ht => le_trans (le_of_eq ?_) (hb t ht)⟩
  congr 1
  funext x
  change resOp lam A φ J (t, x) = _
  unfold resOp
  rw [heq (slab T) A φ hopen (h.smooth_A.mono hK) (h.smooth_φ.mono hK) h.eq (t, x)
    ⟨ht, mem_univ x⟩]
  simp only [h.iterCovD_eq_slice ht, h.iterD_gauss_eq_slice ht, mul_assoc, Finsupp.sum]

/-- `∂_t 𝐃_J φ` is bounded in `L²`, hence `𝐃_J φ` is Lipschitz in time with values in `L²`. -/
private theorem IsSmoothSolution.small_deriv_iterCovD (h : IsSmoothSolution lam T A φ X)
    (K : List (Fin 2)) : TimeL2Bdd T fun t x => fderiv ℝ (iterCovD A ex K φ) (t, x) es := by
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterCovD_le K
  have hDt : TimeL2Bdd T fun t x => covD A es (iterCovD A ex K φ) (t, x) := by
    have hL : TimeL2Bdd T fun t x => iterCovD (sliceA A t) e (0 :: 0 :: K) (sl φ t) x +
        iterCovD (sliceA A t) e (1 :: 1 :: K) (sl φ t) x :=
      (h.small_iterCovD (by simp)).add (h.small_iterCovD (by simp))
    obtain ⟨M, hM, hb⟩ := (((h.small_resOp K).add (hL.const_mul (-1))).add
      ((h.small_potential_mul K).const_mul (-1))).const_mul (-Complex.I)
    refine ⟨M, hM, fun t ht => le_trans (le_of_eq ?_) (hb t ht)⟩
    congr 1
    funext x
    have hlap : covLap A ex (iterCovD A ex K φ) (t, x) =
        iterCovD (sliceA A t) e (0 :: 0 :: K) (sl φ t) x +
          iterCovD (sliceA A t) e (1 :: 1 :: K) (sl φ t) x := by
      rw [covLap, Fin.sum_univ_two, ← h.iterCovD_eq_slice ht, ← h.iterCovD_eq_slice ht]
      rfl
    simp only [resOp]
    rw [hlap, h.iterCovD_eq_slice ht K x, show φ (t, x) = sl φ t x from rfl]
    linear_combination (covD A es (iterCovD A ex K φ) (t, x)) * Complex.I_mul_I
  have hAt : TimeL2Bdd T fun t x => Complex.I * (A (t, x) es : ℂ) *
      iterCovD (sliceA A t) e K (sl φ t) x := by
    have hc : ∀ t ∈ Ioo 0 T, Continuous fun x : Plane => (A (t, x) es : ℂ) := fun t ht =>
      Complex.continuous_ofReal.comp
        (((contDiff_timeSlice h.smooth_A (Ioo_subset_Icc_self ht)).continuous).clm_apply
          continuous_const)
    obtain ⟨N, hN, hNb⟩ := h.potential_t []
    have hAs : TimeL2Bdd T fun t x => (A (t, x) es : ℂ) :=
      ⟨N, hN, fun t ht => (eLpNorm_mono (hc t ht).aestronglyMeasurable
        fun x => (Complex.norm_real _).le).trans (hNb t ht)⟩
    refine hAs.of_le_mul (B := B) (fun t ht => (continuous_const.mul (hc t ht)).mul
      (h.contDiff_iterCovD_sl (Ioo_subset_Icc_self ht) K).continuous) fun t ht x => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB t (Ioo_subset_Icc_self ht) x) (norm_nonneg _)
  obtain ⟨M, hM, hb⟩ := hDt.add hAt
  refine ⟨M, hM, fun t ht => le_trans (le_of_eq ?_) (hb t ht)⟩
  congr 1
  funext x
  simp only [covD_apply, h.iterCovD_eq_slice ht K x]
  ring

/-- `𝐃_J φ(s) - 𝐃_J φ(t)` is in `L²` with norm at most `M |s - t|`, for `s, t ∈ [0, T]` and every
word `J`, including the empty one. -/
theorem IsSmoothSolution.exists_lipschitz_iterCovD (h : IsSmoothSolution lam T A φ X) (hT : 0 < T)
    (J : List (Fin 2)) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => iterCovD (sliceA A s) e J (sl φ s) x -
        iterCovD (sliceA A t) e J (sl φ t) x) 2 volume ≤ ENNReal.ofReal |s - t| * M := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  -- a representative which is smooth up to the ends of the time interval
  obtain ⟨W, hW, hWeq⟩ : ∃ W : HPlane → ℂ, ContDiffOn ℝ ∞ W (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Icc 0 T, ∀ x, W (t, x) = iterCovD (sliceA A t) e J (sl φ t) x := by
    induction J with
    | nil => exact ⟨φ, h.smooth_φ, fun _ _ _ => rfl⟩
    | cons j J ih =>
      obtain ⟨W, hW, hWeq⟩ := ih
      refine ⟨fun z => dSlab T (some j) W z - Complex.I * (A z (ex j) : ℂ) * W z, ?_, ?_⟩
      · refine (contDiffOn_dSlab hT hW _).sub ((contDiffOn_const.mul ?_).mul hW)
        exact Complex.ofRealCLM.contDiff.comp_contDiffOn (h.smooth_A.clm_apply contDiffOn_const)
      · intro t ht x
        have hmaps : MapsTo (fun y : Plane => ((t, y) : HPlane)) univ (Icc 0 T ×ˢ univ) :=
          fun y _ => ⟨ht, mem_univ y⟩
        have h1 := ((hW.differentiableOn (by simp)) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt.comp
          x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt hmaps
        have h2 : (fun y => W (t, y)) = iterCovD (sliceA A t) e J (sl φ t) := funext (hWeq t ht)
        rw [hasFDerivWithinAt_univ, Function.comp_def, h2] at h1
        have h3 : dSlab T (some j) W (t, x) =
            fderiv ℝ (iterCovD (sliceA A t) e J (sl φ t)) x (e j) := by
          rw [h1.fderiv]
          rfl
        rw [iterCovD_cons, covD_apply]
        simp only [h3, hWeq t ht x, sliceA_apply]
        rfl
  have hWs : ContDiffOn ℝ 1 W (slab T) := (hW.mono hK).of_le (WithTop.coe_le_coe.2 le_top)
  have hEq : EqOn W (iterCovD A ex J φ) (slab T) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    rw [hWeq t (Ioo_subset_Icc_self ht) x, h.iterCovD_eq_slice ht J x]
  obtain ⟨M, hM, hb⟩ := h.small_deriv_iterCovD J
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have h4 := eLpNorm_sub_le_of_deriv_le_Icc hT hW.continuousOn hWs hM (fun τ hτ => ?_) hs ht
  · simpa only [hWeq s hs, hWeq t ht] using h4
  refine le_trans (le_of_eq ?_) (hb τ hτ)
  congr 1
  funext x
  rw [(hEq.eventuallyEq_of_mem (hopen.mem_nhds ⟨hτ, mem_univ x⟩)).fderiv_eq]

/-- The right side of the equation for `𝐃_J φ` is bounded and Lipschitz in time with
values in `L²`. -/
private theorem IsSmoothSolution.good_resOp (h : IsSmoothSolution lam T A φ X) (hT : 0 < T)
    (J : List (Fin 2)) : TimeLip T fun t x => resOp lam A φ J (t, x) := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨c₁, c₂, c₃, h1, h2, h3, heq⟩ := higher_schrodinger lam J
  have hD : ∀ K, TimeLip T fun t x => iterCovD (sliceA A t) e K (sl φ t) x := by
    intro K
    obtain ⟨M, hM, hb⟩ := h.exists_lipschitz_iterCovD hT K
    exact ⟨h.bdd_iterCovD K, M, hM, fun s hs t ht =>
      hb s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)⟩
  have hG : ∀ K, TimeLip T fun t x => ((iterD e K (slG A φ t) x : ℝ) : ℂ) := by
    intro K
    obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterD_slG_le K
    refine TimeLip.of_const (fun t ht => Complex.continuous_ofReal.comp
      (h.contDiff_iterD_slG (Ioo_subset_Icc_self ht) K).continuous)
      ⟨B, hB0, fun t ht x => ?_⟩ fun s hs t ht => by rw [h.slG_eq hs ht]
    rw [Complex.norm_real]
    exact hB t (Ioo_subset_Icc_self ht) x
  have s1 := TimeLip.finsupp_sum (T := T) c₁ (fun K t x => iterCovD (sliceA A t) e K (sl φ t) x)
    fun K _ => hD K
  have s2 := TimeLip.finsupp_sum (T := T) c₂ (fun τ t x =>
    conj (iterCovD (sliceA A t) e τ.1 (sl φ t) x) * iterCovD (sliceA A t) e τ.2.1 (sl φ t) x *
      iterCovD (sliceA A t) e τ.2.2 (sl φ t) x) fun τ _ =>
    ((hD τ.1).conj.mul (hD τ.2.1)).mul (hD τ.2.2)
  have s3 := TimeLip.finsupp_sum (T := T) c₃ (fun τ t x =>
    ((iterD e τ.1 (slG A φ t) x : ℝ) : ℂ) * iterCovD (sliceA A t) e τ.2 (sl φ t) x)
    fun τ _ => (hG τ.1).mul (hD τ.2)
  have hs := (s1.add s2).add s3
  have hval : ∀ t ∈ Ioo 0 T, (fun x => resOp lam A φ J (t, x)) = fun x =>
      (c₁.sum fun K w => w * iterCovD (sliceA A t) e K (sl φ t) x) +
      (c₂.sum fun τ w => w * (conj (iterCovD (sliceA A t) e τ.1 (sl φ t) x) *
        iterCovD (sliceA A t) e τ.2.1 (sl φ t) x *
        iterCovD (sliceA A t) e τ.2.2 (sl φ t) x)) +
      c₃.sum fun τ w => w * (((iterD e τ.1 (slG A φ t) x : ℝ) : ℂ) *
        iterCovD (sliceA A t) e τ.2 (sl φ t) x) := by
    intro t ht
    funext x
    rw [resOp, heq (slab T) A φ hopen (h.smooth_A.mono hK) (h.smooth_φ.mono hK) h.eq (t, x)
      ⟨ht, mem_univ x⟩]
    simp only [h.iterCovD_eq_slice ht, h.iterD_gauss_eq_slice ht, mul_assoc, Finsupp.sum]
  obtain ⟨L, hL, hLb⟩ := hs.lip
  obtain ⟨B, hB0, hB⟩ := hs.bdd
  refine ⟨⟨fun t ht => ?_, B, hB0, fun t ht x => ?_⟩, L, hL, fun s hs' t ht => ?_⟩
  · rw [hval t ht]
    exact hs.cont t ht
  · rw [congrFun (hval t ht) x]
    exact hB t ht x
  · simp only [congrFun (hval s hs'), congrFun (hval t ht)]
    exact hLb s hs' t ht

/-! ### Lemma 4.5 for `𝐃_J φ` -/

/-- A family which is Lipschitz in time in `L²` is continuous in time in `L²`. -/
private theorem tendsto_of_lipschitz {T t : ℝ} (ht : t ∈ Ioo 0 T) {v : ℝ → Plane → ℂ}
    {L : ℝ≥0∞} (hL : L ≠ ⊤) (h : ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x => v s x - v t x) 2 volume ≤ ENNReal.ofReal |s - t| * L) :
    Tendsto (fun s => eLpNorm (fun x => v s x - v t x) 2 volume) (𝓝 t) (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t| * L) (𝓝 t) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t|) (𝓝 t) (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 t)).sub_const t).abs
      simpa using h2
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact h s hs t ht

/-- Lemma 4.5 applied to `u = 𝐃_J φ`, `J ≠ []`: `‖𝐃_J φ(t)‖²_{L²}` is differentiable in `t`, with
derivative `2 ∫ Im(ū f) dx` and `|d/dt| ≤ 2 ‖u‖ ‖f‖`, where `f` is the left side of the equation of
Lemma 4.6 for `𝐃_J φ`. -/
theorem IsSmoothSolution.hasDerivAt_integral_iterCovD (h : IsSmoothSolution lam T A φ X)
    {J : List (Fin 2)} (hJ : J ≠ []) {t : ℝ} (ht : t ∈ Ioo 0 T) {f : HPlane → ℂ}
    (hf : ∀ z ∈ slab T, Complex.I * covD A es (iterCovD A ex J φ) z +
      covLap A ex (iterCovD A ex J φ) z +
      ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * iterCovD A ex J φ z = f z) :
    HasDerivAt (fun s => ∫ x, ‖iterCovD (sliceA A s) e J (sl φ s) x‖ ^ 2)
        (2 * ∫ x, (conj (iterCovD A ex J φ (t, x)) * f (t, x)).im) t ∧
      |deriv (fun s => ∫ x, ‖iterCovD (sliceA A s) e J (sl φ s) x‖ ^ 2) t| ≤
        2 * (eLpNorm (iterCovD (sliceA A t) e J (sl φ t)) 2 volume).toReal *
          (eLpNorm (fun x : Plane => f (t, x)) 2 volume).toReal := by
  have hT : 0 < T := ht.1.trans ht.2
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hslice : ∀ s ∈ Ioo 0 T, (fun x : Plane => iterCovD A ex J φ (s, x)) =
      iterCovD (sliceA A s) e J (sl φ s) := fun s hs => funext (h.iterCovD_eq_slice hs J)
  have hfs : ∀ s ∈ Ioo 0 T, (fun x : Plane => f (s, x)) = fun x => resOp lam A φ J (s, x) :=
    fun s hs => funext fun x => (hf (s, x) ⟨hs, mem_univ x⟩).symm
  have hgood := h.good_resOp hT J
  obtain ⟨Mu, hMu, hub⟩ := h.small_iterCovD hJ
  obtain ⟨Mf, hMf, hfb⟩ := h.small_resOp J
  obtain ⟨Lu, hLu, hulip⟩ := h.exists_lipschitz_iterCovD hT J
  obtain ⟨Lf, hLf, hflip⟩ := hgood.lip
  have hD : ∀ j, TimeL2Bdd T fun s x => iterCovD (sliceA A s) e (j :: J) (sl φ s) x :=
    fun j => h.small_iterCovD (List.cons_ne_nil _ _)
  have key := abstract_energy (T := T) (A := A) (V := fun z => lam / 2 * (1 - ‖φ z‖ ^ 2))
    (u := iterCovD A ex J φ) (f := f) (hA.of_le (WithTop.coe_le_coe.2 le_top))
    ((contDiffOn_iterCovD hopen hA hφ ex J).of_le (WithTop.coe_le_coe.2 le_top)) hf
    (fun s hs => by
      rw [hslice s hs]
      exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hub s hs).trans_lt hMu.lt_top))
    (fun s hs => by
      rw [hfs s hs]
      exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hfb s hs).trans_lt hMf.lt_top))
    (fun r hr => by
      obtain ⟨M0, hM0, h0⟩ := hD 0
      obtain ⟨M1, hM1, h1⟩ := hD 1
      refine ⟨M0 + M1, ENNReal.add_ne_top.2 ⟨hM0, hM1⟩, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs j
      have heq : (fun x : Plane => covD A (ex j) (iterCovD A ex J φ) (s, x)) =
          iterCovD (sliceA A s) e (j :: J) (sl φ s) :=
        funext (h.iterCovD_eq_slice hs (j :: J))
      rw [heq]
      fin_cases j
      exacts [(h0 s hs).trans le_self_add, (h1 s hs).trans le_add_self])
    (fun r hr => by
      refine tendsto_of_lipschitz (v := fun s x => iterCovD A ex J φ (s, x)) hr hLu
        fun a ha b hb => ?_
      simp only [h.iterCovD_eq_slice ha, h.iterCovD_eq_slice hb]
      exact hulip a (Ioo_subset_Icc_self ha) b (Ioo_subset_Icc_self hb))
    (fun r hr => by
      refine tendsto_of_lipschitz (v := fun s x => f (s, x)) hr hLf fun a ha b hb => ?_
      simp only [congrFun (hfs a ha), congrFun (hfs b hb)]
      exact hflip a ha b hb) t ht
  have hcongr : (fun s => ∫ x, ‖iterCovD (sliceA A s) e J (sl φ s) x‖ ^ 2) =ᶠ[𝓝 t]
      fun s => ∫ x : Plane, ‖iterCovD A ex J φ (s, x)‖ ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp only [h.iterCovD_eq_slice hs]
  refine ⟨key.1.congr_of_eventuallyEq hcongr, ?_⟩
  rw [hcongr.deriv_eq, ← hslice t ht]
  exact key.2

end Magnetic
