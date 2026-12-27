module

public import css_gwp.Picard.SmoothSolution.Limit
import css_gwp.Picard.PathHelmholtz
import css_gwp.Picard.Path.Slices

/-!
# Spatial `L²` bounds up to a finite order, and constant good sequences

Auxiliary calculus for `IsSmoothSolution.isAffinePath` (Section 4 of the paper). `SpaceBound T n f`
says that `f` is smooth on `[0, T] × ℝ²` and that `∂_J f(t)`, `|J| ≤ n`, is bounded in `L²(ℝ²)`
uniformly in `t`. With all orders `n`, such a function has bounded derivatives, so it is a good
constant sequence in the sense of the calculus of Appendix C.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.AffinePathAux

open Magnetic.Iterates

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}

/-- `f` is smooth on the closed slab, and `∂_J f(t)`, `|J| ≤ n`, is bounded in `L²`, uniformly in
`t ∈ [0, T]`. -/
structure SpaceBound (T : ℝ) (n : ℕ) (f : HPlane → F) : Prop where
  smooth : Smooth T f
  bound : ∀ J : List (Fin 2), J.length ≤ n →
    ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T, eLpNorm (fun x : Plane => iterSD J f (t, x)) 2 volume ≤ M

/-- Lowering the order. -/
theorem SpaceBound.mono {n m : ℕ} {f : HPlane → F} (h : SpaceBound T n f) (hm : m ≤ n) :
    SpaceBound T m f :=
  ⟨h.smooth, fun J hJ => h.bound J (hJ.trans hm)⟩

/-- The bounds up to order `n + 1` are the `L²` bound of `f` and the bounds up to order `n` of the
first derivatives. -/
theorem spaceBound_succ {n : ℕ} {f : HPlane → F} (hf : SpaceBound T 0 f)
    (h : ∀ j, SpaceBound T n (sderiv j f)) : SpaceBound T (n + 1) f := by
  refine ⟨hf.smooth, fun J hJ => ?_⟩
  rcases List.eq_nil_or_concat J with rfl | ⟨K, j, rfl⟩
  · exact hf.bound [] (by simp)
  · rw [List.concat_eq_append] at hJ ⊢
    rw [iterSD_concat]
    exact (h j).bound K (by simpa using hJ)

/-- The first derivatives of a function with bounds up to order `n + 1`. -/
theorem SpaceBound.sderiv (hT : 0 < T) {n : ℕ} {f : HPlane → F} (h : SpaceBound T (n + 1) f)
    (j : Fin 2) : SpaceBound T n (Magnetic.sderiv j f) := by
  refine ⟨smooth_sderiv hT h.smooth j, fun J hJ => ?_⟩
  rw [← iterSD_concat]
  exact h.bound _ (by simpa using hJ)

/-- The bounds only depend on the values on the closed slab. -/
theorem SpaceBound.congr {n : ℕ} {f g : HPlane → F} (hf : SpaceBound T n f)
    (h : EqOn g f (cslab T)) : SpaceBound T n g := by
  refine ⟨hf.smooth.congr h, fun J hJ => ?_⟩
  obtain ⟨M, hM⟩ := hf.bound J hJ
  refine ⟨M, fun t ht => ?_⟩
  have e1 : (fun x : Plane => iterSD J g (t, x)) = fun x => iterSD J f (t, x) :=
    funext fun x => iterSD_congr h J ⟨ht, mem_univ x⟩
  rw [e1]
  exact hM t ht

/-- Sums. -/
theorem SpaceBound.add (hT : 0 < T) {n : ℕ} {f g : HPlane → F} (hf : SpaceBound T n f)
    (hg : SpaceBound T n g) : SpaceBound T n fun z => f z + g z := by
  refine ⟨hf.smooth.add hg.smooth, fun J hJ => ?_⟩
  obtain ⟨M, hM⟩ := hf.bound J hJ
  obtain ⟨M', hM'⟩ := hg.bound J hJ
  refine ⟨M + M', fun t ht => ?_⟩
  have e1 : (fun x : Plane => iterSD J (fun z => f z + g z) (t, x)) =
      (fun x => iterSD J f (t, x)) + fun x => iterSD J g (t, x) :=
    funext fun x => iterSD_add hT J hf.smooth hg.smooth ⟨ht, mem_univ x⟩
  rw [e1, ENNReal.coe_add]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hM t ht) (hM' t ht))

/-- Continuous linear maps. -/
theorem SpaceBound.clm (hT : 0 < T) {n : ℕ} {f : HPlane → F} (hf : SpaceBound T n f)
    (L : F →L[ℝ] G) : SpaceBound T n fun z => L (f z) := by
  refine ⟨hf.smooth.continuousLinearMap_comp L, fun J hJ => ?_⟩
  obtain ⟨M, hM⟩ := hf.bound J hJ
  refine ⟨‖L‖₊ * M, fun t ht => ?_⟩
  have e1 : (fun x : Plane => iterSD J (fun z => L (f z)) (t, x)) =
      fun x => L (iterSD J f (t, x)) :=
    funext fun x => iterSD_clm hT L J hf.smooth ⟨ht, mem_univ x⟩
  rw [e1, ENNReal.coe_mul]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (L.continuous.comp_aestronglyMeasurable (aesm_iterSD hT hf.smooth J ht))
    (c := (‖L‖₊ : ℝ)) (g := fun x => iterSD J f (t, x))
    (Eventually.of_forall fun x => by rw [coe_nnNorm]; exact L.le_opNorm _) 2).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul' le_rfl (hM t ht)

/-- Differences. -/
theorem SpaceBound.sub (hT : 0 < T) {n : ℕ} {f g : HPlane → F} (hf : SpaceBound T n f)
    (hg : SpaceBound T n g) : SpaceBound T n fun z => f z - g z :=
  (hf.add hT (hg.clm hT (-ContinuousLinearMap.id ℝ F))).congr
    fun _ _ => sub_eq_add_neg _ _

/-- The product with a function with bounded derivatives. -/
theorem SpaceBound.bilin (hT : 0 < T) (B : F →L[ℝ] G →L[ℝ] H) {n : ℕ} {f : HPlane → F}
    {g : HPlane → G} (hf : SpaceBound T n f) (hg : Conv0 T fun _ : ℕ => g) :
    SpaceBound T n fun z => B (f z) (g z) := by
  have base : ∀ (f : HPlane → F) (g : HPlane → G), SpaceBound T 0 f →
      (Conv0 T fun _ : ℕ => g) → SpaceBound T 0 fun z => B (f z) (g z) := by
    intro f g hf hg
    refine ⟨smooth_bilin B hf.smooth (hg.smooth 0), fun J hJ => ?_⟩
    obtain rfl : J = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hJ)
    obtain ⟨M, hM⟩ := hf.bound [] le_rfl
    obtain ⟨M', hM'⟩ := (hg.uc []).bdd
    refine ⟨‖B‖₊ * M'.toNNReal * M, fun t ht => ?_⟩
    rw [ENNReal.coe_mul]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (aesm_iterSD (f := fun z => B (f z) (g z)) hT
        (smooth_bilin B hf.smooth (hg.smooth 0)) [] ht)
      (c := ((‖B‖₊ * M'.toNNReal : ℝ≥0) : ℝ)) (g := fun x => iterSD [] f (t, x))
      (Eventually.of_forall fun x => ?_) 2).trans ?_
    · have h1 : ‖g (t, x)‖ ≤ (M'.toNNReal : ℝ) :=
        (hM' 0 (t, x) ⟨ht, mem_univ x⟩).trans (Real.le_coe_toNNReal M')
      change ‖B (f (t, x)) (g (t, x))‖ ≤ ((‖B‖₊ * M'.toNNReal : ℝ≥0) : ℝ) * ‖f (t, x)‖
      refine (B.le_opNorm₂ _ _).trans ?_
      rw [NNReal.coe_mul, coe_nnNorm, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg B))
        (norm_nonneg _)
    · rw [ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul' le_rfl (hM t ht)
  induction n generalizing f g with
  | zero => exact base f g hf hg
  | succ n ih =>
    refine spaceBound_succ (base f g (hf.mono (Nat.zero_le _)) hg) fun j => ?_
    exact ((ih (hf.sderiv hT j) hg).add hT
      (ih (hf.mono (Nat.le_succ _)) (hg.sderiv hT j))).congr (sderiv_bilin B hf.smooth
        (hg.smooth 0) j)

/-- A path in `C^∞([0, T]; H^∞)` has bounds of every order. -/
theorem spaceBound_of_hinfPath (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) (n : ℕ) :
    SpaceBound T n f :=
  ⟨hf.1, fun J _ => (hf.iterSD hT J).eLpNorm_slice_le hT⟩

/-- A real function with `L²` bounds of every order has bounded spatial derivatives. -/
theorem conv0_of_spaceBound_real (hT : 0 < T) {f : HPlane → ℝ} (hf : ∀ n, SpaceBound T n f) :
    Conv0 T fun _ : ℕ => f := by
  refine ⟨fun _ => (hf 0).smooth, fun J => ?_⟩
  obtain ⟨C, hC⟩ := norm_le_hNorm_two
  have hb : ∀ K : List (Fin 2), ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => iterSD K f (t, x)) 2 volume ≤ M :=
    fun K => (hf K.length).bound K le_rfl
  choose M hM using hb
  set S : ℝ≥0∞ := ∑ n ∈ Finset.range 3, ∑ K : Fin n → Fin 2, (M (List.ofFn K ++ J) : ℝ≥0∞)
    with hS
  have hStop : S ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top
  have key : ∀ z ∈ cslab T, ‖iterSD J f z‖ ≤ ((C : ℝ≥0∞) * S).toReal := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    set h : Plane → ℝ := fun y => iterSD J f (t, y) with hh
    have hsm : ContDiff ℝ ∞ h := contDiff_slice_closed (smooth_iterSD hT (hf 0).smooth J) ht
    have heq : h = iterD e J fun y => f (t, y) := (iterD_slice_eq_iterSD J f t).symm
    have hle : hNorm 2 h ≤ S := by
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun K _ => ?_
      have e1 : iterD e (List.ofFn K) h = fun y => iterSD (List.ofFn K ++ J) f (t, y) := by
        rw [heq, iterD_iterD, iterD_slice_eq_iterSD]
      rw [e1]
      exact hM _ t ht
    have h1 := (hC h hsm (hle.trans_lt hStop.lt_top) x).trans (mul_le_mul' le_rfl hle)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hStop) h1
    rwa [toReal_eNorm] at h2
  exact ⟨⟨_, fun _ => key⟩, fun u hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

/-- A complex function with `L²` bounds of every order has bounded spatial derivatives. -/
theorem conv0_of_spaceBound_complex (hT : 0 < T) {f : HPlane → ℂ} (hf : ∀ n, SpaceBound T n f) :
    Conv0 T fun _ : ℕ => f := by
  have hre := conv0_of_spaceBound_real hT fun n => (hf n).clm hT Complex.reCLM
  have him := conv0_of_spaceBound_real hT fun n => (hf n).clm hT Complex.imCLM
  refine ((hre.clm hT Complex.ofRealCLM).add hT
    ((him.clm hT Complex.ofRealCLM).clm hT (ContinuousLinearMap.mul ℝ ℂ Complex.I))).congr
    fun _ z _ => ?_
  change f z = ((f z).re : ℂ) + Complex.I * ((f z).im : ℂ)
  rw [mul_comm]
  exact (Complex.re_add_im (f z)).symm

/-- A function with bounds of every order and bounded derivatives is a good constant sequence
without time derivatives. -/
theorem good_zero {f : HPlane → F} (hc : Conv0 T fun _ : ℕ => f) (hf : ∀ n, SpaceBound T n f) :
    Good T 0 fun _ : ℕ => f := by
  refine ⟨hc, fun J => ?_⟩
  obtain ⟨M, hM⟩ := (hf J.length).bound J le_rfl
  exact ⟨M, fun _ => hM⟩

/-- A constant sequence which is good to every order is a path in `C^∞([0, T]; H^∞)`. -/
theorem hinfPath_of_good [CompleteSpace F] (hT : 0 < T) {f : HPlane → F}
    (hf : ∀ m, Good T m fun _ : ℕ => f) : HinfPath T f := by
  have h : slim (fun _ : ℕ => f) = f := funext fun _ => tendsto_const_nhds.limUnder_eq
  have h1 := hinfPath_slim hT hf
  rwa [h] at h1

end Magnetic.AffinePathAux
