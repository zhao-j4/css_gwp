module

public import css_gwp.Paradifferential.Box
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import css_gwp.Gauge.GaugeTransform.Regular
import css_gwp.Tension.TimeRegularity.Basic

/-!
# Calculus for `exists_heat_param`: words of derivatives and the norms of the slices

Iterated derivatives `bD` on the closed box, their commutation, the norms `nm` of the space slices,
the sums `SW m k` over the words of length at most `m` with at most `k` derivatives in `s`, and the
Leibniz estimate for products with coefficients in `CbBox`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic.HeatParam

variable {T S : ℝ}

variable {T S : ℝ}

/-- The indices of the directions `∂_s`, `∂_t`, `∂_j`. -/
abbrev Idx := Option (Option (Fin 2))

/-- The index of `∂_j`. -/
abbrev xi (j : Fin 2) : Idx := some (some j)

/-- The iterated derivative on the closed box, for the word `J`. -/
noncomputable def bD (T S : ℝ) : List Idx → (DSpace → ℂ) → DSpace → ℂ
  | [], f => f
  | i :: J, f => dBox T S i (bD T S J f)

/-- The derivative along a concatenated word is the composition of the two derivatives. -/
theorem bD_append (J K : List Idx) (f : DSpace → ℂ) :
    bD T S (J ++ K) f = bD T S J (bD T S K f) := by
  induction J with
  | nil => rfl
  | cons i J ih => simp only [List.cons_append, bD, ih]

/-- `HinfBox` is stable under all iterated derivatives. -/
theorem hinfBox_bD (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℂ} (hf : HinfBox T S f)
    (J : List Idx) : HinfBox T S (bD T S J f) := by
  induction J with
  | nil => exact hf
  | cons i J ih => exact ih.dBox hT hS i

/-- The closed box is contained in the closure of the open box. -/
theorem closed_subset_closure (hT : 0 < T) (hS : 0 < S) : dboxClosed T S ⊆ closure (dbox T S) := by
  unfold dboxClosed dbox slab
  rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]

/-- Continuous functions which agree on the open box agree on the closed box. -/
theorem eqOn_closed (hT : 0 < T) (hS : 0 < S) {f g : DSpace → ℂ}
    (hf : ContinuousOn f (dboxClosed T S)) (hg : ContinuousOn g (dboxClosed T S))
    (h : EqOn f g (dbox T S)) : EqOn f g (dboxClosed T S) :=
  h.of_subset_closure hf hg (dbox_subset_closed T S) (closed_subset_closure hT hS)

/-- Members of `HinfBox` are differentiable up to the boundary. -/
theorem differentiableWithinAt_of_hinfBox {f : DSpace → ℂ} (hf : HinfBox T S f) {z : DSpace}
    (hz : z ∈ dboxClosed T S) : DifferentiableWithinAt ℝ f (dboxClosed T S) z :=
  hf.1.differentiableOn (by simp) z hz

/-- `dBox` only depends on the values on the closed box. -/
theorem dBox_congr (i : Idx) {f g : DSpace → ℂ} (h : EqOn f g (dboxClosed T S)) :
    EqOn (dBox T S i f) (dBox T S i g) (dboxClosed T S) := by
  intro z hz
  simp only [dBox, fderivWithin_congr h (h hz)]

/-- `bD` only depends on the values on the closed box. -/
theorem bD_congr (J : List Idx) {f g : DSpace → ℂ} (h : EqOn f g (dboxClosed T S)) :
    EqOn (bD T S J f) (bD T S J g) (dboxClosed T S) := by
  induction J with
  | nil => exact h
  | cons i J ih => exact dBox_congr i ih

/-- The derivative of a sum. -/
theorem dBox_add (hT : 0 < T) (hS : 0 < S) (i : Idx) {f g : DSpace → ℂ} (hf : HinfBox T S f)
    (hg : HinfBox T S g) : EqOn (dBox T S i fun z => f z + g z)
      (fun z => dBox T S i f z + dBox T S i g z) (dboxClosed T S) := by
  intro z hz
  simp only [dBox]
  rw [fderivWithin_fun_add (uniqueDiffOn_dboxClosed hT hS z hz)
    (differentiableWithinAt_of_hinfBox hf hz) (differentiableWithinAt_of_hinfBox hg hz)]
  rfl

/-- The derivative of a difference. -/
theorem dBox_sub (hT : 0 < T) (hS : 0 < S) (i : Idx) {f g : DSpace → ℂ} (hf : HinfBox T S f)
    (hg : HinfBox T S g) : EqOn (dBox T S i fun z => f z - g z)
      (fun z => dBox T S i f z - dBox T S i g z) (dboxClosed T S) := by
  intro z hz
  simp only [dBox]
  rw [fderivWithin_fun_sub (uniqueDiffOn_dboxClosed hT hS z hz)
    (differentiableWithinAt_of_hinfBox hf hz) (differentiableWithinAt_of_hinfBox hg hz)]
  rfl

/-- The iterated derivative of a sum. -/
theorem bD_add (hT : 0 < T) (hS : 0 < S) (J : List Idx) {f g : DSpace → ℂ} (hf : HinfBox T S f)
    (hg : HinfBox T S g) : EqOn (bD T S J fun z => f z + g z)
      (fun z => bD T S J f z + bD T S J g z) (dboxClosed T S) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons i J ih =>
    exact (dBox_congr i ih).trans
      (dBox_add hT hS i (hinfBox_bD hT hS hf J) (hinfBox_bD hT hS hg J))

/-- The iterated derivative of a difference. -/
theorem bD_sub (hT : 0 < T) (hS : 0 < S) (J : List Idx) {f g : DSpace → ℂ} (hf : HinfBox T S f)
    (hg : HinfBox T S g) : EqOn (bD T S J fun z => f z - g z)
      (fun z => bD T S J f z - bD T S J g z) (dboxClosed T S) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons i J ih =>
    exact (dBox_congr i ih).trans
      (dBox_sub hT hS i (hinfBox_bD hT hS hf J) (hinfBox_bD hT hS hg J))

/-- The product rule up to the boundary. -/
theorem dBox_mul (hT : 0 < T) (hS : 0 < S) (i : Idx) {f g : DSpace → ℂ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (hg : HinfBox T S g) :
    EqOn (dBox T S i fun z => f z * g z)
      (fun z => dBox T S i f z * g z + f z * dBox T S i g z) (dboxClosed T S) := by
  intro z hz
  simp only [dBox]
  rw [fderivWithin_fun_mul (uniqueDiffOn_dboxClosed hT hS z hz)
    (hf.differentiableOn (by simp) z hz) (differentiableWithinAt_of_hinfBox hg hz)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Derivatives commute up to the boundary. -/
theorem dBox_comm (hT : 0 < T) (hS : 0 < S) (i j : Idx) {f : DSpace → ℂ} (hf : HinfBox T S f) :
    EqOn (dBox T S i (dBox T S j f)) (dBox T S j (dBox T S i f)) (dboxClosed T S) :=
  dBox_comm_eqOn hT hS hf.1 i j

/-- The iterated derivative does not depend on the order of the letters of the word. -/
theorem bD_perm (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℂ} (hf : HinfBox T S f) {J K : List Idx}
    (h : J.Perm K) : EqOn (bD T S J f) (bD T S K f) (dboxClosed T S) := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons i _ ih => exact dBox_congr i ih
  | swap i j l => exact dBox_comm hT hS j i (hinfBox_bD hT hS hf l)
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The space derivatives of a slice are the slices of the derivatives, up to the boundary. -/
theorem iterD_slice_bD (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : HinfBox T S g) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (K : List (Fin 2)) :
    (iterD e K fun x : Plane => g (s, (t, x))) =
      fun x => bD T S (K.map xi) g (s, (t, x)) := by
  induction K with
  | nil => rfl
  | cons j K ih =>
    funext x
    have h := hinfBox_bD hT hS hg (K.map xi)
    have hz : ((s, (t, x)) : DSpace) ∈ dboxClosed T S := ⟨hs, ht, mem_univ x⟩
    have h1 := (differentiableWithinAt_of_hinfBox h hz).hasFDerivWithinAt
    have h2 : HasFDerivAt (fun y : Plane => bD T S (K.map xi) g (s, (t, y)))
        ((fderivWithin ℝ (bD T S (K.map xi) g) (dboxClosed T S) (s, (t, x))).comp
          ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane))) x := by
      rw [← hasFDerivWithinAt_univ]
      exact h1.comp x
        ((hasFDerivAt_prodMk_right s (t, x)).comp x
          (hasFDerivAt_prodMk_right t x)).hasFDerivWithinAt
        (fun y _ => show ((s, (t, y)) : DSpace) ∈ dboxClosed T S from ⟨hs, ht, mem_univ y⟩)
    change fderiv ℝ (iterD e K fun x : Plane => g (s, (t, x))) x (e j) = _
    rw [ih, h2.fderiv]
    rfl

/-- Derivatives in `t` and `x` preserve zero data at `s = 0`. -/
theorem dBox_zero_data (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : HinfBox T S g)
    (h0 : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), g (0, y) = 0) (μ : Option (Fin 2)) :
    ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), dBox T S (some μ) g (0, y) = 0 := by
  intro y hy
  have hz : ((0, y) : DSpace) ∈ dboxClosed T S := ⟨⟨le_rfl, hS.le⟩, hy⟩
  have h1 := (differentiableWithinAt_of_hinfBox hg hz).hasFDerivWithinAt
  have h2 := h1.comp y (s := Icc 0 T ×ˢ (univ : Set Plane))
    (hasFDerivAt_prodMk_right (0 : ℝ) y).hasFDerivWithinAt
    (fun w hw => ⟨⟨le_rfl, hS.le⟩, hw⟩)
  have h3 : HasFDerivWithinAt (g ∘ fun w : HPlane => ((0 : ℝ), w)) (0 : HPlane →L[ℝ] ℂ)
      (Icc 0 T ×ˢ (univ : Set Plane)) y :=
    (hasFDerivWithinAt_const (0 : ℂ) y _).congr (fun w hw => h0 w hw) (h0 y hy)
  have h4 := (uniqueDiffOn_closedSlab hT y hy).eq h2 h3
  have h5 : dstx (some μ) = ContinuousLinearMap.inr ℝ ℝ HPlane (dtx μ).2 := by
    cases μ <;> rfl
  have h6 := DFunLike.congr_fun h4 (dtx μ).2
  rw [dBox, h5]
  exact h6

/-- Iterated derivatives in `t` and `x` preserve zero data at `s = 0`. -/
theorem bD_zero_data (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : HinfBox T S g)
    (h0 : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), g (0, y) = 0) (J : List Idx) (hJ : none ∉ J) :
    ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), bD T S J g (0, y) = 0 := by
  induction J with
  | nil => exact h0
  | cons i J ih =>
    rw [List.mem_cons, not_or] at hJ
    obtain ⟨μ, rfl⟩ := Option.ne_none_iff_exists'.1 (Ne.symm hJ.1)
    exact dBox_zero_data hT hS (hinfBox_bD hT hS hg J) (ih hJ.2) μ

/-! ### The norms of the slices -/

/-- `‖g(s, t, ·)‖_{L²}`. -/
noncomputable def nm (g : DSpace → ℂ) (s t : ℝ) : ℝ :=
  (eLpNorm (fun x : Plane => g (s, (t, x))) 2 volume).toReal

/-- The slice norm is nonnegative. -/
theorem nm_nonneg (g : DSpace → ℂ) (s t : ℝ) : 0 ≤ nm g s t := ENNReal.toReal_nonneg

/-- The slices of a member of `HinfBox` are in `L²`, up to the boundary. -/
theorem memLp_slice_box (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : HinfBox T S g) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    MemLp (fun x : Plane => g (s, (t, x))) 2 volume :=
  ((hg.slice hT hS).1 s hs t ht).2 []

/-- The slice norm as an extended nonnegative number. -/
theorem ofReal_nm (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : HinfBox T S g) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal (nm g s t) = eLpNorm (fun x : Plane => g (s, (t, x))) 2 volume :=
  ENNReal.ofReal_toReal (memLp_slice_box hT hS hg hs ht).eLpNorm_ne_top

/-- The slice norm only depends on the values on the closed box. -/
theorem nm_congr {f g : DSpace → ℂ} (h : EqOn f g (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) : nm f s t = nm g s t := by
  have : (fun x : Plane => f (s, (t, x))) = fun x => g (s, (t, x)) :=
    funext fun x => h ⟨hs, ht, mem_univ x⟩
  simp only [nm, this]

/-- The triangle inequality for the slice norm. -/
theorem nm_add_le (hT : 0 < T) (hS : 0 < S) {f g : DSpace → ℂ} (hf : HinfBox T S f)
    (hg : HinfBox T S g) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    nm (fun z => f z + g z) s t ≤ nm f s t + nm g s t := by
  have h1 := memLp_slice_box hT hS hf hs ht
  have h2 := memLp_slice_box hT hS hg hs ht
  have h := eLpNorm_add_le (μ := volume) (f := fun x : Plane => f (s, (t, x)))
    (g := fun x : Plane => g (s, (t, x))) (p := 2) (by norm_num)
  unfold nm
  rw [← ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩) h

/-- The slice norms of a member of `HinfBox` are uniformly bounded. -/
theorem nm_bound (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : HinfBox T S g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, nm g s t ≤ M := by
  obtain ⟨M, hM⟩ := (hg.slice hT hS).2 []
  refine ⟨M, M.2, fun s hs t ht => ?_⟩
  exact ENNReal.toReal_mono ENNReal.coe_ne_top (hM s hs t ht)

/-! ### Words -/

/-- The words of length at most `m` with at most `k` derivatives in `s`. -/
def W (m k : ℕ) : Finset (List Idx) :=
  ((Finset.range (m + 1)).biUnion fun n =>
    (Finset.univ : Finset (Fin n → Idx)).image List.ofFn).filter fun J => J.count none ≤ k

/-- Membership in `W m k`. -/
theorem mem_W {m k : ℕ} {J : List Idx} : J ∈ W m k ↔ J.length ≤ m ∧ J.count none ≤ k := by
  simp only [W, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨n, hn, f, rfl⟩, h⟩
    exact ⟨by rw [List.length_ofFn]; omega, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨J.length, by omega, J.get, List.ofFn_get J⟩, h'⟩

/-- The sum of the norms of the derivatives for the words in `W m k`. -/
noncomputable def SW (T S : ℝ) (m k : ℕ) (g : DSpace → ℂ) (s t : ℝ) : ℝ :=
  ∑ J ∈ W m k, nm (bD T S J g) s t

/-- `SW` is nonnegative. -/
theorem SW_nonneg (m k : ℕ) (g : DSpace → ℂ) (s t : ℝ) : 0 ≤ SW T S m k g s t :=
  Finset.sum_nonneg fun _ _ => nm_nonneg _ _ _

/-- Each term is bounded by the sum `SW`. -/
theorem nm_le_SW {m k : ℕ} {J : List Idx} (h : J.length ≤ m) (h' : J.count none ≤ k)
    (g : DSpace → ℂ) (s t : ℝ) : nm (bD T S J g) s t ≤ SW T S m k g s t :=
  Finset.single_le_sum (f := fun J => nm (bD T S J g) s t) (fun _ _ => nm_nonneg _ _ _)
    (mem_W.2 ⟨h, h'⟩)

/-- `SW` is monotone in the two orders. -/
theorem SW_mono {m m' k k' : ℕ} (h : m ≤ m') (h' : k ≤ k') (g : DSpace → ℂ) (s t : ℝ) :
    SW T S m k g s t ≤ SW T S m' k' g s t := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun _ _ _ => nm_nonneg _ _ _
  rw [mem_W] at hJ ⊢
  exact ⟨hJ.1.trans h, hJ.2.trans h'⟩

/-- `SW` of a derivative is bounded by `SW` of higher order. -/
theorem SW_dBox_le (m k : ℕ) (i : Idx) (g : DSpace → ℂ) (s t : ℝ) :
    SW T S m k (dBox T S i g) s t ≤ SW T S (m + 1) (k + [i].count none) g s t := by
  have h : ∀ J : List Idx, bD T S J (dBox T S i g) = bD T S (J ++ [i]) g := fun J => by
    rw [bD_append]; rfl
  unfold SW
  simp only [h]
  rw [← Finset.sum_image (f := fun J => nm (bD T S J g) s t) (g := fun J => J ++ [i])
    fun a _ b _ hab => List.append_cancel_right hab]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun _ _ _ => nm_nonneg _ _ _
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hJ
  rw [mem_W] at hK ⊢
  rw [List.length_append, List.count_append]
  exact ⟨Nat.add_le_add_right hK.1 1, Nat.add_le_add_right hK.2 _⟩

/-- `SW` of a member of `HinfBox` is uniformly bounded. -/
theorem SW_bound (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : HinfBox T S g) (m k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, SW T S m k g s t ≤ M := by
  choose M hM0 hM using fun J => nm_bound hT hS (hinfBox_bD hT hS hg J)
  exact ⟨∑ J ∈ W m k, M J, Finset.sum_nonneg fun J _ => hM0 J, fun s hs t ht =>
    Finset.sum_le_sum fun J _ => hM J s hs t ht⟩

/-! ### Products with bounded coefficients -/

/-- A bounded smooth coefficient times a member of `HinfBox` is in `HinfBox`. -/
theorem hinfBox_mul (hT : 0 < T) (hS : 0 < S) {a g : DSpace → ℂ} (ha : CbBox T S a)
    (hg : HinfBox T S g) : HinfBox T S fun z => a z * g z :=
  CbBox.bilin_hinf (ContinuousLinearMap.mul ℝ ℂ) hT hS ha hg

/-- A member of `CbBox` is bounded on the closed box. -/
theorem cbBox_bound (hT : 0 < T) (hS : 0 < S) {a : DSpace → ℂ} (ha : CbBox T S a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ dboxClosed T S, ‖a z‖ ≤ M :=
  ha.exists_bound_closed hT hS

/-- The Leibniz estimate. -/
theorem nm_bD_mul_le (hT : 0 < T) (hS : 0 < S) (J : List Idx) {a : DSpace → ℂ}
    (ha : CbBox T S a) : ∃ M : ℝ, 0 ≤ M ∧ ∀ g : DSpace → ℂ, HinfBox T S g →
      ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
        nm (bD T S J fun z => a z * g z) s t ≤ M * SW T S J.length (J.count none) g s t := by
  induction J using List.reverseRecOn generalizing a with
  | nil =>
    obtain ⟨M, hM0, hM⟩ := cbBox_bound hT hS ha
    refine ⟨M, hM0, fun g hg s hs t ht => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (nm_le_SW (J := []) le_rfl le_rfl g s t) hM0)
    have h2 := (memLp_slice_box hT hS hg hs ht).eLpNorm_ne_top
    have h : eLpNorm (fun x : Plane => a (s, (t, x)) * g (s, (t, x))) 2 volume ≤
        ENNReal.ofReal M * eLpNorm (fun x : Plane => g (s, (t, x))) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (memLp_slice_box hT hS (hinfBox_mul hT hS ha hg) hs ht).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_) 2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _ ⟨hs, ht, mem_univ x⟩) (norm_nonneg _)
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at this
  | append_singleton J i ih =>
    obtain ⟨M, hM0, hM⟩ := ih (a := dBox T S i a) (ha.dBox hT hS i)
    obtain ⟨M', hM0', hM'⟩ := ih ha
    refine ⟨M + M', add_nonneg hM0 hM0', fun g hg s hs t ht => ?_⟩
    have h1 := hinfBox_mul hT hS (ha.dBox hT hS i) hg
    have h2 := hinfBox_mul hT hS ha (hg.dBox hT hS i)
    have heq : EqOn (bD T S (J ++ [i]) fun z => a z * g z)
        (fun z => bD T S J (fun w => dBox T S i a w * g w) z +
          bD T S J (fun w => a w * dBox T S i g w) z) (dboxClosed T S) := by
      rw [bD_append]
      exact (bD_congr J (dBox_mul hT hS i ha.1 hg)).trans (bD_add hT hS J h1 h2)
    rw [nm_congr heq hs ht, add_mul]
    refine (nm_add_le hT hS (hinfBox_bD hT hS h1 J) (hinfBox_bD hT hS h2 J) hs ht).trans
      (add_le_add ?_ ?_)
    · refine (hM g hg s hs t ht).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      exact SW_mono (by simp) (by simp [List.count_append]) g s t
    · refine (hM' _ (hg.dBox hT hS i) s hs t ht).trans (mul_le_mul_of_nonneg_left ?_ hM0')
      refine (SW_dBox_le _ _ i g s t).trans_eq ?_
      rw [List.length_append, List.count_append]
      rfl

end Magnetic.HeatParam

