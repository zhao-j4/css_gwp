module

public import css_gwp.Magnetic.Covariant.Iterated
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import css_gwp.Picard.Contraction.Basic

/-!
# Bounded, `L²` bounded and `L²` Lipschitz families

Closure properties of families `t ↦ v(t)` of functions on `ℝ²`, for `t ∈ (0, T)`: uniformly bounded
(`TimeBdd`), uniformly bounded in `L²` (`TimeL2Bdd`), and bounded and Lipschitz in time with respect
to the `L²` distance (`TimeLip`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {T : ℝ}

/-! ### Three classes of families of functions -/

/-- Families of functions on `(0, T)` which are continuous and uniformly bounded. -/
structure TimeBdd (T : ℝ) (v : ℝ → Plane → ℂ) : Prop where
  cont : ∀ t ∈ Ioo 0 T, Continuous (v t)
  bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo 0 T, ∀ x, ‖v t x‖ ≤ B

/-- Bounded families which are Lipschitz in time with respect to the `L²` distance. -/
structure TimeLip (T : ℝ) (v : ℝ → Plane → ℂ) : Prop extends TimeBdd T v where
  lip : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T,
    eLpNorm (fun x => v s x - v t x) 2 volume ≤ ENNReal.ofReal |s - t| * L

/-- Families of functions on `(0, T)` which are uniformly bounded in `L²`. -/
@[expose] def TimeL2Bdd (T : ℝ) (v : ℝ → Plane → ℂ) : Prop :=
  ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T, eLpNorm (v t) 2 volume ≤ M

/-- `L²` bounded families are stable under sums. -/
theorem TimeL2Bdd.add {v w : ℝ → Plane → ℂ} (hv : TimeL2Bdd T v) (hw : TimeL2Bdd T w) :
    TimeL2Bdd T fun t x => v t x + w t x := by
  obtain ⟨M, hM, hv⟩ := hv
  obtain ⟨N, hN, hw⟩ := hw
  exact ⟨M + N, ENNReal.add_ne_top.2 ⟨hM, hN⟩, fun t ht =>
    (eLpNorm_add_le one_le_two).trans (add_le_add (hv t ht) (hw t ht))⟩

/-- `L²` bounded families are stable under multiplication by constants. -/
theorem TimeL2Bdd.const_mul {v : ℝ → Plane → ℂ} (hv : TimeL2Bdd T v) (c : ℂ) :
    TimeL2Bdd T fun t x => c * v t x := by
  obtain ⟨M, hM, hv⟩ := hv
  refine ⟨‖c‖ₑ * M, ENNReal.mul_ne_top eNorm_ne_top hM, fun t ht => ?_⟩
  change eLpNorm (c • v t) 2 volume ≤ _
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right (hv t ht) _

/-- A bounded family times an `L²` bounded one, in the form of a pointwise bound. -/
theorem TimeL2Bdd.of_le_mul {u g : ℝ → Plane → ℂ} (hg : TimeL2Bdd T g)
    (hu : ∀ t ∈ Ioo 0 T, Continuous (u t)) {B : ℝ}
    (h : ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤ B * ‖g t x‖) : TimeL2Bdd T u := by
  obtain ⟨M, hM, hg⟩ := hg
  exact ⟨ENNReal.ofReal B * M, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM, fun t ht =>
    (Contraction.l2_le (hu t ht).aestronglyMeasurable (h t ht)).trans
      (mul_le_mul_right (hg t ht) _)⟩

/-- Bounded families are stable under products. -/
theorem TimeBdd.mul {v w : ℝ → Plane → ℂ} (hv : TimeBdd T v) (hw : TimeBdd T w) :
    TimeBdd T fun t x => v t x * w t x := by
  obtain ⟨B, hB0, hB⟩ := hv.bdd
  obtain ⟨C, hC0, hC⟩ := hw.bdd
  refine ⟨fun t ht => (hv.cont t ht).mul (hw.cont t ht), B * C, mul_nonneg hB0 hC0,
    fun t ht x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB t ht x) (hC t ht x) (norm_nonneg _) hB0

/-- Bounded families are stable under complex conjugation. -/
theorem TimeBdd.conj {v : ℝ → Plane → ℂ} (hv : TimeBdd T v) :
    TimeBdd T fun t x => conj (v t x) := by
  obtain ⟨B, hB0, hB⟩ := hv.bdd
  exact ⟨fun t ht => Complex.continuous_conj.comp (hv.cont t ht), B, hB0,
    fun t ht x => (RCLike.norm_conj _).trans_le (hB t ht x)⟩

/-- A bounded family times an `L²` bounded one is `L²` bounded. -/
theorem TimeL2Bdd.mul_left {v w : ℝ → Plane → ℂ} (hv : TimeBdd T v) (hw : TimeBdd T w)
    (h : TimeL2Bdd T w) : TimeL2Bdd T fun t x => v t x * w t x := by
  obtain ⟨B, -, hB⟩ := hv.bdd
  refine h.of_le_mul (fun t ht => (hv.cont t ht).mul (hw.cont t ht)) (B := B) fun t ht x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB t ht x) (norm_nonneg _)

/-- An `L²` bounded family times a bounded one is `L²` bounded. -/
theorem TimeL2Bdd.mul_right {v w : ℝ → Plane → ℂ} (hv : TimeBdd T v) (hw : TimeBdd T w)
    (h : TimeL2Bdd T v) : TimeL2Bdd T fun t x => v t x * w t x := by
  simp only [mul_comm (v _ _)]
  exact TimeL2Bdd.mul_left hw hv h

/-- `L²` bounded families are stable under complex conjugation. -/
theorem TimeL2Bdd.conj {v : ℝ → Plane → ℂ} (hv : TimeBdd T v) (h : TimeL2Bdd T v) :
    TimeL2Bdd T fun t x => conj (v t x) :=
  h.of_le_mul (fun t ht => Complex.continuous_conj.comp (hv.cont t ht)) (B := 1)
    fun t _ x => by rw [RCLike.norm_conj, one_mul]

/-- Lipschitz families are stable under sums. -/
theorem TimeLip.add {v w : ℝ → Plane → ℂ} (hv : TimeLip T v) (hw : TimeLip T w) :
    TimeLip T fun t x => v t x + w t x := by
  obtain ⟨B, hB0, hB⟩ := hv.bdd
  obtain ⟨C, hC0, hC⟩ := hw.bdd
  obtain ⟨L, hL, hLb⟩ := hv.lip
  obtain ⟨K, hK, hKb⟩ := hw.lip
  refine ⟨⟨fun t ht => (hv.cont t ht).add (hw.cont t ht),
    B + C, add_nonneg hB0 hC0, fun t ht x =>
      (norm_add_le _ _).trans (add_le_add (hB t ht x) (hC t ht x))⟩,
    L + K, ENNReal.add_ne_top.2 ⟨hL, hK⟩, fun s hs t ht => ?_⟩
  have hsplit : (fun x => v s x + w s x - (v t x + w t x)) =
      (fun x => v s x - v t x) + fun x => w s x - w t x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [hsplit, mul_add]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (hLb s hs t ht) (hKb s hs t ht))

/-- Lipschitz families are stable under products. -/
theorem TimeLip.mul {v w : ℝ → Plane → ℂ} (hv : TimeLip T v) (hw : TimeLip T w) :
    TimeLip T fun t x => v t x * w t x := by
  obtain ⟨B, hB0, hB⟩ := hv.bdd
  obtain ⟨C, hC0, hC⟩ := hw.bdd
  obtain ⟨L, hL, hLb⟩ := hv.lip
  obtain ⟨K, hK, hKb⟩ := hw.lip
  refine ⟨hv.toTimeBdd.mul hw.toTimeBdd, ENNReal.ofReal C * L + ENNReal.ofReal B * K, ?_,
    fun s hs t ht => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK⟩
  have h1 : Continuous fun x => (v s x - v t x) * w s x :=
    ((hv.cont s hs).sub (hv.cont t ht)).mul (hw.cont s hs)
  have h2 : Continuous fun x => v t x * (w s x - w t x) :=
    (hv.cont t ht).mul ((hw.cont s hs).sub (hw.cont t ht))
  have hsplit : (fun x => v s x * w s x - v t x * w t x) =
      (fun x => (v s x - v t x) * w s x) + fun x => v t x * (w s x - w t x) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [mul_add, mul_left_comm, mul_left_comm (ENNReal.ofReal |s - t|) (ENNReal.ofReal B)]
  refine add_le_add ?_ ?_
  · refine (Contraction.l2_le h1.aestronglyMeasurable (g := fun x => v s x - v t x)
      (c := C) fun x => ?_).trans (mul_le_mul_right (hLb s hs t ht) _)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC s hs x) (norm_nonneg _)
  · refine (Contraction.l2_le h2.aestronglyMeasurable (g := fun x => w s x - w t x)
      (c := B) fun x => ?_).trans (mul_le_mul_right (hKb s hs t ht) _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB t ht x) (norm_nonneg _)

/-- A family which does not depend on time on `(0, T)`. -/
theorem TimeLip.of_const {v : ℝ → Plane → ℂ} (hc : ∀ t ∈ Ioo 0 T, Continuous (v t))
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo 0 T, ∀ x, ‖v t x‖ ≤ B)
    (h : ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, v s = v t) : TimeLip T v := by
  refine ⟨⟨hc, hb⟩, 0, ENNReal.zero_ne_top, fun s hs t ht => ?_⟩
  have h0 : (fun x => v s x - v t x) = 0 := by
    funext x
    rw [h s hs t ht, sub_self, Pi.zero_apply]
  rw [h0, eLpNorm_zero]
  exact zero_le

/-- Constant families are Lipschitz. -/
theorem TimeLip.const (T : ℝ) (c : ℂ) : TimeLip T fun _ _ => c :=
  TimeLip.of_const (fun _ _ => continuous_const) ⟨‖c‖, norm_nonneg _, fun _ _ _ => le_rfl⟩
    fun _ _ _ _ => rfl

/-- Lipschitz families are stable under complex conjugation. -/
theorem TimeLip.conj {v : ℝ → Plane → ℂ} (hv : TimeLip T v) :
    TimeLip T fun t x => conj (v t x) := by
  obtain ⟨L, hL, hLb⟩ := hv.lip
  refine ⟨hv.toTimeBdd.conj, L, hL, fun s hs t ht => le_trans ?_ (hLb s hs t ht)⟩
  have hc : Continuous fun x => conj (v s x) - conj (v t x) :=
    (Complex.continuous_conj.comp (hv.cont s hs)).sub
      (Complex.continuous_conj.comp (hv.cont t ht))
  have h1 := Contraction.l2_le hc.aestronglyMeasurable
    (g := fun x => v s x - v t x) (c := 1) fun x => by rw [← map_sub, RCLike.norm_conj, one_mul]
  rwa [ENNReal.ofReal_one, one_mul] at h1

/-- Lipschitz families are stable under finite linear combinations. -/
theorem TimeLip.finsupp_sum {ι : Type*} (c : ι →₀ ℂ) (v : ι → ℝ → Plane → ℂ)
    (hv : ∀ i ∈ c.support, TimeLip T (v i)) :
    TimeLip T fun t x => c.sum fun i w => w * v i t x := by
  have hsum : (fun t x => c.sum fun i w => w * v i t x) =
      ∑ i ∈ c.support, fun t x => c i * v i t x := by
    funext t x
    simp only [Finsupp.sum, Finset.sum_apply]
  rw [hsum]
  exact Finset.sum_induction (s := c.support) (fun i t x => c i * v i t x) (TimeLip T)
    (fun a b ha hb => ha.add hb) (TimeLip.const T 0) fun i hi =>
      (TimeLip.const T (c i)).mul (hv i hi)

/-- `L²` bounded families are stable under finite linear combinations. -/
theorem TimeL2Bdd.finsupp_sum {ι : Type*} (c : ι →₀ ℂ) (v : ι → ℝ → Plane → ℂ)
    (hv : ∀ i ∈ c.support, TimeL2Bdd T (v i)) :
    TimeL2Bdd T fun t x => c.sum fun i w => w * v i t x := by
  have hsum : (fun t x => c.sum fun i w => w * v i t x) =
      ∑ i ∈ c.support, fun t x => c i * v i t x := by
    funext t x
    simp only [Finsupp.sum, Finset.sum_apply]
  rw [hsum]
  have h0 : TimeL2Bdd T fun _ _ => (0 : ℂ) :=
    ⟨0, ENNReal.zero_ne_top, fun _ _ => le_of_eq eLpNorm_zero⟩
  exact Finset.sum_induction (s := c.support) (fun i t x => c i * v i t x) (TimeL2Bdd T)
    (fun a b ha hb => ha.add hb) h0 fun i hi => (hv i hi).const_mul (c i)

end Magnetic
