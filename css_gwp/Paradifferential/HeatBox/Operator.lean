module

public import css_gwp.Paradifferential.HeatBox.Slices
public import css_gwp.Paradifferential.Box
import css_gwp.Magnetic.Covariant.IterD
import css_gwp.Magnetic.Covariant.IterD

/-!
# The solution operator of the heat equation on the box (auxiliary file for `HeatBox`)

The equation `∂_s w = Δw + f`, `w(0) = 0`, is solved for every time `t`; all derivatives of the
solution are bounded and continuous on the box, and have the derivatives in `s`, `t` and `x` given
by the equation.
-/

open MeasureTheory Set Filter Topology Magnetic.LinEvo
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HeatBox

variable {T S : ℝ}

variable {f : DSpace → ℂ}

/-! ### The solution operator -/

/-- The solution of `∂_s w = Δw + g(·, t, ·)`, `w(0) = 0`, at time `t`. -/
@[expose] noncomputable def sol (S : ℝ) (g : DSpace → ℂ) (t : ℝ) : HPlane → ℂ := by
  classical
  exact if h : ∃ w, IsSol S (fun z => g (z.1, (t, z.2))) w then h.choose else 0

/-- The solution on the box. -/
@[expose] noncomputable def Hop (S : ℝ) (g : DSpace → ℂ) (z : DSpace) : ℂ :=
  sol S g z.2.1 (z.1, z.2.2)

/-- The spatial derivatives of the solution. -/
@[expose] noncomputable def DJ (S : ℝ) (J : List (Fin 2)) (g : DSpace → ℂ) (z : DSpace) : ℂ :=
  iterSD J (sol S g z.2.1) (z.1, z.2.2)

/-- `sol` solves the equation at every time. -/
lemma isSol_sol (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsSol S (fun z => f (z.1, (t, z.2))) (sol S f t) := by
  have h := exists_isSol hS (hf.slice_t hT hS ht)
  unfold sol
  rw [dite_eq_left h]
  exact h.choose_spec

/-- A uniform bound in `L²` of the spatial derivatives. -/
lemma exists_bound (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      nrm (iterD e J fun x => f (s, (t, x))) ≤ M := by
  obtain ⟨M, hM⟩ := (hf.slice hT hS).2 J
  exact ⟨M, M.2, fun s hs t ht => ENNReal.toReal_le_coe_of_le_coe (hM s hs t ht)⟩

/-- The same, after two further derivatives. -/
lemma exists_bound_two (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K ∈ words 2, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      nrm (iterD e (K ++ J) fun x => f (s, (t, x))) ≤ M := by
  choose M hM0 hM using fun K : List (Fin 2) => exists_bound hT hS hf (K ++ J)
  exact ⟨∑ K ∈ words 2, M K, Finset.sum_nonneg fun K _ => hM0 K, fun K hK s hs t ht =>
    (hM K s hs t ht).trans (Finset.single_le_sum (fun K _ => hM0 K) hK)⟩

/-- The time derivative of the source, after `∂_J`. -/
lemma tderiv_source (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) {r : ℝ}
    (hr : r ∈ Icc 0 S) :
    EqOn (tderiv T (iterSD J fun w => f (r, w)))
      (iterSD J fun w => Magnetic.dBox T S (some none) f (r, w)) (Icc 0 T ×ˢ univ) := by
  intro z hz
  have h := hf.slice_s hT hS hr
  rw [tderiv_iterSD hT h J hz]
  have e1 : (fun y => tderiv T (fun w => f (r, w)) (z.1, y))
      = fun y => Magnetic.dBox T S (some none) f (r, (z.1, y)) :=
    funext fun y => (dBox_t (z := (z.1, y)) hT hf.1 hr ⟨hz.1, mem_univ y⟩ h.1).symm
  have e2 := iterD_slice_eq_iterSD J (tderiv T fun w => f (r, w)) z.1
  have e3 := iterD_slice_eq_iterSD J (fun w => Magnetic.dBox T S (some none) f (r, w)) z.1
  rw [e1] at e2
  exact congrFun (e2.symm.trans e3) z.2

/-- Lipschitz bound of the source in time. -/
lemma source_lip (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) {B : ℝ}
    (hB : ∀ r ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      nrm (iterD e J fun x => Magnetic.dBox T S (some none) f (r, (t, x))) ≤ B)
    {r : ℝ} (hr : r ∈ Icc 0 S) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    nrm (iterD e J fun x => f (r, (b, x)) - f (r, (a, x))) ≤ B * |b - a| := by
  have h := (hf.slice_s hT hS hr).iterSD hT J
  have := nrm_sub_le hT h (B := B) (fun t ht => by
    have e : (fun x => tderiv T (iterSD J fun w => f (r, w)) (t, x))
        = iterD e J fun x => Magnetic.dBox T S (some none) f (r, (t, x)) := by
      rw [iterD_slice_eq_iterSD J (fun w => Magnetic.dBox T S (some none) f (r, w)) t]
      exact funext fun x => tderiv_source hT hS hf J hr ⟨ht, mem_univ x⟩
    rw [e]
    exact hB r hr t ht) ha hb
  rw [iterD_fun_sub (contDiff_box_slice hf.1 hr hb) (contDiff_box_slice hf.1 hr ha),
    iterD_slice_eq_iterSD J (fun w => f (r, w)) b,
    iterD_slice_eq_iterSD J (fun w => f (r, w)) a]
  exact this

/-- Second order Taylor bound of the source in time. -/
lemma source_taylor (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) {B : ℝ}
    (hB : ∀ r ∈ Icc 0 S, ∀ t ∈ Icc 0 T, nrm (iterD e J fun x => Magnetic.dBox T S (some none)
      (Magnetic.dBox T S (some none) f) (r, (t, x))) ≤ B)
    {r : ℝ} (hr : r ∈ Icc 0 S) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    nrm (iterD e J fun x => (f (r, (b, x)) - f (r, (a, x))) -
      (b - a) • Magnetic.dBox T S (some none) f (r, (a, x))) ≤ B * |b - a| ^ 2 := by
  have h := (hf.slice_s hT hS hr).iterSD hT J
  have hf' := hf.dBox hT hS (some none)
  have h' := (hf'.slice_s hT hS hr).iterSD hT J
  have := nrm_taylor_le hT h (B := B) (fun t ht => by
    have e : (fun x => tderiv T (tderiv T (iterSD J fun w => f (r, w))) (t, x))
        = iterD e J fun x => Magnetic.dBox T S (some none)
            (Magnetic.dBox T S (some none) f) (r, (t, x)) := by
      rw [iterD_slice_eq_iterSD J (fun w => Magnetic.dBox T S (some none)
        (Magnetic.dBox T S (some none) f) (r, w)) t]
      funext x
      have h1 : tderiv T (tderiv T (iterSD J fun w => f (r, w))) (t, x)
          = tderiv T (iterSD J fun w => Magnetic.dBox T S (some none) f (r, w)) (t, x) :=
        derivWithin_congr (fun u hu => tderiv_source hT hS hf J hr ⟨hu, mem_univ x⟩)
          (tderiv_source hT hS hf J hr ⟨ht, mem_univ x⟩)
      rw [h1]
      exact tderiv_source hT hS hf' J hr ⟨ht, mem_univ x⟩
    rw [e]
    exact hB r hr t ht) ha hb
  have s1 := contDiff_box_slice hf.1 hr hb
  have s2 := contDiff_box_slice hf.1 hr ha
  have s3 := contDiff_box_slice hf'.1 hr ha
  have e1 : (fun x => (b - a) • Magnetic.dBox T S (some none) f (r, (a, x)))
      = fun x => ((b - a : ℝ) : ℂ) * Magnetic.dBox T S (some none) f (r, (a, x)) :=
    funext fun x => Complex.real_smul
  have s4 : ContDiff ℝ ∞ fun x =>
      ((b - a : ℝ) : ℂ) * Magnetic.dBox T S (some none) f (r, (a, x)) := contDiff_const.mul s3
  have e2 : (fun x => (f (r, (b, x)) - f (r, (a, x))) -
        (b - a) • Magnetic.dBox T S (some none) f (r, (a, x)))
      = fun x => (f (r, (b, x)) - f (r, (a, x))) -
        ((b - a : ℝ) : ℂ) * Magnetic.dBox T S (some none) f (r, (a, x)) :=
    funext fun x => by rw [Complex.real_smul]
  have s12 : ContDiff ℝ ∞ fun x => f (r, (b, x)) - f (r, (a, x)) := s1.sub s2
  rw [e2, iterD_fun_sub s12 s4, iterD_fun_sub s1 s2, iterD_fun_const_mul]
  refine le_of_eq_of_le (congrArg nrm (funext fun x => ?_)) this
  have c1 := congrFun (iterD_slice_eq_iterSD J (fun w => f (r, w)) b) x
  have c2 := congrFun (iterD_slice_eq_iterSD J (fun w => f (r, w)) a) x
  have c3 := congrFun (iterD_slice_eq_iterSD J
    (fun w => Magnetic.dBox T S (some none) f (r, w)) a) x
  have c4 : tderiv T (iterSD J fun w => f (r, w)) (a, x)
      = iterSD J (fun w => Magnetic.dBox T S (some none) f (r, w)) (a, x) :=
    tderiv_source hT hS hf J hr ⟨ha, mem_univ x⟩
  dsimp only at c1 c2 c3 ⊢
  rw [c1, c2, c3, c4, Complex.real_smul]

/-- `DJ` is Lipschitz in time, uniformly in `(s, x)`. -/
lemma DJ_lip (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 S, ∀ x : Plane, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      ‖DJ S J f (s, (b, x)) - DJ S J f (s, (a, x))‖ ≤ C * |b - a| := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_le hS
  obtain ⟨M, -, hM⟩ := exists_bound_two hT hS (hf.dBox hT hS (some none)) J
  refine ⟨B * M, fun s hs x a ha b hb => ?_⟩
  have h := (isSol_sol hT hS hf hb).sub hS (isSol_sol hT hS hf ha)
  have h1 := hB _ _ h J (M * |b - a|)
    (fun K hK r hr => source_lip hT hS hf (K ++ J) (hM K hK) hr ha hb) s hs x
  have e : iterSD J (fun z => sol S f b z - sol S f a z) (s, x)
      = DJ S J f (s, (b, x)) - DJ S J f (s, (a, x)) := by
    have sb := contDiff_slice_closed (isSol_sol hT hS hf hb).path.1 hs
    have sa := contDiff_slice_closed (isSol_sol hT hS hf ha).path.1 hs
    have c := congrFun (iterD_slice_eq_iterSD J (fun z => sol S f b z - sol S f a z) s) x
    rw [iterD_fun_sub sb sa] at c
    rw [← c]
    dsimp only
    rw [iterD_slice_eq_iterSD, iterD_slice_eq_iterSD]
    rfl
  rw [e] at h1
  exact h1.trans_eq (by ring)

/-- `DJ` is continuous on the closed box. -/
lemma continuousOn_DJ (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) :
    ContinuousOn (DJ S J f) (dboxClosed T S) := by
  obtain ⟨C, hC⟩ := DJ_lip hT hS hf J
  rintro ⟨s, t, x⟩ ⟨hs, ht, -⟩
  have hc := ((isSol_sol hT hS hf ht).path.iterSD hS J).1.continuousOn
  have h2 : ContinuousWithinAt (fun z : DSpace => iterSD J (sol S f t) (z.1, z.2.2))
      (dboxClosed T S) (s, (t, x)) :=
    (hc (s, x) ⟨hs, mem_univ x⟩).comp (f := fun z : DSpace => (z.1, z.2.2))
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousWithinAt
      (fun z hz => show (z.1, z.2.2) ∈ Icc 0 S ×ˢ (univ : Set Plane) from ⟨hz.1, mem_univ _⟩)
  have h1 : Tendsto (fun z : DSpace => DJ S J f z - iterSD J (sol S f t) (z.1, z.2.2))
      (𝓝[dboxClosed T S] (s, (t, x))) (𝓝 0) := by
    have h0 : Tendsto (fun z : DSpace => C * |z.2.1 - t|) (𝓝[dboxClosed T S] (s, (t, x)))
        (𝓝 0) := by
      have : Continuous fun z : DSpace => C * |z.2.1 - t| := by fun_prop
      have h := this.tendsto (s, (t, x))
      simp only [sub_self, abs_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hC z.1 hz.1 z.2.2 t ht z.2.1 hz.2.1
  have h3 := h1.add h2
  rw [zero_add] at h3
  have h4 : Tendsto (DJ S J f) (𝓝[dboxClosed T S] (s, (t, x)))
      (𝓝 (iterSD J (sol S f t) (s, x))) := h3.congr fun z => sub_add_cancel _ _
  exact h4

/-- The time derivative of `DJ`. -/
lemma hasDerivWithinAt_DJ_t (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2))
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r => DJ S J f (s, (r, x)))
      (DJ S J (Magnetic.dBox T S (some none) f) (s, (t, x))) (Icc 0 T) t := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_le hS
  have hf' := hf.dBox hT hS (some none)
  obtain ⟨M, -, hM⟩ := exists_bound_two hT hS (hf'.dBox hT hS (some none)) J
  have key : ∀ r ∈ Icc 0 T, ‖DJ S J f (s, (r, x)) - DJ S J f (s, (t, x))
      - (r - t) • DJ S J (Magnetic.dBox T S (some none) f) (s, (t, x))‖
        ≤ B * M * ‖(r - t) ^ 2‖ := by
    intro r hr
    have hr' := isSol_sol hT hS hf hr
    have ht' := isSol_sol hT hS hf ht
    have hd := isSol_sol hT hS hf' ht
    have h := (hr'.sub hS ht').sub hS (hd.smul hS (r - t))
    have h1 := hB _ _ h J (M * |r - t| ^ 2)
      (fun K hK u hu => source_taylor hT hS hf (K ++ J) (hM K hK) hu ht hr) s hs x
    have sr := contDiff_slice_closed hr'.path.1 hs
    have st := contDiff_slice_closed ht'.path.1 hs
    have sd := contDiff_slice_closed hd.path.1 hs
    have e : iterSD J (fun z => (sol S f r z - sol S f t z)
          - (r - t) • sol S (Magnetic.dBox T S (some none) f) t z) (s, x)
        = DJ S J f (s, (r, x)) - DJ S J f (s, (t, x))
          - (r - t) • DJ S J (Magnetic.dBox T S (some none) f) (s, (t, x)) := by
      have c := congrFun (iterD_slice_eq_iterSD J (fun z => (sol S f r z - sol S f t z)
          - (r - t) • sol S (Magnetic.dBox T S (some none) f) t z) s) x
      have e1 : (fun y => (sol S f r (s, y) - sol S f t (s, y))
            - (r - t) • sol S (Magnetic.dBox T S (some none) f) t (s, y))
          = fun y => (sol S f r (s, y) - sol S f t (s, y))
            - ((r - t : ℝ) : ℂ) * sol S (Magnetic.dBox T S (some none) f) t (s, y) :=
        funext fun y => by rw [Complex.real_smul]
      have s12 : ContDiff ℝ ∞ fun y => sol S f r (s, y) - sol S f t (s, y) := sr.sub st
      have s3 : ContDiff ℝ ∞ fun y =>
          ((r - t : ℝ) : ℂ) * sol S (Magnetic.dBox T S (some none) f) t (s, y) :=
        contDiff_const.mul sd
      rw [e1, iterD_fun_sub s12 s3, iterD_fun_sub sr st, iterD_fun_const_mul] at c
      rw [← c, Complex.real_smul]
      dsimp only
      rw [iterD_slice_eq_iterSD, iterD_slice_eq_iterSD, iterD_slice_eq_iterSD]
      rfl
    rw [e] at h1
    refine h1.trans_eq ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_abs]
    ring
  rw [hasDerivWithinAt_iff_isLittleO]
  have hO : (fun r => DJ S J f (s, (r, x)) - DJ S J f (s, (t, x))
      - (r - t) • DJ S J (Magnetic.dBox T S (some none) f) (s, (t, x)))
        =O[𝓝[Icc 0 T] t] fun r => (r - t) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (B * M) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using key r hr
  refine hO.trans_isLittleO ?_
  exact ((Asymptotics.isLittleO_pow_sub_sub t one_lt_two).mono nhdsWithin_le_nhds).congr_left
    fun r => by rw [Real.norm_eq_abs, sq_abs]

/-! ### The spatial derivatives of the source -/

/-- `∂_J` of a function on the box. -/
@[expose] noncomputable def DB (T S : ℝ) (J : List (Fin 2)) (g : DSpace → ℂ) : DSpace → ℂ :=
  J.foldr (fun j h => Magnetic.dBox T S (some (some j)) h) g

/-- `∂_J` preserves the class. -/
lemma hinfBox_DB (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) :
    HinfBox T S (DB T S J f) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact ih.dBox hT hS _

/-- `DB` is computed on the space slices. -/
lemma DB_eq (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    (fun x => DB T S J f (s, (t, x))) = iterD e J fun x => f (s, (t, x)) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change Magnetic.dBox T S (some (some j)) (DB T S J f) (s, (t, x)) = _
    rw [dBox_x hT (hinfBox_DB hT hS hf J).1 hs ht, ih]
    rfl

/-- The heat-time derivative of `DJ`. -/
lemma hasDerivWithinAt_DJ_s (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (J : List (Fin 2))
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r => DJ S J f (r, (t, x)))
      (DJ S (J ++ [0, 0]) f (s, (t, x)) + DJ S (J ++ [1, 1]) f (s, (t, x))
        + DB T S J f (s, (t, x))) (Icc 0 S) s := by
  have h := isSol_sol hT hS hf ht
  have h1 := (h.path.iterSD hS J).hasDerivWithinAt_time hS hs x
  refine h1.congr_deriv ?_
  have hz : (s, x) ∈ Icc 0 S ×ˢ (univ : Set Plane) := ⟨hs, mem_univ x⟩
  rw [tderiv_iterSD hS h.path J hz]
  have heq : EqOn (tderiv S (sol S f t))
      (fun z => (iterSD [0, 0] (sol S f t) z + iterSD [1, 1] (sol S f t) z) + f (z.1, (t, z.2)))
      (Icc 0 S ×ˢ univ) := by
    have hopen : EqOn (tderiv S (sol S f t)) (fun z => (iterSD [0, 0] (sol S f t) z
        + iterSD [1, 1] (sol S f t) z) + f (z.1, (t, z.2))) (slab S) := by
      rintro ⟨r, y⟩ hy
      refine (congrFun (h.tderiv_eq_slice hS hy.1) y).trans ?_
      dsimp only
      have a : ∀ j : Fin 2, pd j (pd j fun u => sol S f t (r, u)) y
          = iterSD [j, j] (sol S f t) (r, y) := fun j =>
        congrFun (iterD_slice_eq_iterSD [j, j] (sol S f t) r) y
      rw [a, a]
    have hcl : (Icc 0 S ×ˢ univ : Set HPlane) ⊆ closure (slab S) := by
      change _ ⊆ closure (Ioo 0 S ×ˢ (univ : Set Plane))
      rw [closure_prod_eq, closure_Ioo hS.ne, closure_univ]
    exact hopen.of_subset_closure (h.path.tderiv hS).1.continuousOn
      (((h.path.iterSD hS [0, 0]).1.continuousOn.add
        (h.path.iterSD hS [1, 1]).1.continuousOn).add h.source.1.continuousOn)
      (slab_subset_closed S) hcl
  have sV := contDiff_slice_closed h.path.1 hs
  have sf := contDiff_box_slice hf.1 hs ht
  have sj : ∀ I, ContDiff ℝ ∞ (iterD e I fun y => sol S f t (s, y)) := fun I =>
    contDiff_iterD sV I
  have e1 : (fun y => tderiv S (sol S f t) (s, y)) = fun y =>
      (iterD e [0, 0] (fun u => sol S f t (s, u)) y
        + iterD e [1, 1] (fun u => sol S f t (s, u)) y) + f (s, (t, y)) := by
    funext y
    rw [heq ⟨hs, mem_univ y⟩, iterD_slice_eq_iterSD, iterD_slice_eq_iterSD]
  have c := congrFun (iterD_slice_eq_iterSD J (tderiv S (sol S f t)) s) x
  have s12 : ContDiff ℝ ∞ fun y => iterD e [0, 0] (fun u => sol S f t (s, u)) y
      + iterD e [1, 1] (fun u => sol S f t (s, u)) y := (sj _).add (sj _)
  rw [e1, iterD_fun_add s12 sf, iterD_fun_add (sj _) (sj _), ← iterD_append, ← iterD_append] at c
  rw [← c, congrFun (DB_eq hT hS hf J hs ht) x]
  dsimp only
  rw [iterD_slice_eq_iterSD, iterD_slice_eq_iterSD]
  rfl

end Magnetic.HeatBox
