module

public import css_gwp.Picard.SmoothSolution.Classes

/-!
# The classes `L2B` and `Good` of sequences of paths (Appendix C)

Uniform `L²` bounds for all derivatives, their stability under sums, products with bounded
sequences and derivatives, constant sequences and shifts.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.Iterates

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}

/-! ### The class `L2B` -/

/-- All spatial derivatives of `f n` are bounded in `L²(ℝ²)`, uniformly in `n` and `t`. -/
@[expose] def L2B0 (T : ℝ) (f : ℕ → HPlane → F) : Prop :=
  ∀ J, ∃ M : ℝ≥0, ∀ n, ∀ t ∈ Icc 0 T,
    eLpNorm (fun x : Plane => iterSD J (f n) (t, x)) 2 volume ≤ M

/-- The same for the first `m` time derivatives. -/
@[expose] def L2B (T : ℝ) : ℕ → (ℕ → HPlane → F) → Prop
  | 0, f => L2B0 T f
  | m + 1, f => L2B0 T f ∧ L2B T m fun n => tderiv T (f n)

/-- Bounds with time derivatives contain the bounds without them. -/
theorem L2B.l2b0 {m : ℕ} {f : ℕ → HPlane → F} (h : L2B T m f) : L2B0 T f := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

/-- Lowering the number of time derivatives. -/
theorem L2B.pred {m : ℕ} {f : ℕ → HPlane → F} (h : L2B T (m + 1) f) : L2B T m f := by
  induction m generalizing f with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, ih h.2⟩

/-- `L2B0` only depends on the values on the closed slab. -/
theorem L2B0.congr {f g : ℕ → HPlane → F} (hf : L2B0 T f) (h : ∀ n, EqOn (g n) (f n) (cslab T)) :
    L2B0 T g := by
  intro J
  obtain ⟨M, hM⟩ := hf J
  refine ⟨M, fun n t ht => ?_⟩
  have e1 : (fun x : Plane => iterSD J (g n) (t, x)) = fun x => iterSD J (f n) (t, x) :=
    funext fun x => iterSD_congr (h n) J ⟨ht, mem_univ x⟩
  rw [e1]
  exact hM n t ht

/-- `L2B` only depends on the values on the closed slab. -/
theorem L2B.congr {m : ℕ} {f g : ℕ → HPlane → F} (hf : L2B T m f)
    (h : ∀ n, EqOn (g n) (f n) (cslab T)) : L2B T m g := by
  induction m generalizing f g with
  | zero => exact L2B0.congr hf h
  | succ m ih => exact ⟨hf.1.congr h, ih hf.2 fun n => tderiv_congr (h n)⟩

/-- Slice derivatives of smooth functions are measurable on each time slice. -/
theorem aesm_iterSD (hT : 0 < T) {f : HPlane → F} (hf : Smooth T f) (J : List (Fin 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun x : Plane => iterSD J f (t, x)) volume :=
  (contDiff_slice_closed (smooth_iterSD hT hf J) ht).continuous.aestronglyMeasurable

/-- `L2B0` is closed under sums. -/
theorem L2B0.add (hT : 0 < T) {f g : ℕ → HPlane → F} (hf : L2B0 T f) (hg : L2B0 T g)
    (sf : ∀ n, Smooth T (f n)) (sg : ∀ n, Smooth T (g n)) :
    L2B0 T fun n z => f n z + g n z := by
  intro J
  obtain ⟨M, hM⟩ := hf J
  obtain ⟨M', hM'⟩ := hg J
  refine ⟨M + M', fun n t ht => ?_⟩
  have e1 : (fun x : Plane => iterSD J (fun z => f n z + g n z) (t, x)) =
      (fun x => iterSD J (f n) (t, x)) + fun x => iterSD J (g n) (t, x) :=
    funext fun x => iterSD_add hT J (sf n) (sg n) ⟨ht, mem_univ x⟩
  rw [e1, ENNReal.coe_add]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (hM n t ht) (hM' n t ht))

/-- `L2B0` is preserved by continuous linear maps. -/
theorem L2B0.clm (hT : 0 < T) {f : ℕ → HPlane → F} (hf : L2B0 T f) (L : F →L[ℝ] G)
    (sf : ∀ n, Smooth T (f n)) : L2B0 T fun n z => L (f n z) := by
  intro J
  obtain ⟨M, hM⟩ := hf J
  refine ⟨‖L‖₊ * M, fun n t ht => ?_⟩
  have e1 : (fun x : Plane => iterSD J (fun z => L (f n z)) (t, x)) =
      fun x => L (iterSD J (f n) (t, x)) :=
    funext fun x => iterSD_clm hT L J (sf n) ⟨ht, mem_univ x⟩
  rw [e1, ENNReal.coe_mul]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (L.continuous.comp_aestronglyMeasurable (aesm_iterSD hT (sf n) J ht))
    (c := (‖L‖₊ : ℝ)) (g := fun x => iterSD J (f n) (t, x))
    (Eventually.of_forall fun x => by rw [coe_nnNorm]; exact L.le_opNorm _) 2).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul' le_rfl (hM n t ht)

/-- `L2B0` is closed under space derivatives. -/
theorem L2B0.sderiv {f : ℕ → HPlane → F} (hf : L2B0 T f) (j : Fin 2) :
    L2B0 T fun n => sderiv j (f n) := fun J => by
  simpa only [iterSD_concat] using hf (J ++ [j])

/-- A bilinear expression of a convergent and an `L²`-bounded sequence is `L²`-bounded. -/
theorem L2B0.bilin (hT : 0 < T) (B : F →L[ℝ] G →L[ℝ] H) {f : ℕ → HPlane → F}
    {g : ℕ → HPlane → G} (hf : L2B0 T f) (sf : ∀ n, Smooth T (f n)) (hg : Conv0 T g) :
    L2B0 T fun n z => B (f n z) (g n z) := by
  intro J
  induction J using word_induction generalizing f g with
  | nil =>
    obtain ⟨M, hM⟩ := hf []
    obtain ⟨M', hM'⟩ := (hg.uc []).bdd
    set c : ℝ≥0 := ‖B‖₊ * M'.toNNReal with hc
    refine ⟨c * M, fun n t ht => ?_⟩
    rw [ENNReal.coe_mul]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (aesm_iterSD (f := fun z => B (f n z) (g n z)) hT
        (smooth_bilin B (sf n) (hg.smooth n)) [] ht)
      (c := (c : ℝ)) (g := fun x => iterSD [] (f n) (t, x))
      (Eventually.of_forall fun x => ?_) 2).trans ?_
    · have h1 : ‖g n (t, x)‖ ≤ (M'.toNNReal : ℝ) :=
        (hM' n (t, x) ⟨ht, mem_univ x⟩).trans (Real.le_coe_toNNReal M')
      change ‖B (f n (t, x)) (g n (t, x))‖ ≤ (c : ℝ) * ‖f n (t, x)‖
      refine (B.le_opNorm₂ _ _).trans ?_
      rw [hc, NNReal.coe_mul, coe_nnNorm, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg B))
        (norm_nonneg _)
    · rw [ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul' le_rfl (hM n t ht)
  | concat J j ih =>
    have sf' : ∀ n, Smooth T (Magnetic.sderiv j (f n)) := fun n => smooth_sderiv hT (sf n) j
    obtain ⟨M, hM⟩ := ih (hf.sderiv j) sf' hg
    obtain ⟨M', hM'⟩ := ih hf sf (hg.sderiv hT j)
    refine ⟨M + M', fun n t ht => ?_⟩
    have s1 : Smooth T fun z => B (Magnetic.sderiv j (f n) z) (g n z) :=
      smooth_bilin B (sf' n) (hg.smooth n)
    have s2 : Smooth T fun z => B (f n z) (Magnetic.sderiv j (g n) z) :=
      smooth_bilin B (sf n) (smooth_sderiv hT (hg.smooth n) j)
    have e1 : (fun x : Plane => iterSD (J ++ [j]) (fun z => B (f n z) (g n z)) (t, x)) =
        (fun x => iterSD J (fun z => B (Magnetic.sderiv j (f n) z) (g n z)) (t, x)) +
          fun x => iterSD J (fun z => B (f n z) (Magnetic.sderiv j (g n) z)) (t, x) := by
      funext x
      have hz : ((t, x) : HPlane) ∈ cslab T := ⟨ht, mem_univ x⟩
      rw [iterSD_concat]
      exact ((iterSD_congr (sderiv_bilin B (sf n) (hg.smooth n) j) J).trans
        (iterSD_add hT J s1 s2)) hz
    rw [e1, ENNReal.coe_add]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (hM n t ht) (hM' n t ht))

/-! ### The combined class -/

/-- `Good T m f`: uniform convergence and uniform `L²` bounds for `m` time derivatives. -/
structure Good (T : ℝ) (m : ℕ) (f : ℕ → HPlane → F) : Prop where
  conv : Conv T m f
  l2 : L2B T m f

/-- The terms of a good sequence are smooth. -/
theorem Good.smooth {m : ℕ} {f : ℕ → HPlane → F} (h : Good T m f) (n : ℕ) : Smooth T (f n) :=
  h.conv.conv0.smooth n

/-- Lowering the number of time derivatives. -/
theorem Good.pred {m : ℕ} {f : ℕ → HPlane → F} (h : Good T (m + 1) f) : Good T m f :=
  ⟨h.conv.pred, h.l2.pred⟩

/-- The time derivative of a good sequence is good, with one derivative less. -/
theorem Good.dt {m : ℕ} {f : ℕ → HPlane → F} (h : Good T (m + 1) f) :
    Good T m fun n => tderiv T (f n) :=
  ⟨h.conv.2, h.l2.2⟩

/-- A good sequence with good time derivative is good with one derivative more. -/
theorem Good.succ {m : ℕ} {f : ℕ → HPlane → F} (h : Good T 0 f)
    (h' : Good T m fun n => tderiv T (f n)) : Good T (m + 1) f :=
  ⟨⟨h.conv, h'.conv⟩, ⟨h.l2, h'.l2⟩⟩

/-- `Good` only depends on the values on the closed slab. -/
theorem Good.congr {m : ℕ} {f g : ℕ → HPlane → F} (hf : Good T m f)
    (h : ∀ n, EqOn (g n) (f n) (cslab T)) : Good T m g :=
  ⟨hf.conv.congr h, hf.l2.congr h⟩

/-- Good sequences are closed under sums. -/
theorem Good.add (hT : 0 < T) {m : ℕ} {f g : ℕ → HPlane → F} (hf : Good T m f)
    (hg : Good T m g) : Good T m fun n z => f n z + g n z := by
  induction m generalizing f g with
  | zero =>
    exact ⟨Conv.add hT hf.conv hg.conv,
      L2B0.add hT hf.l2 hg.l2 hf.smooth hg.smooth⟩
  | succ m ih =>
    exact Good.succ ⟨Conv0.add hT hf.conv.conv0 hg.conv.conv0,
        L2B0.add hT hf.l2.l2b0 hg.l2.l2b0 hf.smooth hg.smooth⟩
      ((ih hf.dt hg.dt).congr fun n => tderiv_add hT (hf.smooth n) (hg.smooth n))

/-- Good sequences are preserved by continuous linear maps. -/
theorem Good.clm (hT : 0 < T) {m : ℕ} {f : ℕ → HPlane → F} (hf : Good T m f)
    (L : F →L[ℝ] G) : Good T m fun n z => L (f n z) := by
  induction m generalizing f with
  | zero => exact ⟨Conv.clm hT hf.conv L, L2B0.clm hT hf.l2 L hf.smooth⟩
  | succ m ih =>
    exact Good.succ ⟨Conv0.clm hT hf.conv.conv0 L, L2B0.clm hT hf.l2.l2b0 L hf.smooth⟩
      ((ih hf.dt).congr fun n => tderiv_clm hT L (hf.smooth n))

/-- Good sequences are closed under space derivatives. -/
theorem Good.sderiv (hT : 0 < T) {m : ℕ} {f : ℕ → HPlane → F} (hf : Good T m f) (j : Fin 2) :
    Good T m fun n => sderiv j (f n) := by
  induction m generalizing f with
  | zero => exact ⟨Conv.sderiv hT hf.conv j, L2B0.sderiv hf.l2 j⟩
  | succ m ih =>
    exact Good.succ ⟨Conv0.sderiv hT hf.conv.conv0 j, L2B0.sderiv hf.l2.l2b0 j⟩
      ((ih hf.dt).congr fun n => tderiv_sderiv hT (hf.smooth n) j)

/-- The product of a sequence in `L²` with a bounded one. -/
theorem Good.bilin (hT : 0 < T) (B : F →L[ℝ] G →L[ℝ] H) {m : ℕ} {f : ℕ → HPlane → F}
    {g : ℕ → HPlane → G} (hf : Good T m f) (hg : Conv T m g) :
    Good T m fun n z => B (f n z) (g n z) := by
  induction m generalizing f g with
  | zero =>
    exact ⟨Conv.bilin hT B hf.conv hg, L2B0.bilin hT B hf.l2 hf.smooth hg⟩
  | succ m ih =>
    refine Good.succ ⟨Conv0.bilin hT B hf.conv.conv0 hg.conv0,
      L2B0.bilin hT B hf.l2.l2b0 hf.smooth hg.conv0⟩ ?_
    exact (Good.add hT (ih hf.dt hg.pred) (ih hf.pred hg.2)).congr fun n =>
      tderiv_bilin hT B (hf.smooth n) (hg.conv0.smooth n)

/-- Bilinear expressions of a convergent and a good sequence are good. -/
theorem Good.bilin' (hT : 0 < T) (B : F →L[ℝ] G →L[ℝ] H) {m : ℕ} {f : ℕ → HPlane → F}
    {g : ℕ → HPlane → G} (hf : Conv T m f) (hg : Good T m g) :
    Good T m fun n z => B (f n z) (g n z) :=
  Good.bilin hT B.flip hg hf

/-! ### Constant sequences and shifts -/

/-- Space derivatives preserve `CbPath`. -/
theorem cbPath_sderiv (hT : 0 < T) {g : HPlane → F} (hg : CbPath T g) (j : Fin 2) :
    CbPath T (sderiv j g) := by
  have h := CbPath.dSlab hT hg (some j)
  have heq := sderiv_eqOn_closed hg.1 j
  refine ⟨h.1.congr heq, fun J => ?_⟩
  obtain ⟨M, hM⟩ := h.2 J
  refine ⟨M, fun z hz => ?_⟩
  have h1 : EqOn (sderiv j g) (dSlab T (some j) g) (slab T) := heq.mono (slab_subset_closed T)
  have h2 : iterD etx J (sderiv j g) z = iterD etx J (dSlab T (some j) g) z := by
    have key : ∀ K : List (Option (Fin 2)),
        EqOn (iterD etx K (sderiv j g)) (iterD etx K (dSlab T (some j) g)) (slab T) := by
      intro K
      induction K with
      | nil => exact h1
      | cons k K ih =>
        intro w hw
        change fderiv ℝ _ w (etx k) = fderiv ℝ _ w (etx k)
        rw [(ih.eventuallyEq_of_mem ((isOpen_slab_path T).mem_nhds hw)).fderiv_eq]
    exact key J hz
  rw [h2]
  exact hM z hz

/-- The time derivative preserves `CbPath`. -/
theorem cbPath_tderiv (hT : 0 < T) {g : HPlane → F} (hg : CbPath T g) : CbPath T (tderiv T g) := by
  have h := CbPath.dSlab hT hg none
  have heq := tderiv_eqOn_closed hT hg.1
  refine ⟨h.1.congr heq, fun J => ?_⟩
  obtain ⟨M, hM⟩ := h.2 J
  refine ⟨M, fun z hz => ?_⟩
  have h1 : EqOn (tderiv T g) (dSlab T none g) (slab T) := heq.mono (slab_subset_closed T)
  have key : ∀ K : List (Option (Fin 2)),
      EqOn (iterD etx K (tderiv T g)) (iterD etx K (dSlab T none g)) (slab T) := by
    intro K
    induction K with
    | nil => exact h1
    | cons k K ih =>
      intro w hw
      change fderiv ℝ _ w (etx k) = fderiv ℝ _ w (etx k)
      rw [(ih.eventuallyEq_of_mem ((isOpen_slab_path T).mem_nhds hw)).fderiv_eq]
  rw [key J hz]
  exact hM z hz

/-- Iterated space derivatives preserve `CbPath`. -/
theorem cbPath_iterSD (hT : 0 < T) {g : HPlane → F} (hg : CbPath T g) (J : List (Fin 2)) :
    CbPath T (iterSD J g) := by
  induction J with
  | nil => exact hg
  | cons j J ih => exact cbPath_sderiv hT ih j

/-- A function in `C_b^∞` is bounded on the closed slab. -/
theorem cbPath_bdd (hT : 0 < T) {g : HPlane → F} (hg : CbPath T g) :
    ∃ M : ℝ, ∀ z ∈ cslab T, ‖g z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg.2 []
  refine ⟨M, fun z hz => ?_⟩
  have hsub : cslab T ⊆ closure (slab T) := by
    change Icc 0 T ×ˢ (univ : Set Plane) ⊆ closure (Ioo 0 T ×ˢ univ)
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_univ]
  exact le_on_closure (fun w hw => hM w hw) (hg.1.continuousOn.norm.mono
    (closure_minimal (slab_subset_closed T) (isClosed_Icc.prod isClosed_univ)))
    continuousOn_const (hsub hz)

/-- A constant sequence converges. -/
theorem conv_const (hT : 0 < T) (m : ℕ) {g : HPlane → F} (hg : CbPath T g) :
    Conv T m fun _ : ℕ => g := by
  have h0 : ∀ g : HPlane → F, CbPath T g → Conv0 T fun _ : ℕ => g := by
    intro g hg
    refine ⟨fun _ => hg.1, fun J => ?_⟩
    obtain ⟨M, hM⟩ := cbPath_bdd hT (cbPath_iterSD hT hg J)
    refine ⟨⟨M, fun _ => hM⟩, fun u hu => Eventually.of_forall fun p z _ => ?_⟩
    exact refl_mem_uniformity hu
  induction m generalizing g with
  | zero => exact h0 g hg
  | succ m ih => exact ⟨h0 g hg, ih (cbPath_tderiv hT hg)⟩

/-- A constant `H^∞` path is a good sequence. -/
theorem good_const (hT : 0 < T) (m : ℕ) {g : HPlane → F} [FiniteDimensional ℝ F]
    (hg : HinfPath T g) : Good T m fun _ : ℕ => g := by
  have h0 : ∀ g : HPlane → F, HinfPath T g → L2B0 T fun _ : ℕ => g := by
    intro g hg J
    obtain ⟨M, hM⟩ := (hg.iterSD hT J).eLpNorm_slice_le hT
    exact ⟨M, fun _ => hM⟩
  refine ⟨conv_const hT m (hg.cb hT), ?_⟩
  induction m generalizing g with
  | zero => exact h0 g hg
  | succ m ih => exact ⟨h0 g hg, ih (hg.tderiv hT)⟩

omit [NormedSpace ℝ F] in
/-- Adding back the first term preserves uniform convergence. -/
theorem uc_unshift {f : ℕ → HPlane → F} (h0 : ∃ M : ℝ, ∀ z ∈ cslab T, ‖f 0 z‖ ≤ M)
    (h : UC T fun n => f (n + 1)) : UC T f := by
  obtain ⟨M0, hM0⟩ := h0
  obtain ⟨M, hM⟩ := h.bdd
  refine ⟨⟨max M0 M, fun n z hz => ?_⟩, fun u hu => ?_⟩
  · cases n with
    | zero => exact (hM0 z hz).trans (le_max_left _ _)
    | succ n => exact (hM n z hz).trans (le_max_right _ _)
  · have h1 := h.cauchy u hu
    rw [prod_atTop_atTop_eq, eventually_atTop] at h1 ⊢
    obtain ⟨p, hp⟩ := h1
    refine ⟨(p.1 + 1, p.2 + 1), fun q hq z hz => ?_⟩
    have q1 : p.1 + 1 ≤ q.1 := hq.1
    have q2 : p.2 + 1 ≤ q.2 := hq.2
    have h2 := hp (q.1 - 1, q.2 - 1) ⟨show p.1 ≤ q.1 - 1 by omega,
      show p.2 ≤ q.2 - 1 by omega⟩ z hz
    have e1 : q.1 - 1 + 1 = q.1 := by omega
    have e2 : q.2 - 1 + 1 = q.2 := by omega
    simpa only [e1, e2] using h2

/-- A sequence of paths belongs to the class if it does after dropping the first term. -/
theorem good_unshift (hT : 0 < T) {m : ℕ} {f : ℕ → HPlane → F} [FiniteDimensional ℝ F]
    (hf : ∀ n, HinfPath T (f n)) (h : Good T m fun n => f (n + 1)) : Good T m f := by
  have h0 : ∀ f : ℕ → HPlane → F, (∀ n, HinfPath T (f n)) → Good T 0 (fun n => f (n + 1)) →
      Good T 0 f := by
    intro f hf h
    refine ⟨⟨fun n => (hf n).1, fun J => ?_⟩, fun J => ?_⟩
    · exact uc_unshift (f := fun n => iterSD J (f n))
        (cbPath_bdd hT (cbPath_iterSD hT ((hf 0).cb hT) J)) (h.conv.conv0.uc J)
    · obtain ⟨M0, hM0⟩ := ((hf 0).iterSD hT J).eLpNorm_slice_le hT
      obtain ⟨M, hM⟩ := h.l2.l2b0 J
      refine ⟨max M0 M, fun n t ht => ?_⟩
      cases n with
      | zero => exact (hM0 t ht).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
      | succ n => exact (hM n t ht).trans (ENNReal.coe_le_coe.2 (le_max_right _ _))
  induction m generalizing f with
  | zero => exact h0 f hf h
  | succ m ih =>
    exact Good.succ (h0 f hf ⟨h.conv.conv0, h.l2.l2b0⟩)
      (ih (fun n => (hf n).tderiv hT) h.dt)

end Magnetic.Iterates
