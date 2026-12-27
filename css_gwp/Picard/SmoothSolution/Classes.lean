module

public import css_gwp.Picard.Path
public import css_gwp.Picard.PathHelmholtz
import css_gwp.Picard.Fields.Calc

/-!
# Sequences of paths which converge with all derivatives (Appendix C)

Two classes of sequences of functions on the closed slab `[0, T] × ℝ²`, which are stable under the
operations occurring in the equations of the Picard iterates:

* `Conv T m f`: all spatial derivatives of the first `m` time derivatives of `f n` are uniformly
  bounded and uniformly Cauchy;
* `L2B T m f`: all spatial derivatives of the first `m` time derivatives of `f n` are bounded in
  `L²(ℝ²)`, uniformly in `n` and in `t`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.Iterates

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}

/-- The closed slab `[0, T] × ℝ²`. -/
abbrev cslab (T : ℝ) : Set HPlane := Icc 0 T ×ˢ univ

/-- `f` is smooth on the closed slab. -/
abbrev Smooth (T : ℝ) (f : HPlane → F) : Prop := ContDiffOn ℝ ∞ f (cslab T)

/-! ### Derivatives of smooth functions on the closed slab -/

/-- Space derivatives of smooth functions are smooth. -/
theorem smooth_sderiv (hT : 0 < T) {f : HPlane → F} (hf : Smooth T f) (j : Fin 2) :
    Smooth T (sderiv j f) :=
  (contDiffOn_dSlab hT hf (some j)).congr (sderiv_eqOn_closed hf j)

/-- The time derivative of a smooth function is smooth. -/
theorem smooth_tderiv (hT : 0 < T) {f : HPlane → F} (hf : Smooth T f) : Smooth T (tderiv T f) :=
  (contDiffOn_dSlab hT hf none).congr (tderiv_eqOn_closed hT hf)

/-- Iterated space derivatives of smooth functions are smooth. -/
theorem smooth_iterSD (hT : 0 < T) {f : HPlane → F} (hf : Smooth T f) (J : List (Fin 2)) :
    Smooth T (iterSD J f) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact smooth_sderiv hT ih j

/-- `sderiv` only depends on the values on the closed slab. -/
theorem sderiv_congr {f g : HPlane → F} (h : EqOn f g (cslab T)) (j : Fin 2) :
    EqOn (sderiv j f) (sderiv j g) (cslab T) := by
  rintro ⟨t, x⟩ hz
  have e1 : (fun y : Plane => f (t, y)) = fun y => g (t, y) :=
    funext fun y => h ⟨hz.1, mem_univ y⟩
  simp only [sderiv, e1]

/-- `tderiv` only depends on the values on the closed slab. -/
theorem tderiv_congr {f g : HPlane → F} (h : EqOn f g (cslab T)) :
    EqOn (tderiv T f) (tderiv T g) (cslab T) := by
  rintro ⟨t, x⟩ hz
  exact derivWithin_congr (fun s hs => h ⟨hs, mem_univ x⟩) (h hz)

/-- `iterSD` only depends on the values on the closed slab. -/
theorem iterSD_congr {f g : HPlane → F} (h : EqOn f g (cslab T)) (J : List (Fin 2)) :
    EqOn (iterSD J f) (iterSD J g) (cslab T) := by
  induction J with
  | nil => exact h
  | cons j J ih => exact sderiv_congr ih j

/-- The innermost derivative of an iterated slice derivative can be split off. -/
theorem iterSD_concat (J : List (Fin 2)) (j : Fin 2) (f : HPlane → F) :
    iterSD (J ++ [j]) f = iterSD J (sderiv j f) := by
  induction J with
  | nil => rfl
  | cons k J ih => exact congrArg (sderiv k) ih

/-- The time slices of a smooth function are differentiable. -/
theorem differentiableAt_sl {f : HPlane → F} (hf : Smooth T f) {z : HPlane} (hz : z ∈ cslab T) :
    DifferentiableAt ℝ (fun y : Plane => f (z.1, y)) z.2 :=
  (contDiff_slice_closed hf hz.1).differentiable (by simp) _

/-- `tderiv` is the derivative in time within the closed interval. -/
theorem hasDerivWithinAt_tderiv {f : HPlane → F} (hf : Smooth T f) {z : HPlane}
    (hz : z ∈ cslab T) :
    HasDerivWithinAt (fun s => f (s, z.2)) (tderiv T f z) (Icc 0 T) z.1 := by
  have h : ContDiffOn ℝ ∞ (fun s => f (s, z.2)) (Icc 0 T) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_univ z.2⟩
  exact (h.differentiableOn (by simp) _ hz.1).hasDerivWithinAt

/-- `sderiv` is additive. -/
theorem sderiv_add {f g : HPlane → F} (hf : Smooth T f) (hg : Smooth T g) (j : Fin 2) :
    EqOn (sderiv j fun z => f z + g z) (fun z => sderiv j f z + sderiv j g z) (cslab T) := by
  intro z hz
  simp only [sderiv]
  rw [fderiv_fun_add (differentiableAt_sl hf hz) (differentiableAt_sl hg hz)]
  rfl

/-- `tderiv` is additive. -/
theorem tderiv_add (hT : 0 < T) {f g : HPlane → F} (hf : Smooth T f) (hg : Smooth T g) :
    EqOn (tderiv T fun z => f z + g z) (fun z => tderiv T f z + tderiv T g z) (cslab T) := by
  intro z hz
  exact ((hasDerivWithinAt_tderiv hf hz).add (hasDerivWithinAt_tderiv hg hz)).derivWithin
    (uniqueDiffOn_Icc hT z.1 hz.1)

/-- `sderiv` commutes with continuous linear maps. -/
theorem sderiv_clm (L : F →L[ℝ] G) {f : HPlane → F} (hf : Smooth T f) (j : Fin 2) :
    EqOn (sderiv j fun z => L (f z)) (fun z => L (sderiv j f z)) (cslab T) := by
  intro z hz
  have h := L.hasFDerivAt.comp z.2 (differentiableAt_sl hf hz).hasFDerivAt
  have h' : HasFDerivAt (fun y : Plane => L (f (z.1, y)))
      (L.comp (fderiv ℝ (fun y : Plane => f (z.1, y)) z.2)) z.2 := h
  simp only [sderiv]
  rw [h'.fderiv]
  rfl

/-- `tderiv` commutes with continuous linear maps. -/
theorem tderiv_clm (hT : 0 < T) (L : F →L[ℝ] G) {f : HPlane → F} (hf : Smooth T f) :
    EqOn (tderiv T fun z => L (f z)) (fun z => L (tderiv T f z)) (cslab T) := by
  intro z hz
  exact (L.hasFDerivAt.comp_hasDerivWithinAt z.1 (hasDerivWithinAt_tderiv hf hz)).derivWithin
    (uniqueDiffOn_Icc hT z.1 hz.1)

/-- Leibniz rule for `sderiv`. -/
theorem sderiv_bilin (B : F →L[ℝ] G →L[ℝ] H) {f : HPlane → F} {g : HPlane → G}
    (hf : Smooth T f) (hg : Smooth T g) (j : Fin 2) :
    EqOn (sderiv j fun z => B (f z) (g z))
      (fun z => B (sderiv j f z) (g z) + B (f z) (sderiv j g z)) (cslab T) := by
  intro z hz
  have h := B.hasFDerivAt_of_bilinear (differentiableAt_sl hf hz).hasFDerivAt
    (differentiableAt_sl hg hz).hasFDerivAt
  simp only [sderiv]
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, Prod.mk.eta]
  rw [add_comm]
  rfl

/-- Leibniz rule for `tderiv`. -/
theorem tderiv_bilin (hT : 0 < T) (B : F →L[ℝ] G →L[ℝ] H) {f : HPlane → F} {g : HPlane → G}
    (hf : Smooth T f) (hg : Smooth T g) :
    EqOn (tderiv T fun z => B (f z) (g z))
      (fun z => B (tderiv T f z) (g z) + B (f z) (tderiv T g z)) (cslab T) := by
  intro z hz
  have h := B.hasDerivWithinAt_of_bilinear (hasDerivWithinAt_tderiv hf hz)
    (hasDerivWithinAt_tderiv hg hz)
  refine (h.derivWithin (uniqueDiffOn_Icc hT z.1 hz.1)).trans ?_
  simp only [Prod.mk.eta]
  rw [add_comm]

/-- The spatial and the time derivative commute on the closed slab. -/
theorem tderiv_sderiv (hT : 0 < T) {f : HPlane → F} (hf : Smooth T f) (j : Fin 2) :
    EqOn (tderiv T (sderiv j f)) (sderiv j (tderiv T f)) (cslab T) := by
  have h1 : Smooth T (tderiv T (sderiv j f)) := smooth_tderiv hT (smooth_sderiv hT hf j)
  have h2 : Smooth T (sderiv j (tderiv T f)) := smooth_sderiv hT (smooth_tderiv hT hf) j
  have hO := isOpen_slab_path T
  have hf' : ContDiffOn ℝ ∞ f (slab T) := hf.mono (slab_subset_closed T)
  have heq : EqOn (tderiv T (sderiv j f)) (sderiv j (tderiv T f)) (slab T) := by
    intro z hz
    have a1 : EqOn (sderiv j f) (fun w => fderiv ℝ f w (ex j)) (slab T) := sderiv_eq hf j
    have a2 : EqOn (tderiv T f) (fun w => fderiv ℝ f w es) (slab T) := tderiv_eq hf
    rw [tderiv_eq (smooth_sderiv hT hf j) z hz, sderiv_eq (smooth_tderiv hT hf) j z hz,
      (a1.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq,
      (a2.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]
    exact (fderiv_comm_of_isOpen hO hf' hz (ex j) es).symm
  refine heq.of_subset_closure h1.continuousOn h2.continuousOn (slab_subset_closed T) ?_
  change Icc 0 T ×ˢ (univ : Set Plane) ⊆ closure (Ioo 0 T ×ˢ univ)
  rw [closure_prod_eq, closure_Ioo hT.ne, closure_univ]

/-! ### Uniformly convergent sequences -/

/-- A sequence which is uniformly bounded and uniformly Cauchy on the closed slab. -/
structure UC (T : ℝ) (f : ℕ → HPlane → F) : Prop where
  bdd : ∃ M : ℝ, ∀ n, ∀ z ∈ cslab T, ‖f n z‖ ≤ M
  cauchy : UniformCauchySeqOn f atTop (cslab T)

omit [NormedSpace ℝ F] in
/-- `UC` only depends on the values on the closed slab. -/
theorem UC.congr {f g : ℕ → HPlane → F} (hf : UC T f) (h : ∀ n, EqOn (g n) (f n) (cslab T)) :
    UC T g := by
  obtain ⟨⟨M, hM⟩, hc⟩ := hf
  refine ⟨⟨M, fun n z hz => ?_⟩, fun u hu => ?_⟩
  · rw [h n hz]
    exact hM n z hz
  · filter_upwards [hc u hu] with p hp z hz
    rw [h p.1 hz, h p.2 hz]
    exact hp z hz

omit [NormedSpace ℝ F] in
/-- `UC` is closed under sums. -/
theorem UC.add {f g : ℕ → HPlane → F} (hf : UC T f) (hg : UC T g) :
    UC T fun n z => f n z + g n z := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨M', hM'⟩ := hg.bdd
  exact ⟨⟨M + M', fun n z hz => (norm_add_le _ _).trans (add_le_add (hM n z hz) (hM' n z hz))⟩,
    hf.cauchy.add hg.cauchy⟩

/-- `UC` is preserved by continuous linear maps. -/
theorem UC.clm {f : ℕ → HPlane → F} (hf : UC T f) (L : F →L[ℝ] G) :
    UC T fun n z => L (f n z) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨⟨‖L‖ * M, fun n z hz => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hM n z hz) (norm_nonneg _))⟩, ?_⟩
  exact L.uniformContinuous.comp_uniformCauchySeqOn hf.cauchy

/-- `UC` is preserved by continuous bilinear maps. -/
theorem UC.bilin (B : F →L[ℝ] G →L[ℝ] H) {f : ℕ → HPlane → F} {g : ℕ → HPlane → G}
    (hf : UC T f) (hg : UC T g) : UC T fun n z => B (f n z) (g n z) := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨M', hM'⟩ := hg.bdd
  set A : ℝ := max M 0 with hA
  set A' : ℝ := max M' 0 with hA'
  have hA0 : 0 ≤ A := le_max_right _ _
  have hA0' : 0 ≤ A' := le_max_right _ _
  have hb : ∀ n, ∀ z ∈ cslab T, ‖f n z‖ ≤ A := fun n z hz => (hM n z hz).trans (le_max_left _ _)
  have hb' : ∀ n, ∀ z ∈ cslab T, ‖g n z‖ ≤ A' := fun n z hz =>
    (hM' n z hz).trans (le_max_left _ _)
  refine ⟨⟨‖B‖ * A * A', fun n z hz => (B.le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hb n z hz) (norm_nonneg B)) (hb' n z hz)
      (norm_nonneg _) (mul_nonneg (norm_nonneg B) hA0))⟩, ?_⟩
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  set K : ℝ := ‖B‖ * (A + A') + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨N1, h1⟩ := Metric.uniformCauchySeqOn_iff.1 hf.cauchy (ε / K) (div_pos hε hK0)
  obtain ⟨N2, h2⟩ := Metric.uniformCauchySeqOn_iff.1 hg.cauchy (ε / K) (div_pos hε hK0)
  refine ⟨max N1 N2, fun m hm n hn z hz => ?_⟩
  have d1 := h1 m (le_of_max_le_left hm) n (le_of_max_le_left hn) z hz
  have d2 := h2 m (le_of_max_le_right hm) n (le_of_max_le_right hn) z hz
  rw [dist_eq_norm] at d1 d2 ⊢
  have e1 : B (f m z) (g m z) - B (f n z) (g n z)
      = B (f m z - f n z) (g m z) + B (f n z) (g m z - g n z) := by
    simp only [map_sub, sub_apply]
    abel
  have b1 : ‖B (f m z - f n z) (g m z)‖ ≤ ‖B‖ * (ε / K) * A' :=
    (B.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left d1.le (norm_nonneg B))
      (hb' m z hz) (norm_nonneg _) (mul_nonneg (norm_nonneg B) (div_pos hε hK0).le))
  have b2 : ‖B (f n z) (g m z - g n z)‖ ≤ ‖B‖ * A * (ε / K) :=
    (B.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hb n z hz) (norm_nonneg B))
      d2.le (norm_nonneg _) (mul_nonneg (norm_nonneg B) hA0))
  rw [e1]
  refine (norm_add_le _ _).trans_lt ((add_le_add b1 b2).trans_lt ?_)
  have e2 : ‖B‖ * (ε / K) * A' + ‖B‖ * A * (ε / K) = (‖B‖ * (A + A')) * (ε / K) := by ring
  rw [e2]
  calc (‖B‖ * (A + A')) * (ε / K) < K * (ε / K) :=
        mul_lt_mul_of_pos_right (by rw [hK]; linarith) (div_pos hε hK0)
    _ = ε := mul_div_cancel₀ _ hK0.ne'

/-! ### The class `Conv` -/

/-- All spatial derivatives of `f n` converge uniformly on the closed slab. -/
structure Conv0 (T : ℝ) (f : ℕ → HPlane → F) : Prop where
  smooth : ∀ n, Smooth T (f n)
  uc : ∀ J, UC T fun n => iterSD J (f n)

/-- All spatial derivatives of the first `m` time derivatives of `f n` converge uniformly. -/
@[expose] def Conv (T : ℝ) : ℕ → (ℕ → HPlane → F) → Prop
  | 0, f => Conv0 T f
  | m + 1, f => Conv0 T f ∧ Conv T m fun n => tderiv T (f n)

/-- Convergence with time derivatives contains convergence without them. -/
theorem Conv.conv0 {m : ℕ} {f : ℕ → HPlane → F} (h : Conv T m f) : Conv0 T f := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

/-- Lowering the number of time derivatives. -/
theorem Conv.pred {m : ℕ} {f : ℕ → HPlane → F} (h : Conv T (m + 1) f) : Conv T m f := by
  induction m generalizing f with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, ih h.2⟩

/-- `Conv0` only depends on the values on the closed slab. -/
theorem Conv0.congr {f g : ℕ → HPlane → F} (hf : Conv0 T f) (h : ∀ n, EqOn (g n) (f n) (cslab T)) :
    Conv0 T g :=
  ⟨fun n => (hf.smooth n).congr (h n), fun J => (hf.uc J).congr fun n => iterSD_congr (h n) J⟩

/-- `Conv` only depends on the values on the closed slab. -/
theorem Conv.congr {m : ℕ} {f g : ℕ → HPlane → F} (hf : Conv T m f)
    (h : ∀ n, EqOn (g n) (f n) (cslab T)) : Conv T m g := by
  induction m generalizing f g with
  | zero => exact Conv0.congr hf h
  | succ m ih => exact ⟨hf.1.congr h, ih hf.2 fun n => tderiv_congr (h n)⟩

/-- Induction over the words of spatial derivatives, the last letter first. -/
theorem word_induction {P : List (Fin 2) → Prop} (nil : P [])
    (concat : ∀ J j, P J → P (J ++ [j])) (J : List (Fin 2)) : P J := by
  induction h : J.length generalizing J with
  | zero => rwa [List.length_eq_zero_iff.1 h]
  | succ n ih =>
    rcases List.eq_nil_or_concat J with rfl | ⟨K, j, rfl⟩
    · exact nil
    · rw [List.concat_eq_append] at h ⊢
      exact concat _ _ (ih K (by simpa using h))

/-- `iterSD` is additive. -/
theorem iterSD_add (hT : 0 < T) (J : List (Fin 2)) : ∀ {f g : HPlane → F}, Smooth T f →
    Smooth T g → EqOn (iterSD J fun z => f z + g z)
      (fun z => iterSD J f z + iterSD J g z) (cslab T) := by
  induction J using word_induction with
  | nil => exact fun _ _ _ _ => rfl
  | concat J j ih =>
    intro f g hf hg
    simp only [iterSD_concat]
    exact (iterSD_congr (sderiv_add hf hg j) J).trans
      (ih (smooth_sderiv hT hf j) (smooth_sderiv hT hg j))

/-- `iterSD` commutes with continuous linear maps. -/
theorem iterSD_clm (hT : 0 < T) (L : F →L[ℝ] G) (J : List (Fin 2)) : ∀ {f : HPlane → F},
    Smooth T f → EqOn (iterSD J fun z => L (f z)) (fun z => L (iterSD J f z)) (cslab T) := by
  induction J using word_induction with
  | nil => exact fun _ _ _ => rfl
  | concat J j ih =>
    intro f hf
    simp only [iterSD_concat]
    exact (iterSD_congr (sderiv_clm L hf j) J).trans (ih (smooth_sderiv hT hf j))

/-- `Conv0` is closed under space derivatives. -/
theorem Conv0.sderiv (hT : 0 < T) {f : ℕ → HPlane → F} (hf : Conv0 T f) (j : Fin 2) :
    Conv0 T fun n => sderiv j (f n) :=
  ⟨fun n => smooth_sderiv hT (hf.smooth n) j, fun J => by
    simpa only [iterSD_concat] using hf.uc (J ++ [j])⟩

/-- `Conv0` is closed under sums. -/
theorem Conv0.add (hT : 0 < T) {f g : ℕ → HPlane → F} (hf : Conv0 T f) (hg : Conv0 T g) :
    Conv0 T fun n z => f n z + g n z :=
  ⟨fun n => (hf.smooth n).add (hg.smooth n), fun J =>
    ((hf.uc J).add (hg.uc J)).congr fun n => iterSD_add hT J (hf.smooth n) (hg.smooth n)⟩

/-- `Conv0` is preserved by continuous linear maps. -/
theorem Conv0.clm (hT : 0 < T) {f : ℕ → HPlane → F} (hf : Conv0 T f) (L : F →L[ℝ] G) :
    Conv0 T fun n z => L (f n z) :=
  ⟨fun n => (hf.smooth n).continuousLinearMap_comp L, fun J =>
    ((hf.uc J).clm L).congr fun n => iterSD_clm hT L J (hf.smooth n)⟩

/-- Bilinear expressions of smooth functions are smooth. -/
theorem smooth_bilin (B : F →L[ℝ] G →L[ℝ] H) {f : HPlane → F} {g : HPlane → G}
    (hf : Smooth T f) (hg : Smooth T g) : Smooth T fun z => B (f z) (g z) :=
  (hf.continuousLinearMap_comp B).clm_apply hg

/-- `Conv0` is preserved by continuous bilinear maps. -/
theorem Conv0.bilin (hT : 0 < T) (B : F →L[ℝ] G →L[ℝ] H) {f : ℕ → HPlane → F}
    {g : ℕ → HPlane → G} (hf : Conv0 T f) (hg : Conv0 T g) :
    Conv0 T fun n z => B (f n z) (g n z) := by
  refine ⟨fun n => smooth_bilin B (hf.smooth n) (hg.smooth n), fun J => ?_⟩
  induction J using word_induction generalizing f g with
  | nil => exact (hf.uc []).bilin B (hg.uc [])
  | concat J j ih =>
    have h1 := ih (hf.sderiv hT j) hg
    have h2 := ih hf (hg.sderiv hT j)
    refine (h1.add h2).congr fun n => ?_
    rw [iterSD_concat]
    have s1 : Smooth T fun z => B (Magnetic.sderiv j (f n) z) (g n z) :=
      smooth_bilin B (smooth_sderiv hT (hf.smooth n) j) (hg.smooth n)
    have s2 : Smooth T fun z => B (f n z) (Magnetic.sderiv j (g n) z) :=
      smooth_bilin B (hf.smooth n) (smooth_sderiv hT (hg.smooth n) j)
    exact (iterSD_congr (sderiv_bilin B (hf.smooth n) (hg.smooth n) j) J).trans
      (iterSD_add hT J s1 s2)

/-- `Conv` is closed under sums. -/
theorem Conv.add (hT : 0 < T) {m : ℕ} {f g : ℕ → HPlane → F} (hf : Conv T m f)
    (hg : Conv T m g) : Conv T m fun n z => f n z + g n z := by
  induction m generalizing f g with
  | zero => exact Conv0.add hT hf hg
  | succ m ih =>
    exact ⟨hf.1.add hT hg.1, (ih hf.2 hg.2).congr fun n =>
      tderiv_add hT (hf.1.smooth n) (hg.1.smooth n)⟩

/-- `Conv` is preserved by continuous linear maps. -/
theorem Conv.clm (hT : 0 < T) {m : ℕ} {f : ℕ → HPlane → F} (hf : Conv T m f)
    (L : F →L[ℝ] G) : Conv T m fun n z => L (f n z) := by
  induction m generalizing f with
  | zero => exact Conv0.clm hT hf L
  | succ m ih =>
    exact ⟨hf.1.clm hT L, (ih hf.2).congr fun n => tderiv_clm hT L (hf.1.smooth n)⟩

/-- `Conv` is closed under space derivatives. -/
theorem Conv.sderiv (hT : 0 < T) {m : ℕ} {f : ℕ → HPlane → F} (hf : Conv T m f) (j : Fin 2) :
    Conv T m fun n => sderiv j (f n) := by
  induction m generalizing f with
  | zero => exact Conv0.sderiv hT hf j
  | succ m ih =>
    exact ⟨hf.1.sderiv hT j, (ih hf.2).congr fun n => tderiv_sderiv hT (hf.1.smooth n) j⟩

/-- `Conv` is preserved by continuous bilinear maps. -/
theorem Conv.bilin (hT : 0 < T) (B : F →L[ℝ] G →L[ℝ] H) {m : ℕ} {f : ℕ → HPlane → F}
    {g : ℕ → HPlane → G} (hf : Conv T m f) (hg : Conv T m g) :
    Conv T m fun n z => B (f n z) (g n z) := by
  induction m generalizing f g with
  | zero => exact Conv0.bilin hT B hf hg
  | succ m ih =>
    refine ⟨Conv0.bilin hT B hf.1 hg.1, ?_⟩
    exact (Conv.add hT (ih hf.2 hg.pred) (ih hf.pred hg.2)).congr fun n =>
      tderiv_bilin hT B (hf.1.smooth n) (hg.1.smooth n)

end Magnetic.Iterates
