module

public import css_gwp.Tension.Defs
public import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Tension.TimeRegularity.TimeDeriv
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The endpoint `s = S`

The fields of a smooth solution of (dP-CSS) are smooth on the closed box, so their jets converge
pointwise as `s → S⁻`. By Fatou's lemma an upper bound for their norms at the heat-times `s < S`
which converges as `s → S⁻` gives a bound at `s = S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Fatou's lemma at the endpoint `s = S` for a finite family of weighted `L^p` norms. -/
theorem sum_eLpNorm_endpoint {ι : Type*} [Fintype ι] {S α : ℝ} (hS : 0 < S) {p : ℝ≥0∞}
    (F : ι → ℝ → Plane → ℂ) (hm : ∀ i, ∀ s ∈ Ioc 0 S, AEStronglyMeasurable (F i s) volume)
    (hc : ∀ i x, Tendsto (fun s => F i s x) (𝓝[<] S) (𝓝 (F i S x))) {B : ℝ → ℝ≥0∞}
    {B0 : ℝ≥0∞} (hB : Tendsto B (𝓝[<] S) (𝓝 B0))
    (h : ∀ᶠ s in 𝓝[<] S, ENNReal.ofReal (s ^ α) * ∑ i, eLpNorm (F i s) p volume ≤ B s) :
    ENNReal.ofReal (S ^ α) * ∑ i, eLpNorm (F i S) p volume ≤ B0 := by
  set r : ℕ → ℝ := fun n => S - S / (n + 2) with hr
  have hrS : ∀ n, r n ∈ Ioo 0 S := by
    intro n
    have h2 : (1 : ℝ) < n + 2 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have h3 : S / (n + 2) < S := div_lt_self hS h2
    have h4 : 0 < S / (n + 2) := div_pos hS (by positivity)
    exact ⟨by simp only [hr]; linarith, by simp only [hr]; linarith⟩
  have hrt : Tendsto r atTop (𝓝[<] S) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hrS n).2⟩
    have h0 : Tendsto (fun n : ℕ => S / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  have hw : ∀ s, 0 < s → ENNReal.ofReal (s ^ α) ≠ 0 := fun s hs =>
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs α)).ne'
  have hlim : Tendsto (fun n => B (r n) / ENNReal.ofReal (r n ^ α)) atTop
      (𝓝 (B0 / ENNReal.ofReal (S ^ α))) := by
    refine ENNReal.Tendsto.div (hB.comp hrt) (Or.inr (hw S hS)) ?_
      (Or.inl ENNReal.ofReal_ne_top)
    exact ENNReal.tendsto_ofReal
      ((hrt.mono_right nhdsWithin_le_nhds).rpow_const (Or.inl hS.ne'))
  have hi : ∀ i, eLpNorm (F i S) p volume ≤
      atTop.liminf fun n => eLpNorm (F i (r n)) p volume := fun i =>
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => hm i _ (Ioo_subset_Ioc_self (hrS n))) _
      (hm i S (right_mem_Ioc.2 hS)) (Eventually.of_forall fun x => (hc i x).comp hrt)
  have hsum : ∀ T : Finset ι, ∑ i ∈ T, (atTop.liminf fun n => eLpNorm (F i (r n)) p volume) ≤
      atTop.liminf fun n => ∑ i ∈ T, eLpNorm (F i (r n)) p volume := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (ENNReal.le_liminf_add _ _)
  have key : ∑ i, eLpNorm (F i S) p volume ≤ B0 / ENNReal.ofReal (S ^ α) := by
    refine ((Finset.sum_le_sum fun i _ => hi i).trans (hsum _)).trans ?_
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ((hrt.eventually h).mono fun n hn => ?_)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (hw _ (hrS n).1)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hn
  calc ENNReal.ofReal (S ^ α) * ∑ i, eLpNorm (F i S) p volume
      ≤ ENNReal.ofReal (S ^ α) * (B0 / ENNReal.ofReal (S ^ α)) := mul_le_mul' le_rfl key
    _ ≤ B0 := ENNReal.mul_div_le

/-! ### Functions on the closed box -/

variable {T S lam : ℝ} {A A' : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- A function which is continuous on the closed box converges pointwise as `s → S⁻`. -/
theorem tendsto_box_endpoint {F : Type*} [TopologicalSpace F] {f : DSpace → F}
    (hf : ContinuousOn f (dboxClosed T S)) (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    Tendsto (fun s => f (s, (t, x))) (𝓝[<] S) (𝓝 (f (S, (t, x)))) := by
  have hmem : ∀ s ∈ Icc 0 S, ((s, (t, x)) : DSpace) ∈ dboxClosed T S := fun s hs =>
    ⟨hs, ht, mem_univ x⟩
  refine (hf _ (hmem S (right_mem_Icc.2 hS.le))).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_id.prodMk continuous_const).tendsto S).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hS] with s hs using hmem s (Ioo_subset_Icc_self hs)

/-- The slices of a continuous function on the closed box are continuous. -/
theorem continuous_box_slice {F : Type*} [TopologicalSpace F] {f : DSpace → F}
    (hf : ContinuousOn f (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    Continuous fun x : Plane => f (s, (t, x)) :=
  hf.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    fun x => ⟨hs, ht, mem_univ x⟩

/-- The jets of the slices of a smooth function on the closed box. -/
theorem planeNorm_eq_boxDs (hT : 0 < T) (hS : 0 < S) (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    {f : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Ioo 0 T) (n : ℕ) (p : ℝ≥0∞) :
    planeNorm (A.slice t s) n p (dslice f t s) =
      ∑ J : Fin n → Fin 2,
        eLpNorm (fun x => boxDs T S A (List.ofFn J) f (s, (t, x))) p volume := by
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [iterCovD_slice_eq hT hS hA hf hs ht]

/-- The jets of differences of slices of smooth functions on the closed box. -/
theorem planeNormDiff_eq_boxDs (hT : 0 < T) (hS : 0 < S)
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (hA' : ContDiffOn ℝ ∞ A' (dboxClosed T S))
    {f f' : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hf' : ContDiffOn ℝ ∞ f' (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Ioo 0 T) (n : ℕ) (p : ℝ≥0∞) :
    planeNormDiff (A.slice t s) (A'.slice t s) n p (dslice f t s) (dslice f' t s) =
      ∑ J : Fin n → Fin 2, eLpNorm (fun x => boxDs T S A (List.ofFn J) f (s, (t, x)) -
        boxDs T S A' (List.ofFn J) f' (s, (t, x))) p volume := by
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [iterCovD_slice_eq hT hS hA hf hs ht, iterCovD_slice_eq hT hS hA' hf' hs ht]

/-- The endpoint for the weighted norms of a finite family of smooth functions on the closed
box. -/
theorem sum_pathNorm_endpoint {κ : Type*} [Fintype κ] (hT : 0 < T) (hS : 0 < S)
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) {f : κ → DSpace → ℂ}
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (dboxClosed T S)) {t : ℝ} (ht : t ∈ Ioo 0 T) (α : ℝ)
    (n : ℕ) (p : ℝ≥0∞) {B : ℝ → ℝ≥0∞} {B0 : ℝ≥0∞} (hB : Tendsto B (𝓝[<] S) (𝓝 B0))
    (h : ∀ᶠ s in 𝓝[<] S, ∑ k, pathNorm (A.slice t) α n p (dslice (f k) t) s ≤ B s) :
    ∑ k, pathNorm (A.slice t) α n p (dslice (f k) t) S ≤ B0 := by
  have ht' := Ioo_subset_Icc_self ht
  have key : ∀ s ∈ Icc 0 S, ∑ k, pathNorm (A.slice t) α n p (dslice (f k) t) s =
      ENNReal.ofReal (s ^ (α + n / 2)) * ∑ q : κ × (Fin n → Fin 2),
        eLpNorm (fun x => boxDs T S A (List.ofFn q.2) (f q.1) (s, (t, x))) p volume := by
    intro s hs
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pathNorm, planeNorm_eq_boxDs hT hS hA (hf k) hs ht]
  have hc : ∀ (k : κ) (J : List (Fin 2)), ContinuousOn (boxDs T S A J (f k)) (dboxClosed T S) :=
    fun k J => (contDiffOn_boxDs hT hS hA (hf k) J).continuousOn
  rw [key S (right_mem_Icc.2 hS.le)]
  refine sum_eLpNorm_endpoint hS
    (fun (q : κ × (Fin n → Fin 2)) s x => boxDs T S A (List.ofFn q.2) (f q.1) (s, (t, x)))
    (fun q s hs => (continuous_box_slice (hc _ _) (Ioc_subset_Icc_self hs)
      ht').aestronglyMeasurable)
    (fun q x => tendsto_box_endpoint (hc _ _) hS ht' x) hB ?_
  filter_upwards [h, Ioo_mem_nhdsLT hS] with s h1 hs
  rwa [← key s (Ioo_subset_Icc_self hs)]

/-- The endpoint for the weighted norm of a smooth function on the closed box. -/
theorem pathNorm_endpoint (hT : 0 < T) (hS : 0 < S) (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    {f : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (α : ℝ) (n : ℕ) (p : ℝ≥0∞) {B : ℝ → ℝ≥0∞} {B0 : ℝ≥0∞} (hB : Tendsto B (𝓝[<] S) (𝓝 B0))
    (h : ∀ᶠ s in 𝓝[<] S, pathNorm (A.slice t) α n p (dslice f t) s ≤ B s) :
    pathNorm (A.slice t) α n p (dslice f t) S ≤ B0 := by
  have := sum_pathNorm_endpoint (κ := Fin 1) hT hS hA (f := fun _ => f) (fun _ => hf) ht α n p hB
    (by simpa using h)
  simpa using this

/-- The endpoint for the weighted norm of a difference. -/
theorem pathNormDiff_endpoint (hT : 0 < T) (hS : 0 < S)
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (hA' : ContDiffOn ℝ ∞ A' (dboxClosed T S))
    {f f' : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hf' : ContDiffOn ℝ ∞ f' (dboxClosed T S)) {t : ℝ} (ht : t ∈ Ioo 0 T) (α : ℝ) (n : ℕ)
    (p : ℝ≥0∞) {B : ℝ → ℝ≥0∞} {B0 : ℝ≥0∞} (hB : Tendsto B (𝓝[<] S) (𝓝 B0))
    (h : ∀ᶠ s in 𝓝[<] S,
      pathNormDiff (A.slice t) (A'.slice t) α n p (dslice f t) (dslice f' t) s ≤ B s) :
    pathNormDiff (A.slice t) (A'.slice t) α n p (dslice f t) (dslice f' t) S ≤ B0 := by
  have ht' := Ioo_subset_Icc_self ht
  have key : ∀ s ∈ Icc 0 S,
      pathNormDiff (A.slice t) (A'.slice t) α n p (dslice f t) (dslice f' t) s =
      ENNReal.ofReal (s ^ (α + n / 2)) * ∑ J : Fin n → Fin 2,
        eLpNorm (fun x => boxDs T S A (List.ofFn J) f (s, (t, x)) -
          boxDs T S A' (List.ofFn J) f' (s, (t, x))) p volume := by
    intro s hs
    rw [pathNormDiff, planeNormDiff_eq_boxDs hT hS hA hA' hf hf' hs ht]
  have hc : ∀ J : List (Fin 2), ContinuousOn (boxDs T S A J f) (dboxClosed T S) :=
    fun J => (contDiffOn_boxDs hT hS hA hf J).continuousOn
  have hc' : ∀ J : List (Fin 2), ContinuousOn (boxDs T S A' J f') (dboxClosed T S) :=
    fun J => (contDiffOn_boxDs hT hS hA' hf' J).continuousOn
  rw [key S (right_mem_Icc.2 hS.le)]
  refine sum_eLpNorm_endpoint hS
    (fun (J : Fin n → Fin 2) s x => boxDs T S A (List.ofFn J) f (s, (t, x)) -
      boxDs T S A' (List.ofFn J) f' (s, (t, x)))
    (fun J s hs => ((continuous_box_slice (hc _) (Ioc_subset_Icc_self hs) ht').sub
      (continuous_box_slice (hc' _) (Ioc_subset_Icc_self hs) ht')).aestronglyMeasurable)
    (fun J x => (tendsto_box_endpoint (hc _) hS ht' x).sub
      (tendsto_box_endpoint (hc' _) hS ht' x)) hB ?_
  filter_upwards [h, Ioo_mem_nhdsLT hS] with s h1 hs
  rwa [← key s (Ioo_subset_Icc_self hs)]

/-! ### Real functions -/

/-- The derivatives of a real function are its derivatives for the zero connection. -/
theorem gradNorm_eq_planeNorm {g : DSpace → ℝ}
    (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T)
    (n : ℕ) (p : ℝ≥0∞) :
    gradNorm n p (fun x => g (s, (t, x))) =
      planeNorm ((0 : DConn).slice t s) n p (dslice (fun z => (g z : ℂ)) t s) := by
  refine Finset.sum_congr rfl fun J _ => ?_
  have h0 : (0 : DConn).slice t s = 0 := by
    funext x
    simp [DConn.slice, sliceA, DConn.atS]
  have hsm : ContDiff ℝ ∞ fun x : Plane => g (s, (t, x)) := contDiff_slice_box hg hs ht
  have he : iterCovD ((0 : DConn).slice t s) e (List.ofFn J) (dslice (fun z => (g z : ℂ)) t s) =
      fun x => ((iterD e (List.ofFn J) (fun y => g (s, (t, y))) x : ℝ) : ℂ) := by
    rw [h0, iterCovD_zero]
    funext x
    exact iterD_ofReal isOpen_univ hsm.contDiffOn e _ (mem_univ x)
  have cg : Continuous (iterD e (List.ofFn J) fun y => g (s, (t, y))) :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hsm.contDiffOn e _)).continuous
  rw [he]
  exact eLpNorm_congr_norm_ae cg.aestronglyMeasurable
    (Complex.continuous_ofReal.comp cg).aestronglyMeasurable
    (Eventually.of_forall fun x => (Complex.norm_real _).symm)

/-- The endpoint for the weighted derivatives of a finite family of real functions. -/
theorem sum_gradNorm_endpoint {κ : Type*} [Fintype κ] (hT : 0 < T) (hS : 0 < S)
    {g : κ → DSpace → ℝ} (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (dboxClosed T S)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (β : ℝ) (n : ℕ) (p : ℝ≥0∞) {B : ℝ → ℝ≥0∞} {B0 : ℝ≥0∞}
    (hB : Tendsto B (𝓝[<] S) (𝓝 B0))
    (h : ∀ᶠ s in 𝓝[<] S,
      ENNReal.ofReal (s ^ β) * ∑ k, gradNorm n p (fun x => g k (s, (t, x))) ≤ B s) :
    ENNReal.ofReal (S ^ β) * ∑ k, gradNorm n p (fun x => g k (S, (t, x))) ≤ B0 := by
  have ht' := Ioo_subset_Icc_self ht
  have key : ∀ s ∈ Icc 0 S,
      ENNReal.ofReal (s ^ β) * ∑ k, gradNorm n p (fun x => g k (s, (t, x))) =
        ∑ k, pathNorm ((0 : DConn).slice t) (β - n / 2) n p
          (dslice (fun z => (g k z : ℂ)) t) s := by
    intro s hs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pathNorm, sub_add_cancel, gradNorm_eq_planeNorm (hg k) hs ht']
  rw [key S (right_mem_Icc.2 hS.le)]
  refine sum_pathNorm_endpoint hT hS (A := 0) (f := fun k z => (g k z : ℂ)) contDiffOn_const
    (fun k => Complex.ofRealCLM.contDiff.comp_contDiffOn (hg k)) ht _ n p hB ?_
  filter_upwards [h, Ioo_mem_nhdsLT hS] with s h1 hs
  rwa [← key s (Ioo_subset_Icc_self hs)]

/-! ### The Ampère and Schrödinger tension fields on the closed box -/

/-- The Ampère tension field on the closed box. -/
@[expose] noncomputable def ampBox (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (j : Fin 2)
    (z : DSpace) : ℝ :=
  elecBox T S A j z +
    ∑ k, eps j k * ((conj (φ z) * boxD T S A k φ z).im + ∑ l, dCurv T S A l k z)

/-- The Schrödinger tension field on the closed box. -/
@[expose] noncomputable def schrBox (lam T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (z : DSpace) : ℂ :=
  Complex.I * (dBox T S (some none) φ z - Complex.I * (connT A z : ℂ) * φ z) +
    (∑ j, boxD T S A j (boxD T S A j φ) z) + ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * φ z

/-- `ampBox` is smooth on the closed box. -/
theorem IsSmoothDP.smooth_ampBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (j : Fin 2) : ContDiffOn ℝ ∞ (ampBox T S A φ j) (dboxClosed T S) := by
  refine (h.smooth_elecBox hT hS j).add (ContDiffOn.sum fun k _ => contDiffOn_const.mul
    (ContDiffOn.add ?_ (ContDiffOn.sum fun l _ => (h.hinf_dCurv hT hS l k).1)))
  exact Complex.imCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.contDiff.comp_contDiffOn h.smooth_φ).mul
      (contDiffOn_boxD hT hS h.smooth_A h.smooth_φ k))

/-- `schrBox` is smooth on the closed box. -/
theorem IsSmoothDP.smooth_schrBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) :
    ContDiffOn ℝ ∞ (schrBox lam T S A φ) (dboxClosed T S) := by
  refine ((contDiffOn_const.mul ((contDiffOn_dBox hT hS h.smooth_φ _).sub
    ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn h.hinf_connT.1)).mul
      h.smooth_φ))).add (ContDiffOn.sum fun j _ => contDiffOn_boxD hT hS h.smooth_A
        (contDiffOn_boxD hT hS h.smooth_A h.smooth_φ j) j)).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_const.sub (h.smooth_φ.norm_sq ℝ)))).mul h.smooth_φ)

/-- The slices of the Ampère tension field. -/
theorem IsSmoothDP.ampSlice_eq_ampBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (j : Fin 2) :
    ampSlice A φ t s j = fun x => ampBox T S A φ j (s, (t, x)) := by
  funext x
  exact h.ampSlice_eq hT hS hs ht j x

/-- The slices of the Schrödinger tension field. -/
theorem IsSmoothDP.schrSlice_eq_schrBox (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) :
    schrSlice lam A φ t s = dslice (schrBox lam T S A φ) t s := by
  funext x
  exact h.schrSlice_eq hT hS hs ht x

/-- The slices of the electric field. -/
theorem IsSmoothDP.elec_eq_elecBox (h : IsSmoothDP lam T S A φ X) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Ioo 0 T) (j : Fin 2) : A.elec t s j = fun x => elecBox T S A j (s, (t, x)) := by
  funext x
  exact h.elec_eq hs ht j x

end Magnetic
