module

public import css_gwp.Tension.Defs
public import css_gwp.Paradifferential.Box.Sup
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Caloric.ScalarData
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Calculus and covariant sup bounds for smooth solutions of (dP-CSS)

Derivatives of the slices of a function smooth on the closed box, the covariant derivative `boxD`
on the closed box, sup bounds of `𝐃^{(n)}φ` coming from the covariant energies, and the fact that a
function continuous up to `s = 0` attains its boundary value in `L^p_loc`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ}

/-! ### Derivatives of slices -/

/-- Derivatives of the time × space slice, up to the boundary in heat-time, are one-sided
derivatives on the box. -/
theorem fderiv_slice_time_space {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s : ℝ}
    (hs : s ∈ Icc 0 S) {w : HPlane} (hw : w ∈ slab T) (v : HPlane) :
    fderiv ℝ (fun y => f (s, y)) w v = fderivWithin ℝ f (dboxClosed T S) (s, w) (0, v) := by
  have hmaps : MapsTo (fun y : HPlane => (s, y)) (slab T) (dboxClosed T S) :=
    fun y hy => ⟨hs, Ioo_subset_Icc_self hy.1, hy.2⟩
  have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have h1 := (hf.differentiableOn (by simp) (s, w) (hmaps hw)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y => f (s, y))
      ((fderivWithin ℝ f (dboxClosed T S) (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ HPlane))
      (slab T) w :=
    h1.comp w (hasFDerivAt_prodMk_right s w).hasFDerivWithinAt hmaps
  rw [(h2.hasFDerivAt (hslab.mem_nhds hw)).fderiv]
  rfl

/-- The time derivative of `f` at a fixed point, up to the boundary in heat-time. -/
theorem hasDerivAt_time {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (x : Plane) :
    HasDerivAt (fun r => f (s, (r, x))) (dBox T S (some none) f (s, (t, x))) t := by
  have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hmaps : MapsTo (fun y : HPlane => (s, y)) (slab T) (dboxClosed T S) :=
    fun y hy => ⟨hs, Ioo_subset_Icc_self hy.1, hy.2⟩
  have hd : DifferentiableAt ℝ (fun y : HPlane => f (s, y)) (t, x) :=
    ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps).contDiffAt
      (hslab.mem_nhds hw)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun r : ℝ => ((r, x) : HPlane)) es t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h3 := hd.hasFDerivAt.comp_hasDerivAt t h2
  rw [fderiv_slice_time_space hf hs hw] at h3
  exact h3

/-- Derivatives of the restriction to a fixed time, inside the box. -/
theorem fderiv_atTime {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {z : HPlane} (hz : z ∈ slab S) (v : HPlane) :
    fderiv ℝ (atTime f t) z v = fderiv ℝ f (z.1, (t, z.2)) (v.1, (0, v.2)) := by
  have hmem : (z.1, (t, z.2)) ∈ dbox T S := ⟨hz.1, ht, mem_univ _⟩
  have h1 : HasFDerivAt f (fderiv ℝ f (z.1, (t, z.2))) (z.1, (t, z.2)) :=
    ((hf.contDiffAt (dboxClosed_mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : HPlane => ((w.1, (t, w.2)) : DSpace))
      ((ContinuousLinearMap.fst ℝ ℝ Plane).prod
        ((0 : HPlane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Plane))) z :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const t z).prodMk hasFDerivAt_snd)
  have h3 : HasFDerivAt (atTime f t) ((fderiv ℝ f (z.1, (t, z.2))).comp
      ((ContinuousLinearMap.fst ℝ ℝ Plane).prod
        ((0 : HPlane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Plane)))) z :=
    h1.comp z h2
  rw [h3.fderiv]
  rfl

/-- Second derivatives on the open box commute. -/
theorem dBox_comm {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (i k : Option (Option (Fin 2))) {z : DSpace} (hz : z ∈ dbox T S) :
    dBox T S i (dBox T S k f) z = dBox T S k (dBox T S i f) z := by
  have hc : ContDiffAt ℝ ∞ f z := hf.contDiffAt (dboxClosed_mem_nhds hz)
  have key : ∀ i k : Option (Option (Fin 2)),
      dBox T S i (dBox T S k f) z = fderiv ℝ (fderiv ℝ f) z (dstx i) (dstx k) := by
    intro i k
    have he : dBox T S k f =ᶠ[𝓝 z] fun y => fderiv ℝ f y (dstx k) := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy using dBox_eq k hy
    have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hc.fderiv_right (m := 1) (by simp)).differentiableAt
        (by simp)
    rw [dBox_eq i hz, he.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hc.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)).eq _ _

/-- A function in `C_b^∞` is bounded on the closed box. -/
theorem CbBox.exists_bound_closed (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : CbBox T S f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ dboxClosed T S, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.2 []
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have hcl : z ∈ closure (dbox T S) := by
    simpa only [dbox, slab, dboxClosed, closure_prod_eq, closure_Ioo hS.ne,
      closure_Ioo hT.ne, closure_univ] using hz
  have : (𝓝[dbox T S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine le_of_tendsto ((hf.1.continuousOn z hz).mono (dbox_subset_closed T S)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hM w hw).trans (le_max_left _ _)

/-! ### Covariant derivatives on the box -/

/-- The covariant derivative `𝐃_l = ∂_l - i A_l` on the closed box. -/
@[expose] noncomputable def boxD (T S : ℝ) (A : DConn) (l : Fin 2) (f : DSpace → ℂ)
    (z : DSpace) : ℂ :=
  dBox T S (some (some l)) f z - Complex.I * (A z (dx l) : ℂ) * f z

/-- `𝐃_J` on the closed box. -/
@[expose] noncomputable def boxDs (T S : ℝ) (A : DConn) (J : List (Fin 2)) (f : DSpace → ℂ) :
    DSpace → ℂ :=
  J.foldr (boxD T S A) f

/-- `boxD` preserves smoothness on the closed box. -/
theorem contDiffOn_boxD (hT : 0 < T) (hS : 0 < S) {A : DConn} {f : DSpace → ℂ}
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (l : Fin 2) : ContDiffOn ℝ ∞ (boxD T S A l f) (dboxClosed T S) :=
  (contDiffOn_dBox hT hS hf _).sub ((contDiffOn_const.mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const))).mul hf)

/-- `boxDs` preserves smoothness on the closed box. -/
theorem contDiffOn_boxDs (hT : 0 < T) (hS : 0 < S) {A : DConn} {f : DSpace → ℂ}
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (J : List (Fin 2)) : ContDiffOn ℝ ∞ (boxDs T S A J f) (dboxClosed T S) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact contDiffOn_boxD hT hS hA ih j

/-- The covariant derivative of the time × space slice is `boxD`. -/
theorem covD_atS_eq {A : DConn} {f : DSpace → ℂ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s : ℝ} (hs : s ∈ Icc 0 S) {w : HPlane}
    (hw : w ∈ slab T) (l : Fin 2) :
    covD (A.atS s) (ex l) (fun y => f (s, y)) w = boxD T S A l f (s, w) := by
  rw [covD_apply, fderiv_slice_time_space hf hs hw]
  rfl

/-- The covariant Laplacian of the time × space slice. -/
theorem covLap_atS_eq (hT : 0 < T) (hS : 0 < S) {A : DConn} {f : DSpace → ℂ}
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s : ℝ}
    (hs : s ∈ Icc 0 S) {w : HPlane} (hw : w ∈ slab T) :
    covLap (A.atS s) ex (fun y => f (s, y)) w = ∑ j, boxD T S A j (boxD T S A j f) (s, w) := by
  have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : covD (A.atS s) (ex j) (fun y => f (s, y)) =ᶠ[𝓝 w]
      fun y => boxD T S A j f (s, y) := by
    filter_upwards [hslab.mem_nhds hw] with y hy using covD_atS_eq hf hs hy j
  rw [covD_congr_of_eventuallyEq he]
  exact covD_atS_eq (contDiffOn_boxD hT hS hA hf j) hs hw j

/-- The iterated covariant derivatives of a space slice are slices of `boxDs`, for `t` inside. -/
theorem iterCovD_slice_eq (hT : 0 < T) (hS : 0 < S) {A : DConn} {f : DSpace → ℂ}
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Ioo 0 T) (J : List (Fin 2)) :
    iterCovD (A.slice t s) e J (dslice f t s) = fun x => boxDs T S A J f (s, (t, x)) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have hg := contDiffOn_boxDs hT hS hA hf J
    have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
    change covD (A.slice t s) (e j) (iterCovD (A.slice t s) e J (dslice f t s)) x =
      boxD T S A j (boxDs T S A J f) (s, (t, x))
    rw [ih, ← covD_atS_eq hg hs hw, covD_apply, covD_apply]
    have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
    have hmaps : MapsTo (fun y : HPlane => (s, y)) (slab T) (dboxClosed T S) :=
      fun y hy => ⟨hs, Ioo_subset_Icc_self hy.1, hy.2⟩
    have hd : DifferentiableAt ℝ (fun y : HPlane => boxDs T S A J f (s, y)) (t, x) :=
      ((hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps).contDiffAt
        (hslab.mem_nhds hw)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun y : Plane => boxDs T S A J f (s, (t, y)))
        ((fderiv ℝ (fun y : HPlane => boxDs T S A J f (s, y)) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    rw [h2.fderiv]
    rfl

/-! ### Sup bounds -/

/-- A continuous function on the plane bounded in `L^∞` is bounded everywhere. -/
theorem norm_le_of_eLpNorm_top_le_toReal {G : Type*} [NormedAddCommGroup G] {f : Plane → G}
    (hf : Continuous f) {P : ℝ≥0∞} (hP : P ≠ ⊤) (h : eLpNorm f ⊤ volume ≤ P) (x : Plane) :
    ‖f x‖ ≤ P.toReal := by
  have hae : ∀ᵐ x : Plane, ‖f x‖ ≤ P.toReal := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with y hy
    have := ENNReal.toReal_mono hP (hy.trans h)
    rwa [toReal_eNorm] at this
  have hcl : IsClosed {x : Plane | ‖f x‖ ≤ P.toReal} := isClosed_le hf.norm continuous_const
  have := hcl.closure_eq ▸ (Measure.dense_of_ae hae) x
  exact this

private theorem memLpLoc_of_continuous {G : Type*} [NormedAddCommGroup G] {f : Plane → G}
    (hf : Continuous f) : MemLpLoc f 2 := fun _ hK =>
  memLp_restrict_of_continuous hf hK

/-- One word of a jet is bounded by the jet norm of its length. -/
private theorem eLpNorm_le_jetNorm (U : List (Fin 2) → Plane → ℂ) (p : ℝ≥0∞) (L : List (Fin 2))
    {n : ℕ} (hn : L.length = n) : eLpNorm (U L) p volume ≤ jetNorm U n p := by
  subst hn
  have := Finset.single_le_sum (f := fun J : Fin L.length → Fin 2 =>
    eLpNorm (U (List.ofFn J)) p volume) (fun _ _ => zero_le) (Finset.mem_univ L.get)
  simpa [jetNorm, List.ofFn_get] using this

/-- The covariant derivatives of positive order are bounded in `L²_x`, uniformly in `(t, s)`. -/
theorem IsSmoothDP.exists_jetNorm_le {lam : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (n : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
      eLpNorm (fun x => 1 - ‖dslice φ t s x‖ ^ 2) 2 volume ≤ M ∧
      ∀ m ∈ Finset.Icc 1 n,
        jetNorm (fun J => iterCovD (A.slice t s) e J (dslice φ t s)) m 2 ≤ M := by
  obtain ⟨M, hM, hb⟩ := h.energy n
  have key : ∀ a : ℝ≥0∞, a ^ 2 ≤ M → a ≤ M ^ (2⁻¹ : ℝ) := by
    intro a ha
    have := ENNReal.rpow_le_rpow ha (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at this
  refine ⟨M ^ (2⁻¹ : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM, fun t ht s hs => ?_⟩
  have h1 := hb t ht s hs
  unfold covEnergy at h1
  refine ⟨key _ ?_, fun m hm => key _ ?_⟩
  · exact (le_self_add.trans le_self_add).trans h1
  · refine le_trans ?_ (le_add_self.trans h1)
    exact Finset.single_le_sum (f := fun k => jetNorm (fun J => iterCovD (sliceA (A.atS s) t) e J
      fun x => φ (s, (t, x))) k 2 ^ 2) (fun _ _ => zero_le) hm

/-- `𝐃_J φ` is bounded on the closed box (for `t` inside), for every word `J`. -/
theorem IsSmoothDP.exists_norm_boxDs_le {lam : ℝ} (hS : 0 < S) {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (J : List (Fin 2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo 0 T, ∀ x,
      ‖boxDs T S A J φ (s, (t, x))‖ ≤ B := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, le_rfl, fun s _ t ht => absurd (ht.1.trans ht.2) hT.not_gt⟩
  obtain ⟨M, hM, hb⟩ := h.exists_jetNorm_le (J.length + 2)
  have key : ∃ P : ℝ≥0∞, P ≠ ⊤ ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo 0 T,
      eLpNorm (iterCovD (A.slice t s) e J (dslice φ t s)) ⊤ volume ≤ P := by
    have data : ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo 0 T,
        ContDiff ℝ ∞ (A.slice t s) ∧ ContDiff ℝ ∞ (dslice φ t s) := by
      intro s hs t ht
      have ht' := Ioo_subset_Icc_self ht
      refine ⟨?_, contDiff_slice_box h.smooth_φ hs ht'⟩
      exact ((ContinuousLinearMap.compL ℝ Plane DSpace ℝ).flip
        ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp
          (ContinuousLinearMap.inr ℝ ℝ Plane))).contDiff.comp
        (contDiff_slice_box h.smooth_A hs ht')
    rcases eq_or_ne J [] with rfl | hJ
    · obtain ⟨C, hC⟩ := magnetic_sobolev_Linfty
      refine ⟨C * (1 + M ^ (1 / 3 : ℝ) * M ^ (1 / 3 : ℝ)), ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)⟩), fun s hs t ht => ?_⟩
      obtain ⟨ha, hu⟩ := data s hs t ht
      obtain ⟨h0, hj⟩ := hb t (Ioo_subset_Icc_self ht) s hs
      have h1 := hj 1 (Finset.mem_Icc.2 ⟨le_rfl, by simp⟩)
      have h2 := hj 2 (Finset.mem_Icc.2 ⟨by simp, by simp⟩)
      refine (hC (A.slice t s) (dslice φ t s) _ (memLpLoc_of_continuous ha.continuous)
        (isCovJet_of_contDiff ha hu 2) (h1.trans_lt hM.lt_top) (h2.trans_lt hM.lt_top) ?_).trans
        ?_
      · unfold MemLp
        rw [inhmgELpNorm_eq_eLpNorm one_le_two]
        exact h0.trans_lt hM.lt_top
      · gcongr
    · obtain ⟨C, hC⟩ := magnetic_agmon
      have hn : 1 ≤ J.length := List.length_pos_iff.2 hJ
      refine ⟨C * M ^ (1 / 2 : ℝ) * (4 * M) ^ (1 / 2 : ℝ), ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.mul_ne_top (by simp) hM)), fun s hs t ht => ?_⟩
      obtain ⟨ha, hu⟩ := data s hs t ht
      obtain ⟨-, hj⟩ := hb t (Ioo_subset_Icc_self ht) s hs
      set U : List (Fin 2) → Plane → ℂ := fun K => iterCovD (A.slice t s) e K (dslice φ t s)
        with hU
      set Φ := U J with hΦ
      have hsm : ContDiff ℝ ∞ Φ := contDiffOn_univ.1
        (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hu.contDiffOn e J)
      have hUU : (fun K => iterCovD (A.slice t s) e K Φ) = fun K => U (K ++ J) := by
        funext K
        exact (iterCovD_append _ _ _ _ _).symm
      have h0 : eLpNorm Φ 2 volume ≤ M :=
        (eLpNorm_le_jetNorm U 2 J rfl).trans (hj _ (Finset.mem_Icc.2 ⟨hn, by omega⟩))
      have hjet : ∀ m ≤ 2, jetNorm (fun K => iterCovD (A.slice t s) e K Φ) m 2 ≤ 4 * M := by
        intro m hm
        rw [hUU]
        have hm' : m + J.length ∈ Finset.Icc 1 (J.length + 2) :=
          Finset.mem_Icc.2 ⟨by omega, by omega⟩
        refine (Finset.sum_le_card_nsmul Finset.univ _ M fun K _ => ?_).trans ?_
        · exact (eLpNorm_le_jetNorm U 2 (List.ofFn K ++ J) (by simp)).trans (hj _ hm')
        · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          gcongr
          exact_mod_cast Nat.pow_le_pow_right two_pos hm
      refine (hC (A.slice t s) Φ _ (memLpLoc_of_continuous ha.continuous)
        ⟨isCovJet_of_contDiff ha hsm 2, fun m hm => (hjet m hm).trans_lt
          (ENNReal.mul_lt_top (by simp) hM.lt_top)⟩).trans ?_
      gcongr
      exact hjet 2 le_rfl
  obtain ⟨P, hP, hPb⟩ := key
  refine ⟨P.toReal, ENNReal.toReal_nonneg, fun s hs t ht x => ?_⟩
  have e1 := iterCovD_slice_eq hT hS h.smooth_A h.smooth_φ hs ht J
  have hc : Continuous (iterCovD (A.slice t s) e J (dslice φ t s)) := by
    rw [e1]
    exact (contDiff_slice_box (contDiffOn_boxDs hT hS h.smooth_A h.smooth_φ J) hs
      (Ioo_subset_Icc_self ht)).continuous
  have := norm_le_of_eLpNorm_top_le_toReal hc hP (hPb s hs t ht) x
  rwa [e1] at this

/-! ### Traces -/

/-- A function continuous up to `s = 0` attains its boundary value in `L^p_loc`. -/
theorem hasTrace_of_continuousOn {G : Type*} [NormedAddCommGroup G] (hS : 0 < S) (p : ℝ≥0∞)
    {U : HPlane → G} (hU : ContinuousOn U (Icc 0 S ×ˢ univ)) :
    HasTrace p U fun x => U (0, x) := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  set c : ℝ≥0∞ := (volume.restrict K) univ ^ p.toReal⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have h0 : Tendsto (fun δ : ℝ => c * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ENNReal.Tendsto.const_mul (a := c) h1 (Or.inr hct)
    simpa using this
  obtain ⟨δ, hδc, hδ⟩ := ((h0.eventually_le_const hε).and self_mem_nhdsWithin).exists
  have hu : UniformContinuousOn U (Icc 0 S ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (hU.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨η, hη, hηU⟩ := Metric.uniformContinuousOn_iff.1 hu δ hδ
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min S η) :=
    Ioo_mem_nhdsGT (lt_min hS hη)
  filter_upwards [hev] with s hs
  have hsS : s ∈ Icc 0 S := ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  have hsl : ∀ r ∈ Icc 0 S, Continuous fun x => U (r, x) := fun r hr =>
    hU.comp_continuous (Continuous.prodMk_right r) fun x => ⟨hr, mem_univ x⟩
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  refine le_trans (eLpNorm_le_of_ae_bound (C := δ)
    ((hsl s hsS).sub (hsl 0 h0S)).aestronglyMeasurable ?_) hδc
  refine ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_
  have := hηU (s, x) ⟨hsS, hx⟩ (0, x) ⟨h0S, hx⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact max_lt (hs.2.trans_le (min_le_right _ _)) hη)
  exact (dist_eq_norm (U (s, x)) (U (0, x))) ▸ this.le

end Magnetic
