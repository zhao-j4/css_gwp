module

public import css_gwp.Picard.Path.Slices
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recognising paths in `C^∞([0, T]; H^∞)`, and integration in time

A family of functions which is closed under the partial derivatives in `t` and `x`, up to the
boundary of the slab, and whose members are continuous and bounded in `L²_x`, consists of paths in
`C^∞([0, T]; H^∞)`. As a consequence the primitive in time of a path is a path.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-- The linear map with the values `g₀`, `g₁`, `g₂` on `∂_t`, `∂_1`, `∂_2`. -/
private noncomputable def jac (g₀ g₁ g₂ : F) : HPlane →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight g₀ +
    ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight g₁ +
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight g₂

private theorem plane_decomp (x : Plane) : x = x 0 • e 0 + x 1 • e 1 := by
  ext i
  fin_cases i <;> simp [e]

/-- One dimensional mean value estimate, for a derivative which is close to a constant. -/
private theorem norm_sub_sub_le_of_deriv {f f' : ℝ → F} {s : Set ℝ} {a b : ℝ} {c : F} {ε : ℝ}
    (hs : Convex ℝ s) (hf : ∀ r ∈ s, HasDerivWithinAt f (f' r) s r) (hb : ∀ r ∈ s, ‖f' r - c‖ ≤ ε)
    (ha : a ∈ s) (hbs : b ∈ s) : ‖f b - f a - (b - a) • c‖ ≤ ε * ‖b - a‖ := by
  have h : ∀ r ∈ s, HasDerivWithinAt (fun r => f r - r • c) (f' r - c) s r := fun r hr => by
    have h1 := (hf r hr).sub ((hasDerivAt_id r).smul_const c).hasDerivWithinAt
    rw [one_smul] at h1
    exact h1
  have h2 := hs.norm_image_sub_le_of_norm_hasDerivWithin_le h hb ha hbs
  refine le_of_eq_of_le ?_ h2
  rw [sub_smul]
  congr 1
  abel

/-- Continuous partial derivatives up to the boundary give the derivative within the closed
slab. -/
private theorem hasFDerivWithinAt_of_partial {f g₀ g₁ g₂ : HPlane → F}
    (hg₀ : ContinuousOn g₀ (Icc 0 T ×ˢ univ)) (hg₁ : ContinuousOn g₁ (Icc 0 T ×ˢ univ))
    (hg₂ : ContinuousOn g₂ (Icc 0 T ×ˢ univ))
    (h0 : ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => f (r, x)) (g₀ (t, x)) (Icc 0 T) t)
    (h1 : ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => f (t, x + r • e 0)) (g₁ (t, x)) 0)
    (h2 : ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => f (t, x + r • e 1)) (g₂ (t, x)) 0)
    {z : HPlane} (hz : z ∈ Icc 0 T ×ˢ (univ : Set Plane)) :
    HasFDerivWithinAt f (jac (g₀ z) (g₁ z) (g₂ z)) (Icc 0 T ×ˢ univ) z := by
  have hline : ∀ (j : Fin 2) (g : HPlane → F), (∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => f (t, x + r • e j)) (g (t, x)) 0) → ∀ t ∈ Icc 0 T, ∀ (y : Plane)
      (r : ℝ), HasDerivAt (fun r : ℝ => f (t, y + r • e j)) (g (t, y + r • e j)) r := by
    intro j g h t ht y r
    have h3 : HasDerivAt (fun s : ℝ => f (t, (y + r • e j) + (s - r) • e j))
        (g (t, y + r • e j)) r := by
      have h4 := h t ht (y + r • e j)
      rw [← sub_self r] at h4
      exact HasDerivAt.comp_sub_const r r h4
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [sub_smul]
    congr 2
    abel
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  have hclose : ∀ g : HPlane → F, ContinuousOn g (Icc 0 T ×ˢ univ) →
      ∀ᶠ w in 𝓝[Icc 0 T ×ˢ univ] z, ‖g w - g z‖ ≤ c / 3 := by
    intro g hg
    filter_upwards [Metric.tendsto_nhds.1 (hg z hz) _ hc3] with w hw
    rw [← dist_eq_norm]
    exact hw.le
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hclose g₀ hg₀).and ((hclose g₁ hg₁).and (hclose g₂ hg₂)))
  have hδ4 : 0 < δ / 4 := by positivity
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ / 4, hδ4, ?_⟩
  rintro w ⟨hw, hwS⟩
  obtain ⟨t, x⟩ := z
  obtain ⟨s, y⟩ := w
  have ht : t ∈ Icc 0 T := hz.1
  have hs : s ∈ Icc 0 T := hwS.1
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw
  obtain ⟨hst, hyx⟩ := hw
  set v := y - x with hv
  have hvn : ‖v‖ < δ / 4 := by rwa [hv, ← dist_eq_norm]
  have hv0 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : ‖v 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have hy : y = x + v 0 • e 0 + v 1 • e 1 := by
    rw [add_assoc, ← plane_decomp v, hv]
    abel
  have hmem : ∀ (r : ℝ) (q : Plane), r ∈ Icc 0 T → dist r t < δ → dist q x < δ →
      ‖g₀ (r, q) - g₀ (t, x)‖ ≤ c / 3 ∧ ‖g₁ (r, q) - g₁ (t, x)‖ ≤ c / 3 ∧
        ‖g₂ (r, q) - g₂ (t, x)‖ ≤ c / 3 := by
    intro r q hr h3 h4
    refine hball (a := (r, q)) ⟨?_, hr, mem_univ q⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt h3 h4
  have he : ∀ j : Fin 2, ‖e j‖ = 1 := fun j => by simp [e]
  -- the increment in time
  have hA : ‖f (s, y) - f (t, y) - (s - t) • g₀ (t, x)‖ ≤ c / 3 * ‖s - t‖ := by
    have hsub : uIcc t s ⊆ Icc 0 T := (convex_Icc 0 T).ordConnected.uIcc_subset ht hs
    refine norm_sub_sub_le_of_deriv (f := fun r => f (r, y)) (f' := fun r => g₀ (r, y))
      (convex_uIcc t s) (fun r hr => (h0 r (hsub hr) y).mono hsub) (fun r hr => ?_)
      left_mem_uIcc right_mem_uIcc
    refine (hmem r y (hsub hr) ?_ (hyx.trans (by linarith))).1
    refine lt_of_le_of_lt ?_ (hst.trans (by linarith : δ / 4 < δ))
    rw [dist_comm r, dist_comm s]
    exact Real.dist_left_le_of_mem_uIcc hr
  -- the increments in space
  have hstep : ∀ (j : Fin 2) (g : HPlane → F) (q : Plane) (a : ℝ),
      (∀ r ∈ uIcc 0 a, HasDerivAt (fun r : ℝ => f (t, q + r • e j)) (g (t, q + r • e j)) r) →
      (∀ r ∈ uIcc 0 a, ‖g (t, q + r • e j) - g (t, x)‖ ≤ c / 3) →
      ‖f (t, q + a • e j) - f (t, q) - a • g (t, x)‖ ≤ c / 3 * ‖a‖ := by
    intro j g q a hd hb
    have := norm_sub_sub_le_of_deriv (f := fun r => f (t, q + r • e j))
      (f' := fun r => g (t, q + r • e j)) (convex_uIcc 0 a)
      (fun r hr => (hd r hr).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
    simpa only [zero_smul, add_zero, sub_zero] using this
  have habs : ∀ (a r : ℝ), r ∈ uIcc 0 a → ‖r‖ ≤ ‖a‖ := fun a r hr => by
    have := Real.dist_left_le_of_mem_uIcc hr
    simpa [Real.dist_eq, abs_sub_comm] using this
  have hB : ‖f (t, x + v 0 • e 0) - f (t, x) - v 0 • g₁ (t, x)‖ ≤ c / 3 * ‖v 0‖ := by
    refine hstep 0 g₁ x (v 0) (fun r _ => hline 0 g₁ h1 t ht x r) fun r hr => ?_
    refine (hmem t _ ht (by simpa using hδ) ?_).2.1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one]
    exact lt_of_le_of_lt ((habs _ _ hr).trans hv0) (hvn.trans (by linarith))
  have hC : ‖f (t, y) - f (t, x + v 0 • e 0) - v 1 • g₂ (t, x)‖ ≤ c / 3 * ‖v 1‖ := by
    rw [hy]
    refine hstep 1 g₂ (x + v 0 • e 0) (v 1) (fun r _ => hline 1 g₂ h2 t ht _ r) fun r hr => ?_
    refine (hmem t _ ht (by simpa using hδ) ?_).2.2
    rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, he, he, mul_one, mul_one]
    have h3 := (habs _ _ hr).trans hv1
    linarith
  have hJ : f (s, y) - f (t, x) - jac (g₀ (t, x)) (g₁ (t, x)) (g₂ (t, x)) ((s, y) - (t, x)) =
      (f (s, y) - f (t, y) - (s - t) • g₀ (t, x)) +
        (f (t, x + v 0 • e 0) - f (t, x) - v 0 • g₁ (t, x)) +
        (f (t, y) - f (t, x + v 0 • e 0) - v 1 • g₂ (t, x)) := by
    have : jac (g₀ (t, x)) (g₁ (t, x)) (g₂ (t, x)) ((s, y) - (t, x)) =
        (s - t) • g₀ (t, x) + v 0 • g₁ (t, x) + v 1 • g₂ (t, x) := by
      simp [jac, hv]
    rw [this]
    abel
  change ‖f (s, y) - f (t, x) - jac (g₀ (t, x)) (g₁ (t, x)) (g₂ (t, x)) ((s, y) - (t, x))‖ ≤
    c * ‖(s, y) - (t, x)‖
  rw [hJ]
  refine norm_add₃_le.trans ?_
  have hn1 : ‖s - t‖ ≤ ‖(s, y) - (t, x)‖ := norm_fst_le ((s, y) - (t, x))
  have hn2 : ‖v‖ ≤ ‖(s, y) - (t, x)‖ := norm_snd_le ((s, y) - (t, x))
  have h3 := mul_le_mul_of_nonneg_left hn1 hc3.le
  have h4 := mul_le_mul_of_nonneg_left (hv0.trans hn2) hc3.le
  have h5 := mul_le_mul_of_nonneg_left (hv1.trans hn2) hc3.le
  linarith

/-- A family of functions which is closed under `∂_t`, `∂_1`, `∂_2`, up to the boundary, and whose
members are continuous and bounded in `L²_x`, consists of paths in `C^∞_t H^∞_x`. -/
theorem hinfPath_of_family (hT : 0 < T) (S : Set (HPlane → F))
    (hc : ∀ f ∈ S, ContinuousOn f (Icc 0 T ×ˢ univ))
    (hb : ∀ f ∈ S, ∃ M : ℝ≥0, ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤ M)
    (hx : ∀ f ∈ S, ∀ j, ∃ g ∈ S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => f (t, x + r • e j)) (g (t, x)) 0)
    (ht : ∀ f ∈ S, ∃ g ∈ S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => f (r, x)) (g (t, x)) (Icc 0 T) t) :
    ∀ f ∈ S, HinfPath T f := by
  have hder : ∀ f ∈ S, ∃ g₀ ∈ S, ∃ g₁ ∈ S, ∃ g₂ ∈ S, ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane),
      HasFDerivWithinAt f (jac (g₀ z) (g₁ z) (g₂ z)) (Icc 0 T ×ˢ univ) z := by
    intro f hf
    obtain ⟨g₀, hg₀, h0⟩ := ht f hf
    obtain ⟨g₁, hg₁, h1⟩ := hx f hf 0
    obtain ⟨g₂, hg₂, h2⟩ := hx f hf 1
    exact ⟨g₀, hg₀, g₁, hg₁, g₂, hg₂, fun z hz =>
      hasFDerivWithinAt_of_partial (hc g₀ hg₀) (hc g₁ hg₁) (hc g₂ hg₂) h0 h1 h2 hz⟩
  have hu := uniqueDiffOn_closedSlab hT
  have hsm : ∀ n : ℕ, ∀ f ∈ S, ContDiffOn ℝ n f (Icc 0 T ×ˢ univ) := by
    intro n
    induction n with
    | zero => exact fun f hf => contDiffOn_zero.2 (hc f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨g₀, hg₀, g₁, hg₁, g₂, hg₂, h⟩ := hder f hf
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hu]
      refine ⟨fun z hz => (h z hz).differentiableWithinAt,
        fun h' => absurd h' (WithTop.natCast_ne_top n), ?_⟩
      have hj : ContDiffOn ℝ n (fun z => jac (g₀ z) (g₁ z) (g₂ z)) (Icc 0 T ×ˢ univ) := by
        unfold jac
        exact ((contDiffOn_const.smulRight (ih g₀ hg₀)).add
          (contDiffOn_const.smulRight (ih g₁ hg₁))).add (contDiffOn_const.smulRight (ih g₂ hg₂))
      exact hj.congr fun z hz => (h z hz).fderivWithin (hu z hz)
  have hit : ∀ J : List (Option (Fin 2)), ∀ f ∈ S, ∃ g ∈ S, EqOn (iterD etx J f) g (slab T) := by
    intro J
    induction J with
    | nil => exact fun f hf => ⟨f, hf, fun _ _ => rfl⟩
    | cons i J ih =>
      intro f hf
      obtain ⟨g, hg, heq⟩ := ih f hf
      obtain ⟨g₀, hg₀, g₁, hg₁, g₂, hg₂, h⟩ := hder g hg
      have key : ∀ z ∈ slab T, iterD etx (i :: J) f z = jac (g₀ z) (g₁ z) (g₂ z) (etx i) := by
        intro z hz
        change fderiv ℝ (iterD etx J f) z (etx i) = _
        rw [(heq.eventuallyEq_of_mem ((isOpen_slab_path T).mem_nhds hz)).fderiv_eq,
          ((h z (slab_subset_closed T hz)).hasFDerivAt (closedSlab_mem_nhds hz)).fderiv]
      rcases i with _ | j
      · refine ⟨g₀, hg₀, fun z hz => (key z hz).trans ?_⟩
        simp [jac, etx, es]
      · fin_cases j
        · refine ⟨g₁, hg₁, fun z hz => (key z hz).trans ?_⟩
          simp [jac, etx, ex, e]
        · refine ⟨g₂, hg₂, fun z hz => (key z hz).trans ?_⟩
          simp [jac, etx, ex, e]
  intro f hf
  refine ⟨contDiffOn_infty.2 fun n => hsm n f hf, fun J => ?_⟩
  obtain ⟨g, hg, heq⟩ := hit J f hf
  obtain ⟨M, hM⟩ := hb g hg
  refine ⟨M, ENNReal.coe_ne_top, fun t htt => ?_⟩
  have : (fun x : Plane => iterD etx J f (t, x)) = fun x => g (t, x) :=
    funext fun x => heq ⟨htt, mem_univ x⟩
  rw [this]
  exact hM t htt

/-! ### Integration in time -/

/-- The primitive in time of a path. -/
private noncomputable def prim (f : HPlane → F) (z : HPlane) : F :=
  ∫ s in (0 : ℝ)..z.1, f (s, z.2)

omit [NormedSpace ℝ F] in
/-- A continuous function on `ℝ × ℝ²` which agrees with `f` on the closed slab. -/
private theorem exists_extension (hT : 0 < T) {f : HPlane → F}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) :
    ∃ h : HPlane → F, Continuous h ∧ ∀ t ∈ Icc 0 T, ∀ x, h (t, x) = f (t, x) := by
  refine ⟨fun z => f ((projIcc 0 T hT.le z.1 : ℝ), z.2), ?_, fun t ht x => ?_⟩
  · refine hf.comp_continuous (f := fun z : HPlane => ((projIcc 0 T hT.le z.1 : ℝ), z.2))
      ?_ fun z => ⟨(projIcc 0 T hT.le z.1).2, mem_univ _⟩
    exact (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
      continuous_snd
  · simp only [projIcc_of_mem hT.le ht]

private theorem prim_eq_of_extension {f h : HPlane → F}
    (he : ∀ t ∈ Icc 0 T, ∀ x, h (t, x) = f (t, x)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    prim f (t, x) = ∫ s in (0 : ℝ)..t, h (s, x) := by
  refine intervalIntegral.integral_congr fun s hs => (he s ?_ x).symm
  rw [uIcc_of_le ht.1] at hs
  exact ⟨hs.1, hs.2.trans ht.2⟩

private theorem continuousOn_prim (hT : 0 < T) {f : HPlane → F}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) : ContinuousOn (prim f) (Icc 0 T ×ˢ univ) := by
  obtain ⟨h, hh, he⟩ := exists_extension hT hf
  have h1 : Continuous fun z : HPlane => ∫ s in (0 : ℝ)..z.1, h (s, z.2) := by
    have h2 : Continuous (Function.uncurry fun (z : HPlane) (s : ℝ) => h (s, z.2)) :=
      hh.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h2 continuous_fst
  exact h1.continuousOn.congr fun z hz => prim_eq_of_extension he hz.1 z.2

private theorem hasDerivWithinAt_prim [CompleteSpace F] (hT : 0 < T) {f : HPlane → F}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r => prim f (r, x)) (f (t, x)) (Icc 0 T) t := by
  obtain ⟨h, hh, he⟩ := exists_extension hT hf
  have h1 : Continuous fun s => h (s, x) := hh.comp (continuous_id.prodMk continuous_const)
  have h2 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, h (s, x)) (h (t, x)) t :=
    intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
      h1.stronglyMeasurable.stronglyMeasurableAtFilter h1.continuousAt
  rw [he t ht x] at h2
  exact h2.hasDerivWithinAt.congr (fun r hr => prim_eq_of_extension he hr x)
    (prim_eq_of_extension he ht x)

private theorem hasDerivAt_prim_line (hT : 0 < T) {f g : HPlane → F}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) (hg : ContinuousOn g (Icc 0 T ×ˢ univ)) (j : Fin 2)
    (hd : ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => f (t, x + r • e j)) (g (t, x)) 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivAt (fun r : ℝ => prim f (t, x + r • e j)) (prim g (t, x)) 0 := by
  obtain ⟨h, hh, he⟩ := exists_extension hT hf
  obtain ⟨k, hk, ke⟩ := exists_extension hT hg
  have hsub : uIoc 0 t ⊆ Icc 0 T := by
    rw [uIoc_of_le ht.1]
    exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hline : ∀ s ∈ Icc 0 T, ∀ r : ℝ,
      HasDerivAt (fun r : ℝ => h (s, x + r • e j)) (k (s, x + r • e j)) r := by
    intro s hs r
    have h4 := hd s hs (x + r • e j)
    rw [← sub_self r] at h4
    have h5 := HasDerivAt.comp_sub_const r r h4
    rw [ke s hs]
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    change h (s, x + q • e j) = f (s, x + r • e j + (q - r) • e j)
    rw [he s hs, sub_smul]
    congr 2
    abel
  have hcpt : IsCompact (Icc 0 T ×ˢ Metric.closedBall x 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hk.continuousOn
  have hcont : ∀ r : ℝ, Continuous fun s => h (s, x + r • e j) := fun r =>
    hh.comp (continuous_id.prodMk continuous_const)
  have hkc : ∀ r : ℝ, Continuous fun s => k (s, x + r • e j) := fun r =>
    hk.comp (continuous_id.prodMk continuous_const)
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := t) (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
    (F := fun r s => h (s, x + r • e j)) (F' := fun r s => k (s, x + r • e j))
    (bound := fun _ => C) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun r => (hcont r).aestronglyMeasurable)
    ((hcont 0).intervalIntegrable _ _) (hkc 0).aestronglyMeasurable
    (Eventually.of_forall fun s hs r hr => hC (s, x + r • e j) ⟨hsub hs, by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have : ‖e j‖ = 1 := by simp [e]
      rw [this, mul_one]
      exact (mem_ball_zero_iff.1 hr).le⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s hs r _ => hline s (hsub hs) r)).2
  have h6 : (∫ s in (0 : ℝ)..t, k (s, x + (0 : ℝ) • e j)) = prim g (t, x) := by
    rw [zero_smul, add_zero, prim_eq_of_extension ke ht]
  rw [h6] at key
  refine key.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  exact prim_eq_of_extension he ht _

private theorem enorm_prim_le {f : HPlane → F} {t : ℝ} (ht : 0 ≤ t) (x : Plane) :
    ‖prim f (t, x)‖ₑ ≤ ∫⁻ s in Ioc 0 t, ‖f (s, x)‖ₑ := by
  rw [prim, intervalIntegral.integral_of_le ht]
  exact eNorm_integral_le_lintegral_eNorm _

/-- Integration in time: the primitive of a path is a path, and its time derivative is the
integrand. -/
theorem HinfPath.primitive [FiniteDimensional ℝ F] (hT : 0 < T) {f : HPlane → F}
    (hf : HinfPath T f) : HinfPath T (fun z => ∫ s in (0 : ℝ)..z.1, f (s, z.2)) ∧
      ∀ z ∈ slab T, fderiv ℝ (fun w : HPlane => ∫ s in (0 : ℝ)..w.1, f (s, w.2)) z es = f z := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set S : Set (HPlane → F) := {g | HinfPath T g ∨ ∃ h : HPlane → F, HinfPath T h ∧ g = prim h}
    with hS
  have hfam : ∀ g ∈ S, HinfPath T g := by
    refine hinfPath_of_family hT S (fun g hg => ?_) (fun g hg => ?_) (fun g hg j => ?_)
      (fun g hg => ?_)
    · rcases hg with hg | ⟨h, hh, rfl⟩
      · exact hg.1.continuousOn
      · exact continuousOn_prim hT hh.1.continuousOn
    · rcases hg with hg | ⟨h, hh, rfl⟩
      · obtain ⟨M, hM⟩ := hg.eLpNorm_slice_le hT
        exact ⟨M, fun t ht => hM t (Ioo_subset_Icc_self ht)⟩
      · obtain ⟨M, hM⟩ := hh.eLpNorm_slice_le hT
        refine ⟨M * T.toNNReal, fun t ht => ?_⟩
        have htc := Ioo_subset_Icc_self ht
        have hcont : Continuous fun x : Plane => prim h (t, x) :=
          continuousOn_univ.1 ((continuousOn_prim hT hh.1.continuousOn).comp
            (continuous_const.prodMk continuous_id).continuousOn fun x _ => ⟨htc, mem_univ x⟩)
        refine (eLpNorm_two_le_of_le_lintegral (h := h) (a := 0) (b := t) (M := M)
          (hh.1.continuousOn.mono (prod_mono (Icc_subset_Icc_right htc.2) Subset.rfl))
          hcont.aestronglyMeasurable (enorm_prim_le htc.1)
          fun r hr => hM r ⟨hr.1.le, hr.2.le.trans htc.2⟩).trans ?_
        rw [sub_zero, ENNReal.coe_mul]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal htc.2) _
    · rcases hg with hg | ⟨h, hh, rfl⟩
      · refine ⟨Magnetic.sderiv j g, Or.inl (hg.sderiv hT j), fun t ht x => ?_⟩
        have h1 : DifferentiableAt ℝ (fun y : Plane => g (t, y)) x :=
          (contDiff_slice_closed hg.1 ht).differentiable (by simp) x
        have h2 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
          have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
          rwa [one_smul] at h3
        have h4 : HasFDerivAt (fun y : Plane => g (t, y)) (fderiv ℝ (fun y => g (t, y)) x)
            (x + (0 : ℝ) • e j) := by
          rw [zero_smul, add_zero]
          exact h1.hasFDerivAt
        exact h4.comp_hasDerivAt 0 h2
      · refine ⟨prim (Magnetic.sderiv j h), Or.inr ⟨_, hh.sderiv hT j, rfl⟩, fun t ht x => ?_⟩
        refine hasDerivAt_prim_line hT hh.1.continuousOn (hh.sderiv hT j).1.continuousOn j
          (fun t ht x => ?_) ht x
        have h1 : DifferentiableAt ℝ (fun y : Plane => h (t, y)) x :=
          (contDiff_slice_closed hh.1 ht).differentiable (by simp) x
        have h2 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
          have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
          rwa [one_smul] at h3
        have h4 : HasFDerivAt (fun y : Plane => h (t, y)) (fderiv ℝ (fun y => h (t, y)) x)
            (x + (0 : ℝ) • e j) := by
          rw [zero_smul, add_zero]
          exact h1.hasFDerivAt
        exact h4.comp_hasDerivAt 0 h2
    · rcases hg with hg | ⟨h, hh, rfl⟩
      · exact ⟨Magnetic.tderiv T g, Or.inl (hg.tderiv hT), fun t ht x =>
          hg.hasDerivWithinAt_time hT ht x⟩
      · exact ⟨h, Or.inl hh, fun t ht x => hasDerivWithinAt_prim hT hh.1.continuousOn ht x⟩
  have hP : HinfPath T (prim f) := hfam _ (Or.inr ⟨f, hf, rfl⟩)
  refine ⟨hP, fun z hz => ?_⟩
  change fderiv ℝ (prim f) z es = f z
  rw [← tderiv_eq hP.1 z hz]
  exact (hasDerivWithinAt_prim hT hf.1.continuousOn (Ioo_subset_Icc_self hz.1) z.2).derivWithin
    (uniqueDiffOn_Icc hT _ (Ioo_subset_Icc_self hz.1))

end Magnetic
