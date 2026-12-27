module

public import css_gwp.Picard.LinearEvolution.Mollify
public import css_gwp.Picard.Path
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Coefficients and source of a linear evolution equation (auxiliary file for `LinearEvolution`)

Spatial derivatives up to the boundary, uniform bounds of the coefficients, multiplication
operators on `L²`, the function `g(t) = u₀ + ∫₀ᵗ f` and the time slices as elements of `L²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LinEvo

/-- The data of the equation `∂_t u = κ Δ u + 2 b · ∇ u + c u + f`, `u(0) = u₀`. -/
structure Data where
  T : ℝ
  κ : ℂ
  b : Pot
  c : HPlane → ℂ
  f : HPlane → ℂ
  u₀ : Plane → ℂ
  hT : 0 < T
  hκ : 0 ≤ κ.re
  hb : ∀ k, CbPath T (b k)
  hc : CbPath T c
  hf : HinfPath T f
  hu₀ : Hinf u₀

/-! ### Derivatives up to the boundary -/

section Deriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-- `∂_J a` on the closed slab. -/
@[expose] noncomputable def dsw (T : ℝ) : List (Fin 2) → (HPlane → F) → HPlane → F
  | [], a => a
  | j :: J, a => dSlab T (some j) (dsw T J a)

/-- `∂_J` preserves `C_b^∞`. -/
lemma cbPath_dsw (hT : 0 < T) {a : HPlane → F} (ha : CbPath T a) (J : List (Fin 2)) :
    CbPath T (dsw T J a) := by
  induction J with
  | nil => exact ha
  | cons j J ih => exact CbPath.dSlab hT ih (some j)

/-- `∂_J` preserves `C^∞([0, T]; H^∞)`. -/
lemma hinfPath_dsw (hT : 0 < T) {a : HPlane → F} (ha : HinfPath T a) (J : List (Fin 2)) :
    HinfPath T (dsw T J a) := by
  induction J with
  | nil => exact ha
  | cons j J ih => exact HinfPath.dSlab hT ih (some j)

/-- `∂_J` preserves smoothness on the closed slab. -/
lemma contDiffOn_dsw (hT : 0 < T) {a : HPlane → F} (ha : ContDiffOn ℝ ∞ a (Icc 0 T ×ˢ univ))
    (J : List (Fin 2)) : ContDiffOn ℝ ∞ (dsw T J a) (Icc 0 T ×ˢ univ) := by
  induction J with
  | nil => exact ha
  | cons j J ih => exact contDiffOn_dSlab hT ih (some j)

/-- On the time slices, `dsw` is the iterated derivative. -/
lemma iterD_slice_dsw (hT : 0 < T) {a : HPlane → F} (ha : ContDiffOn ℝ ∞ a (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (J : List (Fin 2)) :
    iterD e J (fun x => a (t, x)) = fun x => dsw T J a (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J fun x => a (t, x)) x (e j) = _
    rw [ih]
    exact sderiv_eqOn_closed (contDiffOn_dsw hT ha J) j
      (show (t, x) ∈ Icc 0 T ×ˢ (univ : Set Plane) from ⟨ht, mem_univ x⟩)

/-- A `C_b^∞` function is bounded on the closed slab. -/
lemma exists_norm_le_closed (hT : 0 < T) {a : HPlane → F} (ha : CbPath T a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x : Plane, ‖a (t, x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ha.2 []
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  have hc : ContinuousOn (fun s : ℝ => ‖a (s, x)‖) (Icc 0 T) :=
    (ha.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hs, mem_univ x⟩).norm
  have h : ∀ s ∈ Ioo 0 T, ‖a (s, x)‖ ≤ max M 0 := fun s hs =>
    (hM (s, x) ⟨hs, mem_univ x⟩).trans (le_max_left _ _)
  rw [← closure_Ioo hT.ne] at ht hc
  exact le_on_closure h hc continuousOn_const ht

/-- The pointwise derivative in time, up to the boundary. -/
lemma hasDerivWithinAt_dSlab (hT : 0 < T) {a : HPlane → F}
    (ha : ContDiffOn ℝ ∞ a (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r => a (r, x)) (dSlab T none a (t, x)) (Icc 0 T) t := by
  have h : DifferentiableOn ℝ (fun r : ℝ => a (r, x)) (Icc 0 T) :=
    (ha.differentiableOn (by simp)).comp
      (differentiable_id.prodMk (differentiable_const x)).differentiableOn
      fun s hs => ⟨hs, mem_univ x⟩
  rw [← tderiv_eqOn_closed hT ha ⟨ht, mem_univ x⟩]
  exact (h t ht).hasDerivWithinAt

/-- A `C_b^∞` function is Lipschitz in time, uniformly in `x`. -/
lemma exists_lipschitz_time (hT : 0 < T) {a : HPlane → F} (ha : CbPath T a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      ‖a (t, x) - a (s, x)‖ ≤ L * |t - s| := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_closed hT (ha.dSlab hT none)
  refine ⟨L, hL0, fun s hs t ht x => ?_⟩
  have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => hasDerivWithinAt_dSlab hT ha.1 hr x) (fun r hr => hL r hr x) hs ht
  simpa only [Real.norm_eq_abs] using this

end Deriv

namespace Data

variable (d : Data)

/-! ### The coefficients -/

/-- The time, clamped to `[0, T]`. -/
@[expose] noncomputable def π (t : ℝ) : ℝ := projIcc 0 d.T d.hT.le t

/-- The clamped time lies in `[0, T]`. -/
lemma π_mem (t : ℝ) : d.π t ∈ Icc 0 d.T := (projIcc 0 d.T d.hT.le t).2

/-- Clamping is the identity on `[0, T]`. -/
lemma π_of_mem {t : ℝ} (ht : t ∈ Icc 0 d.T) : d.π t = t := by
  simp only [π, projIcc_of_mem d.hT.le ht]

/-- Clamping is continuous. -/
lemma continuous_π : Continuous d.π := continuous_subtypeVal.comp continuous_projIcc

/-- Clamping is `1`-Lipschitz. -/
lemma abs_π_sub (s t : ℝ) : |d.π t - d.π s| ≤ |t - s| := by
  have h := (LipschitzWith.projIcc d.hT.le).dist_le_mul t s
  rw [NNReal.coe_one, one_mul] at h
  exact h

/-- The slices of the coefficient `b`. -/
@[expose] noncomputable def bs (t : ℝ) (k : Fin 2) (x : Plane) : ℝ := d.b k (t, x)

/-- The slices of the coefficient `c`. -/
@[expose] noncomputable def cs (t : ℝ) (x : Plane) : ℂ := d.c (t, x)

/-- The coefficients and their derivatives are bounded uniformly in time. -/
lemma exists_opBound (n : ℕ) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 d.T, OpBound n M (d.bs t) (d.cs t) := by
  have hT := d.hT
  have hbj : ∀ k (J : List (Fin 2)), ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
      ‖dsw d.T J (d.b k) (t, x)‖ ≤ M := fun k J =>
    exists_norm_le_closed hT (cbPath_dsw hT (d.hb k) J)
  have hcj : ∀ J : List (Fin 2), ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
      ‖dsw d.T J d.c (t, x)‖ ≤ M := fun J => exists_norm_le_closed hT (cbPath_dsw hT d.hc J)
  choose Mb hb0 hMb using hbj
  choose Mc hc0 hMc using hcj
  have hS0 : ∀ J, 0 ≤ Mb 0 J + Mb 1 J + Mc J := fun J =>
    add_nonneg (add_nonneg (hb0 0 J) (hb0 1 J)) (hc0 J)
  refine ⟨∑ J ∈ words n, (Mb 0 J + Mb 1 J + Mc J), fun t ht => ?_⟩
  have hle : ∀ J : List (Fin 2), J.length ≤ n →
      Mb 0 J + Mb 1 J + Mc J ≤ ∑ J ∈ words n, (Mb 0 J + Mb 1 J + Mc J) := fun J hJ =>
    Finset.single_le_sum (f := fun J => Mb 0 J + Mb 1 J + Mc J) (fun J _ => hS0 J)
      (mem_words.2 hJ)
  have hbs : ∀ k, ContDiff ℝ ∞ fun x => d.b k (t, x) := fun k =>
    contDiff_slice_closed (d.hb k).1 ht
  refine ⟨fun k => ⟨Complex.ofRealCLM.contDiff.comp (hbs k), fun J hJ x => ?_⟩,
    ⟨contDiff_slice_closed d.hc.1 ht, fun J hJ x => ?_⟩⟩
  · have h1 : iterD e J (fun x => (d.bs t k x : ℂ)) x
        = ((iterD e J (fun x => d.b k (t, x)) x : ℝ) : ℂ) :=
      iterD_ofReal isOpen_univ (hbs k).contDiffOn e J (mem_univ x)
    rw [h1, iterD_slice_dsw hT (d.hb k).1 ht, Complex.norm_real]
    refine (hMb k J t ht x).trans (le_trans ?_ (hle J hJ))
    have := hc0 J
    fin_cases k
    · change Mb 0 J ≤ _
      linarith [hb0 1 J]
    · change Mb 1 J ≤ _
      linarith [hb0 0 J]
  · change ‖iterD e J (fun x => d.c (t, x)) x‖ ≤ _
    rw [iterD_slice_dsw hT d.hc.1 ht]
    exact (hMc J t ht x).trans (le_trans (by linarith [hb0 0 J, hb0 1 J]) (hle J hJ))

/-- The bounds at a fixed time. -/
lemma opBound_all {t : ℝ} (ht : t ∈ Icc 0 d.T) (n : ℕ) : ∃ M, OpBound n M (d.bs t) (d.cs t) := by
  obtain ⟨M, hM⟩ := d.exists_opBound n
  exact ⟨M, hM t ht⟩

/-! ### The function `g(t) = u₀ + ∫₀ᵗ f` -/

/-- `g(t, x) = u₀(x) + ∫₀ᵗ f(s, x) ds`. -/
@[expose] noncomputable def g (z : HPlane) : ℂ := d.u₀ z.2 + ∫ s in (0 : ℝ)..z.1, d.f (s, z.2)

/-- `g ∈ C^∞([0, T]; H^∞)`. -/
lemma hinfPath_g : HinfPath d.T d.g :=
  HinfPath.add (hinfPath_space d.hu₀) (HinfPath.primitive d.hT d.hf).1

/-- Continuity in time at a fixed point. -/
lemma continuousOn_time {a : HPlane → ℂ} (ha : ContinuousOn a (Icc 0 d.T ×ˢ univ)) (x : Plane) :
    ContinuousOn (fun s => a (s, x)) (Icc 0 d.T) :=
  ha.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs => ⟨hs, mem_univ x⟩

/-- Integrability in time at a fixed point. -/
lemma intervalIntegrable_time {a : HPlane → ℂ} (ha : ContinuousOn a (Icc 0 d.T ×ˢ univ))
    (x : Plane) {s t : ℝ} (hs : s ∈ Icc 0 d.T) (ht : t ∈ Icc 0 d.T) :
    IntervalIntegrable (fun r => a (r, x)) volume s t :=
  ((d.continuousOn_time ha x).mono (uIcc_subset_Icc hs ht)).intervalIntegrable

/-- `∂_J g(t, x) = ∂_J u₀(x) + ∫₀ᵗ ∂_J f(s, x) ds`. -/
lemma dsw_g (J : List (Fin 2)) : ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
    dsw d.T J d.g (t, x) = iterD e J d.u₀ x + ∫ s in (0 : ℝ)..t, dsw d.T J d.f (s, x) := by
  have hT := d.hT
  induction J with
  | nil => exact fun _ _ _ => rfl
  | cons j J ih =>
    intro t ht x
    have h0 : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, hT.le⟩
    have hfJ := hinfPath_dsw hT d.hf J
    have hfj := hinfPath_dsw hT d.hf (j :: J)
    have hcont : ContinuousOn (dsw d.T J d.f) (Icc 0 d.T ×ˢ univ) := hfJ.1.continuousOn
    have hcont' : ContinuousOn (dsw d.T (j :: J) d.f) (Icc 0 d.T ×ˢ univ) := hfj.1.continuousOn
    obtain ⟨M, _, hM⟩ := exists_norm_le_closed hT (HinfPath.cb hT hfj)
    have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 d.T := uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 ht)
    have hmeas : ∀ (a : HPlane → ℂ), ContinuousOn a (Icc 0 d.T ×ˢ univ) → ∀ y : Plane,
        AEStronglyMeasurable (fun s => a (s, y)) (volume.restrict (uIoc (0 : ℝ) t)) :=
      fun a ha y => ((d.continuousOn_time ha y).mono hsub).aestronglyMeasurable
        measurableSet_uIoc
    have hline : ∀ (a : HPlane → ℂ), ContDiffOn ℝ ∞ a (Icc 0 d.T ×ˢ univ) → ∀ s ∈ Icc 0 d.T,
        ∀ r : ℝ, HasDerivAt (fun r : ℝ => a (s, x + r • e j))
          (dSlab d.T (some j) a (s, x + r • e j)) r := fun a ha s hs r => by
      have h1 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) r := by
        simpa using ((hasDerivAt_id r).smul_const (e j)).const_add x
      have h2 := (contDiff_slice_closed ha hs).differentiable (by simp) (x + r • e j)
      rw [← sderiv_eqOn_closed ha j (show (s, x + r • e j) ∈ Icc 0 d.T ×ˢ (univ : Set Plane) from
        ⟨hs, mem_univ _⟩)]
      exact h2.hasFDerivAt.comp_hasDerivAt r h1
    have hI : HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..t, dsw d.T J d.f (s, x + r • e j))
        (∫ s in (0 : ℝ)..t, dsw d.T (j :: J) d.f (s, x + (0 : ℝ) • e j)) 0 := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun r s => dsw d.T J d.f (s, x + r • e j))
        (F' := fun r s => dsw d.T (j :: J) d.f (s, x + r • e j)) (bound := fun _ => M)
        (s := univ) univ_mem (Eventually.of_forall fun r => hmeas _ hcont _) ?_
        (hmeas _ hcont' _) (Eventually.of_forall fun s hs r _ => hM s (hsub hs) _)
        intervalIntegrable_const (Eventually.of_forall fun s hs r _ => ?_)).2
      · exact d.intervalIntegrable_time hcont _ h0 ht
      · exact hline _ hfJ.1 s (hsub hs) r
    have hu : HasDerivAt (fun r : ℝ => iterD e J d.u₀ (x + r • e j))
        (iterD e (j :: J) d.u₀ x) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
      have h2 := (differentiable_of_smooth (contDiff_iterD d.hu₀.1 J)) (x + (0 : ℝ) • e j)
      have h3 := h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      simp only [zero_smul, add_zero] at h3
      exact h3
    have hsum := hu.add hI
    have hg := hline _ (contDiffOn_dsw hT d.hinfPath_g.1 J) t ht 0
    simp only [zero_smul, add_zero] at hg hsum
    have he : (fun r : ℝ => dsw d.T J d.g (t, x + r • e j)) = fun r =>
        iterD e J d.u₀ (x + r • e j) + ∫ s in (0 : ℝ)..t, dsw d.T J d.f (s, x + r • e j) :=
      funext fun r => ih t ht _
    rw [he] at hg
    exact hg.unique hsum

/-- `∂_J g(t) - ∂_J g(s) = ∫ₛᵗ ∂_J f`. -/
lemma dsw_g_sub (J : List (Fin 2)) {s t : ℝ} (hs : s ∈ Icc 0 d.T) (ht : t ∈ Icc 0 d.T)
    (x : Plane) : dsw d.T J d.g (t, x) - dsw d.T J d.g (s, x)
      = ∫ r in s..t, dsw d.T J d.f (r, x) := by
  have h0 : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, d.hT.le⟩
  have hc := (hinfPath_dsw d.hT d.hf J).1.continuousOn
  rw [d.dsw_g J t ht, d.dsw_g J s hs, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (d.intervalIntegrable_time hc x h0 ht)
      (d.intervalIntegrable_time hc x h0 hs)]

/-- `∂_t ∂_J g = ∂_J f`. -/
lemma hasDerivWithinAt_dsw_g (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : Plane) :
    HasDerivWithinAt (fun r => dsw d.T J d.g (r, x)) (dsw d.T J d.f (t, x)) (Icc 0 d.T) t := by
  have hc := (hinfPath_dsw d.hT d.hf J).1.continuousOn
  have h := hasDerivWithinAt_dSlab d.hT (contDiffOn_dsw d.hT d.hinfPath_g.1 J) ht x
  -- the derivative is identified through the integral formula
  have : Fact (t ∈ Icc 0 d.T) := ⟨ht⟩
  have h0 : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, d.hT.le⟩
  have hct := d.continuousOn_time hc x
  have hI : HasDerivWithinAt (fun u => ∫ r in (0 : ℝ)..u, dsw d.T J d.f (r, x))
      (dsw d.T J d.f (t, x)) (Icc 0 d.T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (d.intervalIntegrable_time hc x h0 ht)
      (hct.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hct t ht)
  refine (hI.const_add (iterD e J d.u₀ x)).congr (fun u hu => ?_) ?_
  · exact d.dsw_g J u hu x
  · exact d.dsw_g J t ht x

end Data

/-! ### Time slices in `L²` -/

open Classical in
/-- The time slice `a(t, ·)` as an element of `L²` (zero if it does not belong to `L²`). -/
@[expose] noncomputable def sl2 (a : HPlane → ℂ) (t : ℝ) : E2 :=
  if h : MemLp (fun x => a (t, x)) 2 volume then h.toLp _ else 0

/-- The representative of a time slice. -/
lemma sl2_coeFn {a : HPlane → ℂ} {t : ℝ} (h : MemLp (fun x => a (t, x)) 2 volume) :
    sl2 a t =ᵐ[volume] fun x => a (t, x) := by
  rw [sl2, dite_eq_left h]
  exact h.coeFn_toLp

variable {T : ℝ}

/-- The slices of a path belong to `L²`. -/
lemma memLp_slice (hT : 0 < T) {a : HPlane → ℂ} (ha : HinfPath T a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun x => a (t, x)) 2 volume :=
  hinf_memLp (HinfPath.slice hT ha t ht)

/-- The slices of a path are continuous in `L²`. -/
lemma continuousOn_sl2 (hT : 0 < T) {a : HPlane → ℂ} (ha : HinfPath T a) :
    ContinuousOn (sl2 a) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := HinfPath.eLpNorm_sub_le hT ha
  have h : LipschitzOnWith M (sl2 a) (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    have mt := memLp_slice hT ha ht
    have ms := memLp_slice hT ha hs
    rw [dist_eq_norm, sl2, sl2, dite_eq_left mt, dite_eq_left ms, ← MemLp.toLp_sub, Lp.norm_toLp]
    have h1 := hM s hs t ht
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.coe_toReal] at h2
    rw [Real.dist_eq]
    exact h2
  exact h.continuousOn

/-- A path with `Φ(t) - Φ(s) = ∫ₛᵗ Ψ` pointwise has the derivative `Ψ` as an `L²` valued map. -/
lemma hasDerivWithinAt_sl2 (hT : 0 < T) {Φ Ψ : HPlane → ℂ} (hΦ : HinfPath T Φ)
    (hΨ : HinfPath T Ψ)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      Φ (t, x) - Φ (s, x) = ∫ r in s..t, Ψ (r, x))
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt (sl2 Φ) (sl2 Ψ t) (Icc 0 T) t := by
  obtain ⟨M, hM⟩ := HinfPath.eLpNorm_sub_le hT hΨ
  have hΨc : ContinuousOn Ψ (Icc 0 T ×ˢ univ) := hΨ.1.continuousOn
  -- second order estimate, for ordered times
  have key : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → ∀ c ∈ Icc a b, c ∈ Icc 0 T →
      eLpNorm (fun x => Φ (b, x) - Φ (a, x) - (b - a) • Ψ (c, x)) 2 volume
        ≤ (M * ENNReal.ofReal (b - a)) * ENNReal.ofReal (b - a) := by
    intro a b ha hb hab c hc hcT
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
    have hMab : M * ENNReal.ofReal (b - a) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hcont : ContinuousOn (fun z : HPlane => Ψ z - Ψ (c, z.2)) (Icc a b ×ˢ univ) := by
      refine (hΨc.mono (prod_mono hsub Subset.rfl)).sub ?_
      exact hΨc.comp (continuous_const.prodMk continuous_snd).continuousOn
        fun z _ => ⟨hcT, mem_univ _⟩
    have hm : AEStronglyMeasurable (fun x => Φ (b, x) - Φ (a, x) - (b - a) • Ψ (c, x))
        volume := by
      refine (((memLp_slice hT hΦ hb).aestronglyMeasurable.sub
        (memLp_slice hT hΦ ha).aestronglyMeasurable).sub ?_)
      exact ((memLp_slice hT hΨ hcT).aestronglyMeasurable.const_smul (b - a))
    have hpt : ∀ x : Plane, ‖Φ (b, x) - Φ (a, x) - (b - a) • Ψ (c, x)‖ₑ
        ≤ ∫⁻ r in Ioc a b, ‖Ψ (r, x) - Ψ (c, x)‖ₑ := by
      intro x
      have hi : IntervalIntegrable (fun r => Ψ (r, x)) volume a b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab]
        exact hΨc.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨hsub hr, mem_univ x⟩
      have e1 : Φ (b, x) - Φ (a, x) - (b - a) • Ψ (c, x)
          = ∫ r in a..b, (Ψ (r, x) - Ψ (c, x)) := by
        rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
          intervalIntegral.integral_const, h a ha b hb]
      rw [e1, intervalIntegral.integral_of_le hab]
      exact eNorm_integral_le_lintegral_eNorm _
    refine eLpNorm_two_le_of_le_lintegral (h := fun z => Ψ z - Ψ (c, z.2))
      (M := M * ENNReal.ofReal (b - a)) hcont hm hpt fun r hr => ?_
    have hrT : r ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hr)
    refine (hM c hcT r hrT).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact abs_sub_le_iff.2 ⟨by linarith [hr.2, hc.1], by linarith [hr.1, hc.2]⟩
  have hbound : ∀ s ∈ Icc 0 T, ‖sl2 Φ s - sl2 Φ t - (s - t) • sl2 Ψ t‖ ≤ M * (s - t) ^ 2 := by
    intro s hs
    have ms := memLp_slice hT hΦ hs
    have mt := memLp_slice hT hΦ ht
    have mg := memLp_slice hT hΨ ht
    have hae : ⇑(sl2 Φ s - sl2 Φ t - (s - t) • sl2 Ψ t)
        =ᵐ[volume] fun x => Φ (s, x) - Φ (t, x) - (s - t) • Ψ (t, x) := by
      filter_upwards [Lp.coeFn_sub (sl2 Φ s - sl2 Φ t) ((s - t) • sl2 Ψ t),
        Lp.coeFn_sub (sl2 Φ s) (sl2 Φ t), Lp.coeFn_smul (s - t) (sl2 Ψ t), sl2_coeFn ms,
        sl2_coeFn mt, sl2_coeFn mg] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]
    have hR : eLpNorm (fun x => Φ (s, x) - Φ (t, x) - (s - t) • Ψ (t, x)) 2 volume
        ≤ (M * ENNReal.ofReal |s - t|) * ENNReal.ofReal |s - t| := by
      rcases le_total t s with hts | hst
      · rw [abs_of_nonneg (sub_nonneg.2 hts)]
        exact key t s ht hs hts t ⟨le_rfl, hts⟩ ht
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
        have h1 := key s t hs ht hst t ⟨hst, le_rfl⟩ ht
        have e1 : (fun x => Φ (s, x) - Φ (t, x) - (s - t) • Ψ (t, x))
            = -(fun x => Φ (t, x) - Φ (s, x) - (t - s) • Ψ (t, x)) := by
          funext x
          simp only [Pi.neg_apply, sub_smul]
          abel
        rw [e1, eLpNorm_neg]
        exact h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hR
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.coe_toReal, mul_assoc, ← sq, sq_abs] at h2
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    exact h2
  rw [hasDerivWithinAt_iff_isLittleO]
  have h1 : (fun s => sl2 Φ s - sl2 Φ t - (s - t) • sl2 Ψ t)
      =O[𝓝[Icc 0 T] t] fun s => (s - t) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound s hs
  refine h1.trans_isLittleO ?_
  have h2 : (fun s : ℝ => ‖s - t‖ ^ 2) =o[𝓝[Icc 0 T] t] fun s => s - t :=
    (Asymptotics.isLittleO_pow_sub_sub t (m := 2) one_lt_two).mono nhdsWithin_le_nhds
  exact h2.congr_left fun s => by rw [Real.norm_eq_abs, sq_abs]

/-! ### Multiplication operators -/

/-- A continuous bounded coefficient. -/
structure Bdd (a : Plane → ℂ) : Prop where
  cont : Continuous a
  bound : ∃ M : ℝ, ∀ x, ‖a x‖ ≤ M

/-- Products of bounded coefficients and `L²` functions are in `L²`. -/
lemma Bdd.memLp {a : Plane → ℂ} (ha : Bdd a) (g : E2) : MemLp (fun x => a x * g x) 2 volume := by
  obtain ⟨M, hM⟩ := ha.bound
  exact (nrm_mul_le ha.cont hM (Lp.memLp g)).1

/-- `‖a g‖₂ ≤ sup|a| ‖g‖₂`. -/
lemma norm_toLp_mul_le {a : Plane → ℂ} {M : ℝ} (ha : Continuous a) (hM : ∀ x, ‖a x‖ ≤ M) (g : E2)
    (h : MemLp (fun x => a x * g x) 2 volume) : ‖h.toLp _‖ ≤ M * ‖g‖ := by
  rw [norm_toLp_eq]
  refine (nrm_mul_le ha hM (Lp.memLp g)).2.trans_eq ?_
  rw [Lp.norm_def]
  rfl

/-- The operator `g ↦ a g` on `L²`. -/
@[expose] noncomputable def mulOp (a : Plane → ℂ) (ha : Bdd a) : E2 →L[ℂ] E2 :=
  LinearMap.mkContinuous
    { toFun := fun g => (ha.memLp g).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun z g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul z g] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (Classical.choose ha.bound) fun g =>
      norm_toLp_mul_le ha.cont (Classical.choose_spec ha.bound) g (ha.memLp g)

/-- The representative of `mulOp a g`. -/
lemma coeFn_mulOp {a : Plane → ℂ} (ha : Bdd a) (g : E2) :
    mulOp a ha g =ᵐ[volume] fun x => a x * g x :=
  (ha.memLp g).coeFn_toLp

/-- `‖mulOp a - mulOp a'‖ ≤ sup |a - a'|`. -/
lemma norm_mulOp_sub_le {a a' : Plane → ℂ} (ha : Bdd a) (ha' : Bdd a') {N : ℝ}
    (hN : ∀ x, ‖a x - a' x‖ ≤ N) : ‖mulOp a ha - mulOp a' ha'‖ ≤ N := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hN0 fun g => ?_
  have h : MemLp (fun x => (a x - a' x) * g x) 2 volume :=
    (nrm_mul_le (ha.cont.sub ha'.cont) hN (Lp.memLp g)).1
  have e1 : (mulOp a ha - mulOp a' ha') g = h.toLp _ := by
    refine Lp.ext ?_
    rw [sub_apply]
    filter_upwards [Lp.coeFn_sub (mulOp a ha g) (mulOp a' ha' g), coeFn_mulOp ha g,
      coeFn_mulOp ha' g, h.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, sub_mul]
  rw [e1]
  exact norm_toLp_mul_le (ha.cont.sub ha'.cont) hN g h

end Magnetic.LinEvo
