module

public import css_gwp.Paradifferential.Box.Basic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Recognising functions in `C^∞([0, S] × [0, T]; H^∞)`

A family of functions which is closed under the partial derivatives in `x`, `t` and `s`, up to the
boundary of the box, and whose members are continuous and bounded in `L²_x`, consists of functions
in `C^∞([0, S] × [0, T]; H^∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ}

/-- The coordinate of `DSpace` along `dstx i`. -/
private noncomputable def dcoord : Option (Option (Fin 2)) → DSpace →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ ℝ HPlane
  | some none => (ContinuousLinearMap.fst ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ HPlane)
  | some (some j) => (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ HPlane))

/-- The linear map with the value `g i` on `dstx i`. -/
private noncomputable def jac (g : Option (Option (Fin 2)) → F) : DSpace →L[ℝ] F :=
  ∑ i, (dcoord i).smulRight (g i)

private theorem jac_dstx (g : Option (Option (Fin 2)) → F) (i : Option (Option (Fin 2))) :
    jac g (dstx i) = g i := by
  rcases i with _ | _ | j
  · simp [jac, dcoord, dstx, ds, Fintype.sum_option]
  · simp [jac, dcoord, dstx, dtx, dt, es, Fintype.sum_option]
  · fin_cases j <;> simp [jac, dcoord, dstx, dtx, dx, ex, e, Fintype.sum_option]

private theorem dspace_decomp (w : DSpace) :
    w = w.1 • dstx none + w.2.1 • dstx (some none) + w.2.2 0 • dstx (some (some 0)) +
      w.2.2 1 • dstx (some (some 1)) := by
  obtain ⟨s, t, x⟩ := w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [dstx, dtx, ds, dt, dx, es, ex]
  · simp [dstx, dtx, ds, dt, dx, es, ex]
  · ext i
    fin_cases i <;> simp [dstx, dtx, ds, dt, dx, es, ex, e]

private theorem continuous_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E →L[ℝ] ℝ) : Continuous fun v : F => c.smulRight v :=
  (contDiff_const.smulRight contDiff_id : ContDiff ℝ 0 fun v : F => c.smulRight v).continuous

private theorem continuousAt_coprod {X E₁ E₂ : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : X → E₁ →L[ℝ] F} {ψ : X → E₂ →L[ℝ] F} {x : X} (hφ : ContinuousAt φ x)
    (hψ : ContinuousAt ψ x) : ContinuousAt (fun p => (φ p).coprod (ψ p)) x := by
  have h : ∀ p, (φ p).coprod (ψ p) = (φ p).comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
      (ψ p).comp (ContinuousLinearMap.snd ℝ E₁ E₂) := fun p => by
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  simp only [h]
  exact (hφ.clm_comp continuousAt_const).add (hψ.clm_comp continuousAt_const)

/-- Continuous partial derivatives on an open set give differentiability. -/
private theorem differentiableAt_of_partial {f : DSpace → F}
    {g : Option (Option (Fin 2)) → DSpace → F} {Ω : Set DSpace} (hΩ : IsOpen Ω)
    (hd : ∀ i, ∀ z ∈ Ω, HasDerivAt (fun r : ℝ => f (z + r • dstx i)) (g i z) 0)
    (hg : ∀ i, ContinuousOn (g i) Ω) {z : DSpace} (hz : z ∈ Ω) : DifferentiableAt ℝ f z := by
  set L : ℝ × ℝ × ℝ × ℝ → DSpace := fun p => (p.1, p.2.1, p.2.2.1 • e 0 + p.2.2.2 • e 1) with hL
  have hLc : Continuous L := by fun_prop
  have hopen : IsOpen (L ⁻¹' Ω) := hΩ.preimage hLc
  -- the derivatives along the coordinate lines at every point
  have hline : ∀ (i : Option (Option (Fin 2))) (c : ℝ → ℝ × ℝ × ℝ × ℝ) (a : ℝ),
      L (c a) ∈ Ω → (∀ r, L (c r) = L (c a) + (r - a) • dstx i) →
      HasFDerivAt (fun r => f (L (c r)))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (g i (L (c a)))) a := by
    intro i c a ha hc
    have h := hd i _ ha
    rw [← sub_self a] at h
    have h' := HasDerivAt.comp_sub_const a a h
    refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).hasFDerivAt.congr_fderiv
      (by ext; simp)
    exact congrArg f (hc r)
  have hcont : ∀ i (u : ℝ × ℝ × ℝ × ℝ), L u ∈ Ω → ContinuousAt (fun p => g i (L p)) u :=
    fun i u hu => ((hg i).continuousAt (hΩ.mem_nhds hu)).comp hLc.continuousAt
  have hsm : ∀ {X : Type} [TopologicalSpace X] (φ : X → ℝ × ℝ × ℝ × ℝ) (x : X) (i),
      Continuous φ → L (φ x) ∈ Ω →
      ContinuousAt (fun p => (ContinuousLinearMap.id ℝ ℝ).smulRight (g i (L (φ p)))) x := by
    intro X _ φ x i hφ hx
    exact (continuous_smulRight (ContinuousLinearMap.id ℝ ℝ)).continuousAt.comp
      ((hcont i _ hx).comp hφ.continuousAt)
  -- the last two variables
  have h1 : ∀ (a b : ℝ) (v : ℝ × ℝ), L (a, b, v) ∈ Ω →
      HasFDerivAt (fun q : ℝ × ℝ => f (L (a, b, q)))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some (some 0)) (L (a, b, v)))).coprod
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some (some 1)) (L (a, b, v))))) v := by
    intro a b v hv
    have hO : ∀ᶠ q in 𝓝 v, L (a, b, q) ∈ Ω :=
      (hopen.preimage (f := fun q : ℝ × ℝ => (a, b, q)) (by fun_prop)).mem_nhds hv
    refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := v)
      (f := fun c d => f (L (a, b, c, d)))
      (f₁ := fun c d => (ContinuousLinearMap.id ℝ ℝ).smulRight
        (g (some (some 0)) (L (a, b, c, d))))
      (f₂ := fun c d => (ContinuousLinearMap.id ℝ ℝ).smulRight
        (g (some (some 1)) (L (a, b, c, d)))) ?_ ?_
      (hsm (fun q : ℝ × ℝ => (a, b, q)) v _ (by fun_prop) hv)
      (hsm (fun q : ℝ × ℝ => (a, b, q)) v _ (by fun_prop) hv)).hasFDerivAt
    · filter_upwards [hO] with w hw
      refine hline (some (some 0)) (fun r => (a, b, r, w.2)) w.1 hw fun r => ?_
      refine Prod.ext (by simp [hL, dstx, dtx, dx]) (Prod.ext (by simp [hL, dstx, dtx, dx, ex]) ?_)
      simp only [hL, dstx, dtx, dx, ex, Prod.snd_add, Prod.smul_snd]
      module
    · filter_upwards [hO] with w hw
      refine hline (some (some 1)) (fun r => (a, b, w.1, r)) w.2 hw fun r => ?_
      refine Prod.ext (by simp [hL, dstx, dtx, dx]) (Prod.ext (by simp [hL, dstx, dtx, dx, ex]) ?_)
      simp only [hL, dstx, dtx, dx, ex, Prod.snd_add, Prod.smul_snd]
      module
  -- the last three variables
  have h2 : ∀ (a : ℝ) (v : ℝ × ℝ × ℝ), L (a, v) ∈ Ω →
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => f (L (a, q))) v ∧
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => f (L (a, q))) v =
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some none) (L (a, v)))).coprod
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some (some 0)) (L (a, v)))).coprod
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some (some 1)) (L (a, v))))) := by
    intro a v hv
    have hO : ∀ᶠ q in 𝓝 v, L (a, q) ∈ Ω :=
      (hopen.preimage (f := fun q : ℝ × ℝ × ℝ => (a, q)) (by fun_prop)).mem_nhds hv
    have h := (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := v)
      (f := fun b q => f (L (a, b, q)))
      (f₁ := fun b q => (ContinuousLinearMap.id ℝ ℝ).smulRight (g (some none) (L (a, b, q))))
      (f₂ := fun b q => ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (g (some (some 0)) (L (a, b, q)))).coprod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some (some 1)) (L (a, b, q))))) ?_ ?_
      (hsm (fun q : ℝ × ℝ × ℝ => (a, q)) v _ (by fun_prop) hv) ?_).hasFDerivAt
    · exact ⟨h.differentiableAt, h.fderiv⟩
    · filter_upwards [hO] with w hw
      refine hline (some none) (fun r => (a, r, w.2)) w.1 hw fun r => ?_
      refine Prod.ext (by simp [hL, dstx, dtx, dt]) (Prod.ext ?_ (by simp [hL, dstx, dtx, dt, es]))
      simp [hL, dstx, dtx, dt, es]
    · filter_upwards [hO] with w hw
      exact h1 a w.1 w.2 hw
    · exact continuousAt_coprod (hsm (fun q : ℝ × ℝ × ℝ => (a, q)) v _ (by fun_prop) hv)
        (hsm (fun q : ℝ × ℝ × ℝ => (a, q)) v _ (by fun_prop) hv)
  -- all four variables
  have h3 : ∀ v : ℝ × ℝ × ℝ × ℝ, L v ∈ Ω → DifferentiableAt ℝ (fun p => f (L p)) v := by
    intro v hv
    have hO : ∀ᶠ q in 𝓝 v, L q ∈ Ω := hopen.mem_nhds hv
    refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := v)
      (f := fun a q => f (L (a, q)))
      (f₁ := fun a q => (ContinuousLinearMap.id ℝ ℝ).smulRight (g none (L (a, q))))
      (f₂ := fun a q => ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (g (some none) (L (a, q)))).coprod
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some (some 0)) (L (a, q)))).coprod
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (g (some (some 1)) (L (a, q))))))
      ?_ ?_ (hsm (fun q => q) v _ continuous_id hv) ?_).hasFDerivAt.differentiableAt
    · filter_upwards [hO] with w hw
      refine hline none (fun r => (r, w.2)) w.1 hw fun r => ?_
      refine Prod.ext ?_ (by simp [hL, dstx, ds])
      simp [hL, dstx, ds]
    · filter_upwards [hO] with w hw
      have h := h2 w.1 w.2 hw
      exact h.1.hasFDerivAt.congr_fderiv h.2
    · have hc := fun i => hsm (fun q : ℝ × ℝ × ℝ × ℝ => q) v i continuous_id hv
      exact continuousAt_coprod (hc _) (continuousAt_coprod (hc _) (hc _))
  -- back to `DSpace`
  set K : DSpace → ℝ × ℝ × ℝ × ℝ := fun w => (w.1, w.2.1, w.2.2 0, w.2.2 1) with hK
  have hLK : ∀ w, L (K w) = w := by
    intro w
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext i
    fin_cases i <;> simp [hL, hK, e]
  have hKd : DifferentiableAt ℝ K z := by
    have h : ∀ j : Fin 2, DifferentiableAt ℝ (fun w : DSpace => w.2.2 j) z := fun j =>
      (dcoord (some (some j))).differentiableAt
    exact differentiableAt_fst.prodMk
      (differentiableAt_snd.fst.prodMk ((h 0).prodMk (h 1)))
  refine ((h3 (K z) (by rwa [hLK])).comp z hKd).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_)
  simp [hLK]

/-- The closed box is the closure of the open box. -/
private theorem closure_dbox (hT : 0 < T) (hS : 0 < S) : closure (dbox T S) = dboxClosed T S := by
  simp only [dbox, slab, dboxClosed, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne,
    closure_univ]

/-- Continuous partial derivatives up to the boundary give the derivative within the closed
box. -/
private theorem hasFDerivWithinAt_of_partial_box (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    {g : Option (Option (Fin 2)) → DSpace → F} (hf : ContinuousOn f (dboxClosed T S))
    (hg : ∀ i, ContinuousOn (g i) (dboxClosed T S))
    (hd : ∀ i, ∀ z ∈ dbox T S, HasDerivAt (fun r : ℝ => f (z + r • dstx i)) (g i z) 0)
    {z : DSpace} (hz : z ∈ dboxClosed T S) :
    HasFDerivWithinAt f (jac fun i => g i z) (dboxClosed T S) z := by
  have hdiff : ∀ w ∈ dbox T S, DifferentiableAt ℝ f w := fun w hw =>
    differentiableAt_of_partial (isOpen_dbox T S) hd
      (fun i => (hg i).mono (dbox_subset_closed T S)) hw
  have hfd : ∀ w ∈ dbox T S, fderiv ℝ f w = jac fun i => g i w := by
    intro w hw
    have h : ∀ i, fderiv ℝ f w (dstx i) = g i w := by
      intro i
      have h0 : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • dstx i) := by
        rw [zero_smul, add_zero]
        exact (hdiff w hw).hasFDerivAt
      have h1 : HasDerivAt (fun r : ℝ => w + r • dstx i) (dstx i) 0 := by
        have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (dstx i)).const_add w
        rwa [one_smul] at h2
      exact (h0.comp_hasDerivAt 0 h1).unique (hd i w hw)
    refine ContinuousLinearMap.ext fun v => ?_
    rw [dspace_decomp v]
    simp only [map_add, map_smul, h, jac_dstx]
  have hj : ContinuousOn (fun w => jac fun i => g i w) (dboxClosed T S) := by
    unfold jac
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuous_smulRight (dcoord i)).comp_continuousOn (hg i)
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv (f := f) (s := dbox T S) (x := z)
    (f' := jac fun i => g i z) (fun w hw => (hdiff w hw).differentiableWithinAt)
    ((convex_Ioo 0 S).prod ((convex_Ioo 0 T).prod convex_univ)) (isOpen_dbox T S)
    (fun y hy => by
      rw [closure_dbox hT hS] at hy
      exact (hf y hy).mono (dbox_subset_closed T S))
    (by
      refine Tendsto.congr' ?_ ((hj z hz).mono (dbox_subset_closed T S))
      filter_upwards [self_mem_nhdsWithin] with w hw using (hfd w hw).symm)
  rwa [closure_dbox hT hS] at h

/-- A family of continuous functions, bounded in `L²_x`, which is closed under the one-dimensional
derivatives in `x`, `t` and `s` (one-sided at the boundary) consists of functions in
`C^∞([0, S] × [0, T]; H^∞)`. -/
theorem hinfBox_of_family (hT : 0 < T) (hS : 0 < S) (Q : Set (DSpace → F))
    (hc : ∀ f ∈ Q, ContinuousOn f (dboxClosed T S))
    (hb : ∀ f ∈ Q, ∃ M : ℝ≥0, ∀ s ∈ Ioo 0 S, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => f (s, (t, x))) 2 volume ≤ M)
    (hx : ∀ f ∈ Q, ∀ j, ∃ g ∈ Q, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => f (s, (t, x + r • e j))) (g (s, (t, x))) 0)
    (ht : ∀ f ∈ Q, ∃ g ∈ Q, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => f (s, (r, x))) (g (s, (t, x))) (Icc 0 T) t)
    (hs : ∀ f ∈ Q, ∃ g ∈ Q, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => f (r, (t, x))) (g (s, (t, x))) (Icc 0 S) s) :
    ∀ f ∈ Q, HinfBox T S f := by
  have hder : ∀ f ∈ Q, ∃ g : Option (Option (Fin 2)) → DSpace → F, (∀ i, g i ∈ Q) ∧
      ∀ z ∈ dboxClosed T S, HasFDerivWithinAt f (jac fun i => g i z) (dboxClosed T S) z := by
    intro f hf
    have h : ∀ i : Option (Option (Fin 2)), ∃ g ∈ Q, ∀ z ∈ dbox T S,
        HasDerivAt (fun r : ℝ => f (z + r • dstx i)) (g z) 0 := by
      intro i
      rcases i with _ | _ | j
      · obtain ⟨g, hg, h⟩ := hs f hf
        refine ⟨g, hg, fun z hz => ?_⟩
        obtain ⟨s, t, x⟩ := z
        have h1 := (h s (Ioo_subset_Icc_self hz.1) t (Ioo_subset_Icc_self hz.2.1) x).hasDerivAt
          (Icc_mem_nhds hz.1.1 hz.1.2)
        have h2 : HasDerivAt (fun r : ℝ => f (s + r, (t, x))) (g (s, (t, x))) 0 :=
          HasDerivAt.comp_const_add (f := fun r => f (r, (t, x))) s 0 (by rwa [add_zero])
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => congrArg f ?_)
        simp [dstx, ds]
      · obtain ⟨g, hg, h⟩ := ht f hf
        refine ⟨g, hg, fun z hz => ?_⟩
        obtain ⟨s, t, x⟩ := z
        have h1 := (h s (Ioo_subset_Icc_self hz.1) t (Ioo_subset_Icc_self hz.2.1) x).hasDerivAt
          (Icc_mem_nhds hz.2.1.1 hz.2.1.2)
        have h2 : HasDerivAt (fun r : ℝ => f (s, (t + r, x))) (g (s, (t, x))) 0 :=
          HasDerivAt.comp_const_add (f := fun r => f (s, (r, x))) t 0 (by rwa [add_zero])
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => congrArg f ?_)
        simp [dstx, dtx, dt, es]
      · obtain ⟨g, hg, h⟩ := hx f hf j
        refine ⟨g, hg, fun z hz => ?_⟩
        obtain ⟨s, t, x⟩ := z
        have h1 := h s (Ioo_subset_Icc_self hz.1) t (Ioo_subset_Icc_self hz.2.1) x
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => congrArg f ?_)
        simp [dstx, dtx, dx, ex]
    choose g hg h using h
    refine ⟨g, hg, fun z hz => ?_⟩
    exact hasFDerivWithinAt_of_partial_box hT hS (hc f hf) (fun i => hc _ (hg i)) h hz
  have hu := uniqueDiffOn_dboxClosed hT hS
  have hsm : ∀ n : ℕ, ∀ f ∈ Q, ContDiffOn ℝ n f (dboxClosed T S) := by
    intro n
    induction n with
    | zero => exact fun f hf => contDiffOn_zero.2 (hc f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨g, hg, h⟩ := hder f hf
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hu]
      refine ⟨fun z hz => (h z hz).differentiableWithinAt,
        fun h' => absurd h' (WithTop.natCast_ne_top n), ?_⟩
      have hj : ContDiffOn ℝ n (fun z => jac fun i => g i z) (dboxClosed T S) := by
        unfold jac
        exact ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (ih (g i) (hg i))
      exact hj.congr fun z hz => (h z hz).fderivWithin (hu z hz)
  have hit : ∀ J : List (Option (Option (Fin 2))), ∀ f ∈ Q, ∃ g ∈ Q,
      EqOn (iterD dstx J f) g (dbox T S) := by
    intro J
    induction J with
    | nil => exact fun f hf => ⟨f, hf, fun _ _ => rfl⟩
    | cons i J ih =>
      intro f hf
      obtain ⟨g, hg, heq⟩ := ih f hf
      obtain ⟨g', hg', h⟩ := hder g hg
      refine ⟨g' i, hg' i, fun z hz => ?_⟩
      change fderiv ℝ (iterD dstx J f) z (dstx i) = _
      rw [(heq.eventuallyEq_of_mem ((isOpen_dbox T S).mem_nhds hz)).fderiv_eq,
        ((h z (dbox_subset_closed T S hz)).hasFDerivAt (dboxClosed_mem_nhds hz)).fderiv,
        jac_dstx]
  intro f hf
  refine ⟨contDiffOn_infty.2 fun n => hsm n f hf, fun J => ?_⟩
  obtain ⟨g, hg, heq⟩ := hit J f hf
  obtain ⟨M, hM⟩ := hb g hg
  refine ⟨M, ENNReal.coe_ne_top, fun s hs t htt => ?_⟩
  have : (fun x : Plane => iterD dstx J f (s, (t, x))) = fun x => g (s, (t, x)) :=
    funext fun x => heq ⟨hs, htt, mem_univ x⟩
  rw [this]
  exact hM s hs t htt

end Magnetic
