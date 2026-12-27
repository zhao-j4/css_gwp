module

public import css_gwp.Energy.Defs
public import css_gwp.Conservation.Defs
import css_gwp.Continuation.Translate

/-!
# Section 9: translations in time of smooth solutions

Smooth solutions of (dP-CSS) and of (CSS) can be restricted to shorter time intervals and
translated in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-! ### Translations of the differential operators -/

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A' : E → E →L[ℝ] ℝ)
  (f : E → ℂ) (c : E)

private theorem sh_covD (v : E) :
    covD (fun z => A' (z + c)) v (fun z => f (z + c)) = fun z => covD A' v f (z + c) := by
  funext z
  simp only [covD, fderiv_comp_add_right]

private theorem sh_curv (v w z : E) :
    curv (fun y => A' (y + c)) v w z = curv A' v w (z + c) := by
  simp only [curv]
  rw [fderiv_comp_add_right (f := fun y => A' y w), fderiv_comp_add_right (f := fun y => A' y v)]

private theorem sh_covLap {ι : Type*} [Fintype ι] (d : ι → E) (z : E) :
    covLap (fun y => A' (y + c)) d (fun y => f (y + c)) z = covLap A' d f (z + c) := by
  simp only [covLap, sh_covD]

end Translate

/-- (CSS) at a point is invariant under translations. -/
private theorem sh_solvesCSS {lam : ℝ} {B : HConn} {ψ : HPlane → ℂ} {c z : HPlane}
    (h : SolvesCSS lam B ψ (z + c)) :
    SolvesCSS lam (fun w => B (w + c)) (fun w => ψ (w + c)) z := by
  refine ⟨?_, fun j => ?_⟩
  · have h1 := h.schrodinger
    rw [sh_covD, sh_covLap]
    exact h1
  · have h1 := h.ampere j
    have hcur : ∀ k, current (fun w => B (w + c)) (fun w => ψ (w + c)) (ex k) z =
        current B ψ (ex k) (z + c) := fun k => by
      simp only [current, sh_covD]
    have hF : ∀ k l : Fin 2, curv (fun w => B (w + c)) (ex l) (ex k) =
        fun w => curv B (ex l) (ex k) (w + c) := fun k l => funext fun w => sh_curv B c _ _ w
    rw [sh_curv]
    simp only [hcur, hF, fderiv_comp_add_right]
    exact h1

private theorem sh_point (t₀ : ℝ) (z : HPlane) : ((t₀ + z.1, z.2) : HPlane) = z + (t₀, 0) := by
  ext <;> simp [add_comm]

private theorem sh_dpoint (t₀ : ℝ) (z : DSpace) :
    ((z.1, (t₀ + z.2.1, z.2.2)) : DSpace) = z + (0, (t₀, 0)) := by
  refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
  simp [add_comm]

private theorem sh_timeShift {F : Type*} (t₀ : ℝ) (f : DSpace → F) :
    timeShift t₀ f = fun z => f (z + (0, (t₀, 0))) :=
  funext fun z => congrArg f (sh_dpoint t₀ z)

/-- `C^∞_{t,s} H^∞_x` is stable under translations in time. -/
private theorem sh_boundedHinfDP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T T' t₀ : ℝ} {f : DSpace → F} (hf : BoundedHinfDP T S f) (ht₀ : 0 ≤ t₀)
    (hTT : t₀ + T' ≤ T) : BoundedHinfDP T' S fun z => f (z + (0, (t₀, 0))) := by
  intro J
  obtain ⟨M, hM, hfM⟩ := hf J
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have e1 : (fun x : Plane => iterD dstx J (fun z => f (z + (0, (t₀, 0)))) (s, (t, x))) =
      fun x => iterD dstx J f (s, (t₀ + t, x)) := by
    funext x
    rw [iterD_comp_add]
    exact congrArg (iterD dstx J f) (sh_dpoint t₀ (s, (t, x))).symm
  rw [e1]
  exact hfM s hs (t₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `C^∞_t H^∞_x` is stable under translations in time. -/
private theorem sh_boundedHinf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T T' t₀ : ℝ} {f : HPlane → F} (hf : BoundedHinf T f) (ht₀ : 0 ≤ t₀)
    (hTT : t₀ + T' ≤ T) : BoundedHinf T' fun z => f (z + (t₀, 0)) := by
  intro J
  obtain ⟨M, hM, hfM⟩ := hf J
  refine ⟨M, hM, fun t ht => ?_⟩
  have e1 : (fun x : Plane => iterD etx J (fun z => f (z + (t₀, 0))) (t, x)) =
      fun x => iterD etx J f (t₀ + t, x) := by
    funext x
    rw [iterD_comp_add]
    exact congrArg (iterD etx J f) (sh_point t₀ (t, x)).symm
  rw [e1]
  exact hfM (t₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem sh_tendsto {T T' t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (hTT : t₀ + T' ≤ T) :
    Tendsto (fun r => t₀ + r) (𝓝[Icc 0 T'] t) (𝓝[Icc 0 T] (t₀ + t)) :=
  (continuous_const.add continuous_id).continuousWithinAt.tendsto_nhdsWithin
    fun _ hr => ⟨add_nonneg ht₀ hr.1, (add_le_add le_rfl hr.2).trans hTT⟩

private theorem sh_mem_Icc {T T' t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (hTT : t₀ + T' ≤ T)
    (ht : t ∈ Icc 0 T') : t₀ + t ∈ Icc 0 T :=
  ⟨add_nonneg ht₀ ht.1, (add_le_add le_rfl ht.2).trans hTT⟩

private theorem sh_mem_Ioo {T T' t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (hTT : t₀ + T' ≤ T)
    (ht : t ∈ Ioo 0 T') : t₀ + t ∈ Ioo 0 T :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ### Smooth solutions -/

/-- (dP-CSS) is invariant under translations in time. -/
theorem IsSmoothDP.shift {t₀ T' : ℝ} (h : IsSmoothDP lam T S A φ X) (ht₀ : 0 ≤ t₀)
    (hT' : 0 < T') (hTT : t₀ + T' ≤ T) :
    IsSmoothDP lam T' S (A.shift t₀) (timeShift t₀ φ) fun t => X (t₀ + t) := by
  have _ := hT'
  set τ : DSpace → DSpace := fun z => (z.1, (t₀ + z.2.1, z.2.2)) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_fst.prodMk ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hmaps : MapsTo τ (dboxClosed T' S) (dboxClosed T S) := fun z hz =>
    ⟨hz.1, sh_mem_Icc ht₀ hTT hz.2.1, mem_univ _⟩
  have hA : A.shift t₀ = fun z => A (z + (0, (t₀, 0))) := sh_timeShift t₀ A
  have hφ : timeShift t₀ φ = fun z => φ (z + (0, (t₀, 0))) := sh_timeShift t₀ φ
  refine
    { smooth_A := h.smooth_A.comp hτs.contDiffOn hmaps
      smooth_φ := h.smooth_φ.comp hτs.contDiffOn hmaps
      heat := fun z hz => ?_
      css := fun z hz => ?_
      slice_a := fun t ht s hs k => h.slice_a _ (sh_mem_Icc ht₀ hTT ht) s hs k
      slice_φ := fun t ht s hs => h.slice_φ _ (sh_mem_Icc ht₀ hTT ht) s hs
      smooth_slice := fun t ht s hs => h.smooth_slice _ (sh_mem_Icc ht₀ hTT ht) s hs
      energy := fun N => ?_
      mem := fun t ht => h.mem _ (sh_mem_Icc ht₀ hTT ht)
      continuous := fun t ht => (h.continuous _ (sh_mem_Icc ht₀ hTT ht)).comp
        (sh_tendsto ht₀ hTT)
      potential_t := ?_
      potential_s := ?_
      potential_x := fun j k => ?_ }
  · have hz' : z + (0, (t₀, 0)) ∈ dbox T S := by
      rw [← sh_dpoint]
      exact ⟨hz.1, sh_mem_Ioo ht₀ hTT hz.2.1, mem_univ _⟩
    have h1 := h.heat _ hz'
    rw [hA, hφ]
    refine ⟨?_, fun μ => ?_⟩
    · rw [sh_covD, sh_covLap]
      exact h1.scalar
    · have hF : ∀ l : Fin 2, curv (fun w => A (w + (0, (t₀, 0)))) (dx l) (dtx μ) =
          fun w => curv A (dx l) (dtx μ) (w + (0, (t₀, 0))) := fun l =>
        funext fun w => sh_curv A _ _ _ w
      rw [sh_curv]
      simp only [hF, fderiv_comp_add_right]
      exact h1.gauge μ
  · have hz' : z + (t₀, 0) ∈ slab T := by
      rw [← sh_point]
      exact ⟨sh_mem_Ioo ht₀ hTT hz.1, mem_univ _⟩
    have e1 : (A.shift t₀).atS 0 = fun w => A.atS 0 (w + (t₀, 0)) :=
      funext fun w => congrArg (A.atS 0) (sh_point t₀ w)
    have e2 : (fun w => timeShift t₀ φ (0, w)) = fun w => φ (0, w + (t₀, 0)) :=
      funext fun w => congrArg (fun y => φ (0, y)) (sh_point t₀ w)
    rw [e1, e2]
    exact sh_solvesCSS (ψ := fun w => φ (0, w)) (h.css _ hz')
  · obtain ⟨M, hM, hb⟩ := h.energy N
    exact ⟨M, hM, fun t ht s hs => hb (t₀ + t) (sh_mem_Icc ht₀ hTT ht) s hs⟩
  · have e1 : (fun z => A.shift t₀ z dt) = fun z => (fun y => A y dt) (z + (0, (t₀, 0))) := by
      rw [hA]
    rw [e1]
    exact sh_boundedHinfDP (f := fun y => A y dt) h.potential_t ht₀ hTT
  · have e1 : (fun z => A.shift t₀ z ds) = fun z => (fun y => A y ds) (z + (0, (t₀, 0))) := by
      rw [hA]
    rw [e1]
    exact sh_boundedHinfDP (f := fun y => A y ds) h.potential_s ht₀ hTT
  · have e1 : (fun z => fderiv ℝ (fun w => A.shift t₀ w (dx k)) z (dx j)) =
        fun z => (fun y => fderiv ℝ (fun w => A w (dx k)) y (dx j)) (z + (0, (t₀, 0))) := by
      funext z
      rw [hA]
      exact congrArg (fun L : DSpace →L[ℝ] ℝ => L (dx j))
        (fderiv_comp_add_right (f := fun w => A w (dx k)) (x := z) (0, (t₀, 0)))
    rw [e1]
    exact sh_boundedHinfDP (f := fun y => fderiv ℝ (fun w => A w (dx k)) y (dx j))
      (h.potential_x j k) ht₀ hTT

/-- A smooth solution on `[0, T]` is a smooth solution on `[0, T']` for `T' ≤ T`. -/
theorem IsSmoothDP.mono_time {T' : ℝ} (h : IsSmoothDP lam T S A φ X) (hT' : 0 < T')
    (hTT : T' ≤ T) : IsSmoothDP lam T' S A φ X := by
  have h1 := h.shift le_rfl hT' (by rwa [zero_add])
  have e1 : timeShift 0 φ = φ := by
    funext z
    simp [timeShift]
  have e2 : A.shift 0 = A := by
    funext z
    simp [DConn.shift, timeShift]
  have e3 : (fun t => X (0 + t)) = X := by
    funext t
    rw [zero_add]
  rw [e1, e2, e3] at h1
  exact h1

/-- (CSS) is invariant under translations in time. -/
theorem IsSmoothSolution.shift {t₀ T' : ℝ} {B : HConn} {ψ : HPlane → ℂ} {Y : ℝ → FEConfig}
    (h : IsSmoothSolution lam T B ψ Y) (ht₀ : 0 ≤ t₀) (hT' : 0 < T') (hTT : t₀ + T' ≤ T) :
    IsSmoothSolution lam T' (fun z => B (t₀ + z.1, z.2)) (fun z => ψ (t₀ + z.1, z.2))
      fun t => Y (t₀ + t) := by
  have _ := hT'
  set τ : HPlane → HPlane := fun z => (t₀ + z.1, z.2) with hτ
  have hτs : ContDiff ℝ ∞ τ := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo τ (Icc 0 T' ×ˢ univ) (Icc 0 T ×ˢ univ) := fun z hz =>
    ⟨sh_mem_Icc ht₀ hTT hz.1, mem_univ _⟩
  have hB : (fun z : HPlane => B (t₀ + z.1, z.2)) = fun z => B (z + (t₀, 0)) :=
    funext fun z => congrArg B (sh_point t₀ z)
  have hψ : (fun z : HPlane => ψ (t₀ + z.1, z.2)) = fun z => ψ (z + (t₀, 0)) :=
    funext fun z => congrArg ψ (sh_point t₀ z)
  refine
    { smooth_A := h.smooth_A.comp hτs.contDiffOn hmaps
      smooth_φ := h.smooth_φ.comp hτs.contDiffOn hmaps
      eq := fun z hz => ?_
      slice_a := fun t ht k => h.slice_a _ (sh_mem_Icc ht₀ hTT ht) k
      slice_φ := fun t ht => h.slice_φ _ (sh_mem_Icc ht₀ hTT ht)
      smooth_slice := fun t ht => h.smooth_slice _ (sh_mem_Icc ht₀ hTT ht)
      energy := fun N => ?_
      continuous := fun t ht => (h.continuous _ (sh_mem_Icc ht₀ hTT ht)).comp
        (sh_tendsto ht₀ hTT)
      potential_t := ?_
      potential_x := fun j k => ?_ }
  · have hz' : z + (t₀, 0) ∈ slab T := by
      rw [← sh_point]
      exact ⟨sh_mem_Ioo ht₀ hTT hz.1, mem_univ _⟩
    rw [hB, hψ]
    exact sh_solvesCSS (h.eq _ hz')
  · obtain ⟨M, hM, hb⟩ := h.energy N
    exact ⟨M, hM, fun t ht => hb (t₀ + t) (sh_mem_Icc ht₀ hTT ht)⟩
  · have e1 : (fun z : HPlane => B (t₀ + z.1, z.2) es) =
        fun z => (fun y => B y es) (z + (t₀, 0)) :=
      funext fun z => congrArg (fun y => B y es) (sh_point t₀ z)
    rw [e1]
    exact sh_boundedHinf (f := fun y => B y es) h.potential_t ht₀ hTT
  · have e1 : (fun z => fderiv ℝ (fun w : HPlane => B (t₀ + w.1, w.2) (ex k)) z (ex j)) =
        fun z => (fun y => fderiv ℝ (fun w => B w (ex k)) y (ex j)) (z + (t₀, 0)) := by
      funext z
      have e2 : (fun w : HPlane => B (t₀ + w.1, w.2) (ex k)) =
          fun w => (fun y => B y (ex k)) (w + (t₀, 0)) :=
        funext fun w => congrArg (fun y => B y (ex k)) (sh_point t₀ w)
      rw [e2]
      exact congrArg (fun L : HPlane →L[ℝ] ℝ => L (ex j))
        (fderiv_comp_add_right (f := fun y => B y (ex k)) (x := z) (t₀, 0))
    rw [e1]
    exact sh_boundedHinf (f := fun y => fderiv ℝ (fun w => B w (ex k)) y (ex j))
      (h.potential_x j k) ht₀ hTT

end Magnetic
