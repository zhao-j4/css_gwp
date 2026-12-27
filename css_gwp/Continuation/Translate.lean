module

public import css_gwp.Picard.ExistsIterate.Potential
public import css_gwp.Picard.Algebra

/-!
# Time translation and locality for smooth affine solutions

Translation invariance of (CSS-DT), locality of (CSS-DT), and the behaviour of the classes
`C^∞([0, T]; H^∞)` and of affine paths under translations in time. Used for uniqueness and for the
continuation of smooth solutions (Section 4).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Translations -/

section Translate

variable (c : HPlane) (a : Pot) (φ : HPlane → ℂ)

private theorem tr_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : HPlane → F) :
    fderiv ℝ (fun z => f (z + c)) = fun z => fderiv ℝ f (z + c) :=
  funext fun _ => fderiv_comp_add_right c

/-- Iterated derivatives commute with translations. -/
theorem iterD_comp_add {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ι → E) (c : E) (f : E → F) (J : List ι) :
    iterD d J (fun z => f (z + c)) = fun z => iterD d J f (z + c) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    simp only [iterD_cons]
    rw [ih, fderiv_comp_add_right]

private theorem tr_covD (A : HPlane → HPlane →L[ℝ] ℝ) (v : HPlane) (f : HPlane → ℂ) :
    covD (fun z => A (z + c)) v (fun z => f (z + c)) = fun z => covD A v f (z + c) := by
  funext z
  simp only [covD, tr_fderiv]

private theorem tr_curv (A : HPlane → HPlane →L[ℝ] ℝ) (v w : HPlane) :
    curv (fun z => A (z + c)) v w = fun z => curv A v w (z + c) := by
  funext z
  simp only [curv]
  rw [tr_fderiv c (fun y => A y w), tr_fderiv c (fun y => A y v)]

private theorem tr_covLap (A : HPlane → HPlane →L[ℝ] ℝ) (f : HPlane → ℂ) :
    covLap (fun z => A (z + c)) ex (fun z => f (z + c)) =
      fun z => covLap A ex f (z + c) := by
  funext z
  simp only [covLap, tr_covD]

private theorem tr_lap (f : HPlane → ℝ) :
    lap ex (fun z => f (z + c)) = fun z => lap ex f (z + c) := by
  funext z
  simp only [lap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_fderiv c f]
  change fderiv ℝ (fun z => (fun y => fderiv ℝ f y (ex j)) (z + c)) z (ex j) = _
  rw [tr_fderiv c (fun y => fderiv ℝ f y (ex j))]

private theorem tr_sdiv :
    sdiv (fun k z => a k (z + c)) = fun z => sdiv a (z + c) := by
  funext z
  simp only [sdiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L (e j))
    (fderiv_comp_add_right (f := fun y => a j (z.1 + c.1, y)) (x := z.2) c.2)

/-- (CSS-DT) is invariant under translations in space-time. -/
theorem SolvesCSSDT.comp_add {lam : ℝ} {a : Pot} {φ : HPlane → ℂ} {c z : HPlane}
    (h : SolvesCSSDT lam a φ (z + c)) :
    SolvesCSSDT lam (fun k w => a k (w + c)) (fun w => φ (w + c)) z := by
  have hsp : spConn (fun k w => a k (w + c)) = fun w => spConn a (w + c) := rfl
  refine ⟨?_, fun j => ?_⟩
  · have h1 := h.schrodinger
    simp only [schrOp, higgsV] at h1 ⊢
    rw [hsp, tr_covLap, tr_sdiv, tr_fderiv c φ]
    exact h1
  · have h1 := h.heat j
    have hg : gaussField (spConn (fun k w => a k (w + c))) (fun w => φ (w + c)) =
        fun w => gaussField (spConn a) φ (w + c) := by
      funext w
      simp only [gaussField, gaussTension, magField, hsp, tr_curv]
    have hm : ∀ l, moment (fun k w => a k (w + c)) (fun w => φ (w + c)) l z =
        moment a φ l (z + c) := fun l => by
      simp only [moment, hsp, tr_covD]
    have hf : ∀ l, fluxK (fun k w => a k (w + c)) (fun w => φ (w + c)) l z =
        fluxK a φ l (z + c) := fun l => by
      simp only [fluxK, hm, current, hsp, tr_covD]
    simp only [dtSource] at h1 ⊢
    rw [hg, hf, tr_fderiv c (a j), tr_lap, tr_fderiv c (gaussField (spConn a) φ)]
    simp only [hm]
    exact h1

end Translate

/-! ### Locality -/

section Local

variable {Ω : Set HPlane}

private theorem loc_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hΩ : IsOpen Ω)
    {f g : HPlane → F} (h : EqOn f g Ω) : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun _ hx =>
  (h.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq

/-- (CSS-DT) at a point only depends on the fields near the point. -/
theorem SolvesCSSDT.congr {lam : ℝ} {a b : Pot} {φ ψ : HPlane → ℂ} {z : HPlane}
    (h : SolvesCSSDT lam b ψ z) (hΩ : IsOpen Ω) (hz : z ∈ Ω) (ha : ∀ k, EqOn (a k) (b k) Ω)
    (hφ : EqOn φ ψ Ω) : SolvesCSSDT lam a φ z := by
  have hsp : EqOn (spConn a) (spConn b) Ω := fun y hy => by
    unfold spConn
    exact Finset.sum_congr rfl fun k _ => by rw [ha k hy]
  have hcd : ∀ (v : HPlane) (f g : HPlane → ℂ), EqOn f g Ω →
      EqOn (covD (spConn a) v f) (covD (spConn b) v g) Ω := fun v f g hfg y hy => by
    simp only [covD, loc_fderiv hΩ hfg hy, hsp hy, hfg hy]
  have hsd : EqOn (sdiv a) (sdiv b) Ω := fun y hy => by
    unfold sdiv
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun x => a j (y.1, x)) =ᶠ[𝓝 y.2] fun x => b j (y.1, x) := by
      have h2 : Tendsto (fun x : Plane => ((y.1, x) : HPlane)) (𝓝 y.2) (𝓝 y) :=
        (continuous_const.prodMk continuous_id).tendsto _
      exact h2.eventually ((ha j).eventuallyEq_of_mem (hΩ.mem_nhds hy))
    rw [h1.fderiv_eq]
  have hmag : EqOn (magField (spConn a)) (magField (spConn b)) Ω := fun y hy => by
    have h1 : ∀ w, EqOn (fun y => spConn a y w) (fun y => spConn b y w) Ω := fun w y hy =>
      congrArg (fun L : HPlane →L[ℝ] ℝ => L w) (hsp hy)
    simp only [magField, curv, loc_fderiv hΩ (h1 _) hy]
  have hg : EqOn (gaussField (spConn a) φ) (gaussField (spConn b) ψ) Ω := fun y hy => by
    simp only [gaussField, gaussTension, hφ hy, hmag hy]
  have hm : ∀ l, moment a φ l z = moment b ψ l z := fun l => by
    simp only [moment, hφ hz, hcd _ _ _ hφ hz]
  have hfl : ∀ l, fluxK a φ l z = fluxK b ψ l z := fun l => by
    simp only [fluxK, hm, current, hφ hz, hcd _ _ _ hφ hz]
  refine ⟨?_, fun j => ?_⟩
  · have h1 := h.schrodinger
    have hl : covLap (spConn a) ex φ z = covLap (spConn b) ex ψ z := by
      unfold covLap
      exact Finset.sum_congr rfl fun j _ => hcd _ _ _ (hcd _ _ _ hφ) hz
    simp only [schrOp, higgsV] at h1 ⊢
    rw [loc_fderiv hΩ hφ hz, hl, hsd hz, hφ hz]
    exact h1
  · have h1 := h.heat j
    have hl : lap ex (a j) z = lap ex (b j) z := by
      unfold lap
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : EqOn (fun y => fderiv ℝ (a j) y (ex i)) (fun y => fderiv ℝ (b j) y (ex i)) Ω :=
        fun y hy => by simp only [loc_fderiv hΩ (ha j) hy]
      rw [loc_fderiv hΩ h2 hz]
    simp only [dtSource, hm] at h1 ⊢
    rw [loc_fderiv hΩ (ha j) hz, hl, hfl, loc_fderiv hΩ hg hz]
    exact h1

end Local

/-! ### Translations in time -/

section Time

variable {T s : ℝ} {X₀ : FEConfig} {a : Pot} {φ : HPlane → ℂ}

private theorem tr_point (z : HPlane) (s : ℝ) : ((z.1 + s, z.2) : HPlane) = z + (s, 0) := by
  ext <;> simp

/-- (CSS-DT) is invariant under translations in time. -/
theorem SolvesCSSDT.translate {lam : ℝ} {z : HPlane}
    (h : SolvesCSSDT lam a φ (z.1 + s, z.2)) :
    SolvesCSSDT lam (fun k w => a k (w.1 + s, w.2)) (fun w => φ (w.1 + s, w.2)) z := by
  simp only [tr_point] at h ⊢
  exact h.comp_add

/-- (CSS-DT) on a slab is invariant under translations in time. -/
theorem SolvesCSSDT.translate_slab {lam : ℝ} (hs : 0 ≤ s)
    (h : ∀ z ∈ slab T, SolvesCSSDT lam a φ z) :
    ∀ z ∈ slab (T - s),
      SolvesCSSDT lam (fun k w => a k (w.1 + s, w.2)) (fun w => φ (w.1 + s, w.2)) z := by
  rintro z ⟨⟨h1, h2⟩, -⟩
  refine SolvesCSSDT.translate (h _ ⟨⟨?_, ?_⟩, mem_univ _⟩)
  · change 0 < z.1 + s
    linarith
  · change z.1 + s < T
    linarith

/-- A path on `[0, T]`, read from the time `s` on, is a path on `[0, T - s]`. -/
theorem HinfPath.translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F}
    (hf : HinfPath T f) (hs : 0 ≤ s) : HinfPath (T - s) fun z => f (z.1 + s, z.2) := by
  refine ⟨?_, fun J => ?_⟩
  · refine hf.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      fun z hz => ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change 0 ≤ z.1 + s
      linarith [hz.1.1]
    · change z.1 + s ≤ T
      linarith [hz.1.2]
  · obtain ⟨M, hM, hfM⟩ := hf.2 J
    refine ⟨M, hM, fun t ht => ?_⟩
    have e1 : (fun z : HPlane => f (z.1 + s, z.2)) = fun z => f (z + (s, 0)) := by
      simp only [tr_point]
    have e2 : (fun x : Plane => iterD etx J (fun z => f (z.1 + s, z.2)) (t, x)) =
        fun x => iterD etx J f (t + s, x) := by
      funext x
      rw [e1, iterD_comp_add]
      simp
    rw [e2]
    exact hfM (t + s) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- An affine path on `[0, T]` is an affine path on every shorter interval. -/
theorem IsAffinePath.mono {T' : ℝ} (h : IsAffinePath T X₀ a φ) (hT : T' ≤ T) :
    IsAffinePath T' X₀ a φ :=
  ⟨fun k => (h.a k).mono hT, h.φ.mono hT⟩

/-- An affine path on `[0, T]`, read from the time `s` on, is an affine path on `[0, T - s]`. -/
theorem IsAffinePath.translate (h : IsAffinePath T X₀ a φ) (hs : 0 ≤ s) :
    IsAffinePath (T - s) X₀ (fun k z => a k (z.1 + s, z.2)) fun z => φ (z.1 + s, z.2) :=
  ⟨fun k => (h.a k).translate hs, h.φ.translate hs⟩

/-- Every time slice of an affine path is affine data. -/
theorem IsAffinePath.isAffineDatum (h : IsAffinePath T X₀ a φ) (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 T) : IsAffineDatum X₀ (a.at t) (sl φ t) :=
  ⟨fun k => (h.a k).slice hT t ht, h.φ.slice hT t ht⟩

end Time

end Magnetic
