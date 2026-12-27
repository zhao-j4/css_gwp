module

public import css_gwp.Difference.Source.Bounds
public import css_gwp.Tension.Main.Transfer
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.SchrodingerDiff.Words
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 10: the jets of a smooth solution as functions of `(s, x)`

At a fixed time `t` a solution in caloric gauge is a caloric extension `(B, ψ)` with its tension
fields. This gives the joint continuity of the weighted jets in `(s, x)`, and their relation with
the norms of Section 6.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The caloric extension of the slice at the time `t` of a solution in caloric gauge, with its
tension fields. -/
structure IsSourceGauge (lam S t : ℝ) (A : DConn) (φ : DSpace → ℂ) (Y : FEConfig) (B : HConn)
    (ψ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) : Prop where
  tension : IsTensionSlice lam S Y B ψ E Ψ
  slice : IsSliceEq S B ψ (A.slice t) (dslice φ t)
  elec : ∀ s ∈ Ioo 0 S, ∀ j, (fun x => E j (s, x)) = A.elec t s j
  schr : ∀ s ∈ Ioo 0 S, (fun x => Ψ (s, x)) = schrSlice lam A φ t s

/-- A solution in caloric gauge has such an extension. -/
theorem IsSmoothDP.exists_sourceGauge {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hlam : 0 < lam) (hS : 0 < S)
    (ht : t ∈ Ioo 0 T) (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) :
    ∃ B ψ E Ψ, IsSourceGauge lam S t A φ (X t 0) B ψ E Ψ := by
  obtain ⟨B, ψ, E, Ψ, θ, hts, -, -, -, hE, he⟩ := h.exists_tensionGauge hlam hS ht
  obtain ⟨hq, hθ⟩ := he hA
  refine ⟨B, ψ, E, Ψ, hts, hq, fun s hs j => (hE s hs).1 j, fun s hs => ?_⟩
  rw [(hE s hs).2, hθ]
  funext x
  simp [gaugeΦ]

namespace IsSourceGauge

variable {lam S t s : ℝ} {A : DConn} {φ : DSpace → ℂ} {Y : FEConfig} {B : HConn}
  {ψ : HPlane → ℂ} {E : Fin 2 → HPlane → ℝ} {Ψ : HPlane → ℂ}

/-- The connection is smooth. -/
theorem smooth_B (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) : ContDiffOn ℝ ∞ B (slab S) := by
  obtain ⟨T', hT', hB, -⟩ := g.slice.flow
  exact hB.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl)

/-- The scalar field is smooth. -/
theorem smooth_ψ (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) : ContDiffOn ℝ ∞ ψ (slab S) := by
  obtain ⟨T', hT', -, hψ⟩ := g.slice.flow
  exact hψ.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl)

/-- The magnetic field is smooth. -/
theorem smooth_mag (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) :
    ContDiffOn ℝ ∞ (fun w => (magField B w : ℂ)) (slab S) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField (isOpen_slab S) g.smooth_B)

/-- The electric field is smooth. -/
theorem smooth_elecC (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => (E j w : ℂ)) (slab S) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (g.tension.smooth_E j)

/-- The jets of `φ` are those of the caloric extension. -/
theorem uJet_eq (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (hs : s ∈ Ioc 0 S)
    (w : List (Fin 2)) : uJet A φ t s w = jetW s B ψ w := by
  funext x
  simp only [uJet, jetW, g.slice.iterCovD_eq hs]

/-- The magnetic field of the extension is that of the solution. -/
theorem magField_eq (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (hs : s ∈ Ioc 0 S) :
    (fun x : Plane => magField B (s, x)) = A.mag t s :=
  funext fun x => g.slice.curv_eq hs 0 1 x

private theorem iterD_slice_ofReal {F : HPlane → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun w => (F w : ℂ)) (slab S)) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : s ∈ Ioo 0 S) (he : (fun y : Plane => F (s, y)) = f) (K : List (Fin 2)) (x : Plane) :
    iterD ex K (fun w => (F w : ℂ)) (s, x) = ((iterD e K f x : ℝ) : ℂ) := by
  rw [iterD_slice hF hs K x]
  have e1 : (fun y : Plane => (F (s, y) : ℂ)) = fun y => (f y : ℂ) := by
    funext y
    rw [← he]
  rw [e1]
  exact iterD_ofReal isOpen_univ hf.contDiffOn e K (mem_univ x)

/-- The electric jets are jets of the extension. -/
theorem eJet_eq {T : ℝ} {X : ℝ → ℝ → FEConfig} (g : IsSourceGauge lam S t A φ Y B ψ E Ψ)
    (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 S) (j : Fin 2)
    (K : List (Fin 2)) : eJet A t s j K = jetQ s (fun w => (E j w : ℂ)) K := by
  funext x
  rw [eJet, jetQ, iterD_slice_ofReal (g.smooth_elecC j)
    (h.contDiff_elec_slice ht (Ioo_subset_Icc_self hs) j) hs (g.elec s hs j)]

/-- The magnetic jets are jets of the extension. -/
theorem mJet_eq {T : ℝ} {X : ℝ → ℝ → FEConfig} (g : IsSourceGauge lam S t A φ Y B ψ E Ψ)
    (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 S) (K : List (Fin 2))
    (x : Plane) : mJet A t s K x = ((s ^ ((K.length : ℝ) / 2) : ℝ) : ℂ) *
      iterD ex K (fun w => (magField B w : ℂ)) (s, x) := by
  rw [mJet, iterD_slice_ofReal g.smooth_mag
    (h.contDiff_mag_slice (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)) hs
    (g.magField_eq (Ioo_subset_Ioc_self hs))]

/-- The top order magnetic jets are jets of `∂_j F₁₂`. -/
theorem mJet_append_eq {T : ℝ} {X : ℝ → ℝ → FEConfig} (g : IsSourceGauge lam S t A φ Y B ψ E Ψ)
    (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 S) (K : List (Fin 2))
    (j : Fin 2) : mJet A t s (K ++ [j]) = jetQ s (dMag B j) K := by
  funext x
  rw [g.mJet_eq h ht hs, jetQ, dMag, iterD_append]
  have e1 : (((K ++ [j]).length : ℝ)) / 2 = ((K.length : ℝ) + 1) / 2 := by simp
  rw [e1]

/-- The jets of the term `𝐃_J CSS` in the extension. -/
theorem cJet_eq (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) (x : Plane) : cJet lam A φ t s J x =
      ((s ^ ((J.length : ℝ) / 2) : ℝ) : ℂ) * iterCovD B ex J Ψ (s, x) := by
  rw [cJet, iterCovD_slice g.smooth_B g.tension.smooth_Ψ hs, g.slice.eq_a s
    (Ioo_subset_Ioc_self hs), g.schr s hs]

/-- The weighted jets of the source are jointly continuous in `(s, x)`. -/
theorem exists_continuousOn_jets {T : ℝ} {X : ℝ → ℝ → FEConfig}
    (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (h : IsSmoothDP lam T S A φ X)
    (ht : t ∈ Ioo 0 T) :
    ∃ (qE : Fin 2 → List (Fin 2) → HPlane → ℂ) (qF f c : List (Fin 2) → HPlane → ℂ),
      (∀ j K, ContinuousOn (qE j K) (slab S)) ∧ (∀ K, ContinuousOn (qF K) (slab S)) ∧
      (∀ L, ContinuousOn (f L) (slab S)) ∧ (∀ J, ContinuousOn (c J) (slab S)) ∧
      ∀ s ∈ Ioo 0 S, (∀ j K x, qE j K (s, x) = eJet A t s j K x) ∧
        (∀ K x, qF K (s, x) = mJet A t s K x) ∧ (∀ L x, f L (s, x) = uJet A φ t s L x) ∧
        (∀ J x, c J (s, x) = cJet lam A φ t s J x) := by
  have hΩ := isOpen_slab S
  have hw : ∀ α : ℝ, ContinuousOn (fun z : HPlane => ((z.1 ^ α : ℝ) : ℂ)) (slab S) := by
    intro α
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact continuousOn_fst.rpow_const fun z hz => Or.inl (mem_slab.1 hz).1.ne'
  refine ⟨fun j K z => ((z.1 ^ (((K.length : ℝ) + 1) / 2) : ℝ) : ℂ) *
      iterD ex K (fun w => (E j w : ℂ)) z,
    fun K z => ((z.1 ^ ((K.length : ℝ) / 2) : ℝ) : ℂ) *
      iterD ex K (fun w => (magField B w : ℂ)) z,
    fun L z => ((z.1 ^ ((L.length : ℝ) / 2) : ℝ) : ℂ) * iterCovD B ex L ψ z,
    fun J z => ((z.1 ^ ((J.length : ℝ) / 2) : ℝ) : ℂ) * iterCovD B ex J Ψ z,
    fun j K => (hw _).mul (contDiffOn_iterD hΩ (g.smooth_elecC j) ex K).continuousOn,
    fun K => (hw _).mul (contDiffOn_iterD hΩ g.smooth_mag ex K).continuousOn,
    fun L => (hw _).mul (contDiffOn_iterCovD hΩ g.smooth_B g.smooth_ψ ex L).continuousOn,
    fun J => (hw _).mul (contDiffOn_iterCovD hΩ g.smooth_B g.tension.smooth_Ψ ex J).continuousOn,
    fun s hs => ⟨fun j K x => ?_, fun K x => ?_, fun L x => ?_, fun J x => ?_⟩⟩
  · rw [g.eJet_eq h ht hs]
    rfl
  · rw [g.mJet_eq h ht hs]
  · rw [g.uJet_eq (Ioo_subset_Ioc_self hs)]
    rfl
  · rw [g.cJet_eq hs]

end IsSourceGauge

end Magnetic
