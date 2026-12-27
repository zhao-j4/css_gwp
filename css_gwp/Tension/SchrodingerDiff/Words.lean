module

public import css_gwp.Tension.SchrodingerDiff.Pointwise

/-!
# Section 6: the weighted jets and the norms `parNorm`

The `L^p` norm of a weighted jet, or of the difference of two, is bounded by the corresponding
`parNorm` or `parNormDiff`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The `L^p` norm of a real multiple. -/
theorem eLpNorm_ofReal_mul_left {r : ℝ} (hr : 0 ≤ r) (f : Plane → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (r : ℂ) * f x) p volume = ENNReal.ofReal r * eLpNorm f p volume := by
  have h : (fun x => (r : ℂ) * f x) = r • f := by
    funext x
    simp
  rw [h, eLpNorm_const_smul, Real.eNorm_of_nonneg hr]

private theorem exists_word (w : List (Fin 2)) : ∃ J : Fin w.length → Fin 2, List.ofFn J = w :=
  ⟨fun i => w[i], List.ofFn_getElem⟩

/-- One word of `parNorm`. -/
theorem eLpNorm_word_le_parNorm (A : HConn) (α : ℝ) (p : ℝ≥0∞) (U : HPlane → ℂ) (s : ℝ)
    (w : List (Fin 2)) :
    ENNReal.ofReal (s ^ (α + (w.length : ℝ) / 2)) *
        eLpNorm (fun x : Plane => iterCovD A ex w U (s, x)) p volume ≤
      parNorm A α w.length p U s := by
  obtain ⟨J, hJ⟩ := exists_word w
  refine mul_le_mul' le_rfl ?_
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun J : Fin w.length → Fin 2 =>
    eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) U (s, x)) p volume)
    (fun _ _ => zero_le) (Finset.mem_univ J))
  rw [hJ]

/-- One word of `parNormDiff`. -/
theorem eLpNorm_word_sub_le_parNormDiff (A A' : HConn) (α : ℝ) (p : ℝ≥0∞) (U U' : HPlane → ℂ)
    (s : ℝ) (w : List (Fin 2)) :
    ENNReal.ofReal (s ^ (α + (w.length : ℝ) / 2)) *
        eLpNorm (fun x : Plane => iterCovD A ex w U (s, x) - iterCovD A' ex w U' (s, x)) p
          volume ≤
      parNormDiff A A' α w.length p U U' s := by
  obtain ⟨J, hJ⟩ := exists_word w
  refine mul_le_mul' le_rfl ?_
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun J : Fin w.length → Fin 2 =>
    eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) U (s, x) -
      iterCovD A' ex (List.ofFn J) U' (s, x)) p volume)
    (fun _ _ => zero_le) (Finset.mem_univ J))
  rw [hJ]

/-- `‖(s^{1/2}𝐃)^w φ(s)‖_p ≤ parNorm`. -/
theorem eLpNorm_jetW_le {s : ℝ} (hs : 0 < s) (A : HConn) (φ : HPlane → ℂ) (w : List (Fin 2))
    (p : ℝ≥0∞) : eLpNorm (jetW s A φ w) p volume ≤ parNorm A 0 w.length p φ s := by
  refine le_of_eq_of_le ?_ (eLpNorm_word_le_parNorm A 0 p φ s w)
  rw [zero_add]
  exact eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs.le _) _ _

/-- The difference of two weighted jets. -/
theorem eLpNorm_jetW_sub_le {s : ℝ} (hs : 0 < s) (A A' : HConn) (φ φ' : HPlane → ℂ)
    (w : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (fun x => jetW s A φ w x - jetW s A' φ' w x) p volume ≤
      parNormDiff A A' 0 w.length p φ φ' s := by
  refine le_of_eq_of_le ?_ (eLpNorm_word_sub_le_parNormDiff A A' 0 p φ φ' s w)
  rw [zero_add, ← eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs.le _)]
  congr 1
  funext x
  simp [jetW, mul_sub]

/-- `‖s^{1/2} (s^{1/2}∇)^a Q(s)‖_p ≤ parNorm`. -/
theorem eLpNorm_jetQ_le {s : ℝ} (hs : 0 < s) (Q : HPlane → ℂ) (a : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (jetQ s Q a) p volume ≤ parNorm 0 (1 / 2) a.length p Q s := by
  refine le_of_eq_of_le ?_ (eLpNorm_word_le_parNorm 0 (1 / 2) p Q s a)
  have h : (1 : ℝ) / 2 + (a.length : ℝ) / 2 = ((a.length : ℝ) + 1) / 2 := by ring
  rw [iterCovD_zero, h]
  exact eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs.le _) _ _

private theorem iterD_sub_eqOn {S : ℝ} {f g : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab S))
    (hg : ContDiffOn ℝ ∞ g (slab S)) (a : List (Fin 2)) :
    EqOn (iterD ex a (fun w => f w - g w)) (fun w => iterD ex a f w - iterD ex a g w)
      (slab S) := by
  intro z hz
  have h := iterCovD_add_of_contDiffOn (d := ex) (A := (0 : HConn)) (isOpen_slab S)
    contDiffOn_const (hf.sub hg) hg a hz
  simp only [sub_add_cancel, iterCovD_zero] at h
  exact eq_sub_of_add_eq h.symm

/-- The difference of the weighted derivatives of two smooth functions. -/
theorem eLpNorm_jetQ_sub_le {S s : ℝ} (hs : s ∈ Ioo 0 S) {f g : HPlane → ℂ}
    (hf : ContDiffOn ℝ ∞ f (slab S)) (hg : ContDiffOn ℝ ∞ g (slab S)) (a : List (Fin 2))
    (p : ℝ≥0∞) :
    eLpNorm (fun x => jetQ s f a x - jetQ s g a x) p volume ≤
      parNorm 0 (1 / 2) a.length p (fun w => f w - g w) s := by
  refine le_of_eq_of_le ?_ (eLpNorm_jetQ_le hs.1 (fun w => f w - g w) a p)
  congr 1
  funext x
  simp only [jetQ, iterD_sub_eqOn hf hg a (mem_slab.2 hs : ((s, x) : HPlane) ∈ slab S), mul_sub]

/-- The difference of the weighted derivatives of `∇F₁₂`. -/
theorem eLpNorm_jetQ_dMag_sub_le {S s : ℝ} (hs : s ∈ Ioo 0 S) {A A' : HConn}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S)) (j : Fin 2)
    (a : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (fun x => jetQ s (dMag A j) a x - jetQ s (dMag A' j) a x) p volume ≤
      parNorm 0 0 (a.length + 1) p (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) s := by
  have hm : ∀ B : HConn, ContDiffOn ℝ ∞ B (slab S) →
      ContDiffOn ℝ ∞ (fun w => (magField B w : ℂ)) (slab S) := fun B hB =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField (isOpen_slab S) hB)
  have hlen : (a ++ [j]).length = a.length + 1 := by simp
  have h := eLpNorm_word_le_parNorm 0 0 p
    (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) s (a ++ [j])
  rw [hlen, zero_add] at h
  refine le_of_eq_of_le ?_ h
  have hr : (((a.length + 1 : ℕ) : ℝ)) / 2 = ((a.length : ℝ) + 1) / 2 := by
    push_cast
    ring
  rw [hr, ← eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs.1.le _)]
  congr 1
  funext x
  have hz : ((s, x) : HPlane) ∈ slab S := mem_slab.2 hs
  have e : (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) =
      fun w => (magField A w : ℂ) - (magField A' w : ℂ) := by
    funext w
    push_cast
    rfl
  have e2 := iterD_sub_eqOn (hm A hA) (hm A' hA') (a ++ [j]) hz
  simp only [iterCovD_zero, e, e2, jetQ, dMag, ← iterD_append, mul_sub]

/-- `‖s^α (s^{1/2}𝐃)^{(n)} U‖` with `α = 0` is `s^{1/2}` times the norm with `α = -1/2`. -/
theorem parNorm_zero_eq_rpow_mul {s : ℝ} (hs : 0 < s) (A : HConn) (n : ℕ) (p : ℝ≥0∞)
    (U : HPlane → ℂ) :
    parNorm A 0 n p U s = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * parNorm A (-(1 / 2)) n p U s := by
  unfold parNorm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs]
  congr 3
  ring

end Magnetic
