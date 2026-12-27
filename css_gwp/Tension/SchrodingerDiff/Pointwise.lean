module

public import css_gwp.Tension.SchrodingerDiff.Terms
public import css_gwp.Tension.Schrodinger.Leibniz

/-!
# Section 6: the difference of the source of the Schrödinger tension field at one heat-time

The expansion of `s^{1+n/2} 𝐃_J (schrSource)(s)`, `|J| = n`, into products of the weighted jets
`(s^{1/2}𝐃)^w φ`, `s^{1/2} (s^{1/2}∇)^a E` and `s^{1/2} (s^{1/2}∇)^a ∇F₁₂`, and the resulting
`L²` bound for the difference of two solutions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace Magnetic

/-- The weighted jet `(s^{1/2}𝐃)^w φ(s)`. -/
@[expose] def jetW (s : ℝ) (A : HConn) (φ : HPlane → ℂ) (w : List (Fin 2)) (x : Plane) : ℂ :=
  ((s ^ ((w.length : ℝ) / 2) : ℝ) : ℂ) * iterCovD A ex w φ (s, x)

/-- The weighted derivative `s^{1/2} (s^{1/2}∇)^a Q(s)`. -/
@[expose] def jetQ (s : ℝ) (Q : HPlane → ℂ) (a : List (Fin 2)) (x : Plane) : ℂ :=
  ((s ^ (((a.length : ℝ) + 1) / 2) : ℝ) : ℂ) * iterD ex a Q (s, x)

/-- The derivative `∂_j F₁₂` of the magnetic field, as a complex function. -/
@[expose] def dMag (A : HConn) (j : Fin 2) : HPlane → ℂ :=
  iterD ex [j] (fun w => (magField A w : ℂ))

/-- `∂_j F₁₂` is smooth. -/
theorem contDiffOn_dMag {S : ℝ} {A : HConn} (hA : ContDiffOn ℝ ∞ A (slab S)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (dMag A j) (slab S) :=
  contDiffOn_iterD (isOpen_slab S) (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_magField (isOpen_slab S) hA)) ex [j]

/-- The weighted jets are continuous on a heat-time slice. -/
theorem continuous_jetW {S s : ℝ} {A : HConn} {φ : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (hs : s ∈ Ioo 0 S) (w : List (Fin 2)) :
    Continuous (jetW s A φ w) :=
  continuous_const.mul
    (contDiff_slice (contDiffOn_iterCovD (isOpen_slab S) hA hφ ex w) hs).continuous

/-- The weighted derivatives are continuous on a heat-time slice. -/
theorem continuous_jetQ {S s : ℝ} {Q : HPlane → ℂ} (hQ : ContDiffOn ℝ ∞ Q (slab S))
    (hs : s ∈ Ioo 0 S) (a : List (Fin 2)) : Continuous (jetQ s Q a) :=
  continuous_const.mul (contDiff_slice (contDiffOn_iterD (isOpen_slab S) hQ ex a) hs).continuous

/-- The four kinds of terms in `s^{1+n/2} 𝐃_J (schrSource)(s)`. -/
@[expose] def srcJet (lam s : ℝ) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
    (J : List (Fin 2)) (x : Plane) : ℂ :=
  2 * ∑ l, ((wordSplits J).map fun ab =>
      jetQ s (fun w => (E l w : ℂ)) ab.1 x * jetW s A φ (ab.2 ++ [l]) x).sum +
  (-(2 * Complex.I)) * ∑ p : Fin 2 × Fin 2, (eps p.2 p.1 : ℂ) * ((wordSplits J).map fun ab =>
      jetQ s (dMag A p.2) ab.1 x * jetW s A φ (ab.2 ++ [p.1]) x).sum +
  (lam : ℂ) * ∑ l, (2 * ((tripleSplits J).map fun t =>
        conj (jetW s A φ (t.1 ++ [l]) x) * jetW s A φ (t.2.2 ++ [l]) x * jetW s A φ t.2.1 x).sum +
      ((tripleSplits J).map fun t =>
        jetW s A φ (t.2.1 ++ [l]) x * jetW s A φ (t.2.2 ++ [l]) x * conj (jetW s A φ t.1 x)).sum)

private theorem iterD_const_mul {S : ℝ} (c : ℂ) {f : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f (slab S))
    (a : List (Fin 2)) :
    EqOn (iterD ex a (fun w => c * f w)) (fun w => c * iterD ex a f w) (slab S) := by
  have h := iterCovD_const_mul_sum (κ := Unit) (d := ex) (A := (0 : HConn)) (isOpen_slab S)
    contDiffOn_const c (g := fun _ => f) (fun _ => hf) a
  simpa only [Finset.univ_unique, Finset.sum_singleton, iterCovD_zero] using h

private theorem iterD_curv_eq {S : ℝ} {A : HConn} (hA : ContDiffOn ℝ ∞ A (slab S))
    (a : List (Fin 2)) (j l : Fin 2) {z : HPlane} (hz : z ∈ slab S) :
    iterD ex (a ++ [j]) (fun w => (curv A (ex j) (ex l) w : ℂ)) z =
      (eps j l : ℂ) * iterD ex a (dMag A j) z := by
  have hcurv : (fun w => (curv A (ex j) (ex l) w : ℂ)) =
      fun w => (eps j l : ℂ) * (magField A w : ℂ) := by
    funext w
    fin_cases j <;> fin_cases l <;> simp [curv, magField, eps]
  have hm : ContDiffOn ℝ ∞ (fun w => (magField A w : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField (isOpen_slab S) hA)
  rw [hcurv, iterD_const_mul _ hm _ hz]
  dsimp only
  rw [dMag, iterD_append]

private theorem rpow_split {s : ℝ} (hs : 0 < s) {m p q : ℝ} (h : 1 + m / 2 = p + q) :
    ((s ^ (1 + m / 2) : ℝ) : ℂ) = ((s ^ p : ℝ) : ℂ) * ((s ^ q : ℝ) : ℂ) := by
  rw [h, Real.rpow_add hs, Complex.ofReal_mul]

/-- The expansion of `s^{1+n/2} 𝐃_J (schrSource)(s)` in weighted jets. -/
theorem rpow_mul_iterCovD_schrSource (lam : ℝ) {S s : ℝ} {A : HConn}
    (hA : ContDiffOn ℝ ∞ A (slab S)) {φ : HPlane → ℂ} (hφ : ContDiffOn ℝ ∞ φ (slab S))
    {E : Fin 2 → HPlane → ℝ} (hE : ∀ j, ContDiffOn ℝ ∞ (E j) (slab S)) (J : List (Fin 2))
    (hs : s ∈ Ioo 0 S) (x : Plane) :
    ((s ^ (1 + (J.length : ℝ) / 2) : ℝ) : ℂ) * iterCovD A ex J (schrSource lam A φ E) (s, x) =
      srcJet lam s A φ E J x := by
  have hz : ((s, x) : HPlane) ∈ slab S := mem_slab.2 hs
  have hs0 : 0 < s := hs.1
  rw [iterCovD_schrSource lam hA hφ hE J hz]
  set c : ℂ := ((s ^ (1 + (J.length : ℝ) / 2) : ℝ) : ℂ) with hc
  dsimp only
  unfold srcJet
  have hdist : ∀ a b d : ℂ, c * (2 * a + -(2 * Complex.I) * b + (lam : ℂ) * d) =
      2 * (c * a) + -(2 * Complex.I) * (c * b) + (lam : ℂ) * (c * d) := fun a b d => by ring
  rw [hdist]
  have h1 : ∀ l : Fin 2, c * ((wordSplits J).map fun ab =>
        iterD ex ab.1 (fun w => (E l w : ℂ)) (s, x) * iterCovD A ex (ab.2 ++ [l]) φ (s, x)).sum =
      ((wordSplits J).map fun ab =>
        jetQ s (fun w => (E l w : ℂ)) ab.1 x * jetW s A φ (ab.2 ++ [l]) x).sum := by
    intro l
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun ab hab => ?_)
    have hlen := length_of_mem_wordSplits J ab hab
    have h : 1 + (J.length : ℝ) / 2 =
        ((ab.1.length : ℝ) + 1) / 2 + ((ab.2 ++ [l]).length : ℝ) / 2 := by
      rw [← hlen, List.length_append, List.length_singleton]
      push_cast
      ring
    rw [hc, rpow_split hs0 h]
    unfold jetQ jetW
    ring
  have h2 : ∀ p : Fin 2 × Fin 2, c * ((wordSplits J).map fun ab =>
        iterD ex (ab.1 ++ [p.2]) (fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) (s, x) *
          iterCovD A ex (ab.2 ++ [p.1]) φ (s, x)).sum =
      (eps p.2 p.1 : ℂ) * ((wordSplits J).map fun ab =>
        jetQ s (dMag A p.2) ab.1 x * jetW s A φ (ab.2 ++ [p.1]) x).sum := by
    intro p
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun ab hab => ?_)
    have hlen := length_of_mem_wordSplits J ab hab
    have h : 1 + (J.length : ℝ) / 2 =
        ((ab.1.length : ℝ) + 1) / 2 + ((ab.2 ++ [p.1]).length : ℝ) / 2 := by
      rw [← hlen, List.length_append, List.length_singleton]
      push_cast
      ring
    rw [hc, rpow_split hs0 h, iterD_curv_eq hA _ _ _ hz]
    unfold jetQ jetW
    ring
  have h3 : ∀ l : Fin 2, c * ((tripleSplits J).map fun t =>
        conj (iterCovD A ex (t.1 ++ [l]) φ (s, x)) * iterCovD A ex t.2.1 φ (s, x) *
          iterCovD A ex (t.2.2 ++ [l]) φ (s, x)).sum =
      ((tripleSplits J).map fun t =>
        conj (jetW s A φ (t.1 ++ [l]) x) * jetW s A φ (t.2.2 ++ [l]) x *
          jetW s A φ t.2.1 x).sum := by
    intro l
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have hlen := length_of_mem_tripleSplits J t ht
    have h : 1 + (J.length : ℝ) / 2 = ((t.1 ++ [l]).length : ℝ) / 2 +
        ((t.2.2 ++ [l]).length : ℝ) / 2 + (t.2.1.length : ℝ) / 2 := by
      rw [← hlen, List.length_append, List.length_append, List.length_singleton]
      push_cast
      ring
    have hsplit : c = ((s ^ (((t.1 ++ [l]).length : ℝ) / 2) : ℝ) : ℂ) *
        ((s ^ (((t.2.2 ++ [l]).length : ℝ) / 2) : ℝ) : ℂ) *
        ((s ^ ((t.2.1.length : ℝ) / 2) : ℝ) : ℂ) := by
      rw [hc, h, Real.rpow_add hs0, Real.rpow_add hs0, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [hsplit]
    unfold jetW
    rw [map_mul, Complex.conj_ofReal]
    ring
  have h4 : ∀ l : Fin 2, c * ((tripleSplits J).map fun t =>
        conj (iterCovD A ex t.1 φ (s, x)) * iterCovD A ex (t.2.1 ++ [l]) φ (s, x) *
          iterCovD A ex (t.2.2 ++ [l]) φ (s, x)).sum =
      ((tripleSplits J).map fun t =>
        jetW s A φ (t.2.1 ++ [l]) x * jetW s A φ (t.2.2 ++ [l]) x *
          conj (jetW s A φ t.1 x)).sum := by
    intro l
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have hlen := length_of_mem_tripleSplits J t ht
    have h : 1 + (J.length : ℝ) / 2 = ((t.2.1 ++ [l]).length : ℝ) / 2 +
        ((t.2.2 ++ [l]).length : ℝ) / 2 + (t.1.length : ℝ) / 2 := by
      rw [← hlen, List.length_append, List.length_append, List.length_singleton]
      push_cast
      ring
    have hsplit : c = ((s ^ (((t.2.1 ++ [l]).length : ℝ) / 2) : ℝ) : ℂ) *
        ((s ^ (((t.2.2 ++ [l]).length : ℝ) / 2) : ℝ) : ℂ) *
        ((s ^ ((t.1.length : ℝ) / 2) : ℝ) : ℂ) := by
      rw [hc, h, Real.rpow_add hs0, Real.rpow_add hs0, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [hsplit]
    unfold jetW
    rw [map_mul, Complex.conj_ofReal]
    ring
  congr 1
  congr 1
  · congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => h1 l
  · congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => h2 p
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h3 l, ← h4 l]
    ring

private theorem eLpNorm_fin_sum_le {ι : Type*} [Fintype ι] (F F' : ι → Plane → ℂ) (B : ℝ≥0∞)
    (h : ∀ i, eLpNorm (fun x => F i x - F' i x) 2 volume ≤ B) :
    eLpNorm (fun x => (∑ i, F i x) - ∑ i, F' i x) 2 volume ≤ Fintype.card ι * B := by
  have e : (fun x => (∑ i, F i x) - ∑ i, F' i x) = ∑ i, fun x => F i x - F' i x := by
    funext x
    simp [Finset.sum_sub_distrib]
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp

private theorem eLpNorm_const_mul_sub_le (c : ℂ) (F F' : Plane → ℂ) :
    eLpNorm (fun x => c * F x - c * F' x) 2 volume ≤
      ‖c‖ₑ * eLpNorm (fun x => F x - F' x) 2 volume := by
  have e : (fun x => c * F x - c * F' x) = c • fun x => F x - F' x := by
    funext x
    simp [mul_sub]
  rw [e]
  exact eLpNorm_const_smul_le

/-- **The difference of the sources at one heat-time**: for `|J| = n`, if the weighted jets of
`φ, φ'` are factors with bounds `P, g, h, Δ, ρ`, and those of `E'` and `∇F₁₂'` are bounded by `q`
in `L^∞`, and the differences by `dq` in `L²`, then
`‖s^{1+n/2} δ𝐃_J (schrSource)‖₂ ≤ 12 2^n (dq g + q Δ) + 6 |λ| 4^n (3 P g Δ + ρ (g² + g h))`. -/
theorem eLpNorm_srcJet_sub_le (lam : ℝ) {S s : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ}
    {E E' : Fin 2 → HPlane → ℝ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hA' : ContDiffOn ℝ ∞ A' (slab S)) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    (hφ' : ContDiffOn ℝ ∞ φ' (slab S)) (hE : ∀ j, ContDiffOn ℝ ∞ (E j) (slab S))
    (hE' : ∀ j, ContDiffOn ℝ ∞ (E' j) (slab S)) (hs : s ∈ Ioo 0 S) (J : List (Fin 2))
    {P g h Δ ρ dq q : ℝ≥0∞} (hg : g ≠ ⊤) (hh : h ≠ ⊤)
    (hfac : ∀ w : List (Fin 2), w.length ≤ J.length + 1 →
      IsDiffFactor P g h Δ ρ (!w.isEmpty) (jetW s A φ w) (jetW s A' φ' w))
    (hqE : ∀ (l : Fin 2) (a : List (Fin 2)), a.length ≤ J.length →
      eLpNorm (jetQ s (fun w => (E' l w : ℂ)) a) ⊤ volume ≤ q ∧
        eLpNorm (fun x => jetQ s (fun w => (E l w : ℂ)) a x -
          jetQ s (fun w => (E' l w : ℂ)) a x) 2 volume ≤ dq)
    (hqF : ∀ (j : Fin 2) (a : List (Fin 2)), a.length ≤ J.length →
      eLpNorm (jetQ s (dMag A' j) a) ⊤ volume ≤ q ∧
        eLpNorm (fun x => jetQ s (dMag A j) a x - jetQ s (dMag A' j) a x) 2 volume ≤ dq) :
    eLpNorm (fun x => srcJet lam s A φ E J x - srcJet lam s A' φ' E' J x) 2 volume ≤
      12 * 2 ^ J.length * (dq * g + q * Δ) +
        6 * ‖(lam : ℂ)‖ₑ * 4 ^ J.length * (3 * (P * g * Δ) + ρ * (g * g + g * h)) := by
  set B : ℝ≥0∞ := dq * g + q * Δ with hB
  set T : ℝ≥0∞ := 3 * (P * g * Δ) + ρ * (g * g + g * h) with hT
  have hW := fun w => continuous_jetW hA hφ hs w
  have hW' := fun w => continuous_jetW hA' hφ' hs w
  have hEc : ∀ l, ContDiffOn ℝ ∞ (fun w => (E l w : ℂ)) (slab S) := fun l =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hE l)
  have hEc' : ∀ l, ContDiffOn ℝ ∞ (fun w => (E' l w : ℂ)) (slab S) := fun l =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hE' l)
  have hlen : ((wordSplits J).length : ℝ≥0∞) = 2 ^ J.length := by
    rw [length_wordSplits_eq]
    norm_num
  have htri : ((tripleSplits J).length : ℝ≥0∞) ≤ 4 ^ J.length := by
    exact_mod_cast length_tripleSplits_le J
  -- the sums of products of two factors
  have hbi : ∀ (Q Q' : HPlane → ℂ) (l : Fin 2), ContDiffOn ℝ ∞ Q (slab S) →
      ContDiffOn ℝ ∞ Q' (slab S) → (∀ a : List (Fin 2), a.length ≤ J.length →
        eLpNorm (jetQ s Q' a) ⊤ volume ≤ q ∧
          eLpNorm (fun x => jetQ s Q a x - jetQ s Q' a x) 2 volume ≤ dq) →
      eLpNorm (fun x => ((wordSplits J).map fun ab =>
          jetQ s Q ab.1 x * jetW s A φ (ab.2 ++ [l]) x).sum -
        ((wordSplits J).map fun ab =>
          jetQ s Q' ab.1 x * jetW s A' φ' (ab.2 ++ [l]) x).sum) 2 volume ≤ 2 ^ J.length * B := by
    intro Q Q' l hQ hQ' hq
    refine (eLpNorm_listSum_sub_le (wordSplits J)
      (fun ab x => jetQ s Q ab.1 x * jetW s A φ (ab.2 ++ [l]) x)
      (fun ab x => jetQ s Q' ab.1 x * jetW s A' φ' (ab.2 ++ [l]) x) B
      (fun ab _ => (continuous_jetQ hQ hs _).mul (hW _))
      (fun ab _ => (continuous_jetQ hQ' hs _).mul (hW' _)) fun ab hab => ?_).trans_eq
      (by rw [hlen])
    have hl := length_of_mem_wordSplits J ab hab
    obtain ⟨hq1, hq2⟩ := hq ab.1 (by omega)
    have hf := hfac (ab.2 ++ [l]) (by rw [List.length_append, List.length_singleton]; omega)
    have hne : (!(ab.2 ++ [l]).isEmpty) = true := by simp
    rw [hne] at hf
    obtain ⟨h1, -, -, -, h5⟩ := hf.der rfl
    exact eLpNorm_bi_sub_le (continuous_jetQ hQ hs _) (continuous_jetQ hQ' hs _) (hW _) (hW' _)
      hq2 h1 hq1 h5
  -- the sums of products of three factors
  have hfacne : ∀ (w : List (Fin 2)) (l : Fin 2), w.length ≤ J.length →
      IsDiffFactor P g h Δ ρ true (jetW s A φ (w ++ [l])) (jetW s A' φ' (w ++ [l])) := by
    intro w l hw
    have hf := hfac (w ++ [l]) (by rw [List.length_append, List.length_singleton]; omega)
    have hne : (!(w ++ [l]).isEmpty) = true := by simp
    rwa [hne] at hf
  have h3 : ∀ l : Fin 2, eLpNorm (fun x => ((tripleSplits J).map fun t =>
          conj (jetW s A φ (t.1 ++ [l]) x) * jetW s A φ (t.2.2 ++ [l]) x *
            jetW s A φ t.2.1 x).sum -
        ((tripleSplits J).map fun t =>
          conj (jetW s A' φ' (t.1 ++ [l]) x) * jetW s A' φ' (t.2.2 ++ [l]) x *
            jetW s A' φ' t.2.1 x).sum) 2 volume ≤ 4 ^ J.length * T := by
    intro l
    refine (eLpNorm_listSum_sub_le (tripleSplits J)
      (fun t x => conj (jetW s A φ (t.1 ++ [l]) x) * jetW s A φ (t.2.2 ++ [l]) x *
        jetW s A φ t.2.1 x)
      (fun t x => conj (jetW s A' φ' (t.1 ++ [l]) x) * jetW s A' φ' (t.2.2 ++ [l]) x *
        jetW s A' φ' t.2.1 x) T
      (fun t _ => ((Complex.continuous_conj.comp (hW _)).mul (hW _)).mul (hW _))
      (fun t _ => ((Complex.continuous_conj.comp (hW' _)).mul (hW' _)).mul (hW' _))
      fun t ht => ?_).trans (mul_le_mul' htri le_rfl)
    have hl := length_of_mem_tripleSplits J t ht
    exact eLpNorm_tri_sub_le hg hh (hfacne t.1 l (by omega)).conj (hfacne t.2.2 l (by omega))
      (hfac t.2.1 (by omega))
  have h4 : ∀ l : Fin 2, eLpNorm (fun x => ((tripleSplits J).map fun t =>
          jetW s A φ (t.2.1 ++ [l]) x * jetW s A φ (t.2.2 ++ [l]) x *
            conj (jetW s A φ t.1 x)).sum -
        ((tripleSplits J).map fun t =>
          jetW s A' φ' (t.2.1 ++ [l]) x * jetW s A' φ' (t.2.2 ++ [l]) x *
            conj (jetW s A' φ' t.1 x)).sum) 2 volume ≤ 4 ^ J.length * T := by
    intro l
    refine (eLpNorm_listSum_sub_le (tripleSplits J)
      (fun t x => jetW s A φ (t.2.1 ++ [l]) x * jetW s A φ (t.2.2 ++ [l]) x *
        conj (jetW s A φ t.1 x))
      (fun t x => jetW s A' φ' (t.2.1 ++ [l]) x * jetW s A' φ' (t.2.2 ++ [l]) x *
        conj (jetW s A' φ' t.1 x)) T
      (fun t _ => ((hW _).mul (hW _)).mul (Complex.continuous_conj.comp (hW _)))
      (fun t _ => ((hW' _).mul (hW' _)).mul (Complex.continuous_conj.comp (hW' _)))
      fun t ht => ?_).trans (mul_le_mul' htri le_rfl)
    have hl := length_of_mem_tripleSplits J t ht
    exact eLpNorm_tri_sub_le hg hh (hfacne t.2.1 l (by omega)) (hfacne t.2.2 l (by omega))
      (hfac t.1 (by omega)).conj
  -- assembly
  set X1 : Plane → ℂ := fun x => ∑ l, ((wordSplits J).map fun ab =>
    jetQ s (fun w => (E l w : ℂ)) ab.1 x * jetW s A φ (ab.2 ++ [l]) x).sum with hX1
  set Y1 : Plane → ℂ := fun x => ∑ l, ((wordSplits J).map fun ab =>
    jetQ s (fun w => (E' l w : ℂ)) ab.1 x * jetW s A' φ' (ab.2 ++ [l]) x).sum with hY1
  set X2 : Plane → ℂ := fun x => ∑ p : Fin 2 × Fin 2, (eps p.2 p.1 : ℂ) *
    ((wordSplits J).map fun ab =>
      jetQ s (dMag A p.2) ab.1 x * jetW s A φ (ab.2 ++ [p.1]) x).sum with hX2
  set Y2 : Plane → ℂ := fun x => ∑ p : Fin 2 × Fin 2, (eps p.2 p.1 : ℂ) *
    ((wordSplits J).map fun ab =>
      jetQ s (dMag A' p.2) ab.1 x * jetW s A' φ' (ab.2 ++ [p.1]) x).sum with hY2
  set X3 : Plane → ℂ := fun x => ∑ l, (2 * ((tripleSplits J).map fun t =>
        conj (jetW s A φ (t.1 ++ [l]) x) * jetW s A φ (t.2.2 ++ [l]) x * jetW s A φ t.2.1 x).sum +
      ((tripleSplits J).map fun t =>
        jetW s A φ (t.2.1 ++ [l]) x * jetW s A φ (t.2.2 ++ [l]) x * conj (jetW s A φ t.1 x)).sum)
    with hX3
  set Y3 : Plane → ℂ := fun x => ∑ l, (2 * ((tripleSplits J).map fun t =>
        conj (jetW s A' φ' (t.1 ++ [l]) x) * jetW s A' φ' (t.2.2 ++ [l]) x *
          jetW s A' φ' t.2.1 x).sum +
      ((tripleSplits J).map fun t =>
        jetW s A' φ' (t.2.1 ++ [l]) x * jetW s A' φ' (t.2.2 ++ [l]) x *
          conj (jetW s A' φ' t.1 x)).sum) with hY3
  have b1 : eLpNorm (fun x => X1 x - Y1 x) 2 volume ≤ 2 * (2 ^ J.length * B) := by
    refine (eLpNorm_fin_sum_le _ _ (2 ^ J.length * B) fun l => ?_).trans_eq (by simp)
    exact hbi _ _ l (hEc l) (hEc' l) (hqE l)
  have b2 : eLpNorm (fun x => X2 x - Y2 x) 2 volume ≤ 4 * (2 ^ J.length * B) := by
    refine (eLpNorm_fin_sum_le _ _ (2 ^ J.length * B) fun p => ?_).trans_eq (by norm_num)
    refine (eLpNorm_const_mul_sub_le _ _ _).trans ((mul_le_mul' ?_ (hbi _ _ p.1
      (contDiffOn_dMag hA _) (contDiffOn_dMag hA' _) (hqF p.2))).trans_eq (one_mul _))
    rw [← ofReal_norm, Complex.norm_real]
    refine ENNReal.ofReal_le_one.2 ?_
    unfold eps
    split_ifs <;> simp
  have b3 : eLpNorm (fun x => X3 x - Y3 x) 2 volume ≤ 2 * (3 * (4 ^ J.length * T)) := by
    refine (eLpNorm_fin_sum_le _ _ (3 * (4 ^ J.length * T)) fun l => ?_).trans_eq (by simp)
    have e : ∀ a a' b b' : Plane → ℂ, (fun x => (2 * a x + b x) - (2 * a' x + b' x)) =
        (fun x => 2 * a x - 2 * a' x) + fun x => b x - b' x := by
      intro a a' b b'
      funext x
      simp only [Pi.add_apply]
      ring
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ?_
    have h2 : ‖(2 : ℂ)‖ₑ = 2 := by
      rw [← ofReal_norm]
      simp
    refine (add_le_add ((eLpNorm_const_mul_sub_le _ _ _).trans (mul_le_mul' h2.le (h3 l)))
      (h4 l)).trans_eq ?_
    ring
  have hfun : (fun x => srcJet lam s A φ E J x - srcJet lam s A' φ' E' J x) =
      (fun x => 2 * X1 x - 2 * Y1 x) +
        ((fun x => -(2 * Complex.I) * X2 x - -(2 * Complex.I) * Y2 x) +
          fun x => (lam : ℂ) * X3 x - (lam : ℂ) * Y3 x) := by
    funext x
    simp only [srcJet, hX1, hY1, hX2, hY2, hX3, hY3, Pi.add_apply]
    ring
  have h2 : ‖(2 : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm]
    simp
  have h2I : ‖-(2 * Complex.I)‖ₑ = 2 := by
    rw [← ofReal_norm]
    simp
  have c1 := (eLpNorm_const_mul_sub_le 2 X1 Y1).trans (mul_le_mul' h2.le b1)
  have c2 := (eLpNorm_const_mul_sub_le (-(2 * Complex.I)) X2 Y2).trans (mul_le_mul' h2I.le b2)
  have c3 := (eLpNorm_const_mul_sub_le (lam : ℂ) X3 Y3).trans (mul_le_mul' le_rfl b3)
  rw [hfun]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add c1 ((eLpNorm_add_le one_le_two).trans
    (add_le_add c2 c3))).trans_eq ?_)
  ring

end Magnetic
