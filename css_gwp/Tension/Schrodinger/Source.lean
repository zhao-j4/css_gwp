module

public import css_gwp.Tension.Schrodinger.Leibniz
public import css_gwp.Magnetic.BilinearInterpolation
public import css_gwp.Magnetic.Analysis.CovJet

/-!
# Section 6: bilinear bounds for the source of the Schrödinger tension field

The bounds for `𝐃_J (schrSource)` at one heat-time, from bounds for the factors. The quantity `h`
stands for `s^{-1/2}`, `D` for `‖𝐃φ̄‖₂`, `m` for `‖φ(s)‖_∞` and `c` for the envelope.

* `eLpNorm_mul_le_bilinear`: bilinear interpolation for two derivatives of smooth functions on a
  heat-time slice.
* `eLpNorm_iterCovD_schrSource_le`: the bound for `‖𝐃_J (schrSource)(s)‖₂`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

private theorem hasWeakCovD_slice {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S)) (hs : s ∈ Ioo 0 S)
    (j : Fin 2) :
    HasWeakCovD univ (sliceA A s) (e j) (fun x : Plane => U (s, x))
      (fun x => iterCovD A ex [j] U (s, x)) := by
  have hVs : ContDiff ℝ ∞ fun x : Plane => U (s, x) := contDiff_slice hU hs
  have hjet : IsCovJet (sliceA A s) 1 (fun x : Plane => U (s, x))
      (fun J => iterCovD (sliceA A s) e J fun x : Plane => U (s, x)) :=
    isCovJet_of_contDiff (contDiff_sliceA hA hs) hVs 1
  have h1 := hjet.cons j [] (by simp)
  have h2 : iterCovD (sliceA A s) e [j] (fun x : Plane => U (s, x)) =
      fun x => iterCovD A ex [j] U (s, x) := by
    funext x
    exact (iterCovD_slice hA hU hs [j] x).symm
  simp only [h2] at h1
  exact h1

/-- Bilinear interpolation for two smooth functions on a heat-time slice, with two independent
connections. -/
theorem eLpNorm_mul_le_bilinear : ∃ C : ℝ≥0, ∀ (S s : ℝ) (A B : HPlane → HPlane →L[ℝ] ℝ)
    (U V : HPlane → ℂ), ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ B (slab S) →
    ContDiffOn ℝ ∞ U (slab S) → ContDiffOn ℝ ∞ V (slab S) → s ∈ Ioo 0 S →
    eLpNorm (fun x : Plane => U (s, x)) 2 volume ≠ ⊤ →
    eLpNorm (fun x : Plane => V (s, x)) 2 volume ≠ ⊤ →
    eLpNorm (fun x : Plane => U (s, x) * V (s, x)) 2 volume ≤
      C * ((∑ j, eLpNorm (fun x : Plane => iterCovD A ex [j] U (s, x)) 2 volume) *
          eLpNorm (fun x : Plane => V (s, x)) 2 volume +
        eLpNorm (fun x : Plane => U (s, x)) 2 volume *
          ∑ j, eLpNorm (fun x : Plane => iterCovD B ex [j] V (s, x)) 2 volume) := by
  obtain ⟨C, hC⟩ := bilinear_interpolation
  refine ⟨C, fun S s A B U V hA hB hU hV hs hUf hVf => ?_⟩
  have hUm : MemLp (fun x : Plane => U (s, x)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hUf.lt_top
  have hVm : MemLp (fun x : Plane => V (s, x)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hVf.lt_top
  have h := hC 1 (sliceA A s) (sliceA B s) _ _ _ _ one_pos hUm hVm
    (hasWeakCovD_slice hA hU hs) (hasWeakCovD_slice hB hV hs)
  simpa only [Real.one_rpow, Complex.ofReal_one, one_mul] using h

private theorem eLpNorm_sum_le_card {κ : Type*} [Fintype κ] (g : κ → Plane → ℂ) (B : ℝ≥0∞)
    (h : ∀ k, eLpNorm (g k) 2 volume ≤ B) :
    eLpNorm (fun x => ∑ k, g k x) 2 volume ≤ Fintype.card κ * B := by
  have e1 : (fun x => ∑ k, g k x) = ∑ k, g k := by
    funext x; rw [Finset.sum_apply]
  rw [e1]
  refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun k _ => h k).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

private theorem eLpNorm_const_mul_le (a : ℂ) (f : Plane → ℂ) :
    eLpNorm (fun x => a * f x) 2 volume ≤ ‖a‖ₑ * eLpNorm f 2 volume :=
  (eLpNorm_const_smul a f 2 volume).le

/-- **The bound for the source at one heat-time**: if the derivatives of `φ` and of the
coefficients `E_l`, `∇F₁₂` satisfy the bounds below, then `‖𝐃_J (schrSource)(s)‖₂` is bounded by
`C K³ B c h^{n+1}` for every word `J` of length `n`. -/
theorem eLpNorm_iterCovD_schrSource_le (lam : ℝ) (n : ℕ) : ∃ C : ℝ≥0, ∀ (S s : ℝ)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
    (K D m c M B h : ℝ≥0∞), ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ φ (slab S) →
    (∀ j, ContDiffOn ℝ ∞ (E j) (slab S)) → s ∈ Ioo 0 S →
    1 ≤ K → K ≠ ⊤ → D ≠ ⊤ → c ≠ ⊤ → M ≠ ⊤ → B ≠ ⊤ → h ≠ ⊤ →
    M * D ≤ 8 * B → (m + D) * D ≤ 8 * B →
    (∀ (w : List (Fin 2)) (k : ℕ), w.length = k + 1 → k ≤ n →
      eLpNorm (fun x : Plane => iterCovD A ex w φ (s, x)) 2 volume ≤ K * D * h ^ k) →
    (∀ (w : List (Fin 2)), w.length ≤ n →
      eLpNorm (fun x : Plane => iterCovD A ex w φ (s, x)) ⊤ volume ≤
        K * (m + D) * h ^ w.length) →
    (∀ (w : List (Fin 2)) (k : ℕ), w.length = k + 2 → k ≤ n →
      eLpNorm (fun x : Plane => iterCovD A ex w φ (s, x)) 2 volume ≤ K * c * h ^ (k + 1)) →
    (∀ (w : List (Fin 2)) (l : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane => iterD ex w (fun z => (E l z : ℂ)) (s, x)) 2 volume ≤
        K * B * h ^ w.length) →
    (∀ (w : List (Fin 2)) (j l : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane => iterD ex (j :: w) (fun z => (E l z : ℂ)) (s, x)) 2 volume ≤
        K * M * c * h ^ (w.length + 1)) →
    (∀ (w : List (Fin 2)) (a b : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane =>
          iterD ex (w ++ [a]) (fun z => (curv A (ex a) (ex b) z : ℂ)) (s, x)) 2 volume ≤
        K * B * h ^ w.length) →
    (∀ (w : List (Fin 2)) (j a b : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane =>
          iterD ex (j :: (w ++ [a])) (fun z => (curv A (ex a) (ex b) z : ℂ)) (s, x)) 2 volume ≤
        K * M * c * h ^ (w.length + 1)) →
    ∀ J : List (Fin 2), J.length = n →
      eLpNorm (fun x : Plane => iterCovD A ex J (schrSource lam A φ E) (s, x)) 2 volume ≤
        C * (K ^ 3 * (B * c * h ^ (n + 1))) := by
  obtain ⟨Cb, hCb⟩ := eLpNorm_mul_le_bilinear
  set Cq : ℝ≥0 := 34 * Cb with hCq
  set Cc : ℝ≥0 := 32 * Cb with hCc
  refine ⟨2 * (2 * (2 ^ n * Cq)) + 2 * (4 * (2 ^ n * Cq)) +
      ‖(lam : ℂ)‖₊ * (2 * (2 * (4 ^ n * Cc) + 4 ^ n * Cc)),
    fun S s A φ E K D m c M B h hA hφ hE hs hK1 hK hD hc hM hB hh hMD hmD h2 hi hcc hE0 hE1
      hF0 hF1 J hJ => ?_⟩
  have hΩ := isOpen_slab S
  set R := K ^ 3 * (B * c * h ^ (n + 1)) with hR
  have hcont : ∀ (A' : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ), ContDiffOn ℝ ∞ A' (slab S) →
      ContDiffOn ℝ ∞ U (slab S) → ∀ w, Continuous fun x : Plane => iterCovD A' ex w U (s, x) :=
    fun A' U hA' hU w => (contDiff_slice (contDiffOn_iterCovD hΩ hA' hU ex w) hs).continuous
  have hfin : ∀ {x y : ℝ≥0∞} (k : ℕ), x ≠ ⊤ → y ≠ ⊤ → K * x * y ^ k ≠ ⊤ := fun k hx hy =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hx) (ENNReal.pow_ne_top hy)
  -- the products of a coefficient and a derivative of `φ`
  have hQ : ∀ (q : HPlane → ℂ), ContDiffOn ℝ ∞ q (slab S) →
      ∀ (a v : List (Fin 2)) (b : ℕ), v.length = b + 1 → a.length + b = n →
      eLpNorm (fun x : Plane => iterD ex a q (s, x)) 2 volume ≤ K * B * h ^ a.length →
      (∀ j, eLpNorm (fun x : Plane => iterD ex (j :: a) q (s, x)) 2 volume ≤
        K * M * c * h ^ (a.length + 1)) →
      eLpNorm (fun x : Plane => iterD ex a q (s, x) * iterCovD A ex v φ (s, x)) 2 volume ≤
        Cq * R := by
    intro q hq a v b hv hab hq0 hq1
    have h0 : ContDiffOn ℝ ∞ (0 : HPlane → HPlane →L[ℝ] ℝ) (slab S) := contDiffOn_const
    have hv0 := h2 v b hv (by omega)
    have hz : ∀ w, iterCovD (0 : HPlane → HPlane →L[ℝ] ℝ) ex w q = iterD ex w q :=
      fun w => iterCovD_zero ex w q
    have key := hCb S s 0 A (iterD ex a q) (iterCovD A ex v φ) h0 hA
      (contDiffOn_iterD hΩ hq ex a) (contDiffOn_iterCovD hΩ hA hφ ex v) hs
      (ne_top_of_le_ne_top (hfin _ hB hh) hq0) (ne_top_of_le_ne_top (hfin _ hD hh) hv0)
    have hd1 : ∀ j : Fin 2, eLpNorm (fun x : Plane =>
        iterCovD 0 ex [j] (iterD ex a q) (s, x)) 2 volume ≤ K * M * c * h ^ (a.length + 1) := by
      intro j
      rw [← hz a, ← iterCovD_append, hz]
      exact hq1 j
    have hd2 : ∀ j : Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex [j] (iterCovD A ex v φ) (s, x)) 2 volume ≤ K * c * h ^ (b + 1) := by
      intro j
      rw [← iterCovD_append]
      exact hcc _ b (by simp [hv]) (by omega)
    refine key.trans ?_
    refine (mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' (Finset.sum_le_sum fun j _ => hd1 j) hv0)
      (mul_le_mul' hq0 (Finset.sum_le_sum fun j _ => hd2 j)))).trans ?_
    simp only [Fin.sum_univ_two]
    have e1 : (Cb : ℝ≥0∞) * ((K * M * c * h ^ (a.length + 1) + K * M * c * h ^ (a.length + 1)) *
          (K * D * h ^ b) +
          K * B * h ^ a.length * (K * c * h ^ (b + 1) + K * c * h ^ (b + 1))) =
        Cb * (2 * (K ^ 2 * (c * h ^ (n + 1))) * (M * D + B)) := by
      rw [← hab]
      ring
    have e2 : M * D + B ≤ 17 * B := by
      refine (add_le_add hMD (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 9))).trans_eq ?_
      ring
    have e3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
    rw [e1]
    calc (Cb : ℝ≥0∞) * (2 * (K ^ 2 * (c * h ^ (n + 1))) * (M * D + B))
        ≤ Cb * (2 * (K ^ 3 * (c * h ^ (n + 1))) * (17 * B)) := by gcongr
      _ = Cq * R := by
          rw [hR, hCq]
          push_cast
          ring
  -- the products of three derivatives of `φ`
  have hC : ∀ (t y z : List (Fin 2)) (b d : ℕ), y.length = b + 1 → z.length = d + 1 →
      t.length + b + d = n → ∀ f : Plane → ℂ,
      (∀ x, ‖f x‖ = ‖iterCovD A ex t φ (s, x)‖ *
        ‖iterCovD A ex y φ (s, x) * iterCovD A ex z φ (s, x)‖) →
      AEStronglyMeasurable f volume → eLpNorm f 2 volume ≤ Cc * R := by
    intro t y z b d hy hz htot f hf hfm
    have hy0 := h2 y b hy (by omega)
    have hz0 := h2 z d hz (by omega)
    have key := hCb S s A A (iterCovD A ex y φ) (iterCovD A ex z φ) hA hA
      (contDiffOn_iterCovD hΩ hA hφ ex y) (contDiffOn_iterCovD hΩ hA hφ ex z) hs
      (ne_top_of_le_ne_top (hfin _ hD hh) hy0) (ne_top_of_le_ne_top (hfin _ hD hh) hz0)
    have hd : ∀ (w : List (Fin 2)) (k : ℕ), w.length = k + 1 → k ≤ n → ∀ j : Fin 2,
        eLpNorm (fun x : Plane => iterCovD A ex [j] (iterCovD A ex w φ) (s, x)) 2 volume ≤
          K * c * h ^ (k + 1) := by
      intro w k hw hk j
      rw [← iterCovD_append]
      exact hcc _ k (by simp [hw]) hk
    have h23 := key.trans (mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' (Finset.sum_le_sum fun j _ => hd y b hy (by omega) j) hz0)
      (mul_le_mul' hy0 (Finset.sum_le_sum fun j _ => hd z d hz (by omega) j))))
    have htm : ∀ᵐ x : Plane, ‖iterCovD A ex t φ (s, x)‖ₑ ≤ K * (m + D) * h ^ t.length := by
      have ht := hi t (by omega)
      rw [eLpNorm_exponent_top (hcont A φ hA hφ t).aestronglyMeasurable] at ht
      exact (eNorm_ae_le_eLpNormEssSup _ _).mono fun x hx => hx.trans ht
    have h1 : eLpNorm f 2 volume ≤ K * (m + D) * h ^ t.length *
        eLpNorm (fun x : Plane => iterCovD A ex y φ (s, x) * iterCovD A ex z φ (s, x)) 2
          volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hfm ?_
      filter_upwards [htm] with x hx
      rw [← ofReal_norm (f x), hf x, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
        ofReal_norm]
      exact mul_le_mul' hx le_rfl
    refine h1.trans ((mul_le_mul' le_rfl h23).trans ?_)
    simp only [Fin.sum_univ_two]
    have e1 : K * (m + D) * h ^ t.length * ((Cb : ℝ≥0∞) *
          ((K * c * h ^ (b + 1) + K * c * h ^ (b + 1)) * (K * D * h ^ d) +
            K * D * h ^ b * (K * c * h ^ (d + 1) + K * c * h ^ (d + 1)))) =
        Cb * (4 * (K ^ 3 * (c * h ^ (n + 1))) * ((m + D) * D)) := by
      rw [← htot]
      ring
    rw [e1]
    calc (Cb : ℝ≥0∞) * (4 * (K ^ 3 * (c * h ^ (n + 1))) * ((m + D) * D))
        ≤ Cb * (4 * (K ^ 3 * (c * h ^ (n + 1))) * (8 * B)) := by gcongr
      _ = Cc * R := by
          rw [hR, hCc]
          push_cast
          ring
  have hφc := hcont A φ hA hφ
  have hEc : ∀ l, ContDiffOn ℝ ∞ (fun w => (E l w : ℂ)) (slab S) := fun l =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hE l)
  have hFc : ∀ a b, ContDiffOn ℝ ∞ (fun w => (curv A (ex a) (ex b) w : ℂ)) (slab S) := fun a b =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_curv hΩ hA (ex a) (ex b))
  have hsplit : ∀ ab ∈ wordSplits J, ab.1.length + ab.2.length = n := fun ab hab =>
    (length_of_mem_wordSplits J ab hab).trans hJ
  -- the three groups of terms
  have T1 : ∀ l : Fin 2, eLpNorm (fun x : Plane => ((wordSplits J).map fun ab =>
      iterD ex ab.1 (fun w => (E l w : ℂ)) (s, x) *
        iterCovD A ex (ab.2 ++ [l]) φ (s, x)).sum) 2 volume ≤ (2 ^ n : ℕ) * (Cq * R) := by
    intro l
    rw [← hJ, ← length_wordSplits_eq J]
    refine eLpNorm_list_map_sum_le (fun (ab : List (Fin 2) × List (Fin 2)) (x : Plane) =>
      iterD ex ab.1 (fun w => (E l w : ℂ)) (s, x) *
        iterCovD A ex (ab.2 ++ [l]) φ (s, x)) _ _ fun ab hab => ?_
    have := hsplit ab hab
    exact hQ _ (hEc l) ab.1 _ ab.2.length (by simp) this (hE0 _ l (by omega))
      (fun j => hE1 _ j l (by omega))
  have T2 : ∀ p : Fin 2 × Fin 2, eLpNorm (fun x : Plane => ((wordSplits J).map fun ab =>
      iterD ex (ab.1 ++ [p.2]) (fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) (s, x) *
        iterCovD A ex (ab.2 ++ [p.1]) φ (s, x)).sum) 2 volume ≤ (2 ^ n : ℕ) * (Cq * R) := by
    intro p
    rw [← hJ, ← length_wordSplits_eq J]
    refine eLpNorm_list_map_sum_le (fun (ab : List (Fin 2) × List (Fin 2)) (x : Plane) =>
      iterD ex (ab.1 ++ [p.2]) (fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) (s, x) *
        iterCovD A ex (ab.2 ++ [p.1]) φ (s, x)) _ _ fun ab hab => ?_
    have := hsplit ab hab
    have e1 : ∀ a : List (Fin 2), iterD ex (a ++ [p.2])
        (fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) =
        iterD ex a (iterD ex [p.2] fun w => (curv A (ex p.2) (ex p.1) w : ℂ)) :=
      fun a => iterD_append _ _ _ _
    rw [e1]
    refine hQ _ (contDiffOn_iterD hΩ (hFc _ _) ex [p.2]) ab.1 _ ab.2.length (by simp) this
      ?_ fun j => ?_
    · rw [← e1]
      exact hF0 _ p.2 p.1 (by omega)
    · rw [← e1]
      exact hF1 _ j p.2 p.1 (by omega)
  have T3 : ∀ l : Fin 2,
      eLpNorm (fun x : Plane => 2 * ((tripleSplits J).map fun t =>
            conj (iterCovD A ex (t.1 ++ [l]) φ (s, x)) * iterCovD A ex t.2.1 φ (s, x) *
              iterCovD A ex (t.2.2 ++ [l]) φ (s, x)).sum +
          ((tripleSplits J).map fun t =>
            conj (iterCovD A ex t.1 φ (s, x)) * iterCovD A ex (t.2.1 ++ [l]) φ (s, x) *
              iterCovD A ex (t.2.2 ++ [l]) φ (s, x)).sum) 2 volume ≤
        2 * ((4 ^ n : ℕ) * (Cc * R)) + (4 ^ n : ℕ) * (Cc * R) := by
    intro l
    have htl : ((tripleSplits J).length : ℝ≥0∞) ≤ (4 ^ n : ℕ) := by
      rw [← hJ]
      exact_mod_cast length_tripleSplits_le J
    have htot : ∀ t ∈ tripleSplits J, t.1.length + t.2.1.length + t.2.2.length = n :=
      fun t ht => (length_of_mem_tripleSplits J t ht).trans hJ
    have hm : ∀ u v w : List (Fin 2), AEStronglyMeasurable (fun x : Plane =>
        conj (iterCovD A ex u φ (s, x)) * iterCovD A ex v φ (s, x) *
          iterCovD A ex w φ (s, x)) volume := fun u v w =>
      (((Complex.continuous_conj.comp (hφc u)).mul (hφc v)).mul (hφc w)).aestronglyMeasurable
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_const_mul_le 2 _).trans ?_
      rw [show ‖(2 : ℂ)‖ₑ = 2 by rw [← ofReal_norm]; norm_num]
      refine mul_le_mul' le_rfl (le_trans ?_ (mul_le_mul' htl le_rfl))
      refine eLpNorm_list_map_sum_le (fun (t : List (Fin 2) × List (Fin 2) × List (Fin 2))
        (x : Plane) => conj (iterCovD A ex (t.1 ++ [l]) φ (s, x)) *
          iterCovD A ex t.2.1 φ (s, x) * iterCovD A ex (t.2.2 ++ [l]) φ (s, x)) _ _
        fun t ht => ?_
      have := htot t ht
      refine hC t.2.1 (t.1 ++ [l]) (t.2.2 ++ [l]) t.1.length t.2.2.length (by simp) (by simp)
        (by omega) _ (fun x => ?_) (hm _ _ _)
      simp only [norm_mul, RCLike.norm_conj]
      ring
    · refine le_trans ?_ (mul_le_mul' htl le_rfl)
      refine eLpNorm_list_map_sum_le (fun (t : List (Fin 2) × List (Fin 2) × List (Fin 2))
        (x : Plane) => conj (iterCovD A ex t.1 φ (s, x)) *
          iterCovD A ex (t.2.1 ++ [l]) φ (s, x) * iterCovD A ex (t.2.2 ++ [l]) φ (s, x)) _ _
        fun t ht => ?_
      have := htot t ht
      refine hC t.1 (t.2.1 ++ [l]) (t.2.2 ++ [l]) t.2.1.length t.2.2.length (by simp) (by simp)
        (by omega) _ (fun x => ?_) (hm _ _ _)
      simp only [norm_mul, RCLike.norm_conj]
      ring
  have hexp := fun x : Plane =>
    iterCovD_schrSource lam hA hφ hE J (x := (s, x)) ⟨hs, mem_univ x⟩
  simp only [hexp]
  have n2 : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
  have nI : ‖-(2 * Complex.I)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
  have nl : ‖(lam : ℂ)‖ₑ = (‖(lam : ℂ)‖₊ : ℝ≥0∞) := rfl
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans
    (add_le_add ((eLpNorm_const_mul_le _ _).trans
        (mul_le_mul' n2.le (eLpNorm_sum_le_card _ _ T1)))
      ((eLpNorm_const_mul_le _ _).trans
        (mul_le_mul' nI.le (eLpNorm_sum_le_card _ _ T2)))))
    ((eLpNorm_const_mul_le _ _).trans
      (mul_le_mul' nl.le (eLpNorm_sum_le_card _ _ T3)))).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end Magnetic
