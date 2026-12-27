module

public import css_gwp.Picard.ConnBounds.Step
public import css_gwp.Picard.Background

/-!
# Summing the estimates for the magnetic potential

The initial data of the two parts of the potential, the time integrals of the curl free part, and
monotonicity of the covariant energy.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace AffineBounds

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- The magnetic potential of the new iterate is the initial one at `t = 0`. -/
theorem hat_zero (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : (0 : ℝ) ∈ Icc 0 T)
    (k : Fin 2) : (fun x => (hat adf acf).at 0 k x) = aI k := by
  have hc1 : Continuous fun x => hat adf acf k (0, x) - X₀.a k x :=
    (contDiff_slice_closed (h.path_hat.a k).1 hT).continuous
  have hc2 : Continuous fun x => aI k x - X₀.a k x := (h.datum.a k).1.continuous
  have e1 : (fun x => hat adf acf k (0, x) - X₀.a k x) = fun x => aI k x - X₀.a k x := by
    refine (hc1.ae_eq_iff_eq volume hc2).1 ?_
    filter_upwards [h.iterate.init_a.add k] with x hx
    rw [hx]
    rfl
  funext x
  exact sub_left_injective (congrFun e1 x)

/-- A Helmholtz decomposition of smooth fields, from the classical identities. -/
theorem isHelmholtz_of_classical {δ B C : Fin 2 → Plane → ℝ} (hB : ∀ k, Hinf (B k))
    (hC : ∀ k, Hinf (C k)) (hadd : ∀ k x, B k x + C k x = δ k x)
    (hdiv : ∀ x, fderiv ℝ (B 0) x (e 0) + fderiv ℝ (B 1) x (e 1) = 0)
    (hcurl : ∀ x, fderiv ℝ (C 1) x (e 0) - fderiv ℝ (C 0) x (e 1) = 0) :
    IsHelmholtz 2 δ B C := by
  refine ⟨fun k => by simpa using (hB k).2 [], fun k => by simpa using (hC k).2 [],
    fun k => Eventually.of_forall fun x => (hadd k x).symm, fun χ hχ hc => ?_, fun χ hχ hc => ?_⟩
  · have := weak_of_classical (hB 0).1 (hB 1).1 (v := e 0) (w := e 1) (s := 1)
      (fun x => by rw [one_mul]; exact hdiv x) hχ hc
    simpa only [one_mul] using this
  · have := weak_of_classical (hC 1).1 (hC 0).1 (v := e 0) (w := e 1) (s := -1)
      (fun x => by rw [neg_one_mul, ← sub_eq_add_neg]; exact hcurl x) hχ hc
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this

/-- The two parts of the initial data are bounded by `aI - Å` at every order. -/
theorem init_parts_le (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T)
    (L : List (Fin 2)) (k : Fin 2) :
    eLpNorm (iterD e L fun x => wPart X₀ adf acf k (0, x)) 2 volume ≤
        ∑ j, eLpNorm (iterD e L fun x => aI j x - X₀.a j x) 2 volume ∧
      eLpNorm (iterD e L fun x => acf k (0, x)) 2 volume ≤
        ∑ j, eLpNorm (iterD e L fun x => aI j x - X₀.a j x) 2 volume := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hH : IsHelmholtz 2 (fun j x => aI j x - X₀.a j x)
      (fun j x => wPart X₀ adf acf j (0, x)) (fun j x => acf j (0, x)) :=
    isHelmholtz_of_classical (fun j => hinf_w h hT h0 j) (fun j => hinf_c h hT h0 j)
      (fun j x => init_sum h hT j x) (div_w h hT h0) (curl_c h hT h0)
  exact (hH.iterD (fun j => h.datum.a j) (fun j => (hinf_w h hT h0 j).1)
    (fun j => (hinf_c h hT h0 j).1) L).eLpNorm_le k

/-- The hypothesis of `heat_bounds` from the bounds of the fields. -/
theorem heat_source {F : ℝ≥0∞} {N : ℕ}
    (hG : ∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ F)
    (hK : ∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
      gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ F)
    {L : List (Fin 2)} (hL : L.length + 1 ≤ N) (j : Fin 2) : ∀ r ∈ Ioo 0 T,
      ∑ k, eLpNorm (iterD e L fun x => fluxK a φ k (r, x)) 2 volume +
        eLpNorm (iterD e (L ++ [j]) (gaussI aI φI)) 2 volume ≤ 3 * F := by
  intro r hr
  have h1 : ∀ k, eLpNorm (iterD e L fun x => fluxK a φ k (r, x)) 2 volume ≤ F := fun k =>
    (term_le_gradNorm L 2 _).trans (hK r hr _ hL k)
  have h2 : eLpNorm (iterD e (L ++ [j]) (gaussI aI φI)) 2 volume ≤ F := by
    refine (term_le_gradNorm _ 2 _).trans (hG _ ?_)
    simpa using hL
  rw [Fin.sum_univ_two, show (3 : ℝ≥0∞) * F = F + F + F by ring]
  exact add_le_add (add_le_add (h1 0) (h1 1)) h2

/-- A word of length at least one and at most `n + 1`. -/
theorem exists_cons_of_length {m : ℕ} {L : List (Fin 2)} (h : L.length = m + 1) :
    ∃ l L', L = l :: L' ∧ L'.length = m := by
  cases L with
  | nil => simp at h
  | cons l L' => exact ⟨l, L', rfl, by simpa using h⟩

/-- Measurability in time of the gradient norms of `Â^cf`. -/
theorem aemeasurable_gradNorm (hT : 0 < T) {f : HPlane → ℝ} (hf : HinfPath T f) (n : ℕ) :
    AEMeasurable (fun t => gradNorm n 2 fun x => f (t, x)) (volume.restrict (Ioo 0 T)) := by
  refine Finset.aemeasurable_fun_sum _ fun J _ => ?_
  simp only [iterD_slice_eq_iterSD]
  exact aemeasurable_slice hT (hf.iterSD hT _)

/-- The top order of `Â^cf` in `L²` in time. -/
theorem tNorm_gradNorm_c (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T)
    {F : ℝ≥0∞} {N : ℕ} (hN : 1 ≤ N)
    (hG : ∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ F)
    (hK : ∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
      gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ F) (j : Fin 2) :
    tNorm T (fun t => gradNorm (N + 1) 2 fun x => acf j (t, x)) ≤
      2 * gradNorm N 2 (fun x => acf j (0, x)) +
        2 ^ (N + 1) * (3 * F * ENNReal.ofReal T ^ (1 / 2 : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine (tNorm_sum_le Finset.univ (f := fun (J : Fin (n + 1 + 1) → Fin 2) t =>
    eLpNorm (iterD e (List.ofFn J) fun x => acf j (t, x)) 2 volume) fun J _ => ?_).trans ?_
  · simp only [iterD_slice_eq_iterSD]
    exact aemeasurable_slice hT ((h.path_cf j).iterSD hT _)
  have hJ : ∀ J : Fin (n + 1 + 1) → Fin 2,
      tNorm T (fun t => eLpNorm (iterD e (List.ofFn J) fun x => acf j (t, x)) 2 volume) ≤
        eLpNorm (iterD e (List.ofFn (Fin.tail J)) fun x => acf j (0, x)) 2 volume +
          3 * F * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
    intro J
    obtain ⟨l, L, e1, hL⟩ := exists_cons_of_length (m := n) (L := List.ofFn (Fin.tail J)) (by simp)
    have e2 : List.ofFn J = J 0 :: l :: L := by
      rw [List.ofFn_succ, ← e1]
      rfl
    rw [e1, e2]
    exact (((heat_bounds h hT L j (heat_source hG hK (by omega) j) 0 ⟨le_rfl, hT.le⟩).2 l).2 (J 0))
  refine (Finset.sum_le_sum fun J _ => hJ J).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  congr 1
  · rw [← (Fin.consEquiv fun _ : Fin (n + 1 + 1) => Fin 2).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.tail_cons, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rfl
  · simp [nsmul_eq_mul]

/-- The sup bound in time of the derivatives of `Â^cf`. -/
theorem gradNorm_c_le (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T)
    {F : ℝ≥0∞} {N n : ℕ} (hn : n + 1 ≤ N)
    (hG : ∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ F)
    (hK : ∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
      gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ F)
    {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin 2) :
    gradNorm (n + 1) 2 (fun x => acf j (t, x)) ≤
      gradNorm (n + 1) 2 (fun x => acf j (0, x)) +
        2 ^ (n + 1) * (3 * F * ENNReal.ofReal T ^ (1 / 2 : ℝ)) := by
  have hJ : ∀ J : Fin (n + 1) → Fin 2,
      eLpNorm (iterD e (List.ofFn J) fun x => acf j (t, x)) 2 volume ≤
        eLpNorm (iterD e (List.ofFn J) fun x => acf j (0, x)) 2 volume +
          3 * F * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
    intro J
    obtain ⟨l, L, e1, hL⟩ := exists_cons_of_length (m := n) (L := List.ofFn J) (by simp)
    rw [e1]
    exact ((heat_bounds h hT L j (heat_source hG hK (by omega) j) t ht).2 l).1
  refine (Finset.sum_le_sum fun J _ => hJ J).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  congr 1
  simp [nsmul_eq_mul]

/-- `√T` for `T ≤ S`. -/
theorem ofReal_rpow_le {S : ℝ} (hTS : T ≤ S) :
    ENNReal.ofReal T ^ (1 / 2 : ℝ) ≤ ((S.toNNReal ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hTS) (by norm_num)

/-- `∇^{(n)}` of the curl of the background. -/
theorem gradNorm_bgCurl_le (hX₀ : IsBackground X₀) (n : ℕ) :
    gradNorm n 2 (bgCurl X₀) ≤ ∑ k, gradNorm (n + 1) 2 (X₀.a k) := by
  have h1 := contDiff_dirD (hX₀.smooth_a 1) (e 0)
  have h2 := contDiff_dirD (hX₀.smooth_a 0) (e 1)
  refine (gradNorm_sub_le h1 h2 n one_le_two).trans ?_
  rw [Fin.sum_univ_two, add_comm (gradNorm (n + 1) 2 (X₀.a 0))]
  exact add_le_add (gradNorm_fderiv_le _ _ _ _) (gradNorm_fderiv_le _ _ _ _)

/-- `covEnergy` is monotone in the order. -/
theorem covEnergy_mono {m n : ℕ} (h : m ≤ n) (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) :
    covEnergy m A φ ≤ covEnergy n A φ :=
  add_le_add (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))))
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl h))

end AffineBounds

end Magnetic
