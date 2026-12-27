module

public import css_gwp.Configurations.Defs
import css_gwp.Configurations.SmoothRep
import css_gwp.Configurations.ConnSmooth.Jet
import css_gwp.Configurations.ConnSmooth.L4
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Conservation.WeakVorticity
import css_gwp.Magnetic.HelmholtzLp
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import css_gwp.Picard.Background.L4

/-!
# Smoothness and bounds for the magnetic potential in Coulomb gauge (Proposition B.4)

In Coulomb gauge the magnetic potential of a smooth configuration is smooth, `∇A ∈ H^∞`, and
`‖∇^{(n)} A‖_{L^∞}` is bounded by the norms of `½(1 - |φ|²)`, `F₁₂` and `𝐃^{(≤1)} 𝐃φ` (B.1).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Identification of classical and weak derivatives -/

private lemma cs_iterD_ae {a : Plane → ℝ} (ha : ContDiff ℝ ∞ a)
    {A : List (Fin 2) → Plane → ℝ} {N : ℕ∞} (h0 : A [] =ᵐ[volume] a)
    (hw : ∀ j (J : List (Fin 2)), (J.length : ℕ∞) ≤ N →
      HasWeakDeriv univ (e j) (A J) (A (j :: J)))
    (j : Fin 2) (J : List (Fin 2)) (hJ : (J.length : ℕ∞) ≤ N) :
    iterD e (j :: J) a =ᵐ[volume] A (j :: J) := by
  have step : ∀ j (J : List (Fin 2)), (J.length : ℕ∞) ≤ N → iterD e J a =ᵐ[volume] A J →
      iterD e (j :: J) a =ᵐ[volume] A (j :: J) := by
    intro j J hJ h
    have hs : ContDiff ℝ ∞ (iterD e J a) :=
      contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ ha.contDiffOn e J)
    have h1 : HasWeakDeriv univ (e j) (iterD e J a) (iterD e (j :: J) a) :=
      hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
        (hs.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
    have h2 := (hw j J hJ).congr_ae (ae_restrict_of_ae h.symm) Filter.EventuallyEq.rfl
    have h3 := h1.ae_unique isOpen_univ h2
    rwa [Measure.restrict_univ] at h3
  have all : ∀ J : List (Fin 2), (J.length : ℕ∞) ≤ N → iterD e J a =ᵐ[volume] A J := by
    intro J
    induction J with
    | nil => exact fun _ => h0.symm
    | cons i K ih =>
      intro hK
      have hK' : (K.length : ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.le_succ K.length) hK
      exact step i K hK' (ih hK')
  exact step j J hJ (all J hJ)

/-! ### Sup bounds from a jet in `L²` -/

private lemma cs_sup_of_jet : ∃ C : ℝ≥0, ∀ (A : List (Fin 2) → Plane → ℝ) (J : List (Fin 2)),
    MemLp (A J) 2 volume → (∀ j, MemLp (A (j :: J)) 2 volume) →
    (∀ i j, MemLp (A (i :: j :: J)) 2 volume) →
    (∀ j, HasWeakDeriv univ (e j) (A J) (A (j :: J))) →
    (∀ i j, HasWeakDeriv univ (e i) (A (j :: J)) (A (i :: j :: J))) →
    eLpNorm (A J) ⊤ volume ≤ C * (eLpNorm (A J) 2 volume +
      ∑ j, eLpNorm (A (j :: J)) 2 volume + ∑ i, ∑ j, eLpNorm (A (i :: j :: J)) 2 volume) := by
  obtain ⟨C4, h4⟩ := eLpNorm_four_le_of_weak
  obtain ⟨Ci, hi⟩ := eLpNorm_top_le_of_weak
  refine ⟨Ci * (C4 * 3), fun A J h0 h1 h2 w1 w2 => ?_⟩
  set S := eLpNorm (A J) 2 volume + ∑ j, eLpNorm (A (j :: J)) 2 volume +
    ∑ i, ∑ j, eLpNorm (A (i :: j :: J)) 2 volume with hS
  have f0 := h4 (A J) (fun j => A (j :: J)) h0 h1 w1
  have f1 : ∀ j, MemLp (A (j :: J)) 4 volume ∧ eLpNorm (A (j :: J)) 4 volume ≤
      C4 * (eLpNorm (A (j :: J)) 2 volume + ∑ i, eLpNorm (A (i :: j :: J)) 2 volume) :=
    fun j => h4 (A (j :: J)) (fun i => A (i :: j :: J)) (h1 j) (fun i => h2 i j) fun i => w2 i j
  refine (hi (A J) (fun j => A (j :: J)) f0.1 (fun j => (f1 j).1) w1).trans ?_
  push_cast
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  have b0 : eLpNorm (A J) 4 volume ≤ C4 * S :=
    f0.2.trans (mul_le_mul_right le_self_add _)
  have b1 : ∀ j, eLpNorm (A (j :: J)) 4 volume ≤ C4 * S := by
    intro j
    refine (f1 j).2.trans (mul_le_mul_right (add_le_add ?_ ?_) _)
    · exact (Finset.single_le_sum (f := fun j => eLpNorm (A (j :: J)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self
    · exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (f := fun j => eLpNorm (A (i :: j :: J)) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ j)
  rw [Fin.sum_univ_two]
  refine (add_le_add b0 (add_le_add (b1 0) (b1 1))).trans_eq ?_
  ring

/-! ### Proposition B.4, qualitative part -/

/-- **Proposition B.4**, qualitative part: in Coulomb gauge the magnetic potential of a smooth
configuration is smooth and bounded with all its derivatives, and `∇A ∈ H^∞`. -/
theorem conn_smooth {X : FEConfig} (hX : IsSmoothConfig X) (hC : X.IsCoulomb) :
    ∃ a : Fin 2 → Plane → ℝ, (∀ k, ContDiff ℝ ∞ (a k)) ∧ (∀ k, X.a k =ᵐ[volume] a k) ∧
      (∀ n k, gradNorm n ⊤ (a k) < ⊤) ∧ ∀ n, 1 ≤ n → ∀ k, gradNorm n 2 (a k) < ⊤ := by
  obtain ⟨Cj, hj⟩ := exists_coulomb_jet
  obtain ⟨Cs, hs⟩ := cs_sup_of_jet
  obtain ⟨C4, h4⟩ := eLpNorm_four_le_of_weak
  obtain ⟨Ci, hi⟩ := eLpNorm_top_le_of_weak
  obtain ⟨V, hV0, hVw, hVm⟩ := hX.mag
  obtain ⟨A, hA0, hAw, hAm, -⟩ := hj X.a X.da V ⊤ X.memLp_a X.weak_da X.memLp_da hC
    (by rw [hV0]; rfl) (fun j J _ => hVw j J) (fun J _ => hVm J)
  have hw : ∀ j (J : List (Fin 2)) k, HasWeakDeriv univ (e j) (A J k) (A (j :: J) k) :=
    fun j J k => hAw j J k le_top
  have hm : ∀ i (K : List (Fin 2)) k, MemLp (A (i :: K) k) 2 volume :=
    fun i K k => hAm i K k le_top
  have hloc : ∀ J k, MemLpLoc (A J k) 2 := by
    intro J k K hK
    cases J with
    | nil =>
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      rw [hA0]
      exact ((X.memLp_a k).restrict K).mono_exponent (by norm_num)
    | cons i J => exact (hm i J k).restrict K
  have hrep : ∀ k, ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ J, iterD e J g =ᵐ[volume] A J k :=
    fun k => exists_contDiff_rep (V := fun J => A J k) (fun j J => hw j J k) fun J => hloc J k
  choose a ha hae using hrep
  have hsup : ∀ J k, eLpNorm (A J k) ⊤ volume < ⊤ := by
    intro J k
    cases J with
    | cons i K =>
      refine (hs (fun J => A J k) (i :: K) (hm i K k) (fun j => hm j (i :: K) k)
        (fun l j => hm l (j :: i :: K) k) (fun j => hw j (i :: K) k)
        (fun l j => hw l (j :: i :: K) k)).trans_lt ?_
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.add_lt_top.2 ⟨(hm i K k).eLpNorm_lt_top, ?_⟩, ?_⟩)
      · exact ENNReal.sum_lt_top.2 fun j _ => (hm j (i :: K) k).eLpNorm_lt_top
      · exact ENNReal.sum_lt_top.2 fun l _ => ENNReal.sum_lt_top.2 fun j _ =>
          (hm l (j :: i :: K) k).eLpNorm_lt_top
    | nil =>
      have h1 : ∀ j, MemLp (A [j] k) 4 volume := fun j =>
        (h4 (A [j] k) (fun i => A [i, j] k) (hm j [] k) (fun i => hm i [j] k)
          fun i => hw i [j] k).1
      have h0 : MemLp (A [] k) 4 volume := by rw [hA0]; exact X.memLp_a k
      refine (hi (A [] k) (fun j => A [j] k) h0 h1 fun j => hw j [] k).trans_lt ?_
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
        ⟨h0.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun j _ => (h1 j).eLpNorm_lt_top⟩)
  refine ⟨a, ha, fun k => ?_, fun n k => ?_, fun n hn k => ?_⟩
  · have := hae k []
    rw [iterD_nil, hA0] at this
    exact this.symm
  · refine ENNReal.sum_lt_top.2 fun J _ => ?_
    rw [eLpNorm_congr_ae (hae k _)]
    exact hsup _ k
  · refine ENNReal.sum_lt_top.2 fun J _ => ?_
    rw [eLpNorm_congr_ae (hae k _)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [List.ofFn_succ]
    exact (hm _ _ k).eLpNorm_lt_top

/-! ### The `L⁴` bound of the potential -/

/-! ### Proposition B.4, the bound (B.1) -/

/-- **Proposition B.4**, the bound (B.1): `‖∇^{(n)} A‖_{L^∞}` is bounded in terms of
`‖½(1 - |φ|²)‖_{L²}`, `‖F₁₂‖_{H^{n+1}}` and `‖𝐃^{(≤1)} 𝐃φ‖_{L²}`. -/
theorem conn_bound (n : ℕ) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0) (X : FEConfig)
    (U : List (Fin 2) → Plane → ℂ) (V : List (Fin 2) → Plane → ℝ) (a : Fin 2 → Plane → ℝ),
    X.IsCoulomb → IsCovJet (conn X.a) 2 X.φ U → IsWeakJet (n + 1) X.F V →
    (∀ k, ContDiff ℝ ∞ (a k)) → (∀ k, X.a k =ᵐ[volume] a k) →
    eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) / 2) 2 volume ≤ M → sobNorm V (n + 1) ≤ M →
    wordNorm U 1 2 + wordNorm U 2 2 ≤ M → ∀ k, gradNorm n ⊤ (a k) ≤ C M := by
  obtain ⟨Cj, hj⟩ := exists_coulomb_jet
  obtain ⟨Cs, hs⟩ := cs_sup_of_jet
  obtain ⟨C4, h4⟩ := eLpNorm_four_le_of_weak
  obtain ⟨Ci, hi⟩ := eLpNorm_top_le_of_weak
  obtain ⟨E, hE⟩ := eLpNorm_four_coulomb_le
  -- bound of one derivative of order `n`
  set B : ℝ≥0 → ℝ≥0 := fun M =>
    Cs * (Cj * M + (Cj * M + Cj * M) + (Cj * M + Cj * M + (Cj * M + Cj * M))) +
      Ci * (E M + (C4 * (Cj * M + (Cj * M + Cj * M)) + C4 * (Cj * M + (Cj * M + Cj * M))))
    with hB
  refine ⟨fun M => (2 ^ n : ℕ) * B M, fun M X U V a hC hU hV ha hae hq hVM hUM k => ?_⟩
  have hVs : ∀ J : List (Fin 2), J.length ≤ n + 1 → eLpNorm (V J) 2 volume ≤ M := by
    intro J hJ
    refine le_trans ?_ hVM
    have h1 : eLpNorm (V J) 2 volume ≤ wordNorm V J.length 2 := by
      have := Finset.single_le_sum
        (f := fun I : Fin J.length → Fin 2 => eLpNorm (V (List.ofFn I)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ J.get)
      simpa [wordNorm, List.ofFn_get] using this
    exact h1.trans (Finset.single_le_sum (f := fun m => wordNorm V m 2) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hJ)))
  have hVm : ∀ J : List (Fin 2), J.length ≤ n + 1 → MemLp (V J) 2 volume := fun J hJ =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hVs J hJ).trans_lt ENNReal.coe_lt_top)
  have hVw : ∀ j (J : List (Fin 2)), J.length < n + 1 →
      HasWeakDeriv univ (e j) (V J) (V (j :: J)) := fun j J h => hV.cons j J h
  have hn1 : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
  obtain ⟨A, hA0, hAw, hAm, hAb⟩ := hj X.a X.da V ((n + 1 : ℕ) : ℕ∞) X.memLp_a X.weak_da
    X.memLp_da hC (by rw [hV.nil]; rfl) (fun j J h => hVw j J (by exact_mod_cast h))
    (fun J h => hVm J (by exact_mod_cast h))
  have hw : ∀ j (J : List (Fin 2)), J.length ≤ n + 1 →
      HasWeakDeriv univ (e j) (A J k) (A (j :: J) k) := fun j J h =>
    hAw j J k (by exact_mod_cast h)
  have hm : ∀ i (K : List (Fin 2)), K.length ≤ n + 1 → MemLp (A (i :: K) k) 2 volume :=
    fun i K h => hAm i K k (by exact_mod_cast h)
  have hb : ∀ i (K : List (Fin 2)), K.length ≤ n + 1 →
      eLpNorm (A (i :: K) k) 2 volume ≤ (Cj * M : ℝ≥0) := by
    intro i K h
    have h1 : eLpNorm (A (i :: K) k) 2 volume ≤ ∑ i, ∑ k, eLpNorm (A (i :: K) k) 2 volume :=
      (Finset.single_le_sum (f := fun k => eLpNorm (A (i :: K) k) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, eLpNorm (A (i :: K) k) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ i))
    refine h1.trans ((hAb K (by exact_mod_cast h)).trans ?_)
    push_cast
    exact mul_le_mul_right (hVs K h) _
  have hone : ∀ J : List (Fin 2), J.length = n → eLpNorm (iterD e J (a k)) ⊤ volume ≤ B M := by
    intro J hJ
    have h0 : A [] k =ᵐ[volume] a k := by rw [hA0]; exact hae k
    cases J with
    | cons i K =>
      have hK : K.length + 1 = n := by simpa using hJ
      have hit := cs_iterD_ae (ha k) (A := fun J => A J k) (N := ((n + 1 : ℕ) : ℕ∞)) h0
        (fun j J h => hw j J (by exact_mod_cast h)) i K (by exact_mod_cast (by omega))
      rw [eLpNorm_congr_ae hit]
      have h := hs (fun J => A J k) (i :: K) (hm i K (by omega))
        (fun j => hm j (i :: K) (by simp; omega))
        (fun l j => hm l (j :: i :: K) (by simp; omega))
        (fun j => hw j (i :: K) (by simp; omega))
        (fun l j => hw l (j :: i :: K) (by simp; omega))
      refine h.trans ?_
      have h2 : (B M : ℝ≥0∞) ≥ (Cs : ℝ≥0∞) * ((Cj * M : ℝ≥0) +
          ((Cj * M : ℝ≥0) + (Cj * M : ℝ≥0)) +
          ((Cj * M : ℝ≥0) + (Cj * M : ℝ≥0) + ((Cj * M : ℝ≥0) + (Cj * M : ℝ≥0)))) := by
        rw [hB]
        simp only [ENNReal.coe_add, ENNReal.coe_mul]
        exact le_self_add
      refine le_trans (mul_le_mul_right ?_ _) h2
      simp only [Fin.sum_univ_two]
      refine add_le_add (add_le_add (hb i K (by omega))
        (add_le_add (hb _ _ (by simp; omega)) (hb _ _ (by simp; omega))))
        (add_le_add (add_le_add (hb _ _ (by simp; omega)) (hb _ _ (by simp; omega)))
          (add_le_add (hb _ _ (by simp; omega)) (hb _ _ (by simp; omega))))
    | nil =>
      have hn : n = 0 := by simpa using hJ.symm
      rw [iterD_nil, ← eLpNorm_congr_ae h0]
      have h1 : ∀ j, MemLp (A [j] k) 4 volume ∧ eLpNorm (A [j] k) 4 volume ≤
          (C4 * (Cj * M + (Cj * M + Cj * M)) : ℝ≥0) := by
        intro j
        have h := h4 (A [j] k) (fun i => A [i, j] k) (hm j [] (by simp))
          (fun i => hm i [j] (by simp)) fun i => hw i [j] (by simp)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [Fin.sum_univ_two]
        simp only [ENNReal.coe_add, ENNReal.coe_mul]
        refine mul_le_mul_right (add_le_add ?_ (add_le_add ?_ ?_)) _
        · exact (hb j [] (by simp)).trans_eq (ENNReal.coe_mul _ _)
        · exact (hb 0 [j] (by simp)).trans_eq (ENNReal.coe_mul _ _)
        · exact (hb 1 [j] (by simp)).trans_eq (ENNReal.coe_mul _ _)
      have h00 : MemLp (A [] k) 4 volume := by rw [hA0]; exact X.memLp_a k
      have hE' : eLpNorm (A [] k) 4 volume ≤ E M := by
        rw [hA0]
        exact hE M X U V hC hU hV.nil (fun j => hVw j [] (by simp)) hq (hVs [] (by simp))
          (fun j => hVs [j] (by simp)) hUM k
      have h := hi (A [] k) (fun j => A [j] k) h00 (fun j => (h1 j).1) fun j => hw j [] (by simp)
      refine h.trans ?_
      have h2 : (Ci : ℝ≥0∞) * ((E M : ℝ≥0∞) +
          ((C4 * (Cj * M + (Cj * M + Cj * M)) : ℝ≥0) +
            (C4 * (Cj * M + (Cj * M + Cj * M)) : ℝ≥0))) ≤ (B M : ℝ≥0∞) := by
        rw [hB]
        simp only [ENNReal.coe_add, ENNReal.coe_mul]
        exact le_add_self
      refine le_trans (mul_le_mul_right ?_ _) h2
      rw [Fin.sum_univ_two]
      exact add_le_add hE' (add_le_add (h1 0).2 (h1 1).2)
  refine (Finset.sum_le_sum fun J _ => hone (List.ofFn J) List.length_ofFn).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rfl

end Magnetic
