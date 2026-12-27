module

public import css_gwp.Strichartz.Defs
public import css_gwp.Paradifferential.Defs
import css_gwp.Strichartz.Commutator
import css_gwp.Strichartz.LowHigh.Fields

/-!
# The low-high paraproduct commutator estimate

Section 8 of the paper, Lemma 8.2, (8.3):
`s^{n/2} ∑_{|J| = n} ‖[i𝐃_t + 𝐃^j𝐃_j, 𝐃_J] u‖_{L²} ≤ C 𝒞^♯ ‖(s^{1/2}𝐃)^{(≤ n)} u‖_{L²}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The `L²` norm of `c ∂_K F 𝐃_L u` on a time slice. -/
private theorem term_bound {s : ℝ} (hs : 0 < s) {a b p : ℝ} (hab : a + b = p) (c : ℂ)
    {f : Plane → ℝ} {g : Plane → ℂ} (hf : Continuous f) {M Y : ℝ≥0∞}
    (h1 : ENNReal.ofReal (s ^ a) * eLpNorm f ⊤ volume ≤ M)
    (h2 : ENNReal.ofReal (s ^ b) * eLpNorm g 2 volume ≤ Y) :
    ENNReal.ofReal (s ^ p) * eLpNorm (fun x => c * (f x : ℂ) * g x) 2 volume ≤
      ‖c‖ₑ * (M * Y) := by
  have h3 : eLpNorm (fun x => c * (f x : ℂ) * g x) 2 volume ≤
      ‖c‖ₑ * (eLpNorm f ⊤ volume * eLpNorm g 2 volume) := by
    have e1 : (fun x => c * (f x : ℂ) * g x) = c • ((fun x => (f x : ℂ)) • g) := by
      funext x
      simp [mul_assoc]
    have e2 : eLpNorm (fun x => (f x : ℂ)) ⊤ volume = eLpNorm f ⊤ volume :=
      eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
        hf.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
    rw [e1, eLpNorm_const_smul, ← e2]
    exact mul_le_mul_right (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := fun x => (f x : ℂ)) 2
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable) _
  rw [← hab, Real.rpow_add hs, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
  calc _ ≤ ENNReal.ofReal (s ^ a) * ENNReal.ofReal (s ^ b) *
        (‖c‖ₑ * (eLpNorm f ⊤ volume * eLpNorm g 2 volume)) := mul_le_mul_right h3 _
    _ = ‖c‖ₑ * ((ENNReal.ofReal (s ^ a) * eLpNorm f ⊤ volume) *
        (ENNReal.ofReal (s ^ b) * eLpNorm g 2 volume)) := by ring
    _ ≤ ‖c‖ₑ * (M * Y) := mul_le_mul_right (mul_le_mul' h1 h2) _

/-- A term of order `≤ n` is bounded by `‖(s^{1/2}𝐃)^{(≤ n)} v‖_{L²}`. -/
private theorem scaled_le_scaledNormLe (a : Plane → Plane →L[ℝ] ℝ) (s : ℝ) {n : ℕ}
    (L : List (Fin 2)) (hL : L.length ≤ n) (v : Plane → ℂ) :
    ENNReal.ofReal (s ^ ((L.length : ℝ) / 2)) * eLpNorm (iterCovD a e L v) 2 volume ≤
      scaledNormLe a s n v := by
  have h1 : eLpNorm (iterCovD a e L v) 2 volume ≤ planeNorm a L.length 2 v := by
    have := Finset.single_le_sum (f := fun J : Fin L.length → Fin 2 =>
      eLpNorm (iterCovD a e (List.ofFn J) v) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ L.get)
    simpa [planeNorm, List.ofFn_get] using this
  refine (mul_le_mul_right h1 _).trans ?_
  exact Finset.single_le_sum (f := fun m => scaledNorm a s m v) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hL))

/-- The sum of the `L²` norms of a finite family, weighted by `s^p`. -/
private theorem mul_eLpNorm_sum_le {ι : Type*} (t : Finset ι) (f : ι → Plane → ℂ)
    (w : ℝ≥0∞) (B : ι → ℝ≥0∞)
    (h : ∀ i ∈ t, w * eLpNorm (f i) 2 volume ≤ B i) :
    w * eLpNorm (fun x => ∑ i ∈ t, f i x) 2 volume ≤ ∑ i ∈ t, B i := by
  have e1 : (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by
    funext x
    rw [Finset.sum_apply]
  rw [e1]
  refine (mul_le_mul_right (eLpNorm_sum_le one_le_two) w).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- **Lemma 8.2, (8.3)** (`lem:low-high`), the low-high paraproduct commutator. -/
theorem low_high_bound {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ) (t s : ℝ), 0 < S →
    IsSmoothDP lam T S A φ X → ContDiffOn ℝ ∞ u (slab T) → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ ((n : ℝ) / 2)) * ∑ J : Fin n → Fin 2,
        eLpNorm (fun x : Plane => paraOp (A.atS s) (iterCovD (A.atS s) ex (List.ofFn J) u) (t, x) -
          iterCovD (A.atS s) ex (List.ofFn J) (paraOp (A.atS s) u) (t, x)) 2 volume ≤
      C * (cSharp S X φ t s * scaledNormLe (A.slice t s) s n (sl u t)) := by
  cases n with
  | zero =>
    refine ⟨0, fun T S A φ X u t s _ _ _ _ _ => ?_⟩
    have h0 : ∀ J : Fin 0 → Fin 2, (fun x : Plane =>
        paraOp (A.atS s) (iterCovD (A.atS s) ex (List.ofFn J) u) (t, x) -
          iterCovD (A.atS s) ex (List.ofFn J) (paraOp (A.atS s) u) (t, x)) = 0 := fun J => by
      funext x
      exact sub_self _
    simp only [h0, eLpNorm_zero, Finset.sum_const_zero, mul_zero, ENNReal.coe_zero, zero_mul,
      le_refl]
  | succ m =>
    choose c d hcd using fun J : Fin (m + 1) → Fin 2 => low_high_commutator m J
    choose CF hCF using fun k => exists_mag_bound_cSharp hlam k
    choose CE hCE using fun k => exists_elec_bound_cSharp hlam k
    set K0 : ℝ≥0 := ∑ k ∈ Finset.range (m + 2), (CF k + CE k) with hK0
    set W : (Fin (m + 1) → Fin 2) → ℝ≥0∞ := fun J =>
      (∑ a ∈ Finset.antidiagonal m, ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2, ∑ j,
        ‖c J (List.ofFn K) (List.ofFn L) j‖ₑ) +
      ∑ a ∈ Finset.antidiagonal (m + 1), ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2,
        ‖d J (List.ofFn K) (List.ofFn L)‖ₑ with hW
    have hWtop : (∑ J, W J) ≠ ⊤ := by
      simp [hW, ENNReal.sum_eq_top, ENNReal.add_eq_top]
    refine ⟨(∑ J, W J).toNNReal * K0, fun T S A φ X u t s hS h hu ht hs => ?_⟩
    have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
    have hs0 : 0 < s := hs.1
    have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
    have hA := h.contDiffOn_atS hsI
    set Y := scaledNormLe (A.slice t s) s (m + 1) (sl u t) with hY
    set Q := cSharp S X φ t s with hQ
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hWtop, Finset.mul_sum, mul_assoc,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun J _ => ?_
    -- the factors on the time slice
    have hD : ∀ L : List (Fin 2), (fun x : Plane => iterCovD (A.atS s) ex L u (t, x)) =
        iterCovD (A.slice t s) e L (sl u t) := fun L =>
      funext fun x => iterCovD_slice hA hu ht L x
    have cF : ∀ (v w : HPlane) (K : List (Fin 2)),
        Continuous (iterD e K (fun y => curv (A.atS s) v w (t, y))) := by
      intro v w K
      have hc := contDiffOn_curv hΩ hA v w
      have e1 : iterD e K (fun y => curv (A.atS s) v w (t, y)) =
          fun x => iterD ex K (curv (A.atS s) v w) (t, x) :=
        funext fun x => (iterD_slice hc ht K x).symm
      rw [e1]
      exact (contDiffOn_iterD hΩ hc ex K).continuousOn.comp_continuous (by fun_prop)
        fun x => ⟨ht, mem_univ x⟩
    have cM : ∀ K : List (Fin 2), Continuous (iterD e K (A.mag t s)) := by
      intro K
      have := cF (ex 0) (ex 1) K
      have e1 : (fun y => curv (A.atS s) (ex 0) (ex 1) (t, y)) = A.mag t s := by
        have h2 := iterD_mag_slice h hsI ht []
        funext y
        exact Complex.ofReal_inj.1 (congrFun h2 y)
      rwa [e1] at this
    have cE : ∀ (j : Fin 2) (K : List (Fin 2)), Continuous (iterD e K (A.elec t s j)) :=
      fun j K => cF es (ex j) K
    -- the two kinds of terms
    set f1 : List (Fin 2) → List (Fin 2) → Fin 2 → Plane → ℂ := fun K L j x =>
      c J K L j * ((iterD e K (A.elec t s j) x : ℝ) : ℂ) * iterCovD (A.slice t s) e L (sl u t) x
      with hf1
    set f2 : List (Fin 2) → List (Fin 2) → Plane → ℂ := fun K L x =>
      d J K L * ((iterD e K (A.mag t s) x : ℝ) : ℂ) * iterCovD (A.slice t s) e L (sl u t) x with hf2
    have e1 : (fun x : Plane => paraOp (A.atS s) (iterCovD (A.atS s) ex (List.ofFn J) u) (t, x) -
          iterCovD (A.atS s) ex (List.ofFn J) (paraOp (A.atS s) u) (t, x)) =
        fun x =>
          (∑ a ∈ Finset.antidiagonal m, ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2, ∑ j,
            f1 (List.ofFn K) (List.ofFn L) j x) +
          ∑ a ∈ Finset.antidiagonal (m + 1), ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2,
            f2 (List.ofFn K) (List.ofFn L) x := by
      funext x
      rw [hcd J T (A.atS s) u hA hu (t, x) ⟨ht, mem_univ x⟩]
      have eD : ∀ L, iterCovD (A.atS s) ex L u (t, x) = iterCovD (A.slice t s) e L (sl u t) x :=
        fun L => congrFun (hD L) x
      have eE : ∀ j K, iterD ex K (fun w => (curv (A.atS s) es (ex j) w : ℂ)) (t, x) =
          ((iterD e K (A.elec t s j) x : ℝ) : ℂ) := fun j K =>
        congrFun (iterD_elec_slice h hsI ht j K) x
      have eM : ∀ K, iterD ex K (fun w => (curv (A.atS s) (ex 0) (ex 1) w : ℂ)) (t, x) =
          ((iterD e K (A.mag t s) x : ℝ) : ℂ) := fun K => congrFun (iterD_mag_slice h hsI ht K) x
      simp only [hf1, hf2, eD, eE, eM]
    have hK1 : ∀ k, k ≤ m + 1 → (CF k : ℝ≥0∞) ≤ K0 ∧ (CE k : ℝ≥0∞) ≤ K0 := by
      intro k hk
      have h1 : CF k + CE k ≤ K0 := Finset.single_le_sum (f := fun k => CF k + CE k)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
      exact ⟨ENNReal.coe_le_coe.2 (le_self_add.trans h1),
        ENNReal.coe_le_coe.2 (le_add_self.trans h1)⟩
    have hp : ((m + 1 : ℕ) : ℝ) / 2 = ((m : ℝ) + 1) / 2 := by push_cast; ring
    have b1 : ∀ a ∈ Finset.antidiagonal m, ∀ (K : Fin a.1 → Fin 2) (L : Fin a.2 → Fin 2)
        (j : Fin 2), ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) / 2)) *
          eLpNorm (f1 (List.ofFn K) (List.ofFn L) j) 2 volume ≤
        ‖c J (List.ofFn K) (List.ofFn L) j‖ₑ * ((K0 * Q) * Y) := by
      intro a ha K L j
      rw [Finset.mem_antidiagonal] at ha
      refine term_bound (a := ((a.1 : ℝ) + 1) / 2) (b := (a.2 : ℝ) / 2) hs0 ?_ _ (cE j _)
        ?_ ?_
      · rw [hp, ← ha]
        push_cast
        ring
      · exact (hCE a.1 T S A φ X t s j _ List.length_ofFn hS h ht hs).trans
          (mul_le_mul_left (hK1 a.1 (by omega)).2 _)
      · have := scaled_le_scaledNormLe (A.slice t s) s (n := m + 1) (List.ofFn L)
          (by rw [List.length_ofFn]; omega) (sl u t)
        rwa [List.length_ofFn] at this
    have b2 : ∀ a ∈ Finset.antidiagonal (m + 1), ∀ (K : Fin a.1 → Fin 2) (L : Fin a.2 → Fin 2),
        ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) / 2)) *
          eLpNorm (f2 (List.ofFn K) (List.ofFn L)) 2 volume ≤
        ‖d J (List.ofFn K) (List.ofFn L)‖ₑ * ((K0 * Q) * Y) := by
      intro a ha K L
      rw [Finset.mem_antidiagonal] at ha
      refine term_bound (a := (a.1 : ℝ) / 2) (b := (a.2 : ℝ) / 2) hs0 ?_ _ (cM _) ?_ ?_
      · rw [← ha]
        push_cast
        ring
      · exact (hCF a.1 T S A φ X t s _ List.length_ofFn hS h ht hs).trans
          (mul_le_mul_left (hK1 a.1 (by omega)).1 _)
      · have := scaled_le_scaledNormLe (A.slice t s) s (n := m + 1) (List.ofFn L)
          (by rw [List.length_ofFn]; omega) (sl u t)
        rwa [List.length_ofFn] at this
    have s1 : ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) / 2)) * eLpNorm (fun x =>
          ∑ a ∈ Finset.antidiagonal m, ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2, ∑ j,
            f1 (List.ofFn K) (List.ofFn L) j x) 2 volume ≤
        ∑ a ∈ Finset.antidiagonal m, ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2, ∑ j,
          ‖c J (List.ofFn K) (List.ofFn L) j‖ₑ * ((K0 * Q) * Y) := by
      refine mul_eLpNorm_sum_le _ _ _ _ fun a ha => ?_
      refine mul_eLpNorm_sum_le _ _ _ _ fun K _ => ?_
      refine mul_eLpNorm_sum_le _ _ _ _ fun L _ => ?_
      exact mul_eLpNorm_sum_le _ _ _ _ fun j _ => b1 a ha K L j
    have s2 : ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) / 2)) * eLpNorm (fun x =>
          ∑ a ∈ Finset.antidiagonal (m + 1), ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2,
            f2 (List.ofFn K) (List.ofFn L) x) 2 volume ≤
        ∑ a ∈ Finset.antidiagonal (m + 1), ∑ K : Fin a.1 → Fin 2, ∑ L : Fin a.2 → Fin 2,
          ‖d J (List.ofFn K) (List.ofFn L)‖ₑ * ((K0 * Q) * Y) := by
      refine mul_eLpNorm_sum_le _ _ _ _ fun a ha => ?_
      refine mul_eLpNorm_sum_le _ _ _ _ fun K _ => ?_
      exact mul_eLpNorm_sum_le _ _ _ _ fun L _ => b2 a ha K L
    rw [e1]
    have hadd : ∀ f g : Plane → ℂ, eLpNorm (fun x => f x + g x) 2 volume ≤
        eLpNorm f 2 volume + eLpNorm g 2 volume := fun f g => eLpNorm_add_le one_le_two
    refine (mul_le_mul_right (hadd _ _) _).trans ?_
    rw [mul_add]
    refine (add_le_add s1 s2).trans (le_of_eq ?_)
    rw [← mul_assoc (K0 : ℝ≥0∞), hW]
    simp only [add_mul, Finset.sum_mul]

end Magnetic
