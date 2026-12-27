module

public import css_gwp.Picard.Defs
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.MagneticJet
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.MagneticJet.Tools

/-!
# Tame products and sup bounds (Appendix C)

Bounds for `‖𝐃_K φ · 𝐃_L ψ‖_{L²}`, `|K| + |L| = m`, which are linear in the norms of order `m`,
and sup bounds by the magnetic energy of order `3`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Weighted geometric mean is at most the sum. -/
private theorem rpow_mul_rpow_le_add {x y : ℝ≥0∞} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    x ^ (1 - θ) * y ^ θ ≤ x + y := by
  have h2 : (0 : ℝ) ≤ 1 - θ := by linarith
  calc x ^ (1 - θ) * y ^ θ ≤ (max x y) ^ (1 - θ) * (max x y) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (le_max_left _ _) h2)
          (ENNReal.rpow_le_rpow (le_max_right _ _) h0)
    _ = max x y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h2 h0, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ x + y := max_le le_self_add le_add_self

private theorem contDiff_conn {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k)) :
    ContDiff ℝ ∞ (conn a) := by
  unfold conn
  exact ContDiff.sum fun k _ => (ha k).smul contDiff_const

private theorem contDiff_iterCovD_conn {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    {φ : Plane → ℂ} (hφ : ContDiff ℝ ∞ φ) (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterCovD (conn a) e J φ) :=
  contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ (contDiff_conn ha).contDiffOn
    hφ.contDiffOn e J)

private theorem memLpLoc_conn {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k)) :
    MemLpLoc (conn a) 2 := fun _ hK =>
  by
    have : IsFiniteMeasure (volume.restrict (_ : Set Plane)) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    have hc := (contDiff_conn ha).continuous
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hK.measurableSet hM)

/-- Gagliardo–Nirenberg–Hölder step for two covariant jets with `|K| = k ≥ 1`, `|L| = l ≥ 1`. -/
private theorem tame_interior (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) : ∃ C : ℝ≥0,
    ∀ (a b : Fin 2 → Plane → ℝ) (φ ψ : Plane → ℂ) (K L : List (Fin 2)),
    K.length = k → L.length = l → (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, ContDiff ℝ ∞ (b i)) →
    ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
    (∀ n, 1 ≤ n → n ≤ k + l → jetNorm (fun J => iterCovD (conn a) e J φ) n 2 < ⊤) →
    (∀ n, 1 ≤ n → n ≤ k + l → jetNorm (fun J => iterCovD (conn b) e J ψ) n 2 < ⊤) →
    eLpNorm (fun x => iterCovD (conn a) e K φ x * iterCovD (conn b) e L ψ x) 2 volume ≤
      C * (jetNorm (fun J => iterCovD (conn a) e J φ) 1 2 *
          jetNorm (fun J => iterCovD (conn b) e J ψ) (k + l) 2 +
        jetNorm (fun J => iterCovD (conn b) e J ψ) 1 2 *
          jetNorm (fun J => iterCovD (conn a) e J φ) (k + l) 2) := by
  obtain ⟨C1, h1⟩ := magnetic_gagliardo_nirenberg (n := k + l) (j := k) hk (by lia)
  obtain ⟨C2, h2⟩ := magnetic_gagliardo_nirenberg (n := k + l) (j := l) hl (by lia)
  refine ⟨C1 * C2, fun a b φ ψ K L hK hL ha hb hφ hψ hfa hfb => ?_⟩
  set U := fun J => iterCovD (conn a) e J φ with hU
  set V := fun J => iterCovD (conn b) e J ψ with hV
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set m : ℝ := ((k + l : ℕ) : ℝ) with hm
  have hmkl : m = (k : ℝ) + l := by rw [hm]; push_cast; ring
  have hm0 : 0 < m := by rw [hmkl]; linarith
  have hp : ENNReal.HolderTriple (ENNReal.ofReal (2 * m / k)) (ENNReal.ofReal (2 * m / l)) 2 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [inv_div, inv_div]
    field_simp
    linarith
  have hhold : eLpNorm (fun x => U K x * V L x) 2 volume ≤
      eLpNorm (U K) (ENNReal.ofReal (2 * m / k)) volume *
        eLpNorm (V L) (ENNReal.ofReal (2 * m / l)) volume :=
    eLpNorm_smul_le_mul_eLpNorm (φ := U K) (f := V L)
      (contDiff_iterCovD_conn ha hφ K).continuous.aestronglyMeasurable
      (contDiff_iterCovD_conn hb hψ L).continuous.aestronglyMeasurable
  have gU := h1 (conn a) φ U (memLpLoc_conn ha)
    (isCovJet_of_contDiff (contDiff_conn ha) hφ _) hfa
  have gV := h2 (conn b) ψ V (memLpLoc_conn hb)
    (isCovJet_of_contDiff (contDiff_conn hb) hψ _) hfb
  set θ : ℝ := (k : ℝ) / m with hθ
  have hθ' : (l : ℝ) / m = 1 - θ := by
    rw [hθ]; field_simp; linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : 0 ≤ 1 - θ := by rw [← hθ']; positivity
  rw [hθ', sub_sub_cancel] at gV
  have eK : eLpNorm (U K) (ENNReal.ofReal (2 * m / k)) volume ≤
      jetNorm U k (ENNReal.ofReal (2 * m / k)) := hK ▸ eLpNorm_le_jetNorm U K _
  have eL : eLpNorm (V L) (ENNReal.ofReal (2 * m / l)) volume ≤
      jetNorm V l (ENNReal.ofReal (2 * m / l)) := hL ▸ eLpNorm_le_jetNorm V L _
  set u1 := jetNorm U 1 2
  set um := jetNorm U (k + l) 2
  set v1 := jetNorm V 1 2
  set vm := jetNorm V (k + l) 2
  calc eLpNorm (fun x => U K x * V L x) 2 volume
      ≤ (C1 * u1 ^ (1 - θ) * um ^ θ) * (C2 * v1 ^ θ * vm ^ (1 - θ)) :=
        hhold.trans (mul_le_mul' (eK.trans gU) (eL.trans gV))
    _ = (C1 * C2 : ℝ≥0∞) * ((u1 * vm) ^ (1 - θ) * (v1 * um) ^ θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ1, ENNReal.mul_rpow_of_nonneg _ _ hθ0]
        ring
    _ ≤ ((C1 * C2 : ℝ≥0) : ℝ≥0∞) * (u1 * vm + v1 * um) := by
        rw [ENNReal.coe_mul]
        exact mul_le_mul_right (rpow_mul_rpow_le_add hθ0 (by linarith)) _

/-- **Tame product estimate, two connections** (Appendix C): `‖𝐃_K φ · 𝐃_L ψ‖_{L²}`,
`|K| + |L| = m`, is linear in the norms of order `m`. -/
theorem tame_product_cov (m : ℕ) : ∃ C : ℝ≥0, ∀ (a b : Fin 2 → Plane → ℝ) (φ ψ : Plane → ℂ)
    (K L : List (Fin 2)), K.length + L.length = m → (∀ k, ContDiff ℝ ∞ (a k)) →
    (∀ k, ContDiff ℝ ∞ (b k)) → ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
    (∀ n, 1 ≤ n → n ≤ m → jetNorm (fun J => iterCovD (conn a) e J φ) n 2 < ⊤) →
    (∀ n, 1 ≤ n → n ≤ m → jetNorm (fun J => iterCovD (conn b) e J ψ) n 2 < ⊤) →
    eLpNorm (fun x => iterCovD (conn a) e K φ x * iterCovD (conn b) e L ψ x) 2 volume ≤
      C * ((eLpNorm φ ⊤ volume + jetNorm (fun J => iterCovD (conn a) e J φ) 1 2) *
          jetNorm (fun J => iterCovD (conn b) e J ψ) m 2 +
        (eLpNorm ψ ⊤ volume + jetNorm (fun J => iterCovD (conn b) e J ψ) 1 2) *
          jetNorm (fun J => iterCovD (conn a) e J φ) m 2) := by
  have hex : ∀ k : ℕ, ∃ C : ℝ≥0, 1 ≤ k → k < m →
      ∀ (a b : Fin 2 → Plane → ℝ) (φ ψ : Plane → ℂ) (K L : List (Fin 2)),
      K.length = k → L.length = m - k → (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, ContDiff ℝ ∞ (b i)) →
      ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
      (∀ n, 1 ≤ n → n ≤ m → jetNorm (fun J => iterCovD (conn a) e J φ) n 2 < ⊤) →
      (∀ n, 1 ≤ n → n ≤ m → jetNorm (fun J => iterCovD (conn b) e J ψ) n 2 < ⊤) →
      eLpNorm (fun x => iterCovD (conn a) e K φ x * iterCovD (conn b) e L ψ x) 2 volume ≤
        C * (jetNorm (fun J => iterCovD (conn a) e J φ) 1 2 *
            jetNorm (fun J => iterCovD (conn b) e J ψ) m 2 +
          jetNorm (fun J => iterCovD (conn b) e J ψ) 1 2 *
            jetNorm (fun J => iterCovD (conn a) e J φ) m 2) := by
    intro k
    by_cases h : 1 ≤ k ∧ k < m
    · obtain ⟨C, hC⟩ := tame_interior k (m - k) h.1 (by lia)
      have e1 : k + (m - k) = m := by lia
      rw [e1] at hC
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using hex
  refine ⟨1 + ∑ k ∈ Finset.range m, D k, fun a b φ ψ K L hKL ha hb hφ hψ hfa hfb => ?_⟩
  set U := fun J => iterCovD (conn a) e J φ with hU
  set V := fun J => iterCovD (conn b) e J ψ with hV
  set C : ℝ≥0 := 1 + ∑ k ∈ Finset.range m, D k
  have hC1 : (1 : ℝ≥0∞) ≤ C := by exact_mod_cast le_self_add (a := (1 : ℝ≥0))
  set A := (eLpNorm φ ⊤ volume + jetNorm U 1 2) * jetNorm V m 2
  set B := (eLpNorm ψ ⊤ volume + jetNorm V 1 2) * jetNorm U m 2
  have hcU := (contDiff_iterCovD_conn ha hφ K).continuous.aestronglyMeasurable (μ := volume)
  have hcV := (contDiff_iterCovD_conn hb hψ L).continuous.aestronglyMeasurable (μ := volume)
  rcases K.eq_nil_or_concat with hK | ⟨K', i, hK⟩
  · subst hK
    have hLm : L.length = m := by simpa using hKL
    calc eLpNorm (fun x => φ x * V L x) 2 volume
        ≤ eLpNorm φ ⊤ volume * eLpNorm (V L) 2 volume :=
          eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2) (φ := φ) (f := V L)
            hφ.continuous.aestronglyMeasurable hcV
      _ ≤ A := mul_le_mul' le_self_add (hLm ▸ eLpNorm_le_jetNorm V L 2)
      _ ≤ A + B := le_self_add
      _ ≤ C * (A + B) := le_mul_of_one_le_left' hC1
  have hK1 : 1 ≤ K.length := by rw [hK]; simp
  rcases L.eq_nil_or_concat with hL | ⟨L', i', hL⟩
  · subst hL
    have hKm : K.length = m := by simpa using hKL
    calc eLpNorm (fun x => U K x * ψ x) 2 volume
        ≤ eLpNorm (U K) 2 volume * eLpNorm ψ ⊤ volume :=
          eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := ⊤) (r := 2) (φ := U K) (f := ψ)
            hcU hψ.continuous.aestronglyMeasurable
      _ ≤ jetNorm U m 2 * (eLpNorm ψ ⊤ volume + jetNorm V 1 2) :=
          mul_le_mul' (hKm ▸ eLpNorm_le_jetNorm U K 2) le_self_add
      _ = B := mul_comm _ _
      _ ≤ A + B := le_add_self
      _ ≤ C * (A + B) := le_mul_of_one_le_left' hC1
  have hL1 : 1 ≤ L.length := by rw [hL]; simp
  have hKm : K.length < m := by lia
  have h := hD K.length hK1 hKm a b φ ψ K L rfl (by lia) ha hb hφ hψ hfa hfb
  have hDC : D K.length ≤ C :=
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 hKm)).trans le_add_self
  refine h.trans (mul_le_mul' (by exact_mod_cast hDC) (add_le_add ?_ ?_))
  · exact mul_le_mul' le_add_self le_rfl
  · exact mul_le_mul' le_add_self le_rfl

/-- **Tame product estimate** (Appendix C): `‖∂_K f · 𝐃_L ψ‖_{L²}`, `|K| + |L| = m`, is linear in
the norms of order `m`. -/
theorem tame_product (m : ℕ) : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ) (f : Plane → ℝ) (ψ : Plane → ℂ)
    (K L : List (Fin 2)), K.length + L.length = m → (∀ k, ContDiff ℝ ∞ (a k)) → ContDiff ℝ ∞ f →
    ContDiff ℝ ∞ ψ → (∀ n, 1 ≤ n → n ≤ m → gradNorm n 2 f < ⊤) →
    (∀ n, 1 ≤ n → n ≤ m → jetNorm (fun J => iterCovD (conn a) e J ψ) n 2 < ⊤) →
    eLpNorm (fun x => ((iterD e K f x : ℝ) : ℂ) * iterCovD (conn a) e L ψ x) 2 volume ≤
      C * ((eLpNorm f ⊤ volume + gradNorm 1 2 f) * jetNorm (fun J => iterCovD (conn a) e J ψ) m 2 +
        (eLpNorm ψ ⊤ volume + jetNorm (fun J => iterCovD (conn a) e J ψ) 1 2) *
          gradNorm m 2 f) := by
  obtain ⟨C, hC⟩ := tame_product_cov m
  refine ⟨C, fun a f ψ K L hKL ha hf hψ hff hfψ => ?_⟩
  set g : Plane → ℂ := fun x => (f x : ℂ) with hg
  have hgc : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have h0 : conn (fun _ _ => 0 : Fin 2 → Plane → ℝ) = 0 := by
    funext x
    simp [conn]
  have hit : ∀ J : List (Fin 2), iterCovD (conn (fun _ _ => 0 : Fin 2 → Plane → ℝ)) e J g =
      fun x => ((iterD e J f x : ℝ) : ℂ) := by
    intro J
    rw [h0, iterCovD_zero]
    funext x
    exact iterD_ofReal isOpen_univ hf.contDiffOn e J (mem_univ x)
  have hjet : ∀ n, jetNorm (fun J => iterCovD (conn (fun _ _ => 0 : Fin 2 → Plane → ℝ)) e J g) n 2
      = gradNorm n 2 f := by
    intro n
    unfold jetNorm gradNorm
    refine Finset.sum_congr rfl fun J _ => ?_
    have hc : Continuous (iterD e (List.ofFn J) f) := (contDiffOn_univ.1
      (contDiffOn_iterD isOpen_univ hf.contDiffOn e (List.ofFn J))).continuous
    simp only [hit]
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (Eventually.of_forall fun x => by simp [Complex.norm_real])
  have htop : eLpNorm g ⊤ volume = eLpNorm f ⊤ volume :=
    eLpNorm_congr_norm_ae hgc.continuous.aestronglyMeasurable
      hf.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [g, Complex.norm_real])
  have h := hC (fun _ _ => 0) a g ψ K L hKL (fun _ => contDiff_const) ha hgc hψ
    (fun n h1 h2 => by rw [hjet]; exact hff n h1 h2) hfψ
  rw [hjet, hjet, htop, hit K] at h
  exact h

/-- **Sup bounds by the magnetic energy of order `3`** (Appendix C): `φ`, `𝐃φ` in `L^∞` and `𝐃²φ`
in `L⁴`. -/
theorem magEnergy_sup : ∃ C : ℝ → ℝ≥0, ∀ (E : ℝ) (a : Fin 2 → Plane → ℝ) (φ : Plane → ℂ),
    (∀ k, ContDiff ℝ ∞ (a k)) → ContDiff ℝ ∞ φ → magEnergy 3 a φ ≤ ENNReal.ofReal E →
    eLpNorm φ ⊤ volume ≤ C E ∧ (∀ j, eLpNorm (covD (conn a) (e j) φ) ⊤ volume ≤ C E) ∧
      ∀ i j, eLpNorm (covD (conn a) (e i) (covD (conn a) (e j) φ)) 4 volume ≤ C E := by
  obtain ⟨Cs, hCs⟩ := magnetic_sobolev_Linfty
  obtain ⟨Ca, hCa⟩ := magnetic_agmon
  obtain ⟨Cg, hCg⟩ := gn_covariant (p := 4) (by norm_num)
  -- the three bounds, as functions of a bound `R` for all the norms of order at most `3`
  set F : ℝ≥0∞ → ℝ≥0∞ := fun R =>
    Cs * (1 + (2 * R) ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ)) +
      Ca * R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) +
      Cg * R ^ (2 / 4 : ℝ) * (2 * R) ^ (1 - 2 / 4 : ℝ) with hF
  set R : ℝ → ℝ≥0∞ := fun E => ENNReal.ofReal E ^ (1 / 2 : ℝ) with hR
  have hRtop : ∀ E, R E ≠ ⊤ := fun E =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hFtop : ∀ E, F (R E) ≠ ⊤ := by
    intro E
    have h2 : 2 * R E ≠ ⊤ := ENNReal.mul_ne_top (by simp) (hRtop E)
    have r : ∀ (x : ℝ≥0∞) (s : ℝ), x ≠ ⊤ → 0 ≤ s → x ^ s ≠ ⊤ := fun x s hx hs =>
      ENNReal.rpow_ne_top_of_nonneg hs hx
    simp only [hF]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨by simp,
        ENNReal.mul_ne_top (r _ _ h2 (by norm_num)) (r _ _ (hRtop E) (by norm_num))⟩)
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (r _ _ (hRtop E) (by norm_num))) (r _ _ (hRtop E) (by norm_num))
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (r _ _ (hRtop E) (by norm_num))) (r _ _ h2 (by norm_num))
  refine ⟨fun E => (F (R E)).toNNReal, fun E a φ ha hφ hE => ?_⟩
  simp only [ENNReal.coe_toNNReal (hFtop E)]
  set U := fun J => iterCovD (conn a) e J φ with hU
  have hsqrt : ∀ x : ℝ≥0∞, x ^ 2 ≤ ENNReal.ofReal E → x ≤ R E := by
    intro x hx
    have := ENNReal.rpow_le_rpow hx (z := 1 / 2) (by norm_num)
    rwa [← ENNReal.rpow_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] at this
  have hjet : ∀ n, 1 ≤ n → n ≤ 3 → jetNorm U n 2 ≤ R E := by
    intro n h1 h3
    refine hsqrt _ (le_trans ?_ hE)
    refine le_trans ?_ (le_add_self)
    exact Finset.single_le_sum (s := Finset.Icc 1 3) (f := fun n => jetNorm U n 2 ^ 2)
      (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨h1, h3⟩)
  have hfin : ∀ n, 1 ≤ n → n ≤ 3 → jetNorm U n 2 < ⊤ := fun n h1 h3 =>
    (hjet n h1 h3).trans_lt (hRtop E).lt_top
  have hword : ∀ L : List (Fin 2), 1 ≤ L.length → L.length ≤ 3 → eLpNorm (U L) 2 volume ≤ R E :=
    fun L h1 h3 => (eLpNorm_le_jetNorm U L 2).trans (hjet _ h1 h3)
  have hmem : ∀ L : List (Fin 2), 1 ≤ L.length → L.length ≤ 3 → MemLp (U L) 2 volume :=
    fun L h1 h3 => memLp_of_eLpNorm_lt_top' two_ne_zero
      ((hword L h1 h3).trans_lt (hRtop E).lt_top)
  have hA := memLpLoc_conn ha
  have hjetφ := isCovJet_of_contDiff (contDiff_conn ha) hφ
  refine ⟨?_, ?_, ?_⟩
  · have hw : eLpNorm (fun x => 1 - ‖φ x‖ ^ 2) 2 volume ≤ 2 * R E := by
      have h0 : eLpNorm (fun x => (1 - ‖φ x‖ ^ 2) / 2) 2 volume ≤ R E :=
        hsqrt _ (le_trans le_self_add hE)
      have : (fun x => 1 - ‖φ x‖ ^ 2) = (2 : ℝ) • fun x => (1 - ‖φ x‖ ^ 2) / 2 := by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, eLpNorm_const_smul]
      refine mul_le_mul' (le_of_eq ?_) h0
      rw [Real.eNorm_eq_ofReal (by norm_num)]
      norm_num
    have hwm : MemLp (fun x => 1 - ‖φ x‖ ^ 2) 2 volume :=
      memLp_of_eLpNorm_lt_top' two_ne_zero
        (hw.trans_lt (ENNReal.mul_lt_top (by simp) (hRtop E).lt_top))
    have h := hCs (conn a) φ U hA (hjetφ 2) (hfin 1 le_rfl (by norm_num))
      (hfin 2 (by norm_num) (by norm_num)) hwm
    refine h.trans (le_trans ?_ (le_self_add.trans le_self_add))
    refine mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul'
      (ENNReal.rpow_le_rpow hw (by norm_num))
      (ENNReal.rpow_le_rpow (hjet 2 (by norm_num) (by norm_num)) (by norm_num))))
  · intro j
    set W : List (Fin 2) → Plane → ℂ := fun J => U (J ++ [j]) with hW
    have hWj : IsCovJet (conn a) 2 (U [j]) W := by
      refine ⟨rfl, fun i J hJ => ?_⟩
      exact (hjetφ 3).cons i (J ++ [j]) (by simp; lia)
    have hWn : ∀ n ≤ 2, jetNorm W n 2 ≤ ∑ J : Fin n → Fin 2, eLpNorm (U (List.ofFn J ++ [j])) 2
        volume := fun n _ => le_rfl
    have hWfin : ∀ n ≤ 2, jetNorm W n 2 < ⊤ := by
      intro n hn
      refine ENNReal.sum_lt_top.2 fun J _ => ?_
      exact (hmem _ (by simp) (by simp; lia)).eLpNorm_lt_top
    have h2 : jetNorm W 2 2 ≤ R E := by
      have h3 : jetNorm W 2 2 ≤ jetNorm U 3 2 := by
        unfold jetNorm
        have hinj : Function.Injective fun J : Fin 2 → Fin 2 => (Fin.snoc J j : Fin 3 → Fin 2) :=
          fun J J' h => by
            have := congrArg Fin.init h
            simpa only [Fin.init_snoc] using this
        have heq : ∀ J : Fin 2 → Fin 2, List.ofFn J ++ [j] = List.ofFn (Fin.snoc J j) := by
          intro J
          rw [List.ofFn_succ' (Fin.snoc J j), List.concat_eq_append]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        simp only [hW, heq]
        rw [← Finset.sum_image (f := fun J : Fin 3 → Fin 2 => eLpNorm (U (List.ofFn J)) 2 volume)
          (s := Finset.univ) (g := fun J : Fin 2 → Fin 2 => (Fin.snoc J j : Fin 3 → Fin 2))
          (fun x _ y _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact h3.trans (hjet 3 (by norm_num) le_rfl)
    have h := hCa (conn a) (U [j]) W hA ⟨hWj, hWfin⟩
    change eLpNorm (U [j]) ⊤ volume ≤ _
    refine h.trans (le_trans ?_ (le_add_self.trans le_self_add))
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (hword [j] (by simp) (by simp)) (by norm_num))) (ENNReal.rpow_le_rpow h2 (by norm_num))
  · intro i j
    change eLpNorm (U [i, j]) 4 volume ≤ _
    have h := hCg (conn a) (U [i, j]) (fun k => U [k, i, j])
      (fun k => (hjetφ 3).cons k [i, j] (by simp)) (hmem _ (by simp) (by simp))
      (fun k => hmem _ (by simp) (by simp))
    rw [show ENNReal.ofReal 4 = 4 by norm_num] at h
    refine h.trans (le_trans ?_ le_add_self)
    refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (hword _ (by simp) (by simp)) (by norm_num))) (ENNReal.rpow_le_rpow ?_ (by norm_num))
    have h3 : ∑ k, eLpNorm (U [k, i, j]) 2 volume ≤ ∑ _k : Fin 2, R E :=
      Finset.sum_le_sum fun k _ => hword _ (by simp) (by simp)
    refine h3.trans (le_of_eq ?_)
    rw [Fin.sum_univ_two, two_mul]

end Magnetic
