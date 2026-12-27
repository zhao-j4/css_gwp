module

public import css_gwp.Picard.ConnBounds.Top
import css_gwp.Magnetic.Covariant.IterD

/-!
# Bounds for the magnetic potential of the iterates

Proposition C.3, (C.9) and (C.10) (`iterate_conn_top`, `iterate_conn_bot`), and the affine bounds
of Proposition C.6, (C.20), on bounded time intervals (`conn_affine_soft`, `iterate_conn_affine`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open AffineBounds

/-- Affine bounds for the magnetic potential on `[0, T]`, `T ≤ S`. -/
theorem conn_affine_soft (N : ℕ) (hN : 3 ≤ N) (lam S : ℝ) : ∃ C : ℝ≥0 → ℝ≥0,
    ∀ (M : ℝ≥0) (T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < T → T ≤ S →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → covEnergy N (conn aI) φI ≤ M →
      covEnergy N (conn X₀.a) X₀.φ + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M →
      (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ M) →
      (∀ t ∈ Icc 0 T, ∑ k, hNorm N (fun x => (hat adf acf).at t k x - X₀.a k x) ≤ C M) ∧
      (∫⁻ t in Ioo 0 T, (∑ k, hNorm (N + 1)
        fun x => (hat adf acf).at t k x - X₀.a k x) ^ 2) ^ (1 / 2 : ℝ) ≤ C M := by
  obtain ⟨C1, hC1⟩ := field_bounds N hN
  obtain ⟨Cb, hCb⟩ := background_bound N (by omega)
  obtain ⟨Cd, hCd⟩ := gradNorm_div_curl
  set σ : ℝ≥0 := S.toNNReal with hσ
  set τ : ℝ≥0 := σ ^ (1 / 2 : ℝ) with hτ
  set R : ℝ≥0 → ℝ≥0 := fun M => M + 3 * C1 M * (σ + τ) with hR
  set W : ℝ≥0 → ℝ≥0 := fun M => M + 2 * C1 M * σ + Cd * (2 * C1 M + Cb M) with hW
  set A : ℝ≥0 → ℝ≥0 := fun M => 2 * (N + 1) * (W M + 2 ^ (N + 1) * R M) with hA
  refine ⟨fun M => A M + (A M + 2 * W M) * τ + 2 ^ (N + 3) * R M,
    fun M T X₀ aI φI a adf acf φ ψ hT hTS h hG hdata hen => ?_⟩
  obtain ⟨hGn, hρn, hKn⟩ := hC1 M T X₀ aI φI a φ hT h.back h.path hG hen
  have hTσ : ENNReal.ofReal T ≤ (σ : ℝ≥0∞) := ENNReal.ofReal_le_ofReal hTS
  have hTτ : ENNReal.ofReal T ^ (1 / 2 : ℝ) ≤ (τ : ℝ≥0∞) := ofReal_rpow_le hTS
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hbg : covEnergy N (conn X₀.a) X₀.φ ≤ M := le_self_add.trans hdata
  have hbgk := hCb M X₀ h.back hbg
  -- the data
  have hδ : ∀ n ≤ N, ∑ j, gradNorm n 2 (fun x => aI j x - X₀.a j x) ≤ M := by
    intro n hn
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_add_self.trans hdata)
    exact Finset.single_le_sum (f := fun n => gradNorm n 2 (fun x => aI j x - X₀.a j x))
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have hinit : ∀ (L : List (Fin 2)), L.length ≤ N → ∀ k,
      eLpNorm (iterD e L fun x => wPart X₀ adf acf k (0, x)) 2 volume ≤ M ∧
      eLpNorm (iterD e L fun x => acf k (0, x)) 2 volume ≤ M := by
    intro L hL k
    have h1 := init_parts_le h hT L k
    have h2 : ∑ j, eLpNorm (iterD e L fun x => aI j x - X₀.a j x) 2 volume ≤ M :=
      (Finset.sum_le_sum fun j _ => term_le_gradNorm L 2 _).trans (hδ _ hL)
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  -- the curl free part
  have hcR : ∀ t ∈ Icc 0 T, ∀ n ≤ N, ∀ k,
      gradNorm n 2 (fun x => acf k (t, x)) ≤ 2 ^ (N + 1) * (R M : ℝ≥0∞) := by
    intro t ht n hn k
    refine (gradNorm_le_of_forall (B := (R M : ℝ≥0∞)) fun L hL => ?_).trans
      (mul_le_mul' (pow_le_pow_right₀ one_le_two (by omega)) le_rfl)
    cases L with
    | nil =>
      have h1 := (heat_bounds h hT [] k (heat_source hGn hKn (by simp; omega) k) t ht).1
      refine h1.trans ?_
      refine (add_le_add (hinit [] (by simp) k).2 (mul_le_mul' le_rfl hTσ)).trans ?_
      simp only [hR, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
      exact add_le_add le_rfl (mul_le_mul' le_rfl le_self_add)
    | cons l L =>
      simp only [List.length_cons] at hL
      have h1 := ((heat_bounds h hT L k (heat_source hGn hKn (by omega) k) t ht).2 l).1
      refine h1.trans ?_
      refine (add_le_add (hinit (l :: L) (by simp; omega) k).2
        (mul_le_mul' le_rfl hTτ)).trans ?_
      simp only [hR, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
      exact add_le_add le_rfl (mul_le_mul' le_rfl le_add_self)
  -- the rest
  have hwW : ∀ t ∈ Icc 0 T, ∀ n ≤ N + 1, ∀ k,
      gradNorm n 2 (fun x => wPart X₀ adf acf k (t, x)) ≤ (W M : ℝ≥0∞) := by
    intro t ht n hn k
    cases n with
    | zero =>
      rw [gradNorm_zero_eq]
      have hK0 : ∀ r ∈ Ioo 0 T, ∀ j, eLpNorm (fun x => fluxK a φ j (r, x)) 2 volume ≤
          (C1 M : ℝ≥0∞) := fun r hr j =>
        (gradNorm_zero_eq 2 _).ge.trans (hKn r hr 0 (by omega) j)
      have h1 := w_sub_le h hT hK0 ht k
      have h2 := (hinit [] (by simp) k).1
      have e1 : (fun x => wPart X₀ adf acf k (t, x)) = fun x => wPart X₀ adf acf k (0, x) +
          (wPart X₀ adf acf k (t, x) - wPart X₀ adf acf k (0, x)) := by
        funext x; ring
      rw [e1]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine (add_le_add h2 (h1.trans (mul_le_mul' le_rfl
        ((ENNReal.ofReal_le_ofReal ht.2).trans hTσ)))).trans ?_
      simp only [hW, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
      exact le_self_add
    | succ n =>
      have hn' : n ≤ N := by omega
      have h1 := hCd (fun k x => wPart X₀ adf acf k (t, x)) (fun k => hinf_w h hT ht k) n
      have hdiv : (fun x => fderiv ℝ (fun y => wPart X₀ adf acf 0 (t, y)) x (e 0) +
          fderiv ℝ (fun y => wPart X₀ adf acf 1 (t, y)) x (e 1)) = fun _ => (0 : ℝ) :=
        funext fun x => div_w h hT ht x
      have hcurl : (fun x => fderiv ℝ (fun y => wPart X₀ adf acf 1 (t, y)) x (e 0) -
          fderiv ℝ (fun y => wPart X₀ adf acf 0 (t, y)) x (e 1)) =
          fun x => chargeField φ (t, x) - gaussI aI φI x - bgCurl X₀ x :=
        funext fun x => curl_w h hT ht x
      have hz : gradNorm n 2 (fun _ : Plane => (0 : ℝ)) = 0 := by
        have h0 : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : ℝ)) = fun _ => 0 := 
          iterD_fun_zero
        simp [gradNorm, h0]
      rw [hdiv, hcurl, hz, add_zero] at h1
      have hρs : ContDiff ℝ ∞ fun x => chargeField φ (t, x) :=
        (((IsAffinePath.fields hT h.back h.path).2.2.1).slice hT t ht).1
      have hGs : ContDiff ℝ ∞ (gaussI aI φI) := h.contDiff_gaussI
      have hbs : ContDiff ℝ ∞ (bgCurl X₀) :=
        (contDiff_dirD (h.back.smooth_a 1) (e 0)).sub (contDiff_dirD (h.back.smooth_a 0) (e 1))
      have h2 : gradNorm n 2 (fun x => chargeField φ (t, x) - gaussI aI φI x - bgCurl X₀ x) ≤
          ((2 * C1 M + Cb M : ℝ≥0) : ℝ≥0∞) := by
        refine (gradNorm_sub_le (hρs.sub hGs) hbs n one_le_two).trans ?_
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul]
        refine add_le_add ((gradNorm_sub_le hρs hGs n one_le_two).trans
          (add_le_add (hρn t ht n hn') (hGn n hn'))) ?_
        refine (gradNorm_bgCurl_le h.back n).trans (le_trans ?_ hbgk)
        refine Finset.sum_le_sum fun k _ => le_add_left ?_
        exact Finset.single_le_sum (f := fun n => gradNorm n 2 (X₀.a k)) (fun _ _ => zero_le)
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      refine (Finset.single_le_sum (f := fun k => gradNorm (n + 1) 2
        (fun x => wPart X₀ adf acf k (t, x))) (fun _ _ => zero_le) (Finset.mem_univ k)).trans ?_
      refine (h1.trans (mul_le_mul' le_rfl h2)).trans ?_
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact le_add_self
  -- the sum
  have hsplit : ∀ t ∈ Icc 0 T, ∀ n k,
      gradNorm n 2 (fun x => (hat adf acf).at t k x - X₀.a k x) ≤
        gradNorm n 2 (fun x => wPart X₀ adf acf k (t, x)) +
          gradNorm n 2 (fun x => acf k (t, x)) := by
    intro t ht n k
    have e1 : (fun x => (hat adf acf).at t k x - X₀.a k x) =
        fun x => wPart X₀ adf acf k (t, x) + acf k (t, x) := by
      funext x
      simp only [Pot.at, wPart]
      ring
    rw [e1]
    exact gradNorm_add_le (hinf_w h hT ht k).1 (hinf_c h hT ht k).1 n one_le_two
  have hsup : ∀ t ∈ Icc 0 T,
      ∑ k, hNorm N (fun x => (hat adf acf).at t k x - X₀.a k x) ≤ (A M : ℝ≥0∞) := by
    intro t ht
    have h1 : ∀ k, hNorm N (fun x => (hat adf acf).at t k x - X₀.a k x) ≤
        ∑ _n ∈ Finset.range (N + 1), ((W M + 2 ^ (N + 1) * R M : ℝ≥0) : ℝ≥0∞) := by
      intro k
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_range] at hn
      rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
      exact (hsplit t ht n k).trans
        (add_le_add (hwW t ht n (by omega) k) (hcR t ht n (by omega) k))
    refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
      nsmul_eq_mul, hA]
    push_cast
    ring
  refine ⟨fun t ht => (hsup t ht).trans (ENNReal.coe_le_coe.2
    (le_self_add.trans le_self_add)), ?_⟩
  change tNorm T (fun t => ∑ k, hNorm (N + 1)
    fun x => (hat adf acf).at t k x - X₀.a k x) ≤ _
  have h1 : ∀ t ∈ Ioo 0 T, ∑ k, hNorm (N + 1) (fun x => (hat adf acf).at t k x - X₀.a k x) ≤
      ((A M + 2 * W M : ℝ≥0) : ℝ≥0∞) + ∑ k, gradNorm (N + 1) 2 (fun x => acf k (t, x)) := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have e1 : ∀ k : Fin 2, hNorm (N + 1) (fun x => (hat adf acf).at t k x - X₀.a k x) =
        hNorm N (fun x => (hat adf acf).at t k x - X₀.a k x) +
          gradNorm (N + 1) 2 (fun x => (hat adf acf).at t k x - X₀.a k x) := fun k =>
      Finset.sum_range_succ _ _
    simp only [e1, Finset.sum_add_distrib]
    rw [ENNReal.coe_add, add_assoc]
    refine add_le_add (hsup t htI) ?_
    refine (Finset.sum_le_sum fun k _ => (hsplit t htI (N + 1) k).trans
      (add_le_add (hwW t htI (N + 1) le_rfl k) le_rfl)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.coe_mul]
    norm_num
  have hm : ∀ k, AEMeasurable (fun t => gradNorm (N + 1) 2 fun x => acf k (t, x))
      (volume.restrict (Ioo 0 T)) := fun k => aemeasurable_gradNorm hT (h.path_cf k) _
  refine (tNorm_mono h1).trans ((tNorm_add_le aemeasurable_const
    (Finset.aemeasurable_fun_sum _ fun k _ => hm k)).trans ?_)
  have h2 : ∀ k, tNorm T (fun t => gradNorm (N + 1) 2 fun x => acf k (t, x)) ≤
      2 ^ (N + 2) * (R M : ℝ≥0∞) := by
    intro k
    refine (tNorm_gradNorm_c h hT (by omega) hGn hKn k).trans ?_
    have h3 : gradNorm N 2 (fun x => acf k (0, x)) ≤ 2 ^ N * (M : ℝ≥0∞) :=
      gradNorm_le_of_forall fun L hL => (hinit L hL.le k).2
    refine (add_le_add (mul_le_mul' le_rfl h3) (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl hTτ))).trans ?_
    have e1 : (2 : ℝ≥0∞) * (2 ^ N * (M : ℝ≥0∞)) = 2 ^ (N + 1) * (M : ℝ≥0∞) := by
      rw [pow_succ]; ring
    have e2 : (2 : ℝ≥0∞) ^ (N + 2) * (R M : ℝ≥0∞) =
        2 ^ (N + 1) * (R M : ℝ≥0∞) + 2 ^ (N + 1) * (R M : ℝ≥0∞) := by
      rw [pow_succ 2 (N + 1)]; ring
    rw [e1, e2]
    refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)
    · exact ENNReal.coe_le_coe.2 le_self_add
    · simp only [hR, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
      exact (mul_le_mul' le_rfl le_add_self).trans le_add_self
  refine (add_le_add (tNorm_const T _).le
    ((tNorm_sum_le _ fun k _ => hm k).trans (Finset.sum_le_sum fun k _ => h2 k))).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hTτ) le_rfl).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3 : ((2 : ℕ) : ℝ≥0∞) * (2 ^ (N + 2) * (R M : ℝ≥0∞)) = 2 ^ (N + 3) * (R M : ℝ≥0∞) := by
    rw [pow_succ 2 (N + 2)]; push_cast; ring
  rw [e3]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact add_le_add le_add_self le_rfl

/-- Proposition C.6, (C.20): the affine bound for the magnetic potential. The parameter `K` bounds
the energy of the background configuration and `‖A^in - Å‖_{H^N}`. -/
theorem iterate_conn_affine (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∃ C : ℝ → ℝ≥0 → ℝ≥0, ∀ (E T : ℝ) (K : ℝ≥0) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ)
      (φI : Plane → ℂ) (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < E → T ≤ T₀ E →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → covEnergy N (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      covEnergy (N + 2) (conn X₀.a) X₀.φ + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ K →
      (∀ t ∈ Icc 0 T, ∑ k, hNorm N (fun x => (hat adf acf).at t k x - X₀.a k x) ≤ C E K) ∧
      (∫⁻ t in Ioo 0 T, (∑ k, hNorm (N + 1)
        fun x => (hat adf acf).at t k x - X₀.a k x) ^ 2) ^ (1 / 2 : ℝ) ≤ C E K := by
  obtain ⟨C, hC⟩ := conn_affine_soft N hN lam 1
  refine ⟨fun _ => 1, fun _ => one_pos,
    fun E K => C (max (2 * E).toNNReal K) + K, ?_⟩
  intro E T K X₀ aI φI a adf acf φ ψ hE hT1 h hG hen hdata
  set M : ℝ≥0 := max (2 * E).toNNReal K with hM
  have h2E : ENNReal.ofReal (2 * E) ≤ M := ENNReal.coe_le_coe.2 (le_max_left _ _)
  have hKM : (K : ℝ≥0∞) ≤ M := ENNReal.coe_le_coe.2 (le_max_right _ _)
  have hCM : (C M : ℝ≥0∞) ≤ ((C M + K : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 le_self_add
  rcases lt_or_ge 0 T with hT | hT
  · have h1 := hC M T X₀ aI φI a adf acf φ ψ hT hT1 h
      ((hG.trans (ENNReal.ofReal_le_ofReal (by linarith))).trans h2E)
      ((add_le_add (covEnergy_mono (by omega) _ _) le_rfl).trans (hdata.trans hKM))
      (fun t ht => (hen t ht).trans h2E)
    exact ⟨fun t ht => (h1.1 t ht).trans hCM, h1.2.trans hCM⟩
  · refine ⟨fun t ht => ?_, ?_⟩
    · have ht0 : t = 0 := le_antisymm (ht.2.trans hT) ht.1
      subst ht0
      refine le_trans ?_ (ENNReal.coe_le_coe.2 (le_add_self (a := K) (b := C M)))
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_add_self.trans hdata)
      have e : ∀ x, (hat adf acf).at 0 k x = aI k x := fun x => congrFun (hat_zero h ht k) x
      simp only [e, le_refl]
    · rw [Ioo_eq_empty (not_lt.2 hT)]
      simp

/-- Proposition C.3, (C.10): the bottom order bound for the magnetic potential. The constant is
absolute. -/
theorem iterate_conn_bot (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∃ C : ℝ≥0, ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < E → T ≤ T₀ E →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      ∀ t ∈ Icc 0 T, ∑ k, eLpNorm (fun x => (hat adf acf).at t k x - X₀.a k x) 2 volume ≤
        C * (1 + ∑ k, eLpNorm (fun x => aI k x - X₀.a k x) 2 volume) := by
  obtain ⟨C1, hC1⟩ := field_bounds 3 le_rfl
  set F : ℝ → ℝ≥0 := fun E => C1 (2 * E).toNNReal with hF
  refine ⟨fun E => 1 / (10 * (F E : ℝ) + 1), fun E => by positivity, 4, ?_⟩
  intro E T X₀ aI φI a adf acf φ ψ hE hTE h hG hen t ht
  set Q := ∑ k, eLpNorm (fun x => aI k x - X₀.a k x) 2 volume with hQ
  rcases lt_or_ge 0 T with hT | hT
  swap
  · have ht0 : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    subst ht0
    have e1 : ∑ k, eLpNorm (fun x => (hat adf acf).at 0 k x - X₀.a k x) 2 volume = Q :=
      Finset.sum_congr rfl fun k _ => by
        have e : ∀ x, (hat adf acf).at 0 k x = aI k x := fun x => congrFun (hat_zero h ht k) x
        simp only [e]
    rw [e1, mul_add, mul_one]
    exact (le_mul_of_one_le_left zero_le (by norm_num)).trans le_add_self
  have h2E : ENNReal.ofReal E ≤ ((2 * E).toNNReal : ℝ≥0∞) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hGn, hρn, hKn⟩ := hC1 _ T X₀ aI φI a φ hT h.back h.path (hG.trans h2E) hen
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have htT : ENNReal.ofReal t ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal ht.2
  have hK0 : ∀ r ∈ Ioo 0 T, ∀ j, eLpNorm (fun x => fluxK a φ j (r, x)) 2 volume ≤ (F E : ℝ≥0∞) :=
    fun r hr j => (gradNorm_zero_eq 2 _).ge.trans (hKn r hr 0 (by omega) j)
  have hk : ∀ k, eLpNorm (fun x => (hat adf acf).at t k x - X₀.a k x) 2 volume ≤
      2 * Q + 5 * (F E : ℝ≥0∞) * ENNReal.ofReal T := by
    intro k
    have hi := init_parts_le h hT [] k
    have h1 := w_sub_le h hT hK0 ht k
    have h2 := (heat_bounds h hT [] k (heat_source hGn hKn (by simp) k) t ht).1
    have e1 : (fun x => (hat adf acf).at t k x - X₀.a k x) = fun x =>
        (wPart X₀ adf acf k (0, x) +
          (wPart X₀ adf acf k (t, x) - wPart X₀ adf acf k (0, x))) + acf k (t, x) := by
      funext x
      simp only [Pot.at, wPart]
      ring
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans
      ((add_le_add (eLpNorm_add_le one_le_two) le_rfl).trans ?_)
    refine (add_le_add (add_le_add hi.1 (h1.trans (mul_le_mul' le_rfl htT)))
      (h2.trans (add_le_add hi.2 le_rfl))).trans_eq ?_
    change Q + 2 * (F E : ℝ≥0∞) * ENNReal.ofReal T +
      (Q + 3 * (F E : ℝ≥0∞) * ENNReal.ofReal T) = _
    ring
  have hsmall : 10 * (F E : ℝ≥0∞) * ENNReal.ofReal T ≤ 4 := by
    have h1 : 10 * (F E : ℝ) * T ≤ 1 := by
      have h2 : (0 : ℝ) < 10 * (F E : ℝ) + 1 := by positivity
      rw [le_div_iff₀ h2] at hTE
      nlinarith [(F E).coe_nonneg, hT.le]
    have e1 : 10 * (F E : ℝ≥0∞) * ENNReal.ofReal T =
        ENNReal.ofReal (10 * (F E : ℝ) * T) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    rw [e1]
    exact (ENNReal.ofReal_le_of_le_toReal (by simpa using h1.trans (by norm_num : (1 : ℝ) ≤ 4)))
  rw [Fin.sum_univ_two]
  refine (add_le_add (hk 0) (hk 1)).trans ?_
  have e2 : 2 * Q + 5 * (F E : ℝ≥0∞) * ENNReal.ofReal T +
      (2 * Q + 5 * (F E : ℝ≥0∞) * ENNReal.ofReal T) =
      4 * Q + 10 * (F E : ℝ≥0∞) * ENNReal.ofReal T := by ring
  rw [e2, ENNReal.coe_ofNat, mul_add, mul_one, add_comm (4 : ℝ≥0∞)]
  exact add_le_add le_rfl hsmall

end Magnetic
