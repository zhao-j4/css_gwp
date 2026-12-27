module

public import css_gwp.Picard.Contraction.PotentialTime

/-!
# The bounds for the difference of two magnetic potentials

The result of the estimates for `w = Â - B̂` of Lemma C.10 of the paper.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

/-- `T (D₀ + D) ≤ D₀ + T D` for `T ≤ 1`. -/
theorem mul_add_le {T : ℝ} (hT : T ≤ 1) (D D₀ : ℝ≥0∞) :
    ENNReal.ofReal T * (D₀ + D) ≤ D₀ + ENNReal.ofReal T * D := by
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_left (ENNReal.ofReal_le_one.2 hT) _).trans_eq (one_mul _)

/-- `D₀ + T D ≤ D₀ + D` for `T ≤ 1`. -/
theorem add_mul_le {T : ℝ} (hT : T ≤ 1) (D D₀ : ℝ≥0∞) :
    D₀ + ENNReal.ofReal T * D ≤ D₀ + D :=
  add_le_add le_rfl ((mul_le_mul_left (ENNReal.ofReal_le_one.2 hT) _).trans_eq (one_mul _))

/-- The integral of a constant over `(0, t)`, `t ≤ T`. -/
theorem lintegral_le_const {t T : ℝ} (ht : t ≤ T) {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ r ∈ Ioo 0 t, f r ≤ c) : ∫⁻ r in Ioo 0 t, f r ≤ ENNReal.ofReal T * c := by
  refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
    (ae_of_all _ h))).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ht) _

/-! ### The steps of the estimate -/

variable {lam T M N : ℝ} {X₀ : FEConfig} {aI bI : Fin 2 → Plane → ℝ} {φI χI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ} {D D₀ : ℝ≥0∞}

private theorem measurable_grad_wcf (acf bcf : Pot) (j : Fin 2) :
    Measurable fun r : ℝ => ∑ l, eLpNorm (fun x : Plane =>
      fderiv ℝ (wcf acf bcf j) (r, x) (ex l)) 2 volume :=
  Finset.measurable_sum _ fun l _ => measurable_slice_norm
    (g := fun z => fderiv ℝ (wcf acf bcf j) z (ex l)) (measurable_fderiv_apply_const ℝ _ _)

/-- The energy estimates for the curl free part of `w = Â - B̂`: bounds in `L²` for `w` and its
gradient, and for the time integral of the gradient. -/
private theorem wcf_bounds (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)
    (S : Small T aI φI a φ bI χI b χ D D₀) (j : Fin 2) :
    (∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => wcf acf bcf j (t, x)) 2 volume ≤
        ENNReal.ofReal (8 * M) * (D₀ + ENNReal.ofReal T * D) ∧
      eLpNorm (fun x : Plane => wcf acf bcf j (t, x)) 2 volume ≤
        ENNReal.ofReal (1 + 12 * M ^ 2 + 2 * N) ∧
      ∀ l, eLpNorm (fun x => fderiv ℝ (fun y => wcf acf bcf j (t, y)) x (e l)) 2 volume ≤
        ENNReal.ofReal (8 + 12 * M ^ 2 + 2 * N)) ∧
    ∫⁻ r in Ioo 0 T, ∑ l, eLpNorm (fun x : Plane =>
        fderiv ℝ (wcf acf bcf j) (r, x) (ex l)) 2 volume ≤
      ENNReal.ofReal (16 * M) * (D₀ + ENNReal.ofReal T * D) := by
  have hM := P.M_nonneg
  have hN := P.N_nonneg
  have hM1 := P.one_le_M
  set Δ := D₀ + ENNReal.ofReal T * D with hΔ
  have hmeas := measurable_grad_wcf acf bcf
  obtain ⟨g, hg, heq, hgle⟩ := P.exists_source j
  have hE := heat_energy P.pos (P.path_wcf j) hg heq
  have hgD : ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => g (r, x)) 2 volume ≤
      ENNReal.ofReal (6 * M) * D + D₀ := fun r hr => (hgle r hr).trans (P.source_le S hr j)
  set G1 := ENNReal.ofReal (12 * M ^ 2 + 2 * N) with hG1
  have hgU : ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => g (r, x)) 2 volume ≤ G1 := fun r hr =>
    (hgle r hr).trans (P.source_unif hr j)
  have h8M : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (6 * M) := ENNReal.one_le_ofReal.2 (by linarith)
  have hsum : ∀ t ∈ Icc 0 T, eLpNorm (fun x : Plane => wcf acf bcf j (0, x)) 2 volume +
      ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => g (r, x)) 2 volume ≤
        ENNReal.ofReal (8 * M) * Δ := by
    intro t ht
    refine (add_le_add (P.wcf_zero_le S j).1 (lintegral_le_const ht.2 fun r hr =>
      hgD r ⟨hr.1, hr.2.trans_le ht.2⟩)).trans ?_
    have h1 : ENNReal.ofReal T * (ENNReal.ofReal (6 * M) * D + D₀) ≤
        ENNReal.ofReal (6 * M) * (ENNReal.ofReal T * D) + D₀ := by
      rw [mul_add, mul_left_comm]
      exact add_le_add le_rfl
        ((mul_le_mul_left (ENNReal.ofReal_le_one.2 P.le_one) _).trans_eq (one_mul _))
    refine (add_le_add le_rfl h1).trans ?_
    have e8 : ENNReal.ofReal (8 * M) = ENNReal.ofReal (6 * M) + ENNReal.ofReal (2 * M) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    have h2M : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * M) := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc D₀ + (ENNReal.ofReal (6 * M) * (ENNReal.ofReal T * D) + D₀)
        = ENNReal.ofReal (6 * M) * (ENNReal.ofReal T * D) + 2 * D₀ := by ring
      _ ≤ ENNReal.ofReal (6 * M) * Δ + ENNReal.ofReal (2 * M) * Δ :=
        add_le_add (mul_le_mul_right le_add_self _) (mul_le_mul' h2M le_self_add)
      _ = ENNReal.ofReal (8 * M) * Δ := by rw [e8, add_mul]
  refine ⟨fun t ht => ⟨?_, ?_, fun l => ?_⟩, ?_⟩
  · exact (hE t (Ioo_subset_Icc_self ht)).1.trans (hsum t (Ioo_subset_Icc_self ht))
  · refine (hE t (Ioo_subset_Icc_self ht)).1.trans ?_
    refine (add_le_add (P.wcf_zero_le S j).2 (lintegral_le_const ht.2.le fun r hr =>
      hgU r ⟨hr.1, hr.2.trans ht.2⟩)).trans ?_
    rw [add_assoc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    exact add_le_add le_rfl
      ((mul_le_mul_left (ENNReal.ofReal_le_one.2 P.le_one) _).trans_eq (one_mul _))
  · have h := (hE t (Ioo_subset_Icc_self ht)).2.2 l
    have hI : ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => g (r, x)) 2 volume ^ 2 ≤ G1 ^ 2 := by
      refine (lintegral_le_const ht.2.le fun r hr =>
        pow_le_pow_left' (hgU r ⟨hr.1, hr.2.trans ht.2⟩) 2).trans ?_
      exact (mul_le_mul_left (ENNReal.ofReal_le_one.2 P.le_one) _).trans_eq (one_mul _)
    have h2 := le_self_add.trans (h.trans
      (add_le_add (pow_le_pow_left' (P.grad_wcf_zero_le j l) 2) hI))
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h2.trans ?_)
    have e1 : ENNReal.ofReal (8 + 12 * M ^ 2 + 2 * N) = 8 + G1 := by
      rw [hG1, show 8 + 12 * M ^ 2 + 2 * N = 8 + (12 * M ^ 2 + 2 * N) by ring,
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_ofNat]
    rw [e1, add_sq]
    exact add_le_add le_self_add le_rfl
  · have h := (hE T ⟨P.pos.le, le_rfl⟩).2.1
    have h' : ∫⁻ r in Ioo 0 T, (∑ l, eLpNorm (fun x : Plane =>
        fderiv ℝ (wcf acf bcf j) (r, x) (ex l)) 2 volume) ^ 2 ≤
          4 * (ENNReal.ofReal (8 * M) * Δ) ^ 2 :=
      h.trans (mul_le_mul_right (pow_le_pow_left' (hsum T ⟨P.pos.le, le_rfl⟩) 2) _)
    refine (lintegral_le_of_sq P.le_one (hmeas j) h').trans_eq ?_
    rw [show 16 * M = 2 * (8 * M) by ring, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, mul_assoc]

/-- `div Â - div B̂` is the divergence of the curl free part of `Â - B̂`. -/
private theorem sdiv_sub_eq (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)
    {r : ℝ} (hr : r ∈ Ioo 0 T) :
    (fun x : Plane => sdiv (hat adf acf) (r, x) - sdiv (hat bdf bcf) (r, x)) =
      (fun x => fderiv ℝ (wcf acf bcf 0) (r, x) (ex 0)) +
        fun x => fderiv ℝ (wcf acf bcf 1) (r, x) (ex 1) := by
    funext x
    have z : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ _⟩
    have hn := (isOpen_slab_picard T).mem_nhds z
    have d : ∀ {f : HPlane → ℝ}, ContDiffOn ℝ ∞ f (slab T) → DifferentiableAt ℝ f (r, x) :=
      fun hf => (hf.contDiffAt hn).differentiableAt (by simp)
    have h1 := P.step.div_adf _ z
    have h2 := P.step'.div_adf _ z
    have s1 := sdiv_eq_sum_fderiv (a := hat adf acf) (z := (r, x))
      fun k => d (P.step.contDiffOn_hat k)
    have s2 := sdiv_eq_sum_fderiv (a := hat bdf bcf) (z := (r, x))
      fun k => d (P.step'.contDiffOn_hat k)
    have sp : ∀ (p q : HPlane → ℝ), DifferentiableAt ℝ p (r, x) →
        DifferentiableAt ℝ q (r, x) → ∀ v, fderiv ℝ (fun z => p z + q z) (r, x) v =
          fderiv ℝ p (r, x) v + fderiv ℝ q (r, x) v := fun p q hp hq v => by
      rw [fderiv_fun_add hp hq]
      rfl
    have sm : ∀ (p q : HPlane → ℝ), DifferentiableAt ℝ p (r, x) →
        DifferentiableAt ℝ q (r, x) → ∀ v, fderiv ℝ (fun z => p z - q z) (r, x) v =
          fderiv ℝ p (r, x) v - fderiv ℝ q (r, x) v := fun p q hp hq v => by
      rw [fderiv_fun_sub hp hq]
      rfl
    have a1 := fun k => d (P.step.contDiffOn_acf k)
    have a2 := fun k => d (P.step'.contDiffOn_acf k)
    have b1 := fun k => d (P.step.contDiffOn_adf k)
    have b2 := fun k => d (P.step'.contDiffOn_adf k)
    have w0 := sm _ _ (a1 0) (a2 0) (ex 0)
    have w1 := sm _ _ (a1 1) (a2 1) (ex 1)
    change _ = fderiv ℝ (fun z => acf 0 z - bcf 0 z) (r, x) (ex 0) +
      fderiv ℝ (fun z => acf 1 z - bcf 1 z) (r, x) (ex 1)
    rw [s1, s2, w0, w1, Fin.sum_univ_two, Fin.sum_univ_two]
    unfold hat
    rw [sp _ _ (b1 0) (a1 0), sp _ _ (b1 1) (a1 1), sp _ _ (b2 0) (a2 0),
      sp _ _ (b2 1) (a2 1)]
    linarith

/-- The divergence free part of `Â - B̂` in `L²`: small with the data, and bounded. -/
private theorem wdf_l2 (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)
    (S : Small T aI φI a φ bI χI b χ D D₀) {r : ℝ} (hr : r ∈ Ioo 0 T) (j : Fin 2) :
    eLpNorm (fun x : Plane => wdf adf acf bdf bcf j (r, x)) 2 volume ≤
        ENNReal.ofReal (6 * M) * (D₀ + ENNReal.ofReal T * D) ∧
      eLpNorm (fun x : Plane => wdf adf acf bdf bcf j (r, x)) 2 volume ≤
        ENNReal.ofReal (1 + 12 * M ^ 2) := by
  have hM := P.M_nonneg
  have hM1 := P.one_le_M
  have hdfp := P.path_wdf j
  have h0c : AEStronglyMeasurable (fun x : Plane => wdf adf acf bdf bcf j (0, x)) volume :=
    (HinfPath.slice P.pos hdfp 0 ⟨le_rfl, P.pos.le⟩).1.continuous.aestronglyMeasurable
  have hdf : ∀ B : ℝ≥0∞, (∀ r ∈ Ioo 0 T, ∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) -
      fluxK b χ i (r, x)) 2 volume ≤ B) →
      eLpNorm (fun x : Plane => wdf adf acf bdf bcf j (r, x)) 2 volume ≤
        eLpNorm (fun x : Plane => wdf adf acf bdf bcf j (0, x)) 2 volume +
          B * ENNReal.ofReal T := by
    intro B hB
    have e2 : (fun x => wdf adf acf bdf bcf j (r, x)) =
        (fun x => wdf adf acf bdf bcf j (0, x)) +
          fun x => wdf adf acf bdf bcf j (r, x) - wdf adf acf bdf bcf j (0, x) := by
      funext x
      simp
    rw [e2]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (P.wdf_sub_le hr j hB))
  have hfluxD : ∀ r ∈ Ioo 0 T, ∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) -
      fluxK b χ i (r, x)) 2 volume ≤ ENNReal.ofReal (6 * M) * D := by
    intro r hr
    rw [Fin.sum_univ_two]
    refine (add_le_add (P.flux_sub_le S hr 0) (P.flux_sub_le S hr 1)).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  have hfluxU : ∀ r ∈ Ioo 0 T, ∑ i, eLpNorm (fun x : Plane => fluxK a φ i (r, x) -
      fluxK b χ i (r, x)) 2 volume ≤ ENNReal.ofReal (12 * M ^ 2) := by
    intro r hr
    rw [Fin.sum_univ_two]
    refine (add_le_add (P.flux_sub_le_unif hr 0) (P.flux_sub_le_unif hr 1)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · refine (hdf _ hfluxD).trans ((add_le_add (P.wdf_zero_le S j).1 le_rfl).trans ?_)
    have h6 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (6 * M) := ENNReal.one_le_ofReal.2 (by linarith)
    rw [mul_add, mul_assoc, mul_comm D]
    exact add_le_add (le_mul_of_one_le_left' h6) le_rfl
  · refine (hdf _ hfluxU).trans ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    exact add_le_add (P.wdf_zero_le S j).2
      ((mul_le_mul_right (ENNReal.ofReal_le_one.2 P.le_one) _).trans_eq (mul_one _))

/-- `Â - B̂` in `L²`: small with the data, and bounded. -/
private theorem wpot_l2 (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)
    (S : Small T aI φI a φ bI χI b χ D D₀) {r : ℝ} (hr : r ∈ Ioo 0 T) (j : Fin 2) :
    eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 2 volume ≤
        ENNReal.ofReal (14 * M) * (D₀ + ENNReal.ofReal T * D) ∧
      eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 2 volume ≤
        ENNReal.ofReal (2 + 24 * M ^ 2 + 4 * N) := by
  have hM := P.M_nonneg
  have hN := P.N_nonneg
  set Δ := D₀ + ENNReal.ofReal T * D with hΔ
  have esum : (fun x => wpot adf acf bdf bcf j (r, x)) =
      (fun x => wdf adf acf bdf bcf j (r, x)) + fun x => wcf acf bcf j (r, x) := by
    funext x
    simp only [wdf, Pi.add_apply, sub_add_cancel]
  have hw2 : eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 2 volume ≤
      ENNReal.ofReal (14 * M) * Δ := by
    rw [esum]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add (wdf_l2 P S hr j).1 ((wcf_bounds P S j).1 r hr).1).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  have hw2u : eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 2 volume ≤
      ENNReal.ofReal (2 + 24 * M ^ 2 + 4 * N) := by
    rw [esum]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add (wdf_l2 P S hr j).2 ((wcf_bounds P S j).1 r hr).2.1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  exact ⟨hw2, hw2u⟩

/-- The curl of `Â - B̂`, the difference of charge and Gauss tension, in `L²`. -/
private theorem curl_source_le (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)
    (S : Small T aI φI a φ bI χI b χ D D₀) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => (chargeField φ (r, x) - chargeField χ (r, x)) -
        (gaussI aI φI x - gaussI bI χI x)) 2 volume ≤ ENNReal.ofReal M * D + D₀ ∧
      eLpNorm (fun x : Plane => (chargeField φ (r, x) - chargeField χ (r, x)) -
        (gaussI aI φI x - gaussI bI χI x)) 2 volume ≤ ENNReal.ofReal (2 * M + 2 * N) := by
  have hM := P.M_nonneg
  have hN := P.N_nonneg
  refine ⟨(eLpNorm_sub_le one_le_two).trans
    (add_le_add (P.charge_sub_le S hr) (Pair.gauss_le S)), ?_⟩
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ P.gauss_two)
  refine (eLpNorm_sub_le one_le_two).trans ?_
  rw [two_mul, ENNReal.ofReal_add hM hM]
  exact add_le_add (P.bnd r hr).rho_two (P.bnd' r hr).rho_two

/-- The arithmetic of the small `L⁴` bound: `‖w‖₂ ≤ 14 M Y` and `‖∂_l w‖₂ ≤ C M Y + q` give
`‖w‖₂ + ∑_l ‖∂_l w‖₂ ≤ (14 M + 4 C M + 1) (Y + q)`. -/
private theorem l4_small_arith {M : ℝ} (hM1 : 1 ≤ M) (Cd : ℝ≥0) (Y q : ℝ≥0∞) :
    ENNReal.ofReal (14 * M) * Y +
        ((Cd : ℝ≥0∞) * (ENNReal.ofReal M * Y) + q +
          ((Cd : ℝ≥0∞) * (ENNReal.ofReal M * Y) + q)) ≤
      ENNReal.ofReal (14 * M + 4 * Cd * M + 1) * (Y + q) := by
  have hM : 0 ≤ M := zero_le_one.trans hM1
  set k : ℝ := 14 * M + 4 * Cd * M + 1 with hk
  have hk0 : 0 ≤ k := by positivity
  have e3 : ENNReal.ofReal (14 * M) + 2 * ((Cd : ℝ≥0∞) * ENNReal.ofReal M) ≤
      ENNReal.ofReal k := by
    have h0 : 0 ≤ (Cd : ℝ) * M := by positivity
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cd.coe_nonneg,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hk]
    linarith
  have h2k : (2 : ℝ≥0∞) ≤ ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (Cd : ℝ) * M := by positivity
    rw [hk]
    linarith
  calc ENNReal.ofReal (14 * M) * Y +
        ((Cd : ℝ≥0∞) * (ENNReal.ofReal M * Y) + q +
          ((Cd : ℝ≥0∞) * (ENNReal.ofReal M * Y) + q))
      = (ENNReal.ofReal (14 * M) + 2 * ((Cd : ℝ≥0∞) * ENNReal.ofReal M)) * Y + 2 * q := by
        ring
    _ ≤ ENNReal.ofReal k * Y + ENNReal.ofReal k * q :=
        add_le_add (mul_le_mul_left e3 _) (mul_le_mul_left h2k _)
    _ = ENNReal.ofReal k * (Y + q) := (mul_add _ _ _).symm

/-! ### The bounds -/

/-- The bounds for `w = Â - B̂` and `div w`, with constants which depend only on the bounds `M` and
`N` for the previous iterates and the data. -/
theorem potential_bounds : ∃ c W : ℝ → ℝ → ℝ, (∀ M N, 1 ≤ M → 1 ≤ N → 0 ≤ c M N) ∧
    (∀ M N, 1 ≤ M → 1 ≤ N → 0 ≤ W M N) ∧
    ∀ (lam T M N : ℝ) (X₀ : FEConfig) (aI bI : Fin 2 → Plane → ℝ) (φI χI : Plane → ℂ)
      (a adf acf b bdf bcf : Pot) (φ ψ χ θ : HPlane → ℂ)
      (_ : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) (D D₀ : ℝ≥0∞)
      (_ : Small T aI φI a φ bI χI b χ D D₀),
      ∃ Q : ℝ → ℝ≥0∞, Measurable Q ∧
        ∫⁻ r in Ioo 0 T, Q r ≤ ENNReal.ofReal (c M N) * (D₀ + ENNReal.ofReal T * D) ∧
        ∀ r ∈ Ioo 0 T,
          eLpNorm (fun x : Plane => sdiv (hat adf acf) (r, x) - sdiv (hat bdf bcf) (r, x))
              2 volume ≤ Q r ∧
          ∀ j, eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 2 volume ≤
              ENNReal.ofReal (c M N) * (D₀ + ENNReal.ofReal T * D) ∧
            eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 4 volume ≤
              ENNReal.ofReal (c M N) * (D₀ + D + Q r) ∧
            eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 4 volume ≤
              ENNReal.ofReal (W M N) := by
  obtain ⟨C4, h4⟩ := l4_hinf
  -- the constant of the div-curl estimate does not depend on the data
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ≥0, ∀ (lam T M N : ℝ) (X₀ : FEConfig)
      (aI bI : Fin 2 → Plane → ℝ) (φI χI : Plane → ℂ) (a adf acf b bdf bcf : Pot)
      (φ ψ χ θ : HPlane → ℂ)
      (_ : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ),
      ∀ r ∈ Ioo 0 T, ∀ j l,
        eLpNorm (fun x => fderiv ℝ (fun y => wdf adf acf bdf bcf j (r, y)) x (e l)) 2 volume ≤
          Cd * eLpNorm (fun x : Plane => (chargeField φ (r, x) - chargeField χ (r, x)) -
            (gaussI aI φI x - gaussI bI χI x)) 2 volume := by
    obtain ⟨C, hC⟩ := Pair.grad_wdf_uniform
    exact ⟨C, hC⟩
  set w1 : ℝ → ℝ → ℝ := fun M N => 2 + 24 * M ^ 2 + 4 * N with hw1
  set g1 : ℝ → ℝ → ℝ := fun M N =>
    (8 + 12 * M ^ 2 + 2 * N) + Cd * (2 * M + 2 * N) with hg1
  refine ⟨fun M N => 32 * M + C4 * (14 * M + 4 * Cd * M + 1),
    fun M N => C4 * (w1 M N + 2 * g1 M N), fun M N hM hN => by positivity,
    fun M N hM hN => by
      have : 0 ≤ M := zero_le_one.trans hM
      have : 0 ≤ N := zero_le_one.trans hN
      positivity, ?_⟩
  intro lam T M N X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P D D₀ S
  have hM := P.M_nonneg
  have hN := P.N_nonneg
  have hM1 := P.one_le_M
  set Δ := D₀ + ENNReal.ofReal T * D with hΔ
  have hΔD : Δ ≤ D₀ + D := add_mul_le P.le_one D D₀
  -- the majorant `Q` of `div Â - div B̂`: the gradient of the curl free part
  set Q : ℝ → ℝ≥0∞ := fun r => ∑ j, ∑ l, eLpNorm (fun x : Plane =>
    fderiv ℝ (wcf acf bcf j) (r, x) (ex l)) 2 volume with hQ
  have hmeas := measurable_grad_wcf acf bcf
  have hQm : Measurable Q := Finset.measurable_sum _ fun j _ => hmeas j
  have hslice : ∀ r ∈ Ioo 0 T, ∀ j l, (fun x => fderiv ℝ (fun y => wcf acf bcf j (r, y)) x (e l))
      = fun x => fderiv ℝ (wcf acf bcf j) (r, x) (ex l) := fun r hr j l => by
    funext x
    exact fderiv_slice_slab (f := wcf acf bcf j)
      ((P.step.contDiffOn_acf j).sub (P.step'.contDiffOn_acf j)) hr x l
  have htcf : ∀ j : Fin 2, ∀ l : Fin 2, ∀ r ∈ Ioo 0 T,
      eLpNorm (fun x => fderiv ℝ (fun y => wcf acf bcf j (r, y)) x (e l)) 2 volume ≤ Q r := by
    intro j l r hr
    rw [hslice r hr]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun l => eLpNorm (fun x : Plane =>
      fderiv ℝ (wcf acf bcf j) (r, x) (ex l)) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ l)
  -- the energy estimates for the curl free part
  -- Step 1: the energy estimates for the curl free part
  have hheat := wcf_bounds P S
  refine ⟨Q, hQm, ?_, fun r hr => ⟨?_, fun j => ?_⟩⟩
  · simp only [hQ]
    rw [lintegral_finsetSum _ fun j _ => hmeas j, Fin.sum_univ_two]
    refine (add_le_add (hheat 0).2 (hheat 1).2).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ (C4 : ℝ) * (14 * M + 4 * Cd * M + 1) := by positivity
    linarith
  · rw [sdiv_sub_eq P hr]
    refine (eLpNorm_add_le one_le_two).trans ?_
    simp only [hQ, Fin.sum_univ_two]
    exact add_le_add le_self_add le_add_self
  -- Step 2: the `L²` norm of `Â - B̂`, sum of the divergence free and curl free parts
  have hwpath := P.path_wpot j
  have hdfp := P.path_wdf j
  have hwc : ∀ t ∈ Ioo 0 T, Hinf fun x => wcf acf bcf j (t, x) := fun t ht =>
    HinfPath.slice P.pos (P.path_wcf j) t (Ioo_subset_Icc_self ht)
  have hwd : Hinf fun x => wdf adf acf bdf bcf j (r, x) :=
    HinfPath.slice P.pos hdfp r (Ioo_subset_Icc_self hr)
  have hww : Hinf fun x => wpot adf acf bdf bcf j (r, x) :=
    HinfPath.slice P.pos hwpath r (Ioo_subset_Icc_self hr)
  have esum : (fun x => wpot adf acf bdf bcf j (r, x)) =
      (fun x => wdf adf acf bdf bcf j (r, x)) + fun x => wcf acf bcf j (r, x) := by
    funext x
    simp only [wdf, Pi.add_apply, sub_add_cancel]
  obtain ⟨hw2, hw2u⟩ := wpot_l2 P S hr j
  -- Step 3: the gradient
  have hgrad : ∀ l, (fun x => fderiv ℝ (fun y => wpot adf acf bdf bcf j (r, y)) x (e l)) =
      (fun x => fderiv ℝ (fun y => wdf adf acf bdf bcf j (r, y)) x (e l)) +
        fun x => fderiv ℝ (fun y => wcf acf bcf j (r, y)) x (e l) := by
    intro l
    funext x
    rw [esum]
    rw [fderiv_add (hwd.1.differentiable (by simp) x) ((hwc r hr).1.differentiable (by simp) x)]
    rfl
  obtain ⟨hcurlD, hcurlU⟩ := curl_source_le P S hr
  have hC := hCd lam T M N X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P r hr j
  have hl4 := (h4 _ hww).2
  refine ⟨hw2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), ?_, ?_⟩
  · have : 0 ≤ (C4 : ℝ) * (14 * M + 4 * Cd * M + 1) := by positivity
    linarith
  · have h1 : ∀ l, eLpNorm (fun x => fderiv ℝ (fun y => wpot adf acf bdf bcf j (r, y)) x (e l))
        2 volume ≤ Cd * (ENNReal.ofReal M * D + D₀) + Q r := by
      intro l
      rw [hgrad l]
      exact (eLpNorm_add_le one_le_two).trans
        (add_le_add ((hC l).trans (mul_le_mul_right hcurlD _)) (htcf j l r hr))
    have hMD : ENNReal.ofReal M * D + D₀ ≤ ENNReal.ofReal M * (D₀ + D) := by
      rw [mul_add, add_comm]
      exact add_le_add (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hM1)) le_rfl
    -- Step 4: the small `L⁴` bound
    set Y := D₀ + D with hY
    have h2 : eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 2 volume ≤
        ENNReal.ofReal (14 * M) * Y := hw2.trans (mul_le_mul_right hΔD _)
    refine hl4.trans ?_
    rw [Fin.sum_univ_two]
    refine (mul_le_mul_right (add_le_add h2 (add_le_add
      ((h1 0).trans (add_le_add (mul_le_mul_right hMD _) le_rfl))
      ((h1 1).trans (add_le_add (mul_le_mul_right hMD _) le_rfl)))) _).trans ?_
    refine (mul_le_mul_right (l4_small_arith hM1 Cd Y (Q r)) _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C4.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
  -- Step 5: the uniform `L⁴` bound
  · have h1 : ∀ l, eLpNorm (fun x => fderiv ℝ (fun y => wpot adf acf bdf bcf j (r, y)) x (e l))
        2 volume ≤ ENNReal.ofReal (g1 M N) := by
      intro l
      rw [hgrad l]
      refine (eLpNorm_add_le one_le_two).trans ?_
      have h2 : eLpNorm (fun x => fderiv ℝ (fun y => wdf adf acf bdf bcf j (r, y)) x (e l))
          2 volume ≤ ENNReal.ofReal (Cd * (2 * M + 2 * N)) := by
        refine ((hC l).trans (mul_le_mul_right hcurlU _)).trans_eq ?_
        rw [ENNReal.ofReal_mul Cd.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      refine (add_le_add h2 (((hheat j).1 r hr).2.2 l)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [hg1]
      rw [add_comm]
    refine hl4.trans ?_
    rw [Fin.sum_univ_two]
    refine (mul_le_mul_right (add_le_add hw2u (add_le_add (h1 0) (h1 1))) _).trans_eq ?_
    have hg0 : 0 ≤ g1 M N := by simp only [hg1]; positivity
    have hw0 : 0 ≤ w1 M N := by simp only [hw1]; positivity
    rw [← ENNReal.ofReal_add hg0 hg0, ← ENNReal.ofReal_add hw0 (add_nonneg hg0 hg0),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C4.coe_nonneg]
    congr 1
    ring

end Magnetic.Contraction
