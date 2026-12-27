module

public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Parabolic.EnergyLimit
import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Energy estimates for the covariant heat equation

The energy estimate `parabolic_energy` and the weighted energy estimate
`parabolic_weighted_energy` for `(𝐃_s - 𝐃^ℓ 𝐃_ℓ) U = N`.

Both follow from the localised estimate `cutoff_energy_norm`. The spatial cutoff is removed by
Fatou's lemma. In the unweighted case the initial time is first sent to zero using the trace of
`U`; in the weighted case one chooses initial times along which `s^γ ‖U(s)‖₂ → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Norms of order zero and one -/

private lemma parNorm_zero_eq (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (U : HPlane → ℂ) (s : ℝ) :
    parNorm A α 0 2 U s = ENNReal.ofReal (s ^ α) * eLpNorm (fun x => U (s, x)) 2 volume := by
  simp [parNorm]

private lemma parNorm_one_eq (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (U : HPlane → ℂ) (s : ℝ) :
    parNorm A α 1 2 U s = ENNReal.ofReal (s ^ (α + 1 / 2)) *
      ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume := by
  simp only [parNorm, Nat.cast_one]
  congr 1

/-! ### Conclusion from the bounds without cutoffs -/

private lemma energy_conclude {S γ : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S)) {B : ℝ≥0∞}
    (hsup : ∀ t ∈ Ioo 0 S,
      ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => U (t, x)) 2 volume ≤ B)
    (hdis : ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (2 * γ)) *
      ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ B ^ 2) :
    supNorm (Ioo 0 S) (parNorm A γ 0 2 U) + scaleNorm (Ioo 0 S) 2 (parNorm A γ 1 2 U) ≤
      3 * B := by
  have h1 : supNorm (Ioo 0 S) (parNorm A γ 0 2 U) ≤ B :=
    supNorm_le fun t ht => by
      rw [parNorm_zero_eq]
      exact hsup t ht
  have h2 : scaleNorm (Ioo 0 S) 2 (parNorm A γ 1 2 U) ≤ 2 * B := by
    rw [scaleNorm_two_eq (aemeasurable_parNorm hA hU _ _ _)]
    have h4 : ∫⁻ s in Ioo 0 S, parNorm A γ 1 2 U s ^ 2 * ENNReal.ofReal s⁻¹ ≤
        (2 * B) ^ 2 := by
      have key : ∫⁻ s in Ioo 0 S, parNorm A γ 1 2 U s ^ 2 * ENNReal.ofReal s⁻¹ ≤
          2 * ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (2 * γ)) *
            ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
        have hs0 : 0 < s := hs.1
        have hw : ENNReal.ofReal (s ^ (γ + 1 / 2)) ^ 2 * ENNReal.ofReal s⁻¹ =
            ENNReal.ofReal (s ^ (2 * γ)) := by
          rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs0.le _),
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_two, ← Real.rpow_mul hs0.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hs0]
          ring_nf
        have hsum : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
          have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
          rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two] at this
          norm_num at this
          exact this
        rw [parNorm_one_eq, mul_pow, mul_right_comm, hw, Fin.sum_univ_two, Fin.sum_univ_two]
        refine (mul_le_mul_right (hsum _ _) _).trans_eq ?_
        ring
      calc _ ≤ 2 * ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (2 * γ)) *
            ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume ^ 2 := key
        _ ≤ 2 * B ^ 2 := by gcongr
        _ ≤ (2 * B) ^ 2 := by
          rw [mul_pow]
          gcongr
          norm_num
    refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  refine (add_le_add h1 h2).trans_eq ?_
  ring

private lemma source_eq {S γ : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U N : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S))
    (hN : ∀ z ∈ slab S, parOp A U z = N z) :
    scaleNorm (Ioo 0 S) 1 (parNorm A (γ + 1) 0 2 N) =
      ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ γ) *
        eLpNorm (fun x => parOp A U (s, x)) 2 volume := by
  have hP : ContDiffOn ℝ ∞ (parOp A U) (slab S) := contDiffOn_parOp (isOpen_slab S) hA hU
  have heq : ∀ s ∈ Ioo 0 S, parNorm A (γ + 1) 0 2 (parOp A U) s = parNorm A (γ + 1) 0 2 N s := by
    intro s hs
    have : (fun x => parOp A U (s, x)) = fun x => N (s, x) :=
      funext fun x => hN _ (mem_slab.2 hs)
    rw [parNorm_zero_eq, parNorm_zero_eq, this]
  have hm : AEMeasurable (parNorm A (γ + 1) 0 2 N) (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNorm hA hP _ _ _).congr (ae_restrict_of_forall_mem measurableSet_Ioo heq)
  rw [scaleNorm_one_eq hm]
  refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
  have hs0 : 0 < s := hs.1
  have hw : ENNReal.ofReal (s ^ (γ + 1)) * ENNReal.ofReal s⁻¹ = ENNReal.ofReal (s ^ γ) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add_one hs0.ne',
      mul_inv_cancel_right₀ hs0.ne']
  dsimp only
  rw [← heq s hs, parNorm_zero_eq, mul_right_comm, hw]

/-! ### The error term disappears -/

private lemma tendsto_error (C : ℝ) (P : ℝ≥0∞) {K : ℝ≥0∞} (hK : K ≠ ⊤) (Y J : ℝ≥0∞) :
    Tendsto (fun n : ℕ => Y + ((P + ENNReal.ofReal (8 * (C / ((n : ℝ) + 1)) ^ 2) * K)
      ^ (1 / 2 : ℝ) + 2 * J)) atTop (𝓝 (Y + (P ^ (1 / 2 : ℝ) + 2 * J))) := by
  have h0 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    exact this.const_div_atTop C
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (8 * (C / ((n : ℝ) + 1)) ^ 2) * K) atTop
      (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((h0.pow 2).const_mul 8)
    have h2 := ENNReal.Tendsto.mul_const this (Or.inr hK)
    simpa using h2
  have h3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp
    (h1.const_add P)
  rw [add_zero] at h3
  exact (h3.add_const _).const_add _

/-! ### The two estimates -/

/-- The bounds after removing the spatial cutoff, given bounds for the localised quantities. -/
private lemma energy_remove_cutoff {S γ C : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S))
    {χ : ℕ → Plane → ℝ} (hχ : ∀ n, Continuous (χ n))
    (h1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (P : ℝ≥0∞) {K : ℝ≥0∞} (hK : K ≠ ⊤) (Y J : ℝ≥0∞) {I : Set ℝ} (hI : MeasurableSet I)
    (hIS : I ⊆ Ioo 0 S) {T : Set ℝ} (hTS : T ⊆ Ioo 0 S)
    (hsup : ∀ n : ℕ, ∀ t ∈ T,
      ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => χ n x • U (t, x)) 2 volume ≤
        Y + ((P + ENNReal.ofReal (8 * (C / ((n : ℝ) + 1)) ^ 2) * K) ^ (1 / 2 : ℝ) + 2 * J))
    (hdis : ∀ n : ℕ, ∫⁻ s in I, ENNReal.ofReal (s ^ (2 * γ)) *
        ∑ l, eLpNorm (fun x => χ n x • covD A (ex l) U (s, x)) 2 volume ^ 2 ≤
      (Y + ((P + ENNReal.ofReal (8 * (C / ((n : ℝ) + 1)) ^ 2) * K) ^ (1 / 2 : ℝ) + 2 * J)) ^ 2) :
    (∀ t ∈ T, ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => U (t, x)) 2 volume ≤
      Y + (P ^ (1 / 2 : ℝ) + 2 * J)) ∧
    ∫⁻ s in I, ENNReal.ofReal (s ^ (2 * γ)) *
        ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume ^ 2 ≤
      (Y + (P ^ (1 / 2 : ℝ) + 2 * J)) ^ 2 := by
  have hlim := tendsto_error C P hK Y J
  refine ⟨fun t ht => ?_, ?_⟩
  · exact weight_eLpNorm_le_of_cutoff hχ h1
      (continuous_slice_of_continuousOn_slab hU.continuousOn (hTS ht)) ENNReal.ofReal_ne_top hlim
      fun n => hsup n t ht
  · exact lintegral_dissipation_le_of_cutoff (g := fun l => covD A (ex l) U) hχ h1
      (fun l => (contDiffOn_covD (isOpen_slab S) hA hU (ex l)).continuousOn) hI hIS
      (w := fun s => ENNReal.ofReal (s ^ (2 * γ)))
      (measurable_id.pow_const _).ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
      (((ENNReal.continuous_pow 2).tendsto _).comp hlim) hdis

private lemma spaceCutoff_tendsto {χ : ℕ → Plane → ℝ}
    (h : ∀ (n : ℕ) x, ‖x‖ ≤ (n : ℝ) + 1 → χ n x = 1) (x : Plane) :
    Tendsto (fun n => χ n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖x‖] with n hn
  exact (h n x (by linarith)).symm

/-- `‖χ U(a)‖₂` is asymptotically at most `‖U₀‖₂` as `a → 0⁺`. -/
private lemma eLpNorm_cutoff_trace_le {S : ℝ} {U : HPlane → ℂ} {U₀ : Plane → ℂ}
    (hU : ContinuousOn U (slab S)) (htr : HasTrace 2 U U₀) {χ : Plane → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hfin : eLpNorm U₀ 2 volume ≠ ⊤) {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Ioo 0 S)
    (hlim : Tendsto a atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
      ∀ k, eLpNorm (fun x => χ x • U (a k, x)) 2 volume ≤ e k + eLpNorm U₀ 2 volume := by
  have hU₀ : AEStronglyMeasurable U₀ volume := by
    by_contra h
    exact hfin (eLpNorm_of_not_aestronglyMeasurable h)
  set K := tsupport χ with hKdef
  have hK : IsCompact K := hc
  refine ⟨fun k => eLpNorm (fun x => U (a k, x) - U₀ x) 2 (volume.restrict K), ?_, fun k => ?_⟩
  · refine (htr K hK).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    exact Eventually.of_forall fun k => (ha k).1
  have hUk : Continuous fun x => U (a k, x) := continuous_slice_of_continuousOn_slab hU (ha k)
  have hdm : AEStronglyMeasurable (fun x => U (a k, x) - U₀ x) volume :=
    hUk.aestronglyMeasurable.sub hU₀
  have hbd : ∀ (f : Plane → ℂ) x, ‖χ x • f x‖ ≤ ‖f x‖ := fun f x => by
    rw [norm_smul, Real.norm_of_nonneg (h0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  have hsplit : (fun x => χ x • U (a k, x)) =
      (fun x => χ x • (U (a k, x) - U₀ x)) + fun x => χ x • U₀ x := by
    funext x
    simp [smul_sub]
  rw [hsplit]
  have m1 : AEStronglyMeasurable (fun x => χ x • (U (a k, x) - U₀ x)) volume :=
    hχ.aestronglyMeasurable.smul hdm
  have m2 : AEStronglyMeasurable (fun x => χ x • U₀ x) volume := hχ.aestronglyMeasurable.smul hU₀
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · dsimp only
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport χ).measurableSet.nullMeasurableSet]
    refine eLpNorm_mono_ae m1 (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hbd (fun x => U (a k, x) - U₀ x) x
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact eLpNorm_mono_ae m2 (Eventually.of_forall (hbd U₀))

private lemma lintegral_slab_sq {S : ℝ} {U : HPlane → ℂ}
    (hU : ContinuousOn U (slab S)) (hmem : MemLp U 2 (volume.restrict (slab S))) :
    ∫⁻ s in Ioo 0 S, eLpNorm (fun x => U (s, x)) 2 volume ^ 2 ≠ ⊤ := by
  have hm := aestronglyMeasurable_of_continuousOn_slab hU
  have h1 : eLpNorm U 2 (volume.restrict (slab S)) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top hmem.eLpNorm_ne_top
  rw [eLpNorm_two_sq hm, volume_restrict_slab, lintegral_prod] at h1
  swap
  · rw [← volume_restrict_slab]
    exact hm.eNorm.pow_const 2
  refine ne_of_eq_of_ne ?_ h1
  refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
  exact eLpNorm_two_sq (continuous_slice_of_continuousOn_slab hU hs).aestronglyMeasurable

/-- Energy estimate. -/
theorem parabolic_energy : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (U N : HPlane → ℂ)
    (U₀ : Plane → ℂ), ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ U (slab S) →
    (∀ z ∈ slab S, parOp A U z = N z) → MemLp U 2 (volume.restrict (slab S)) → HasTrace 2 U U₀ →
    supNorm (Ioo 0 S) (parNorm A 0 0 2 U) + scaleNorm (Ioo 0 S) 2 (parNorm A 0 1 2 U) ≤
      C * (eLpNorm U₀ 2 volume + scaleNorm (Ioo 0 S) 1 (parNorm A 1 0 2 N)) := by
  refine ⟨6, fun S A U N U₀ hA hU hN hmem htr => ?_⟩
  have hsrc := source_eq (γ := 0) hA hU hN
  rw [zero_add] at hsrc
  rw [hsrc]
  set J := ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (0 : ℝ)) *
    eLpNorm (fun x => parOp A U (s, x)) 2 volume with hJ
  set Y := eLpNorm U₀ 2 volume with hY
  rw [ENNReal.coe_ofNat]
  by_cases hfin : Y = ⊤
  · rw [hfin, top_add, ENNReal.mul_top (by norm_num)]
    exact le_top
  have h6 : 3 * (Y + 2 * J) ≤ 6 * (Y + J) := by
    calc 3 * (Y + 2 * J) ≤ 3 * (2 * Y + 2 * J) := by
          gcongr
          exact le_mul_of_one_le_left' one_le_two
      _ = 6 * (Y + J) := by ring
  refine le_trans ?_ h6
  set M := ∫⁻ s in Ioo 0 S, eLpNorm (fun x => U (s, x)) 2 volume ^ 2 with hMdef
  have hM : M ≠ ⊤ := lintegral_slab_sq hU.continuousOn hmem
  obtain ⟨χ, Cχ, _, hχ⟩ := exists_spaceCutoff
  have hχc : ∀ n, Continuous (χ n) := fun n => (hχ n).1.continuous
  have h1 := spaceCutoff_tendsto fun n => (hχ n).2.2.2.2.1
  set Z : ℕ → ℝ≥0∞ := fun n =>
    Y + ((0 + ENNReal.ofReal (8 * (Cχ / ((n : ℝ) + 1)) ^ 2) * M) ^ (1 / 2 : ℝ) + 2 * J) with hZ
  -- let the initial time tend to zero
  have key : ∀ (n : ℕ) (b : ℝ), b ∈ Ioo 0 S →
      (∀ t ∈ Ioc 0 b,
        ENNReal.ofReal (t ^ (0 : ℝ)) * eLpNorm (fun x => χ n x • U (t, x)) 2 volume ≤ Z n) ∧
      ∫⁻ s in Ioo 0 b, ENNReal.ofReal (s ^ (2 * (0 : ℝ))) *
        ∑ l, eLpNorm (fun x => χ n x • covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ Z n ^ 2 := by
    intro n b hb
    obtain ⟨hχs, hχcs, hχ0, hχ1, _, hχd, _⟩ := hχ n
    set a : ℕ → ℝ := fun k => b / (k + 2) with hadef
    have ha0 : ∀ k, 0 < a k := fun k => div_pos hb.1 (by positivity)
    have hab : ∀ k, a k ≤ b := fun k =>
      div_le_self hb.1.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have haS : ∀ k, a k ∈ Ioo 0 S := fun k => ⟨ha0 k, (hab k).trans_lt hb.2⟩
    have hanti : Antitone a := fun i j hij => by
      have := hb.1.le
      simp only [hadef]
      gcongr
    have halim : Tendsto a atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact this.const_div_atTop b
    obtain ⟨err, herr, hle⟩ := eLpNorm_cutoff_trace_le hU.continuousOn htr hχs.continuous hχcs
      hχ0 hχ1 hfin haS halim
    have hZk : Tendsto (fun k => err k + Z n) atTop (𝓝 (Z n)) := by
      simpa using herr.add_const (Z n)
    have step : ∀ k,
        (∀ t ∈ Icc (a k) b,
          ENNReal.ofReal (t ^ (0 : ℝ)) * eLpNorm (fun x => χ n x • U (t, x)) 2 volume ≤
            err k + Z n) ∧
        ∫⁻ s in Ioo (a k) b, ENNReal.ofReal (s ^ (2 * (0 : ℝ))) *
          ∑ l, eLpNorm (fun x => χ n x • covD A (ex l) U (s, x)) 2 volume ^ 2 ≤
            (err k + Z n) ^ 2 := by
      intro k
      have h := cutoff_energy_norm hχs hχcs hχ0 hχ1 hχd hA hU (γ := 0) le_rfl (ha0 k) (hab k) hb.2
      dsimp only at h
      have hsub : Ioo (a k) b ⊆ Ioo 0 S := Ioo_subset_Ioo (ha0 k).le hb.2.le
      have hB : ENNReal.ofReal (a k ^ (0 : ℝ)) *
            eLpNorm (fun x => χ n x • U (a k, x)) 2 volume +
          ((ENNReal.ofReal (2 * 0) * (∫⁻ s in Ioo (a k) b,
                ENNReal.ofReal (s ^ (2 * (0 : ℝ) - 1)) *
                  eLpNorm (fun x => U (s, x)) 2 volume ^ 2) +
              ENNReal.ofReal (8 * (Cχ / ((n : ℝ) + 1)) ^ 2) *
                ∫⁻ s in Ioo (a k) b, ENNReal.ofReal (s ^ (2 * (0 : ℝ))) *
                  eLpNorm (fun x => U (s, x)) 2 volume ^ 2) ^ (1 / 2 : ℝ) +
            2 * ∫⁻ s in Ioo (a k) b, ENNReal.ofReal (s ^ (0 : ℝ)) *
              eLpNorm (fun x => parOp A U (s, x)) 2 volume) ≤ err k + Z n := by
        simp only [mul_zero, ENNReal.ofReal_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one,
          one_mul, hZ, hJ, ← add_assoc]
        gcongr ?_ + ?_ + 2 * ?_
        · exact hle k
        · exact ENNReal.rpow_le_rpow (by gcongr; exact lintegral_mono_set hsub) (by norm_num)
        · exact lintegral_mono_set hsub
      exact ⟨fun t ht => (h.1 t ht).trans hB, h.2.trans (by gcongr)⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · refine ge_of_tendsto hZk ?_
      filter_upwards [halim.eventually_le_const ht.1] with k hk
      exact (step k).1 t ⟨hk, ht.2⟩
    · have hmono : Monotone fun k => Ioo (a k) b := fun i j hij =>
        Ioo_subset_Ioo (hanti hij) le_rfl
      have hun : ⋃ k, Ioo (a k) b = Ioo 0 b := by
        refine Subset.antisymm (iUnion_subset fun k => Ioo_subset_Ioo (ha0 k).le le_rfl)
          fun s hs => ?_
        obtain ⟨k, hk⟩ := (halim.eventually_lt_const hs.1).exists
        exact mem_iUnion.2 ⟨k, hk, hs.2⟩
      rw [← hun, setLIntegral_iUnion_of_directed _ hmono.directed_le]
      refine iSup_le fun i => ?_
      refine ge_of_tendsto (((ENNReal.continuous_pow 2).tendsto _).comp hZk) ?_
      filter_upwards [eventually_ge_atTop i] with k hk
      exact (lintegral_mono_set (hmono hk)).trans (step k).2
  -- exhaust the interval and remove the cutoff
  have hdisS : ∀ n : ℕ, ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (2 * (0 : ℝ))) *
      ∑ l, eLpNorm (fun x => χ n x • covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ Z n ^ 2 := by
    intro n
    refine lintegral_Ioo_le_of_forall fun a b ha hab hb => ?_
    exact (lintegral_mono_set (Ioo_subset_Ioo ha.le le_rfl)).trans
      (key n b ⟨ha.trans_le hab, hb⟩).2
  have hfinal := energy_remove_cutoff (γ := 0) (C := Cχ) hA hU hχc h1 0 hM Y J
    measurableSet_Ioo Subset.rfl (T := Ioo 0 S) Subset.rfl
    (fun n t ht => (key n t ht).1 t ⟨ht.1, le_rfl⟩) hdisS
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_add] at hfinal
  exact energy_conclude hA hU hfinal.1 hfinal.2

/-- Weighted energy estimate, with the sharp power `γ^{1/2}`. -/
theorem parabolic_weighted_energy : ∃ C : ℝ≥0, ∀ (γ : ℝ) (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (U N : HPlane → ℂ), 0 < γ → ContDiffOn ℝ ∞ A (slab S) → ContDiffOn ℝ ∞ U (slab S) →
    (∀ z ∈ slab S, parOp A U z = N z) →
    supNorm (Ioo 0 S) (parNorm A γ 0 2 U) + scaleNorm (Ioo 0 S) 2 (parNorm A γ 1 2 U) ≤
      C * (ENNReal.ofReal (γ ^ (1 / 2 : ℝ)) * scaleNorm (Ioo 0 S) 2 (parNorm A γ 0 2 U) +
        scaleNorm (Ioo 0 S) 1 (parNorm A (γ + 1) 0 2 N)) := by
  refine ⟨6, fun γ S A U N hγ hA hU hN => ?_⟩
  rw [source_eq hA hU hN, ENNReal.coe_ofNat]
  set J := ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ γ) *
    eLpNorm (fun x => parOp A U (s, x)) 2 volume with hJ
  set P := ∫⁻ s in Ioo 0 S, ENNReal.ofReal (s ^ (2 * γ - 1)) *
    eLpNorm (fun x => U (s, x)) 2 volume ^ 2 with hP
  have hI : scaleNorm (Ioo 0 S) 2 (parNorm A γ 0 2 U) = P ^ (1 / 2 : ℝ) := by
    rw [scaleNorm_two_eq (aemeasurable_parNorm hA hU _ _ _), hP]
    congr 1
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
    have hs0 : 0 < s := hs.1
    have hw : ENNReal.ofReal (s ^ γ) ^ 2 * ENNReal.ofReal s⁻¹ =
        ENNReal.ofReal (s ^ (2 * γ - 1)) := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs0.le _),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_two, ← Real.rpow_mul hs0.le,
        ← Real.rpow_neg_one, ← Real.rpow_add hs0]
      ring_nf
    dsimp only
    rw [parNorm_zero_eq, mul_pow, mul_right_comm, hw]
  rw [hI]
  have hg0 : ENNReal.ofReal (γ ^ (1 / 2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hγ _)).ne'
  by_cases hPfin : P = ⊤
  · rw [hPfin, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hg0, top_add,
      ENNReal.mul_top (by norm_num)]
    exact le_top
  set X := (ENNReal.ofReal (2 * γ) * P) ^ (1 / 2 : ℝ) + 2 * J with hX
  have hXle : 3 * X ≤ 6 * (ENNReal.ofReal (γ ^ (1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) + J) := by
    have h2 : (ENNReal.ofReal (2 * γ) * P) ^ (1 / 2 : ℝ) ≤
        2 * (ENNReal.ofReal (γ ^ (1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← mul_assoc,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        Real.mul_rpow zero_le_two hγ.le]
      gcongr
      exact Real.rpow_le_self_of_one_le one_le_two (by norm_num)
    calc 3 * X ≤ 3 * (2 * (ENNReal.ofReal (γ ^ (1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) + 2 * J) := by
          rw [hX]
          gcongr
      _ = 6 * (ENNReal.ofReal (γ ^ (1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) + J) := by ring
  refine le_trans ?_ hXle
  obtain ⟨χ, Cχ, _, hχ⟩ := exists_spaceCutoff
  have hχc : ∀ n, Continuous (χ n) := fun n => (hχ n).1.continuous
  have h1 := spaceCutoff_tendsto fun n => (hχ n).2.2.2.2.1
  have hK : ENNReal.ofReal S * P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPfin
  -- remove the cutoff at fixed `0 < a ≤ b < S`
  have key : ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      let Y := ENNReal.ofReal (a ^ γ) * eLpNorm (fun x => U (a, x)) 2 volume
      (∀ t ∈ Icc a b,
        ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => U (t, x)) 2 volume ≤ Y + X) ∧
      ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
        ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ (Y + X) ^ 2 := by
    intro a b ha hab hb Y
    have haS : a ∈ Ioo 0 S := ⟨ha, hab.trans_lt hb⟩
    have hsub : Ioo a b ⊆ Ioo 0 S := Ioo_subset_Ioo ha.le hb.le
    have hUa : Continuous fun x => U (a, x) :=
      continuous_slice_of_continuousOn_slab hU.continuousOn haS
    have hPab : ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ - 1)) *
        eLpNorm (fun x => U (s, x)) 2 volume ^ 2 ≤ P := lintegral_mono_set hsub
    have hKab : ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
        eLpNorm (fun x => U (s, x)) 2 volume ^ 2 ≤ ENNReal.ofReal S * P := by
      refine le_trans ?_ (mul_le_mul_right hPab (ENNReal.ofReal S))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
      have hs0 : 0 < s := ha.trans hs.1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (hs0.trans (hs.2.trans hb)).le]
      gcongr
      have e : s ^ (2 * γ) = s * s ^ (2 * γ - 1) := by
        rw [Real.rpow_sub_one hs0.ne', mul_div_cancel₀ _ hs0.ne']
      rw [e]
      gcongr
      exact (hs.2.trans hb).le
    have hcut : ∀ n : ℕ, ENNReal.ofReal (a ^ γ) *
        eLpNorm (fun x => χ n x • U (a, x)) 2 volume ≤ Y := by
      intro n
      obtain ⟨hχs, _, hχ0, hχ1, _⟩ := hχ n
      refine mul_le_mul_right (eLpNorm_mono_ae (hχs.continuous.smul hUa).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)) _
      change ‖χ n x • U (a, x)‖ ≤ ‖U (a, x)‖
      rw [norm_smul, Real.norm_of_nonneg (hχ0 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
    have step : ∀ n : ℕ,
        let Z := Y + ((ENNReal.ofReal (2 * γ) * P +
          ENNReal.ofReal (8 * (Cχ / ((n : ℝ) + 1)) ^ 2) * (ENNReal.ofReal S * P))
            ^ (1 / 2 : ℝ) + 2 * J)
        (∀ t ∈ Icc a b,
          ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => χ n x • U (t, x)) 2 volume ≤ Z) ∧
        ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
          ∑ l, eLpNorm (fun x => χ n x • covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ Z ^ 2 := by
      intro n Z
      obtain ⟨hχs, hχcs, hχ0, hχ1, _, hχd, _⟩ := hχ n
      have h := cutoff_energy_norm hχs hχcs hχ0 hχ1 hχd hA hU hγ.le ha hab hb
      dsimp only at h
      have hB : ENNReal.ofReal (a ^ γ) * eLpNorm (fun x => χ n x • U (a, x)) 2 volume +
          ((ENNReal.ofReal (2 * γ) * (∫⁻ s in Ioo a b,
                ENNReal.ofReal (s ^ (2 * γ - 1)) * eLpNorm (fun x => U (s, x)) 2 volume ^ 2) +
              ENNReal.ofReal (8 * (Cχ / ((n : ℝ) + 1)) ^ 2) *
                ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
                  eLpNorm (fun x => U (s, x)) 2 volume ^ 2) ^ (1 / 2 : ℝ) +
            2 * ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ γ) *
              eLpNorm (fun x => parOp A U (s, x)) 2 volume) ≤ Z := by
        refine add_le_add (hcut n) (add_le_add (ENNReal.rpow_le_rpow ?_ (by norm_num)) ?_)
        · exact add_le_add (mul_le_mul_right hPab _) (mul_le_mul_right hKab _)
        · exact mul_le_mul_right (lintegral_mono_set hsub) _
      exact ⟨fun t ht => (h.1 t ht).trans hB, h.2.trans (by gcongr)⟩
    have hIcc : Icc a b ⊆ Ioo 0 S := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
    exact energy_remove_cutoff (C := Cχ) hA hU hχc h1 (ENNReal.ofReal (2 * γ) * P) hK Y J
      measurableSet_Ioo hsub (T := Icc a b) hIcc (fun n => (step n).1) (fun n => (step n).2)
  -- initial times with vanishing weighted norm
  have htimes : ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      (∀ t ∈ Icc a b, ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => U (t, x)) 2 volume ≤ X) ∧
      ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
        ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ X ^ 2 := by
    intro a b ha hab hb
    have happrox : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ →
        (∀ t ∈ Icc a b,
          ENNReal.ofReal (t ^ γ) * eLpNorm (fun x => U (t, x)) 2 volume ≤ ε + X) ∧
        ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (2 * γ)) *
          ∑ l, eLpNorm (fun x => covD A (ex l) U (s, x)) 2 volume ^ 2 ≤ (ε + X) ^ 2 := by
      intro ε hε _
      obtain ⟨c, hc, hsmall⟩ := exists_time_weight_lt (S := S) (γ := γ)
        (f := fun s => eLpNorm (fun x => U (s, x)) 2 volume) hPfin ha
        (hab.trans hb.le) hε.ne'
      have h := key c b hc.1 (hc.2.le.trans hab) hb
      dsimp only at h
      refine ⟨fun t ht => (h.1 t ⟨hc.2.le.trans ht.1, ht.2⟩).trans (by gcongr), ?_⟩
      exact (lintegral_mono_set (Ioo_subset_Ioo hc.2.le le_rfl)).trans (h.2.trans (by gcongr))
    have hlim : Tendsto (fun ε : ℝ≥0∞ => ε + X) (𝓝[>] 0) (𝓝 X) := by
      have h : Tendsto (fun ε : ℝ≥0∞ => ε + X) (𝓝 0) (𝓝 (0 + X)) := tendsto_id.add_const X
      rw [zero_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε : ℝ≥0∞ in 𝓝[>] 0, 0 < ε ∧ ε ≠ ⊤ := by
      have h0 : ∀ᶠ ε : ℝ≥0∞ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
      refine h0.and (nhdsWithin_le_nhds ?_)
      exact (eventually_lt_nhds ENNReal.zero_lt_top).mono fun ε h => h.ne
    refine ⟨fun t ht => ?_, ?_⟩
    · exact ge_of_tendsto hlim (hev.mono fun ε h => (happrox ε h.1 h.2).1 t ht)
    · exact ge_of_tendsto (((ENNReal.continuous_pow 2).tendsto _).comp hlim)
        (hev.mono fun ε h => (happrox ε h.1 h.2).2)
  refine energy_conclude hA hU (fun t ht => ?_) (lintegral_Ioo_le_of_forall fun a b ha hab hb =>
    (htimes a b ha hab hb).2)
  exact (htimes t t ht.1 le_rfl ht.2).1 t ⟨le_rfl, le_rfl⟩

end Magnetic
