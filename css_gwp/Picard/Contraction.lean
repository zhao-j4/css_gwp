module

public import css_gwp.Picard.Contraction.Core
import css_gwp.Picard.Contraction.SupBound
import css_gwp.Picard.EnergyBound
import css_gwp.Picard.Fields

/-!
# Contraction estimates for the Picard iteration

The difference estimate (Lemma C.10) for iterates with different data, and the contraction
estimates for iterates with the same data ((C.30) and Proposition C.9).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace Contraction

/-- The difference estimate on time slices, on the closed time interval. The hypotheses are those of
`Magnetic.diff_estimate`; the covariant derivatives of the new iterates are those of the slices. -/
theorem slice_estimate (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧ ∃ C : ℝ → ℝ≥0,
    ∀ (E T : ℝ) (D D₀ : ℝ≥0∞) (X₀ : FEConfig) (aI bI : Fin 2 → Plane → ℝ) (φI χI : Plane → ℂ)
      (a adf acf b bdf bcf : Pot) (φ ψ χ θ : HPlane → ℂ), 0 < E → 0 < T → T ≤ T₀ E →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → IterationStep lam T X₀ bI χI b χ bdf bcf θ →
      SolvesPrev T a φ → SolvesPrev T b χ →
      covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E → covEnergy 3 (conn bI) χI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, magEnergy 3 (b.at t) (sl χ t) ≤ ENNReal.ofReal (2 * E)) →
      ∑ k, hNorm 2 (fun x => aI k x - bI k x) ≤ 1 →
      ∑ k, eLpNorm (fun x => aI k x - bI k x) 2 volume + eLpNorm (fun x => φI x - χI x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn aI) (e j) φI x - covD (conn bI) (e j) χI x) 2 volume +
        hNorm 1 (fun x => gaussI aI φI x - gaussI bI χI x) ≤ D₀ →
      (∀ t ∈ Ioo 0 T, eLpNorm (fun x => sl φ t x - sl χ t x) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (t, x) -
          covD (spConn b) (ex j) χ (t, x)) 2 volume ≤ D) →
      ∀ t ∈ Icc 0 T,
        ∑ k, eLpNorm (fun x => (hat adf acf).at t k x - (hat bdf bcf).at t k x) 2 volume +
          eLpNorm (fun x => sl ψ t x - sl θ t x) 2 volume +
          ∑ j, eLpNorm (fun x => covD (conn ((hat adf acf).at t)) (e j) (sl ψ t) x -
            covD (conn ((hat bdf bcf).at t)) (e j) (sl θ t) x) 2 volume ≤
        C E * (D₀ + ENNReal.ofReal T * D) := by
  obtain ⟨c, κ, hc, hκ, hcore⟩ := core_estimate lam
  obtain ⟨M, hM1, hM⟩ := exists_sliceBnd
  obtain ⟨Te, hTe, hen⟩ := iterate_energy 3 le_rfl lam
  refine ⟨fun E => min 1 (min (Te E) (κ (M E) (max 1 E))), fun E => lt_min one_pos
    (lt_min (hTe E) (hκ _ _ (hM1 E) (le_max_left _ _))),
    fun E => Real.toNNReal (c (M E) (max 1 E)), ?_⟩
  intro E T D D₀ X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ hE hT hTT h h' hV hV' hI hI' hm hm'
    hclose hdata hD t ht
  have hT1 : T ≤ 1 := hTT.trans (min_le_left _ _)
  have hTe' : T ≤ Te E := hTT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTκ : T ≤ κ (M E) (max 1 E) := hTT.trans ((min_le_right _ _).trans (min_le_right _ _))
  have P : Pair lam T (M E) (max 1 E) X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ :=
    ⟨hT, hT1, hM1 E, le_max_left _ _, h, h', hV, hV',
      fun r hr => hM E T r a φ (h.path.contDiffOn_a h.back) h.contDiffOn_old hr
        (hm r (Ioo_subset_Icc_self hr)),
      fun r hr => hM E T r b χ (h'.path.contDiffOn_a h'.back) h'.contDiffOn_old hr
        (hm' r (Ioo_subset_Icc_self hr)),
      fun n hn => gauss_bnd hI n hn h.datum, fun n hn => gauss_bnd hI' n hn h'.datum, hclose⟩
  have hnew := hen E T X₀ aI φI a adf acf φ ψ hE hTe' h hI hm
  have hnew' := hen E T X₀ bI χI b bdf bcf χ θ hE hTe' h' hI' hm'
  exact hcore T (M E) (max 1 E) X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P
    (fun r hr => hM E T r _ ψ h.contDiffOn_hat h.contDiffOn_new hr
      (hnew r (Ioo_subset_Icc_self hr)))
    (fun r hr => hM E T r _ θ h'.contDiffOn_hat h'.contDiffOn_new hr
      (hnew' r (Ioo_subset_Icc_self hr))) D D₀ hdata hD hTκ t ht

/-- The norms of order `≤ 1` of the zero function vanish. -/
theorem hNorm_zero_fun (N : ℕ) : hNorm N (fun _ : Plane => (0 : ℝ)) = 0 := by
  have h : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : ℝ)) = fun _ => 0 := by
    intro J
    induction J with
    | nil => rfl
    | cons j J ih =>
      funext x
      simp [iterD, ih]
  simp [hNorm, gradNorm, h]

end Contraction

open Contraction

/-- The difference estimate, for iterates with different initial data. -/
theorem diff_estimate (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧ ∃ C : ℝ → ℝ≥0,
    ∀ (E T : ℝ) (D D₀ : ℝ≥0∞) (X₀ : FEConfig) (aI bI : Fin 2 → Plane → ℝ) (φI χI : Plane → ℂ)
      (a adf acf b bdf bcf : Pot) (φ ψ χ θ : HPlane → ℂ), 0 < E → 0 < T → T ≤ T₀ E →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → IterationStep lam T X₀ bI χI b χ bdf bcf θ →
      SolvesPrev T a φ → SolvesPrev T b χ →
      covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E → covEnergy 3 (conn bI) χI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, magEnergy 3 (b.at t) (sl χ t) ≤ ENNReal.ofReal (2 * E)) →
      ∑ k, hNorm 2 (fun x => aI k x - bI k x) ≤ 1 →
      ∑ k, eLpNorm (fun x => aI k x - bI k x) 2 volume + eLpNorm (fun x => φI x - χI x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn aI) (e j) φI x - covD (conn bI) (e j) χI x) 2 volume +
        hNorm 1 (fun x => gaussI aI φI x - gaussI bI χI x) ≤ D₀ →
      (∀ t ∈ Ioo 0 T, eLpNorm (fun x => sl φ t x - sl χ t x) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (t, x) -
          covD (spConn b) (ex j) χ (t, x)) 2 volume ≤ D) →
      ∀ t ∈ Ioo 0 T, covDist (hat adf acf) (hat bdf bcf) ψ θ t ≤
        C E * (D₀ + ENNReal.ofReal T * D) := by
  obtain ⟨T₀, hT₀, C, hC⟩ := slice_estimate lam
  refine ⟨T₀, hT₀, C, ?_⟩
  intro E T D D₀ X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ hE hT hTT h h' hV hV' hI hI' hm hm'
    hclose hdata hD t ht
  refine le_trans (le_of_eq ?_) (hC E T D D₀ X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ hE hT hTT
    h h' hV hV' hI hI' hm hm' hclose hdata hD t (Ioo_subset_Icc_self ht))
  have e1 : ∀ j, (fun x : Plane => covD (spConn (hat adf acf)) (ex j) ψ (t, x) -
      covD (spConn (hat bdf bcf)) (ex j) θ (t, x)) = fun x =>
      covD (conn ((hat adf acf).at t)) (e j) (sl ψ t) x -
        covD (conn ((hat bdf bcf).at t)) (e j) (sl θ t) x := fun j => by
    funext x
    rw [Contraction.covD_slice h.contDiffOn_new ht, Contraction.covD_slice h'.contDiffOn_new ht]
  simp only [covDist, e1]

/-- For iterates with the same data the hypotheses on the data of the difference estimate hold,
with `D₀ = 0`. -/
private theorem same_data (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) :
    (∑ k, hNorm 2 (fun x => aI k x - aI k x) ≤ 1) ∧
    ∑ k, eLpNorm (fun x => aI k x - aI k x) 2 volume + eLpNorm (fun x => φI x - φI x) 2 volume +
      ∑ j, eLpNorm (fun x => covD (conn aI) (e j) φI x - covD (conn aI) (e j) φI x) 2 volume +
      hNorm 1 (fun x => gaussI aI φI x - gaussI aI φI x) ≤ 0 := by
  have h0 : ∀ k : Fin 2, (fun x => aI k x - aI k x) = fun _ => (0 : ℝ) := fun k => by simp
  refine ⟨?_, ?_⟩
  · simp only [h0, hNorm_zero_fun, Finset.sum_const_zero, zero_le]
  · simp only [sub_self, eLpNorm_fun_zero, hNorm_zero_fun, Finset.sum_const_zero, add_zero,
      le_refl]

/-- (C.30): the contraction estimate in the covariant distance. -/
theorem iterate_contract_cov (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧ ∃ C : ℝ → ℝ≥0,
    ∀ (E T : ℝ) (D : ℝ≥0∞) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf b bdf bcf : Pot) (φ ψ χ θ : HPlane → ℂ), 0 < E → T ≤ T₀ E →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → IterationStep lam T X₀ aI φI b χ bdf bcf θ →
      SolvesPrev T a φ → SolvesPrev T b χ → covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, magEnergy 3 (b.at t) (sl χ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Ioo 0 T, eLpNorm (fun x => sl φ t x - sl χ t x) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (t, x) -
          covD (spConn b) (ex j) χ (t, x)) 2 volume ≤ D) →
      ∀ t ∈ Ioo 0 T, covDist (hat adf acf) (hat bdf bcf) ψ θ t ≤ ENNReal.ofReal T * C E * D := by
  obtain ⟨T₀, hT₀, C, hC⟩ := diff_estimate lam
  refine ⟨T₀, hT₀, C, ?_⟩
  intro E T D X₀ aI φI a adf acf b bdf bcf φ ψ χ θ hE hTT h h' hV hV' hI hm hm' hD t ht
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨hclose, hdata⟩ := same_data aI φI
  refine (hC E T D 0 X₀ aI aI φI φI a adf acf b bdf bcf φ ψ χ θ hE hT hTT h h' hV hV' hI hI hm hm'
    hclose hdata hD t ht).trans_eq ?_
  rw [zero_add]
  ring

/-! ### The steps of the contraction estimate -/

/-- The affine distance, written with the differences of the potentials and of the fields. -/
private theorem affDist_eq (a b : Pot) (φ χ : HPlane → ℂ) (r : ℝ) :
    affDist a b φ χ r = ∑ k, eLpNorm (fun x : Plane => a k (r, x) - b k (r, x)) 2 volume +
      (eLpNorm (fun x : Plane => φ (r, x) - χ (r, x)) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => Magnetic.sderiv j (fun z => φ z - χ z) (r, x))
          2 volume) := by
  unfold affDist
  rw [hNorm, Finset.sum_range_succ, Finset.sum_range_one, gradNorm_zero', gradNorm_one']
  rfl

/-- `‖f‖₂ ≤ ‖g‖₂ + K ‖u‖₂ + M ‖w‖₂` if this holds pointwise. -/
private theorem eLpNorm_le_three {f g u : Plane → ℂ} {w : Plane → ℝ} {K M : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hf : AEStronglyMeasurable f volume) (hg : Continuous g) (hu : Continuous u)
    (hw : Continuous w) (h : ∀ x, ‖f x‖ ≤ ‖g x‖ + K * ‖u x‖ + M * ‖w x‖) :
    eLpNorm f 2 volume ≤ eLpNorm g 2 volume + ENNReal.ofReal K * eLpNorm u 2 volume +
      ENNReal.ofReal M * eLpNorm w 2 volume := by
  set f1 : Plane → ℝ := fun x => ‖g x‖ with hf1
  set f2 : Plane → ℝ := fun x => K * ‖u x‖ with hf2
  set f3 : Plane → ℝ := fun x => M * ‖w x‖ with hf3
  have hle : ∀ x, ‖f x‖ ≤ (f1 + f2 + f3) x := h
  refine (eLpNorm_mono_real hf hle).trans ?_
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_add_le one_le_two).trans
    (add_le_add (le_of_eq (eLpNorm_norm _ hg.aestronglyMeasurable)) ?_)) ?_)
  · refine l2_le (continuous_const.mul hu.norm).aestronglyMeasurable fun x => ?_
    change ‖K * ‖u x‖‖ ≤ _
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hK]
  · refine l2_le (continuous_const.mul hw.norm).aestronglyMeasurable fun x => ?_
    change ‖M * ‖w x‖‖ ≤ _
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hM]

private theorem ofReal_one_add {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ENNReal.ofReal (1 + 2 * K + M) = 1 + 2 * ENNReal.ofReal K + ENNReal.ofReal M := by
  rw [ENNReal.ofReal_add (by positivity) hM, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- The arithmetic of both changes between covariant and flat derivatives. -/
private theorem sum_three_le (W U V k m : ℝ≥0∞) :
    W + (U + (V + 2 * (k * U) + m * W)) ≤ (1 + 2 * k + m) * (W + U + V) := by
  calc W + (U + (V + 2 * (k * U) + m * W))
      = (W + U + V) + 2 * k * U + m * W := by ring
    _ ≤ (W + U + V) + 2 * k * (W + U + V) + m * (W + U + V) := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_right ?_ _)) (mul_le_mul_right ?_ _)
        · exact le_add_self.trans le_self_add
        · exact le_self_add.trans le_self_add
    _ = (1 + 2 * k + m) * (W + U + V) := by ring

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}

/-- Two new iterates with the same data agree at time `0`. -/
private theorem affDist_new_zero (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) :
    affDist (hat adf acf) (hat bdf bcf) ψ θ 0 = 0 := by
  have hA : ∀ k, (fun x => (hat adf acf).at 0 k x - (hat bdf bcf).at 0 k x) =ᵐ[volume]
      fun _ => (0 : ℝ) := fun k => by
    filter_upwards [h.iterate.init_a.add k, h'.iterate.init_a.add k] with x h1 h2
    change (adf.at 0 k x + acf.at 0 k x) - (bdf.at 0 k x + bcf.at 0 k x) = 0
    rw [← h1, ← h2, sub_self]
  have hu : (fun x => sl ψ 0 x - sl θ 0 x) = fun _ => (0 : ℂ) := by
    funext x
    simp [sl, h.iterate.init_ψ, h'.iterate.init_ψ]
  have hz : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : ℂ)) = fun _ => 0 := by
    intro J
    induction J with
    | nil => rfl
    | cons j J ih =>
      funext x
      simp [iterD, ih]
  have h0 : affDist (hat adf acf) (hat bdf bcf) ψ θ 0 = 0 := by
    unfold affDist
    simp only [eLpNorm_congr_ae (hA _), eLpNorm_fun_zero, Finset.sum_const_zero, zero_add, hu]
    simp [hNorm, gradNorm, hz]
  unfold affDist
  simp only [eLpNorm_congr_ae (hA _), eLpNorm_fun_zero, Finset.sum_const_zero, zero_add, hu]
  simp [hNorm, gradNorm, hz]

/-- The covariant distance of the previous iterates is bounded by their affine distance, if the
potential `a` is bounded by `K` and the field `χ` by `M`. -/
private theorem cov_le_affDist (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) {r : ℝ} (hr : r ∈ Ioo 0 T) {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (ha : ∀ k x, |a k (r, x)| ≤ K) (hχ : ∀ x, ‖χ (r, x)‖ ≤ M) :
    eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume +
      ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x) -
        covD (spConn b) (ex j) χ (r, x)) 2 volume ≤
    ENNReal.ofReal (1 + 2 * K + M) * affDist a b φ χ r := by
  set u0 : Plane → ℂ := fun x => sl φ r x - sl χ r x with hu0
  have hφs : ContDiff ℝ ∞ (sl φ r) := contDiff_slice_slab h.contDiffOn_old hr
  have hχs : ContDiff ℝ ∞ (sl χ r) := contDiff_slice_slab h'.contDiffOn_old hr
  have hu0c : Continuous u0 := hφs.continuous.sub hχs.continuous
  have has : ∀ j, Continuous (a.at r j) := fun j =>
    (contDiff_slice_slab (h.path.contDiffOn_a h.back j) hr).continuous
  have hbs : ∀ j, Continuous (b.at r j) := fun j =>
    (contDiff_slice_slab (h'.path.contDiffOn_a h'.back j) hr).continuous
  have hdu : ∀ j : Fin 2, Continuous fun x => fderiv ℝ u0 x (e j) := fun j =>
    ((hφs.sub hχs).continuous_fderiv (by simp)).clm_apply continuous_const
  set W := ∑ k, eLpNorm (fun x => a.at r k x - b.at r k x) 2 volume with hW
  set U := eLpNorm u0 2 volume with hU
  set V := ∑ j : Fin 2, eLpNorm (fun x => fderiv ℝ u0 x (e j)) 2 volume with hVd
  have haff : affDist a b φ χ r = W + (U + V) := by
    unfold affDist
    have e1 : hNorm 1 (fun x => sl φ r x - sl χ r x) = U + V := by
      rw [hNorm, Finset.sum_range_succ, Finset.sum_range_one, gradNorm_zero', gradNorm_one']
    rw [e1]
  have hd : ∀ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x) -
      covD (spConn b) (ex j) χ (r, x)) 2 volume ≤
      eLpNorm (fun x => fderiv ℝ u0 x (e j)) 2 volume + ENNReal.ofReal K * U +
        ENNReal.ofReal M * eLpNorm (fun x => a.at r j x - b.at r j x) 2 volume := by
    intro j
    have hpt : ∀ x : Plane, covD (spConn a) (ex j) φ (r, x) -
        covD (spConn b) (ex j) χ (r, x) = fderiv ℝ u0 x (e j) -
          Complex.I * (a.at r j x : ℂ) * u0 x -
          Complex.I * ((a.at r j x - b.at r j x : ℝ) : ℂ) * sl χ r x := by
      intro x
      rw [Contraction.covD_slice h.contDiffOn_old hr, Contraction.covD_slice h'.contDiffOn_old hr]
      have e1 : fderiv ℝ u0 x (e j) =
          fderiv ℝ (sl φ r) x (e j) - fderiv ℝ (sl χ r) x (e j) := by
        rw [hu0, fderiv_fun_sub (hφs.differentiable (by simp) x)
          (hχs.differentiable (by simp) x)]
        rfl
      have c1 := conn_at_e a r x j
      have c2 := conn_at_e b r x j
      rw [e1]
      simp only [covD, c1, c2, hu0, Pot.at]
      push_cast
      ring
    have hc : AEStronglyMeasurable (fun x : Plane => covD (spConn a) (ex j) φ (r, x) -
        covD (spConn b) (ex j) χ (r, x)) volume := by
      refine Continuous.aestronglyMeasurable ?_
      simp only [hpt]
      exact ((hdu j).sub ((continuous_const.mul (Complex.continuous_ofReal.comp (has j))).mul
        hu0c)).sub ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((has j).sub (hbs j)))).mul hχs.continuous)
    refine eLpNorm_le_three hK hM hc (hdu j) hu0c ((has j).sub (hbs j)) fun x => ?_
    rw [hpt x]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha j x) (norm_nonneg _)
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left (hχ x) (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw [haff, ofReal_one_add hK hM]
  refine (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hd j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, ← hW, ← hVd, nsmul_eq_mul, Nat.cast_ofNat]
  exact le_add_self.trans ((sum_three_le W U V _ _).trans_eq (by rw [add_assoc W]))

/-- The sup norm of the new potential: it is bounded by the data and the sources, which are
controlled by `M` and by the Gauss tension field of the data. -/
private theorem hat_bound : ∃ Cs : ℝ≥0, ∀ (lam T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ)
    (φI : Plane → ℂ) (a adf acf : Pot) (φ ψ : HPlane → ℂ) (K M G : ℝ),
    IterationStep lam T X₀ aI φI a φ adf acf ψ → SolvesPrev T a φ → 0 < T → T ≤ 1 → 0 ≤ K →
    0 ≤ M → 0 ≤ G → (∀ k x, |aI k x| ≤ K) → (∀ s ∈ Ioo 0 T, SliceBnd M a φ s) →
    (∀ n ≤ 3, gradNorm n 2 (gaussI aI φI) ≤ ENNReal.ofReal G) →
    ∀ r ∈ Ioo 0 T, ∀ (j : Fin 2) (x : Plane),
      |hat adf acf j (r, x)| ≤ K + (5 * M ^ 2 + 9 * (Cs * G)) := by
  obtain ⟨Cs, hCs⟩ := norm_le_hNorm_two
  refine ⟨Cs, fun lam T X₀ aI φI a adf acf φ ψ K M G h hV hT hT1 hK hM hG haI hbnd hgb r hr
    j x => ?_⟩
  set S : ℝ := 5 * M ^ 2 + 9 * (Cs * G) with hS
  have hS0 : 0 ≤ S := by positivity
  have hsrc : ∀ z ∈ slab T, |fluxK a φ j z + fderiv ℝ (gaussI aI φI) z.2 (e j) +
      ∑ l, eps l j * (moment a φ l z + fderiv ℝ (gaussI aI φI) z.2 (e l))| ≤ S := by
    rintro ⟨s, y⟩ hz
    have hs : s ∈ Ioo 0 T := hz.1
    have hb := hbnd s hs
    have hGb := h.datum.hinf_gaussI h.back
    have hgauss : ∀ i, |fderiv ℝ (gaussI aI φI) y (e i)| ≤ Cs * (3 * G) := by
      intro i
      have h3 : hNorm 2 (fun x => fderiv ℝ (gaussI aI φI) x (e i)) ≤
          ENNReal.ofReal (3 * G) := by
        unfold hNorm
        have hfn : ∀ n ∈ Finset.range 3, gradNorm n 2 (fun x =>
            fderiv ℝ (gaussI aI φI) x (e i)) ≤ ENNReal.ofReal G := fun n hn =>
          (gradNorm_fderiv_le _ i n).trans (hgb (n + 1)
            (by have := Finset.mem_range.1 hn; omega))
        refine (Finset.sum_le_sum hfn).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rfl
      have h4 := (hCs _ (hGb.dirD i).1 (h3.trans_lt ENNReal.ofReal_lt_top) y).trans
        (mul_le_mul_right h3 _)
      rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cs.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have hmom : ∀ i, |moment a φ i (s, y)| ≤ M ^ 2 ∧
        |current (spConn a) φ (ex i) (s, y)| ≤ M ^ 2 := by
      intro i
      have h1 : ‖conj (φ (s, y)) * covD (spConn a) (ex i) φ (s, y)‖ ≤ M ^ 2 := by
        rw [norm_mul, Complex.norm_conj, sq]
        exact mul_le_mul (hb.φ_le y) (hb.D_le i y) (norm_nonneg _) hM
      exact ⟨(Complex.abs_re_le_norm _).trans h1, (Complex.abs_im_le_norm _).trans h1⟩
    have hflux : |fluxK a φ j (s, y)| ≤ 3 * M ^ 2 := by
      have h1 : ∀ i, |eps j i * current (spConn a) φ (ex i) (s, y)| ≤ M ^ 2 := fun i => by
        rw [abs_mul]
        refine le_trans (mul_le_mul (norm_eps_le j i) (hmom i).2 (abs_nonneg _) zero_le_one)
          (one_mul _).le
      rw [fluxK, Fin.sum_univ_two]
      have h2 := abs_add_le (eps j 0 * current (spConn a) φ (ex 0) (s, y))
        (eps j 1 * current (spConn a) φ (ex 1) (s, y))
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith [h1 0, h1 1, (hmom j).1]
    have hsum : ∀ l, |eps l j * (moment a φ l (s, y) +
        fderiv ℝ (gaussI aI φI) y (e l))| ≤ M ^ 2 + Cs * (3 * G) := fun l => by
      rw [abs_mul]
      refine le_trans (mul_le_mul (norm_eps_le l j) ((abs_add_le _ _).trans
        (add_le_add (hmom l).1 (hgauss l))) (abs_nonneg _) zero_le_one) (one_mul _).le
    rw [Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    have h5 := abs_add_le (fluxK a φ j (s, y)) (fderiv ℝ (gaussI aI φI) y (e j))
    have h6 := abs_add_le
      (eps 0 j * (moment a φ 0 (s, y) + fderiv ℝ (gaussI aI φI) y (e 0)))
      (eps 1 j * (moment a φ 1 (s, y) + fderiv ℝ (gaussI aI φI) y (e 1)))
    have e9 : S = 5 * M ^ 2 + 9 * (Cs * G) := rfl
    rw [e9]
    linarith [hgauss j, hsum 0, hsum 1]
  refine (norm_hat_le h hV hT hK hS0 haI j hsrc hr x).trans ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right hS0 hT1)

/-- The affine distance of the new iterates is bounded by their covariant distance, if the new
potential is bounded by `K` and the field `θ` by `M`. -/
private theorem affDist_le_cov (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) (hT : 0 < T) {r : ℝ} (hr : r ∈ Ioo 0 T)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hA : ∀ j x, |hat adf acf j (r, x)| ≤ K)
    (hθ : ∀ x, ‖θ (r, x)‖ ≤ M) :
    affDist (hat adf acf) (hat bdf bcf) ψ θ r ≤ ENNReal.ofReal (1 + 2 * K + M) *
      (∑ k, eLpNorm (fun x => (hat adf acf).at r k x - (hat bdf bcf).at r k x) 2 volume +
        eLpNorm (fun x => sl ψ r x - sl θ r x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn ((hat adf acf).at r)) (e j) (sl ψ r) x -
          covD (conn ((hat bdf bcf).at r)) (e j) (sl θ r) x) 2 volume) := by
  have hrc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
  set u : HPlane → ℂ := fun z => ψ z - θ z with hu
  have hup : HinfPath T u := (h.path_hat.φ.sub h'.path_hat.φ).congr fun z _ => by
    simp only [hu]
    ring
  set w : Fin 2 → HPlane → ℝ := fun k z => hat adf acf k z - hat bdf bcf k z with hw
  have hwp : ∀ k, HinfPath T (w k) := fun k =>
    ((h.path_hat.a k).sub (h'.path_hat.a k)).congr fun z _ => by
      simp only [hw]
      ring
  have hψs : ContDiff ℝ ∞ (sl ψ r) := contDiff_slice_slab h.contDiffOn_new hr
  have hθs : ContDiff ℝ ∞ (sl θ r) := contDiff_slice_slab h'.contDiffOn_new hr
  set U := eLpNorm (fun x : Plane => u (r, x)) 2 volume with hU
  set W := ∑ k, eLpNorm (fun x : Plane => w k (r, x)) 2 volume with hW
  set V := ∑ j, eLpNorm (fun x => covD (conn ((hat adf acf).at r)) (e j) (sl ψ r) x -
    covD (conn ((hat bdf bcf).at r)) (e j) (sl θ r) x) 2 volume with hVd
  have huc : Continuous fun x : Plane => u (r, x) := hψs.continuous.sub hθs.continuous
  have hwc : ∀ j, Continuous fun x : Plane => w j (r, x) := fun j =>
    (HinfPath.slice hT (hwp j) r hrc).1.continuous
  have hAc : ∀ j, Continuous fun x : Plane => hat adf acf j (r, x) := fun j =>
    (contDiff_slice_slab (h.contDiffOn_hat j) hr).continuous
  have hBc : ∀ j, Continuous fun x : Plane => hat bdf bcf j (r, x) := fun j =>
    (contDiff_slice_slab (h'.contDiffOn_hat j) hr).continuous
  have hdu : ∀ j, eLpNorm (fun x : Plane => Magnetic.sderiv j u (r, x)) 2 volume ≤
      eLpNorm (fun x => covD (conn ((hat adf acf).at r)) (e j) (sl ψ r) x -
        covD (conn ((hat bdf bcf).at r)) (e j) (sl θ r) x) 2 volume +
        ENNReal.ofReal K * U +
        ENNReal.ofReal M * eLpNorm (fun x : Plane => w j (r, x)) 2 volume := by
    intro j
    set v : Plane → ℂ := fun x => covD (conn ((hat adf acf).at r)) (e j) (sl ψ r) x -
      covD (conn ((hat bdf bcf).at r)) (e j) (sl θ r) x with hv
    have hpt : ∀ x : Plane, Magnetic.sderiv j u (r, x) = v x +
        Complex.I * (hat adf acf j (r, x) : ℂ) * u (r, x) +
        Complex.I * (w j (r, x) : ℂ) * θ (r, x) := by
      intro x
      have e1 : Magnetic.sderiv j u (r, x) =
          fderiv ℝ (sl ψ r) x (e j) - fderiv ℝ (sl θ r) x (e j) := by
        change fderiv ℝ (fun y => sl ψ r y - sl θ r y) x (e j) = _
        rw [fderiv_fun_sub (hψs.differentiable (by simp) x) (hθs.differentiable (by simp) x)]
        rfl
      have c1 := conn_at_e (hat adf acf) r x j
      have c2 := conn_at_e (hat bdf bcf) r x j
      rw [e1]
      simp only [hv, covD, c1, c2, hu, hw, sl]
      push_cast
      ring
    have hvc : Continuous v := by
      have e1 : v = fun x => (fderiv ℝ (sl ψ r) x (e j) -
            Complex.I * (hat adf acf j (r, x) : ℂ) * sl ψ r x) -
          (fderiv ℝ (sl θ r) x (e j) -
            Complex.I * (hat bdf bcf j (r, x) : ℂ) * sl θ r x) := by
        funext x
        simp only [hv, covD, conn_at_e]
      rw [e1]
      exact (((hψs.continuous_fderiv (by simp)).clm_apply continuous_const).sub
        ((continuous_const.mul (Complex.continuous_ofReal.comp (hAc j))).mul
          hψs.continuous)).sub (((hθs.continuous_fderiv (by simp)).clm_apply
            continuous_const).sub ((continuous_const.mul
              (Complex.continuous_ofReal.comp (hBc j))).mul hθs.continuous))
    have hc : AEStronglyMeasurable (fun x : Plane => Magnetic.sderiv j u (r, x)) volume :=
      (HinfPath.slice hT (hup.sderiv hT j) r hrc).1.continuous.aestronglyMeasurable
    refine eLpNorm_le_three hK hM hc hvc huc (hwc j) fun x => ?_
    rw [hpt x]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hA j x) (norm_nonneg _)
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left (hθ x) (norm_nonneg _)).trans_eq (mul_comm _ _)
  change _ ≤ _ * (W + U + V)
  rw [affDist_eq, ← hu, ofReal_one_add hK hM]
  change W + (U + ∑ j, eLpNorm (fun x : Plane => Magnetic.sderiv j u (r, x)) 2 volume) ≤ _
  refine (add_le_add le_rfl (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hdu j))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, ← hVd, ← hW, nsmul_eq_mul, Nat.cast_ofNat]
  exact sum_three_le _ _ _ _ _

/-- The affine distance of the new iterates is Lipschitz in time. -/
private theorem affDist_new_lip (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) (hT : 0 < T) :
    ∃ L : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ q ∈ Icc 0 T,
      affDist (hat adf acf) (hat bdf bcf) ψ θ q ≤
        affDist (hat adf acf) (hat bdf bcf) ψ θ s + L * ENNReal.ofReal |q - s| := by
  have hup : HinfPath T fun z => ψ z - θ z :=
    (h.path_hat.φ.sub h'.path_hat.φ).congr fun z _ => by ring
  have hwp : ∀ k, HinfPath T fun z => hat adf acf k z - hat bdf bcf k z := fun k =>
    ((h.path_hat.a k).sub (h'.path_hat.a k)).congr fun z _ => by ring
  obtain ⟨L0, l0⟩ := path_lip hT (hwp 0)
  obtain ⟨L1, l1⟩ := path_lip hT (hwp 1)
  obtain ⟨L2, l2⟩ := path_lip hT hup
  obtain ⟨L3, l3⟩ := path_lip hT (hup.sderiv hT 0)
  obtain ⟨L4, l4⟩ := path_lip hT (hup.sderiv hT 1)
  refine ⟨L0 + L1 + L2 + L3 + L4, fun s hs q hq => ?_⟩
  simp only [affDist_eq, Fin.sum_univ_two]
  refine (add_le_add (add_le_add (l0 s hs q hq) (l1 s hs q hq)) (add_le_add (l2 s hs q hq)
    (add_le_add (l3 s hs q hq) (l4 s hs q hq)))).trans_eq ?_
  push_cast
  ring

/-- The estimate of Proposition C.9 for general potentials: the time `T` depends also on a bound `K`
for the magnetic potentials in `L^∞`. For data in Coulomb gauge the potentials of all iterates are
bounded in terms of `E`, see `iterate_contract`. -/
theorem iterate_contract_of_bound (lam : ℝ) : ∃ T₀ : ℝ → ℝ≥0 → ℝ, (∀ E K, 0 < T₀ E K) ∧
    ∀ (E T : ℝ) (K : ℝ≥0) (D : ℝ≥0∞) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf b bdf bcf : Pot) (φ ψ χ θ : HPlane → ℂ), 0 < E → T ≤ T₀ E K →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → IterationStep lam T X₀ aI φI b χ bdf bcf θ →
      SolvesPrev T a φ → SolvesPrev T b χ → covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, magEnergy 3 (b.at t) (sl χ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ k x, |aI k x| ≤ K) → (∀ t ∈ Icc 0 T, ∀ k x, |a k (t, x)| ≤ K ∧ |b k (t, x)| ≤ K) →
      (∀ t ∈ Icc 0 T, affDist a b φ χ t ≤ D) →
      ∀ t ∈ Icc 0 T, affDist (hat adf acf) (hat bdf bcf) ψ θ t ≤ D / 2 := by
  obtain ⟨T₁, hT₁, C, hC⟩ := slice_estimate lam
  obtain ⟨M, hM1, hM⟩ := exists_sliceBnd
  obtain ⟨Te, hTe, hen⟩ := iterate_energy 3 le_rfl lam
  obtain ⟨Cs, hCs⟩ := hat_bound
  set Am : ℝ → ℝ≥0 → ℝ := fun E K => K + (5 * M E ^ 2 + 9 * (Cs * max 1 E)) with hAm
  set F : ℝ → ℝ≥0 → ℝ := fun E K => (1 + 2 * Am E K + M E) * C E * (1 + 2 * K + M E) with hF
  have hM0 : ∀ E, 0 ≤ M E := fun E => zero_le_one.trans (hM1 E)
  have hG0 : ∀ E : ℝ, (0 : ℝ) ≤ max 1 E := fun E => zero_le_one.trans (le_max_left _ _)
  have hAm0 : ∀ E K, 0 ≤ Am E K := fun E K => by
    have := hG0 E
    simp only [hAm]
    positivity
  have hF0 : ∀ E K, 0 ≤ F E K := fun E K => by
    have := hAm0 E K
    have := hM0 E
    simp only [hF]
    positivity
  refine ⟨fun E K => min (T₁ E) (min 1 (min (Te E) (2 * F E K + 1)⁻¹)), fun E K => by
    have := hF0 E K
    exact lt_min (hT₁ E) (lt_min one_pos (lt_min (hTe E) (by positivity))), ?_⟩
  intro E T K D X₀ aI φI a adf acf b bdf bcf φ ψ χ θ hE hTT h h' hV hV' hI hm hm' haI hab hD t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  rcases hT0.eq_or_lt with hz | hT
  · have ht0 : t = 0 := le_antisymm (hz ▸ ht.2) ht.1
    rw [ht0, affDist_new_zero h h']
    exact zero_le
  have hT1 : T ≤ 1 := hTT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTT₁ : T ≤ T₁ E := hTT.trans (min_le_left _ _)
  have hTe' : T ≤ Te E :=
    hTT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTF : T * F E K ≤ 2⁻¹ := by
    have h1 : T ≤ (2 * F E K + 1)⁻¹ :=
      hTT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := hF0 E K
    refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hnew := hen E T X₀ aI φI a adf acf φ ψ hE hTe' h hI hm
  have hnew' := hen E T X₀ aI φI b bdf bcf χ θ hE hTe' h' hI hm'
  have hMψ : ∀ r ∈ Ioo 0 T, SliceBnd (M E) (hat bdf bcf) θ r := fun r hr =>
    hM E T r _ θ h'.contDiffOn_hat h'.contDiffOn_new hr (hnew' r (Ioo_subset_Icc_self hr))
  have hMχ : ∀ r ∈ Ioo 0 T, SliceBnd (M E) b χ r := fun r hr =>
    hM E T r b χ (h'.path.contDiffOn_a h'.back) h'.contDiffOn_old hr
      (hm' r (Ioo_subset_Icc_self hr))
  -- Step 1: the previous iterates in the covariant distance
  set cK : ℝ := 1 + 2 * K + M E with hcK
  have hDcov : ∀ r ∈ Ioo 0 T, eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume +
      ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x) -
        covD (spConn b) (ex j) χ (r, x)) 2 volume ≤ ENNReal.ofReal cK * D := fun r hr =>
    (cov_le_affDist h h' hr K.coe_nonneg (hM0 E)
      (fun k x => (hab r (Ioo_subset_Icc_self hr) k x).1) (hMχ r hr).φ_le).trans
      (mul_le_mul_right (hD r (Ioo_subset_Icc_self hr)) _)
  -- Step 2: the covariant estimate for the new iterates
  obtain ⟨hclose, hdata⟩ := same_data aI φI
  have hcov := hC E T (ENNReal.ofReal cK * D) 0 X₀ aI aI φI φI a adf acf b bdf bcf φ ψ χ θ hE hT
    hTT₁ h h' hV hV' hI hI hm hm' hclose hdata hDcov
  -- Step 3: the affine distance on the open interval
  have hopen : ∀ r ∈ Ioo 0 T, affDist (hat adf acf) (hat bdf bcf) ψ θ r ≤ D / 2 := by
    intro r hr
    have hÂ : ∀ j x, |hat adf acf j (r, x)| ≤ Am E K :=
      hCs lam T X₀ aI φI a adf acf φ ψ K (M E) (max 1 E) h hV hT hT1 K.coe_nonneg (hM0 E)
        (hG0 E) haI
        (fun s hs => hM E T s a φ (h.path.contDiffOn_a h.back) h.contDiffOn_old hs
          (hm s (Ioo_subset_Icc_self hs)))
        (fun n hn => gauss_bnd hI n hn h.datum) r hr
    have hX := hcov r (Ioo_subset_Icc_self hr)
    rw [zero_add] at hX
    refine (affDist_le_cov h h' hT hr (hAm0 E K) (hM0 E) hÂ (hMψ r hr).φ_le).trans
      ((mul_le_mul_right hX _).trans ?_)
    have h1 : 0 ≤ 1 + 2 * Am E K + M E := by
      have := hAm0 E K
      have := hM0 E
      positivity
    have hcK0 : 0 ≤ cK := by
      have := hM0 E
      positivity
    have e1 : ENNReal.ofReal (1 + 2 * Am E K + M E) *
        (C E * (ENNReal.ofReal T * (ENNReal.ofReal cK * D))) =
          ENNReal.ofReal (T * F E K) * D := by
      have e2 : T * F E K = (1 + 2 * Am E K + M E) * C E * T * cK := by
        simp only [hF, hcK]
        ring
      rw [e2, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1 (C E).coe_nonneg) hT.le),
        ENNReal.ofReal_mul (mul_nonneg h1 (C E).coe_nonneg), ENNReal.ofReal_mul h1,
        ENNReal.ofReal_coe_nnreal]
      ring
    rw [e1, ENNReal.div_eq_inv_mul]
    refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal hTF).trans_eq ?_) _
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- Step 4: the end points, by continuity
  obtain ⟨L, hL⟩ := affDist_new_lip h h' hT
  exact le_closed_of_lip hT hL hopen t ht

end Magnetic
