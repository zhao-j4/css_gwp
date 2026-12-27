module

public import css_gwp.Picard.Iterates.Sequence
public import css_gwp.Picard.Tame
public import css_gwp.Picard.Contraction.Basic
import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.Covariant.IterD

/-!
# Differences of Picard iterates (Appendix C)

The covariant distance of two iterates, computed on time slices, controls the affine distance. A
contraction in the covariant distance therefore gives the Cauchy property in the affine distance.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace Iterates

variable {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {T : ℝ}

/-! ### Differences of iterates -/

/-- `∂_k φ - i a_k φ`, computed on the time slices. -/
@[expose] noncomputable def covSD (a : Pot) (φ : HPlane → ℂ) (k : Fin 2) (z : HPlane) : ℂ :=
  sderiv k φ z - Complex.I * (a k z : ℂ) * φ z

/-- On the closed slab, the covariant derivative on time slices is `covSD`. -/
theorem covD_eq_covSD {a : Pot} {φ : HPlane → ℂ} (hφ : ContDiffOn ℝ ∞ φ (Icc 0 T ×ˢ univ))
    (k : Fin 2) {z : HPlane} (hz : z ∈ slab T) : covD (spConn a) (ex k) φ z = covSD a φ k z := by
  rw [covD, spConn_ex, covSD, sderiv_eq hφ k z hz]

/-- The smoothness and the bounds of one iterate which are needed to compare two of them. -/
structure Bounded (T : ℝ) (X₀ : FEConfig) (a : Pot) (φ : HPlane → ℂ) (K Ba Bφ : ℝ≥0) : Prop where
  path : IsAffinePath T X₀ a φ
  norm : ∀ t ∈ Icc 0 T, ∑ k, hNorm 3 (fun x => a.at t k x - X₀.a k x) +
    hNorm 3 (fun x => sl φ t x - X₀.φ x) ≤ K
  bda : ∀ t ∈ Icc 0 T, ∀ k x, ‖a k (t, x)‖ ≤ Ba
  bdφ : ∀ t ∈ Icc 0 T, ∀ x, ‖φ (t, x)‖ ≤ Bφ

/-- `‖a - b‖ + ‖φ - χ‖ + ‖D_a φ - D_b χ‖`, computed on the time slices. -/
noncomputable def sDist (a b : Pot) (φ χ : HPlane → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑ k, eLpNorm (fun x => a k (t, x) - b k (t, x)) 2 volume +
    eLpNorm (fun x => φ (t, x) - χ (t, x)) 2 volume +
    ∑ j, eLpNorm (fun x => covSD a φ j (t, x) - covSD b χ j (t, x)) 2 volume

/-- The covariant distance in terms of slice derivatives. -/
theorem covDist_eq_sDist {a b : Pot} {φ χ : HPlane → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (Icc 0 T ×ˢ univ)) (hχ : ContDiffOn ℝ ∞ χ (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : covDist a b φ χ t = sDist a b φ χ t := by
  unfold covDist sDist
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext x
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  rw [covD_eq_covSD hφ j hz, covD_eq_covSD hχ j hz]

section Pair

variable {a b : Pot} {φ χ : HPlane → ℂ} {K Ba Bφ : ℝ≥0}

/-- A bounded iterate has a smooth scalar field. -/
theorem Bounded.contDiffOn_φ (h : Bounded T X₀ a φ K Ba Bφ) (hX : IsBackground X₀) :
    ContDiffOn ℝ ∞ φ (Icc 0 T ×ˢ univ) := by
  have h1 := h.path.φ.1.add
    (hX.smooth_φ.comp contDiff_snd).contDiffOn (s := Icc 0 T ×ˢ (univ : Set Plane))
  exact h1.congr fun z _ => (sub_add_cancel _ _).symm

/-- A bounded iterate has smooth potentials. -/
theorem Bounded.contDiffOn_a (h : Bounded T X₀ a φ K Ba Bφ) (hX : IsBackground X₀) (k : Fin 2) :
    ContDiffOn ℝ ∞ (a k) (Icc 0 T ×ˢ univ) := by
  have h1 := (h.path.a k).1.add
    ((hX.smooth_a k).comp contDiff_snd).contDiffOn (s := Icc 0 T ×ˢ (univ : Set Plane))
  exact h1.congr fun z _ => (sub_add_cancel _ _).symm

/-- The difference of the scalar fields is in `H^∞` on every slice. -/
theorem Bounded.hinf_u (h : Bounded T X₀ a φ K Ba Bφ) (h' : Bounded T X₀ b χ K Ba Bφ)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : Hinf fun x => φ (t, x) - χ (t, x) := by
  have e1 := AffineBounds.hinf_sub (h.path.φ.slice hT t ht) (h'.path.φ.slice hT t ht)
  simpa only [sub_sub_sub_cancel_right] using e1

/-- The difference of two potentials is in `H^∞` on every time slice. -/
theorem Bounded.hinf_w (h : Bounded T X₀ a φ K Ba Bφ) (h' : Bounded T X₀ b χ K Ba Bφ)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 2) :
    Hinf fun x => a k (t, x) - b k (t, x) := by
  have e1 := AffineBounds.hinf_sub ((h.path.a k).slice hT t ht) ((h'.path.a k).slice hT t ht)
  simpa only [sub_sub_sub_cancel_right] using e1

/-- Uniform bound of the derivatives of `φ - φ̊`. -/
theorem Bounded.gradNorm_u (h : Bounded T X₀ a φ K Ba Bφ) {t : ℝ} (ht : t ∈ Icc 0 T) {n : ℕ}
    (hn : n ≤ 3) : gradNorm n 2 (fun x => φ (t, x) - X₀.φ x) ≤ K :=
  le_trans (le_trans (Finset.single_le_sum
    (f := fun n => gradNorm n 2 (fun x => φ (t, x) - X₀.φ x)) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) le_add_self) (h.norm t ht)

/-- Uniform bound of the derivatives of `a - Å`. -/
theorem Bounded.gradNorm_w (h : Bounded T X₀ a φ K Ba Bφ) {t : ℝ} (ht : t ∈ Icc 0 T) {n : ℕ}
    (hn : n ≤ 3) (k : Fin 2) : gradNorm n 2 (fun x => a k (t, x) - X₀.a k x) ≤ K :=
  le_trans (le_trans (le_trans (Finset.single_le_sum
    (f := fun n => gradNorm n 2 (fun x => a k (t, x) - X₀.a k x)) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
    (Finset.single_le_sum (f := fun k => hNorm 3 (fun x => a k (t, x) - X₀.a k x))
      (fun _ _ => zero_le) (Finset.mem_univ k))) le_self_add) (h.norm t ht)

/-- `∂_k (φ - χ)` in terms of the covariant differences. -/
theorem eLpNorm_sderiv_sub_le (h : Bounded T X₀ a φ K Ba Bφ) (h' : Bounded T X₀ b χ K Ba Bφ)
    (hT : 0 < T) (hX : IsBackground X₀) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 2) :
    eLpNorm (iterD e [k] fun x => φ (t, x) - χ (t, x)) 2 volume ≤
      eLpNorm (fun x => covSD a φ k (t, x) - covSD b χ k (t, x)) 2 volume +
        Ba * eLpNorm (fun x => φ (t, x) - χ (t, x)) 2 volume +
        Bφ * eLpNorm (fun x => a k (t, x) - b k (t, x)) 2 volume := by
  have hu := h.hinf_u h' hT ht
  have hw := h.hinf_w h' hT ht k
  have cφ : ContDiff ℝ ∞ fun x => φ (t, x) := contDiff_slice_closed (h.contDiffOn_φ hX) ht
  have cχ : ContDiff ℝ ∞ fun x => χ (t, x) := contDiff_slice_closed (h'.contDiffOn_φ hX) ht
  have ca : ContDiff ℝ ∞ fun x => a k (t, x) := contDiff_slice_closed (h.contDiffOn_a hX k) ht
  set D : Plane → ℂ := fun x => covSD a φ k (t, x) - covSD b χ k (t, x) with hD
  set P : Plane → ℂ := fun x => Complex.I * (a k (t, x) : ℂ) * (φ (t, x) - χ (t, x)) with hP
  set Q : Plane → ℂ := fun x => Complex.I * ((a k (t, x) - b k (t, x) : ℝ) : ℂ) * χ (t, x)
    with hQ
  have e1 : iterD e [k] (fun x => φ (t, x) - χ (t, x)) = D + P + Q := by
    funext x
    have d1 : iterD e [k] (fun x => φ (t, x) - χ (t, x)) x =
        sderiv k φ (t, x) - sderiv k χ (t, x) := by
      rw [iterD_cons]
      change fderiv ℝ (fun x => φ (t, x) - χ (t, x)) x (e k) = _
      rw [fderiv_fun_sub (cφ.differentiable (by simp) x) (cχ.differentiable (by simp) x)]
      rfl
    rw [d1]
    simp only [Pi.add_apply, hD, hP, hQ, covSD]
    push_cast
    ring
  have hPc : Continuous P :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ca.continuous)).mul hu.1.continuous
  have hQc : Continuous Q :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hw.1.continuous)).mul cχ.continuous
  have hPle : eLpNorm P 2 volume ≤ Ba * eLpNorm (fun x => φ (t, x) - χ (t, x)) 2 volume := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (Ba : ℝ))
      (g := fun x => φ (t, x) - χ (t, x)) hPc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) 2).trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
    rw [hP]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (h.bda t ht k x) (norm_nonneg _)
  have hQle : eLpNorm Q 2 volume ≤ Bφ * eLpNorm (fun x => a k (t, x) - b k (t, x)) 2 volume := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (Bφ : ℝ))
      (g := fun x => a k (t, x) - b k (t, x)) hQc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) 2).trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
    rw [hQ]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h'.bdφ t ht x) (norm_nonneg _)
  rw [e1]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add
    ((eLpNorm_add_le one_le_two).trans (add_le_add le_rfl hPle)) hQle)

/-- The affine distance is controlled by the covariant distance. -/
theorem affDist_le_sDist (h : Bounded T X₀ a φ K Ba Bφ) (h' : Bounded T X₀ b χ K Ba Bφ)
    (hT : 0 < T) (hX : IsBackground X₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    affDist a b φ χ t ≤ (1 + 2 * Ba + 2 * Bφ : ℝ≥0) * sDist a b φ χ t := by
  set W : ℝ≥0∞ := ∑ k, eLpNorm (fun x => a k (t, x) - b k (t, x)) 2 volume with hW
  set U : ℝ≥0∞ := eLpNorm (fun x => φ (t, x) - χ (t, x)) 2 volume with hU
  set D : ℝ≥0∞ := ∑ j, eLpNorm (fun x => covSD a φ j (t, x) - covSD b χ j (t, x)) 2 volume
    with hD
  have h1 : hNorm 1 (fun x => sl φ t x - sl χ t x) ≤ U + (D + 2 * Ba * U + Bφ * W) := by
    have e1 : hNorm 1 (fun x => sl φ t x - sl χ t x) = U +
        ∑ j, eLpNorm (iterD e [j] fun x => φ (t, x) - χ (t, x)) 2 volume := by
      rw [hNorm, Finset.sum_range_succ, Finset.sum_range_one, AffineBounds.gradNorm_zero_eq]
      congr 1
    rw [e1]
    refine add_le_add le_rfl ?_
    refine (Finset.sum_le_sum fun j _ => eLpNorm_sderiv_sub_le h h' hT hX ht j).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum, ← hD, ← hU, ← hW, nsmul_eq_mul, Nat.cast_ofNat,
      mul_assoc]
  have e2 : affDist a b φ χ t = W + hNorm 1 (fun x => sl φ t x - sl χ t x) := rfl
  have e3 : sDist a b φ χ t = W + U + D := rfl
  rw [e2, e3]
  refine (add_le_add le_rfl h1).trans ?_
  have key : W + (U + (D + 2 * Ba * U + Bφ * W)) = (W + U + D) + (2 * Ba * U + Bφ * W) := by
    ring
  have h2 : 2 * (Ba : ℝ≥0∞) * U + Bφ * W ≤ (2 * Ba + 2 * Bφ) * (W + U + D) := by
    rw [add_mul]
    refine (add_le_add (mul_le_mul' le_rfl (le_add_self.trans le_self_add))
      (mul_le_mul' (le_mul_of_one_le_left zero_le one_le_two)
        (le_self_add.trans le_self_add))).trans le_rfl
  rw [key]
  refine (add_le_add le_rfl h2).trans_eq ?_
  push_cast
  ring

/-- A uniform bound for the covariant distance. -/
theorem sDist_le (h : Bounded T X₀ a φ K Ba Bφ) (h' : Bounded T X₀ b χ K Ba Bφ)
    (hT : 0 < T) (hX : IsBackground X₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sDist a b φ χ t ≤ (2 * (2 * K) + 2 * K + 2 * (2 * K + Ba * (2 * K) + Bφ * (2 * K)) :
      ℝ≥0) := by
  have cX := hX.smooth_φ
  have hW : ∀ k, eLpNorm (fun x => a k (t, x) - b k (t, x)) 2 volume ≤ 2 * K := by
    intro k
    have e1 : (fun x => a k (t, x) - b k (t, x)) =
        (fun x => a k (t, x) - X₀.a k x) - fun x => b k (t, x) - X₀.a k x := by
      funext x
      simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
    rw [e1, two_mul]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · exact (AffineBounds.gradNorm_zero_eq 2 _).ge.trans (h.gradNorm_w ht (by omega) k)
    · exact (AffineBounds.gradNorm_zero_eq 2 _).ge.trans (h'.gradNorm_w ht (by omega) k)
  have hU : eLpNorm (fun x => φ (t, x) - χ (t, x)) 2 volume ≤ 2 * K := by
    have e1 : (fun x => φ (t, x) - χ (t, x)) =
        (fun x => φ (t, x) - X₀.φ x) - fun x => χ (t, x) - X₀.φ x := by
      funext x
      simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
    rw [e1, two_mul]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · exact (AffineBounds.gradNorm_zero_eq 2 _).ge.trans (h.gradNorm_u ht (by omega))
    · exact (AffineBounds.gradNorm_zero_eq 2 _).ge.trans (h'.gradNorm_u ht (by omega))
  have h1 : ∀ (c : Pot) (ψ : HPlane → ℂ), Bounded T X₀ c ψ K Ba Bφ → ∀ k : Fin 2,
      eLpNorm (iterD e [k] fun x => ψ (t, x) - X₀.φ x) 2 volume ≤ K := fun c ψ hc k =>
    (le_gradNorm_of_length (L := [k]) (n := 1) rfl 2 _).trans (hc.gradNorm_u ht (by omega))
  have hD : ∀ k, eLpNorm (fun x => covSD a φ k (t, x) - covSD b χ k (t, x)) 2 volume ≤
      2 * K + Ba * (2 * K) + Bφ * (2 * K) := by
    intro k
    have cφ : ContDiff ℝ ∞ fun x => φ (t, x) := contDiff_slice_closed (h.contDiffOn_φ hX) ht
    have cχ : ContDiff ℝ ∞ fun x => χ (t, x) := contDiff_slice_closed (h'.contDiffOn_φ hX) ht
    have ca : ContDiff ℝ ∞ fun x => a k (t, x) := contDiff_slice_closed (h.contDiffOn_a hX k) ht
    have hu := h.hinf_u h' hT ht
    have hw := h.hinf_w h' hT ht k
    set D0 : Plane → ℂ := iterD e [k] (fun x => φ (t, x) - χ (t, x)) with hD0
    set P : Plane → ℂ := fun x => -(Complex.I * (a k (t, x) : ℂ) * (φ (t, x) - χ (t, x))) with hP
    set Q : Plane → ℂ := fun x => -(Complex.I * ((a k (t, x) - b k (t, x) : ℝ) : ℂ) * χ (t, x))
      with hQ
    have e1 : (fun x => covSD a φ k (t, x) - covSD b χ k (t, x)) = D0 + P + Q := by
      funext x
      have d1 : D0 x = sderiv k φ (t, x) - sderiv k χ (t, x) := by
        rw [hD0, iterD_cons]
        change fderiv ℝ (fun x => φ (t, x) - χ (t, x)) x (e k) = _
        rw [fderiv_fun_sub (cφ.differentiable (by simp) x) (cχ.differentiable (by simp) x)]
        rfl
      simp only [Pi.add_apply, d1, hP, hQ, covSD]
      push_cast
      ring
    have hD0le : eLpNorm D0 2 volume ≤ 2 * K := by
      have e2 : (fun x => φ (t, x) - χ (t, x)) =
          fun x => (φ (t, x) - X₀.φ x) - (χ (t, x) - X₀.φ x) := by
        funext x
        rw [sub_sub_sub_cancel_right]
      rw [hD0, e2, iterD_fun_sub (cφ.sub cX) (cχ.sub cX), two_mul]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add (h1 a φ h k) (h1 b χ h' k))
    have hPc : Continuous P :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp ca.continuous)).mul
        hu.1.continuous).neg
    have hQc : Continuous Q :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp hw.1.continuous)).mul
        cχ.continuous).neg
    have hPle : eLpNorm P 2 volume ≤ Ba * (2 * K) := by
      refine le_trans ?_ (mul_le_mul' le_rfl hU)
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (Ba : ℝ))
        (g := fun x => φ (t, x) - χ (t, x)) hPc.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_) 2).trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
      rw [hP]
      simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (h.bda t ht k x) (norm_nonneg _)
    have hQle : eLpNorm Q 2 volume ≤ Bφ * (2 * K) := by
      refine le_trans ?_ (mul_le_mul' le_rfl (hW k))
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (Bφ : ℝ))
        (g := fun x => a k (t, x) - b k (t, x)) hQc.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_) 2).trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
      rw [hQ]
      simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h'.bdφ t ht x) (norm_nonneg _)
    rw [e1]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add
      ((eLpNorm_add_le one_le_two).trans (add_le_add hD0le hPle)) hQle)
  unfold sDist
  refine (add_le_add (add_le_add (Finset.sum_le_sum fun k _ => hW k) hU)
    (Finset.sum_le_sum fun k _ => hD k)).trans_eq ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

/-- The `H^{n+1}` norm in terms of the `H^n` norm and the top derivative. -/
theorem hNorm_one_add_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    hNorm 1 (fun x => f x + g x) ≤ hNorm 1 f + hNorm 1 g := by
  unfold hNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => AffineBounds.gradNorm_add_le hf hg n one_le_two

/-- A bound of the affine distance for `0 < t < T` holds also at `t = 0, T`. -/
theorem affDist_le_of_Ioo (h : Bounded T X₀ a φ K Ba Bφ) (h' : Bounded T X₀ b χ K Ba Bφ)
    (hT : 0 < T) {ε : ℝ≥0∞} (hε : ∀ s ∈ Ioo 0 T, affDist a b φ χ s ≤ ε) {t : ℝ}
    (ht : t ∈ Icc 0 T) : affDist a b φ χ t ≤ ε := by
  set w : Fin 2 → HPlane → ℝ := fun k z => (a k z - X₀.a k z.2) - (b k z - X₀.a k z.2) with hw
  set u : HPlane → ℂ := fun z => (φ z - X₀.φ z.2) - (χ z - X₀.φ z.2) with hu
  have hwp : ∀ k, HinfPath T (w k) := fun k => (h.path.a k).sub (h'.path.a k)
  have hup : HinfPath T u := h.path.φ.sub h'.path.φ
  have heq : ∀ s, affDist a b φ χ s =
      ∑ k, eLpNorm (fun x => w k (s, x)) 2 volume + hNorm 1 (fun x => u (s, x)) := by
    intro s
    have e1 : ∀ k, (fun x => a.at s k x - b.at s k x) = fun x => w k (s, x) := fun k => by
      funext x
      simp only [hw, Pot.at, sub_sub_sub_cancel_right]
    have e2 : (fun x => sl φ s x - sl χ s x) = fun x => u (s, x) := by
      funext x
      simp only [hu, sl, sub_sub_sub_cancel_right]
    simp only [affDist, e1, e2]
  choose Mw hMw using fun k => (hwp k).lipschitz hT 0
  obtain ⟨Mu, hMu⟩ := hup.lipschitz hT 1
  set L : ℝ≥0 := ∑ k, Mw k + Mu with hL
  have hstep : ∀ s ∈ Ioo 0 T, affDist a b φ χ t ≤ ε + L * ENNReal.ofReal |t - s| := by
    intro s hs
    have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hW : ∀ k, eLpNorm (fun x => w k (t, x)) 2 volume ≤
        eLpNorm (fun x => w k (s, x)) 2 volume + Mw k * ENNReal.ofReal |t - s| := by
      intro k
      have e1 : (fun x => w k (t, x)) =
          (fun x => w k (s, x)) + fun x => w k (t, x) - w k (s, x) := by
        funext x
        simp only [Pi.add_apply, add_sub_cancel]
      rw [e1]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
      refine le_trans ?_ (hMw k s hs' t ht)
      rw [hNorm, Finset.sum_range_one, AffineBounds.gradNorm_zero_eq]
    have hU : hNorm 1 (fun x => u (t, x)) ≤
        hNorm 1 (fun x => u (s, x)) + Mu * ENNReal.ofReal |t - s| := by
      have c1 := (hup.slice hT s hs').1
      have c2 := (hup.slice hT t ht).1
      have e1 : (fun x => u (t, x)) = fun x => u (s, x) + (u (t, x) - u (s, x)) := by
        funext x
        rw [add_sub_cancel]
      conv_lhs => rw [e1]
      exact (hNorm_one_add_le c1 (c2.sub c1)).trans (add_le_add le_rfl (hMu s hs' t ht))
    have h1 := hε s hs
    rw [heq] at h1 ⊢
    refine (add_le_add (Finset.sum_le_sum fun k _ => hW k) hU).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_add_add_comm, ← add_mul]
    refine add_le_add h1 (mul_le_mul' ?_ le_rfl)
    rw [hL, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
  have hne : (𝓝[Ioo 0 T] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
    exact ht
  have htend : Tendsto (fun s => ε + L * ENNReal.ofReal |t - s|) (𝓝[Ioo 0 T] t) (𝓝 ε) := by
    have h1 : Tendsto (fun s => ENNReal.ofReal |t - s|) (𝓝[Ioo 0 T] t) (𝓝 0) := by
      have h2 : Continuous fun s => ENNReal.ofReal |t - s| :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h3 := h2.tendsto t
      rw [sub_self, abs_zero, ENNReal.ofReal_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h4
    have h5 := h4.const_add ε
    rwa [add_zero] at h5
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hstep)

end Pair

/-- Bounds of order `3` and energy bounds give the data of `Bounded` for all iterates. -/
theorem exists_bounded (hT : 0 < T) (hX : IsBackground X₀) {E : ℝ} {a : ℕ → Pot}
    {φ : ℕ → HPlane → ℂ} (hp : ∀ n, IsAffinePath T X₀ (a n) (φ n))
    (hen : ∀ n, ∀ t ∈ Icc 0 T, magEnergy 3 ((a n).at t) (sl (φ n) t) ≤ ENNReal.ofReal (2 * E))
    {K : ℝ≥0} (hK : ∀ n, ∀ t ∈ Icc 0 T, ∑ k, hNorm 3 (fun x => (a n).at t k x - X₀.a k x) +
      hNorm 3 (fun x => sl (φ n) t x - X₀.φ x) ≤ K) :
    ∃ Ba Bφ : ℝ≥0, ∀ n, Bounded T X₀ (a n) (φ n) K Ba Bφ := by
  obtain ⟨Cs, hCs⟩ := magEnergy_sup
  obtain ⟨Ca, hCa⟩ := norm_le_hNorm_two
  have hbg : ∀ k, ∃ B : ℝ≥0, ∀ x, ‖X₀.a k x‖ₑ ≤ B := by
    intro k
    have h1 := hX.bounded.1 0 k
    rw [AffineBounds.gradNorm_zero_eq] at h1
    refine ⟨(eLpNorm (X₀.a k) ⊤ volume).toNNReal, fun x => ?_⟩
    have h2 : eLpNorm (X₀.a k) ⊤ volume ≤
        ENNReal.ofReal (eLpNorm (X₀.a k) ⊤ volume).toReal := (ENNReal.ofReal_toReal h1.ne).ge
    have h3 := Contraction.norm_le_of_top (hX.smooth_a k).continuous ENNReal.toReal_nonneg h2 x
    rw [ENNReal.coe_toNNReal h1.ne, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h3).trans (ENNReal.ofReal_toReal h1.ne).le
  choose B hB using hbg
  refine ⟨∑ k, B k + Ca * K, Cs (2 * E), fun n => ⟨hp n, hK n, fun t ht k x => ?_,
    fun t ht x => ?_⟩⟩
  · have hv : Hinf fun x => a n k (t, x) - X₀.a k x := ((hp n).a k).slice hT t ht
    have h1 := hCa _ hv.1 (hNorm_lt_top hv 2) x
    have h2 : hNorm 2 (fun x => a n k (t, x) - X₀.a k x) ≤ K :=
      (hNorm_mono (by omega) _).trans (le_trans (le_trans (Finset.single_le_sum
        (f := fun k => hNorm 3 (fun x => (a n).at t k x - X₀.a k x)) (fun _ _ => zero_le)
        (Finset.mem_univ k)) le_self_add) (hK n t ht))
    have h3 : ‖a n k (t, x)‖ₑ ≤ ((∑ k, B k + Ca * K : ℝ≥0) : ℝ≥0∞) := by
      have e1 : a n k (t, x) = X₀.a k x + (a n k (t, x) - X₀.a k x) := by ring
      rw [e1, ENNReal.coe_add, ENNReal.coe_mul]
      refine (eNorm_add_le _ _).trans (add_le_add ((hB k x).trans ?_)
        (h1.trans (mul_le_mul' le_rfl h2)))
      exact ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := B) (fun _ _ => zero_le)
        (Finset.mem_univ k))
    rwa [eNorm_eq_nnNorm, ENNReal.coe_le_coe] at h3
  · have c1 : ContDiff ℝ ∞ (sl (φ n) t) := by
      change ContDiff ℝ ∞ fun x => φ n (t, x)
      have h1 : ContDiff ℝ ∞ fun x => (φ n (t, x) - X₀.φ x) + X₀.φ x :=
        ((hp n).φ.slice hT t ht).1.add hX.smooth_φ
      simpa only [sub_add_cancel] using h1
    have c2 : ∀ k, ContDiff ℝ ∞ ((a n).at t k) := by
      intro k
      change ContDiff ℝ ∞ fun x => a n k (t, x)
      have h1 : ContDiff ℝ ∞ fun x => (a n k (t, x) - X₀.a k x) + X₀.a k x :=
        (((hp n).a k).slice hT t ht).1.add (hX.smooth_a k)
      simpa only [sub_add_cancel] using h1
    have h1 := (hCs (2 * E) _ _ c2 c1 (hen n t ht)).1
    exact Contraction.norm_le_of_top c1.continuous (NNReal.coe_nonneg _)
      (h1.trans_eq ENNReal.ofReal_coe_nnreal.symm) x

/-- The Cauchy property of the iterates, on a short time interval. -/
theorem cauchy_affDist (hT : 0 < T) (hX : IsBackground X₀) {adf acf : ℕ → Pot}
    {φ : ℕ → HPlane → ℂ} {K Ba Bφ : ℝ≥0}
    (hb : ∀ n, Bounded T X₀ (hat (adf n) (acf n)) (φ n) K Ba Bφ)
    (hV : ∀ n, SolvesPrev T (hat (adf (n + 1)) (acf (n + 1))) (φ (n + 1)))
    (hcontr : ∀ n m, ∀ D : ℝ≥0∞,
      (∀ t ∈ Ioo 0 T, eLpNorm (fun x => sl (φ (n + 1)) t x - sl (φ (m + 1)) t x) 2 volume +
        ∑ j, eLpNorm (fun x : Plane =>
          covD (spConn (hat (adf (n + 1)) (acf (n + 1)))) (ex j) (φ (n + 1)) (t, x) -
          covD (spConn (hat (adf (m + 1)) (acf (m + 1)))) (ex j) (φ (m + 1)) (t, x)) 2 volume
            ≤ D) →
      SolvesPrev T (hat (adf (n + 1)) (acf (n + 1))) (φ (n + 1)) →
      SolvesPrev T (hat (adf (m + 1)) (acf (m + 1))) (φ (m + 1)) →
      ∀ t ∈ Ioo 0 T, covDist (hat (adf (n + 2)) (acf (n + 2))) (hat (adf (m + 2)) (acf (m + 2)))
        (φ (n + 2)) (φ (m + 2)) t ≤ D / 2)
    (ε : ℝ≥0) (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Icc 0 T,
      affDist (hat (adf n) (acf n)) (hat (adf m) (acf m)) (φ n) (φ m) t ≤ ε := by
  set B0 : ℝ≥0 := 2 * (2 * K) + 2 * K + 2 * (2 * K + Ba * (2 * K) + Bφ * (2 * K)) with hB0
  have hsm : ∀ n, ContDiffOn ℝ ∞ (φ n) (Icc 0 T ×ˢ univ) := fun n => (hb n).contDiffOn_φ hX
  have hind : ∀ k n m, k + 1 ≤ n → k + 1 ≤ m → ∀ t ∈ Ioo 0 T,
      sDist (hat (adf n) (acf n)) (hat (adf m) (acf m)) (φ n) (φ m) t ≤
        (B0 : ℝ≥0∞) * 2⁻¹ ^ k := by
    intro k
    induction k with
    | zero =>
      intro n m _ _ t ht
      rw [pow_zero, mul_one]
      exact sDist_le (hb n) (hb m) hT hX (Ioo_subset_Icc_self ht)
    | succ k ih =>
      intro n m hn hm t ht
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have hD : ∀ s ∈ Ioo 0 T,
          eLpNorm (fun x => sl (φ (n' + 1)) s x - sl (φ (m' + 1)) s x) 2 volume +
          ∑ j, eLpNorm (fun x : Plane =>
            covD (spConn (hat (adf (n' + 1)) (acf (n' + 1)))) (ex j) (φ (n' + 1)) (s, x) -
            covD (spConn (hat (adf (m' + 1)) (acf (m' + 1)))) (ex j) (φ (m' + 1)) (s, x)) 2
              volume ≤ (B0 : ℝ≥0∞) * 2⁻¹ ^ k := by
        intro s hs
        refine le_trans ?_ (ih (n' + 1) (m' + 1) (by omega) (by omega) s hs)
        rw [← covDist_eq_sDist (hsm _) (hsm _) hs, covDist, add_assoc]
        exact le_add_self
      have h := hcontr n' m' _ hD (hV n') (hV m') t ht
      rw [covDist_eq_sDist (hsm _) (hsm _) ht] at h
      refine h.trans_eq ?_
      rw [pow_succ, ← mul_assoc, div_eq_mul_inv]
  set Q : ℝ≥0 := 1 + 2 * Ba + 2 * Bφ with hQ
  have hlim : Tendsto (fun k => (Q : ℝ≥0∞) * ((B0 : ℝ≥0∞) * 2⁻¹ ^ k)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 2⁻¹) (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
    have h2 := ENNReal.Tendsto.const_mul (a := (B0 : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := (Q : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h3
  have hε' : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.2 hε
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε')).exists
  refine ⟨k + 1, fun n hn m hm t ht => ?_⟩
  refine affDist_le_of_Ioo (hb n) (hb m) hT (fun s hs => ?_) ht
  refine (affDist_le_sDist (hb n) (hb m) hT hX (Ioo_subset_Icc_self hs)).trans ?_
  exact (mul_le_mul' le_rfl (hind k n m hn hm s hs)).trans hk.le

end Iterates

end Magnetic
