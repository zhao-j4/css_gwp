module

public import css_gwp.Difference.Defs
public import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Picard.Path.Slices
import css_gwp.Gauge.GaugeTransform.Regular
import css_gwp.Gauge.Differences.L4
import css_gwp.Gauge.Bounds.Common
import css_gwp.Energy.Envelope
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.IterD

/-!
# Section 10: the two forms of the weak distance

* `distPathE0_sq_le`: the square of the sum of the norms (`distPathE0`) is bounded by the sum of the
  squares of the norms (`sqDistE0`).
* `exists_sqDistE0_le`: for two smooth solutions the weak distance is bounded on `[0, T]`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {lam T S : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}

/-- `(∑ f)² ≤ #s ∑ f²`. -/
private lemma dist_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s f (p := 2) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  simpa only [ENNReal.rpow_two] using h

/-- The jets of the slices are slices of `boxDs`, also at the end points. -/
lemma iterCovD_slice_eq_of_mem_Icc (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℂ}
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (J : List (Fin 2)) :
    iterCovD (A.slice t s) e J (dslice f t s) = fun x => boxDs T S A J f (s, (t, x)) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change covD (A.slice t s) (e j) (iterCovD (A.slice t s) e J (dslice f t s)) x = _
    rw [ih, covD_apply, fderiv_slice_box (contDiffOn_boxDs hT hS hA hf J) hs ht]
    rfl

/-- One word of a jet is bounded by the jet norm of its length. -/
private lemma dist_le_jetNorm (U : List (Fin 2) → Plane → ℂ) (p : ℝ≥0∞) (L : List (Fin 2))
    {n : ℕ} (hn : L.length = n) : eLpNorm (U L) p volume ≤ jetNorm U n p := by
  subst hn
  have := Finset.single_le_sum (f := fun J : Fin L.length → Fin 2 =>
    eLpNorm (U (List.ofFn J)) p volume) (fun _ _ => zero_le) (Finset.mem_univ L.get)
  simpa [jetNorm, List.ofFn_get] using this

/-- The `L²_{ds/s}` norm of a weighted finite sum. -/
private lemma dist_scaleNorm_sq_le {κ : Type*} [Fintype κ] (S : ℝ) (m : ℕ) (f : κ → ℝ → ℝ≥0∞)
    (hf : ∀ J, AEMeasurable (f J) (volume.restrict (Ioo 0 S))) :
    scaleNorm (Ioo 0 S) 2
        (fun s => ENNReal.ofReal (s ^ (0 + ((m + 1 : ℕ) : ℝ) / 2)) * ∑ J, f J s) ^ 2 ≤
      Fintype.card κ * ∑ J, ∫⁻ s in Ioo 0 S,
        ENNReal.ofReal (s ^ ((m : ℝ) + 1)) * f J s ^ 2 * ENNReal.ofReal s⁻¹ := by
  set g : ℝ → ℝ≥0∞ :=
    fun s => ENNReal.ofReal (s ^ (0 + ((m + 1 : ℕ) : ℝ) / 2)) * ∑ J, f J s with hg
  have hw : ∀ β : ℝ, AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ β))
      (volume.restrict (Ioo 0 S)) := fun β =>
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ β)).aemeasurable
  have hgm : AEMeasurable g (volume.restrict (Ioo 0 S)) :=
    (hw _).mul (Finset.aemeasurable_fun_sum _ fun J _ => hf J)
  have hgm' : AEStronglyMeasurable g (heatMeasure (Ioo 0 S)) :=
    (hgm.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
  have h2 : scaleNorm (Ioo 0 S) 2 g ^ 2 =
      ∫⁻ s in Ioo 0 S, ENNReal.ofReal s⁻¹ * g s ^ 2 := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := heatMeasure (Ioo 0 S)) (f := g)
      (p := 2) two_ne_zero hgm'
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, eNorm_eq_self] at h1
    rw [scaleNorm, h1, heatMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  have hm : ∀ J, AEMeasurable (fun s => ENNReal.ofReal (s ^ ((m : ℝ) + 1)) * f J s ^ 2 *
      ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) := fun J =>
    ((hw _).mul ((hf J).pow_const 2)).mul
      (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable
  rw [h2, ← lintegral_finsetSum' _ fun J _ => hm J,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  have hpow : ENNReal.ofReal (s ^ (0 + ((m + 1 : ℕ) : ℝ) / 2)) ^ 2 =
      ENNReal.ofReal (s ^ ((m : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs.1.le _), ← Real.rpow_mul_natCast hs.1.le]
    congr 2
    push_cast
    ring
  calc ENNReal.ofReal s⁻¹ * g s ^ 2
      = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal (s ^ ((m : ℝ) + 1)) * (∑ J, f J s) ^ 2) := by
        rw [hg]
        dsimp only
        rw [mul_pow, hpow]
    _ ≤ ENNReal.ofReal s⁻¹ * (ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
          (Fintype.card κ * ∑ J, f J s ^ 2)) := by
        gcongr
        exact dist_sq_sum Finset.univ fun J => f J s
    _ = Fintype.card κ * ∑ J, ENNReal.ofReal (s ^ ((m : ℝ) + 1)) * f J s ^ 2 *
          ENNReal.ofReal s⁻¹ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

/-- The number of words of length `m + 1 ≤ n` is at most `2ⁿ`. -/
private lemma dist_card_le {m n : ℕ} (h : m < n) :
    (Fintype.card (Fin (m + 1) → Fin 2) : ℝ≥0∞) ≤ 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast Nat.pow_le_pow_right two_pos h

/-- A sum over `m < n` of squares of sums over words. -/
private lemma dist_sq_range (n : ℕ) (a b : ℕ → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ m < n, a m ^ 2 ≤ c * b m) :
    (∑ m ∈ Finset.range n, a m) ^ 2 ≤ n * c * ∑ m ∈ Finset.range n, b m := by
  refine (dist_sq_sum _ a).trans ?_
  rw [Finset.card_range, mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm => h m (Finset.mem_range.1 hm)

private lemma dist_measurable (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') {t : ℝ} (ht : t ∈ Icc 0 T) (J : List (Fin 2)) :
    AEMeasurable (fun s => eLpNorm (sl (covDiff A A' φ φ' s J) t) 2 volume)
      (volume.restrict (Ioo 0 S)) := by
  set F : HPlane → ℂ := fun z =>
    boxDs T S A J φ (z.1, (t, z.2)) - boxDs T S A' J φ' (z.1, (t, z.2)) with hF
  have hmaps : MapsTo (fun z : HPlane => ((z.1, (t, z.2)) : DSpace)) (slab S) (dboxClosed T S) :=
    fun z hz => ⟨Ioo_subset_Icc_self hz.1, ht, mem_univ _⟩
  have hFc : ContinuousOn F (slab S) :=
    ((contDiffOn_boxDs hT hS h.smooth_A h.smooth_φ J).continuousOn.comp (by fun_prop) hmaps).sub
      ((contDiffOn_boxDs hT hS h'.smooth_A h'.smooth_φ J).continuousOn.comp (by fun_prop) hmaps)
  refine (aemeasurable_sliceNorm hFc 2).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  have hs' := Ioo_subset_Icc_self hs
  refine congrArg (fun g => eLpNorm g 2 volume) (funext fun x => ?_)
  have h1 := congrFun (iterCovD_slice_eq_of_mem_Icc hT hS h.smooth_A h.smooth_φ hs' ht J) x
  have h2 := congrFun (iterCovD_slice_eq_of_mem_Icc hT hS h'.smooth_A h'.smooth_φ hs' ht J) x
  exact (congrArg₂ (· - ·) h1 h2).symm

/-- The sum of the norms and the square root of the sum of the squares are equivalent. -/
theorem distPathE0_sq_le (N M : ℕ) : ∃ C : ℝ≥0, ∀ (lam T S : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ)
    (X X' : ℝ → ℝ → FEConfig) (t : ℝ), 0 < T → 0 < S → IsSmoothDP lam T S A φ X →
    IsSmoothDP lam T S A' φ' X' → t ∈ Icc 0 T →
    distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t) ^ 2 ≤
      C * sqDistE0 N M S X X' A A' φ φ' t := by
  set K : ℕ := (N + 2) * 2 ^ (N + 2) + (M + 1) * 2 ^ (M + 2) + 2 with hK
  refine ⟨36 * K, fun lam T S A A' φ φ' X X' t hT hS h h' ht => ?_⟩
  set Q := sqDistE0 N M S X X' A A' φ φ' t with hQ
  have c1 : ((N + 2 : ℕ) : ℝ≥0∞) * 2 ^ (N + 2) ≤ K := by
    exact_mod_cast (show (N + 2) * 2 ^ (N + 2) ≤ K by omega)
  have c3 : ((M + 1 : ℕ) : ℝ≥0∞) * 2 ^ (M + 1) ≤ K := by
    have : (M + 1) * 2 ^ (M + 1) ≤ (M + 1) * 2 ^ (M + 2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
    exact_mod_cast (show (M + 1) * 2 ^ (M + 1) ≤ K by omega)
  have c4 : (2 : ℝ≥0∞) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  have c5 : ((M + 1 : ℕ) : ℝ≥0∞) * (2 * 2 ^ (M + 1)) ≤ K := by
    have : (M + 1) * (2 * 2 ^ (M + 1)) = (M + 1) * 2 ^ (M + 2) := by
      rw [show M + 2 = M + 1 + 1 by omega, pow_succ 2 (M + 1), mul_comm (2 : ℕ)]
    exact_mod_cast (show (M + 1) * (2 * 2 ^ (M + 1)) ≤ K by omega)
  have c0 : (1 : ℝ≥0∞) ≤ K := one_le_two.trans c4
  have le_of : ∀ {c x y : ℝ≥0∞}, c ≤ K → y ≤ Q → x ≤ c * y → x ≤ K * Q :=
    fun hc hy hx => hx.trans (mul_le_mul' hc hy)
  set a1 := ∑ m ∈ Finset.range (N + 2), scaleNorm (Ioo 0 S) 2
    (pathNormDiff (A.slice t) (A'.slice t) 0 (m + 1) 2 (dslice φ t) (dslice φ' t)) with ha1
  set a2 := eLpNorm (fun x => (X t 0).G x - (X' t 0).G x) 2 volume with ha2
  set a3 := ∑ m ∈ Finset.range (M + 1), planeNormDiff (A.slice t S) (A'.slice t S) (m + 1) 2
    (dslice φ t S) (dslice φ' t S) with ha3
  set a4 := ∑ k, eLpNorm (fun x => A.slice t S x (e k) - A'.slice t S x (e k)) 4 volume with ha4
  set a5 := ∑ m ∈ Finset.range (M + 1), ∑ k, gradNorm (m + 1) 2
    fun x => A.slice t S x (e k) - A'.slice t S x (e k) with ha5
  set a6 := eLpNorm (fun x => dslice φ t S x - dslice φ' t S x) ⊤ volume with ha6
  have q1 : highDiff N S A A' φ φ' t ≤ Q := by
    rw [hQ, sqDistE0]
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  have q2 : a2 ^ 2 ≤ Q := by
    rw [hQ, sqDistE0]
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  have q3 : lowDiff M S A A' φ φ' t ≤ Q := by
    rw [hQ, sqDistE0]
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have q4 : (∑ k, eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume ^ 2) ≤ Q := by
    rw [hQ, sqDistE0]
    exact le_add_self.trans (le_self_add.trans le_self_add)
  have q5 : (∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2,
      eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume ^ 2)
      ≤ Q := by
    rw [hQ, sqDistE0]
    exact le_add_self.trans le_self_add
  have q6 : a6 ^ 2 ≤ Q := by
    rw [hQ, sqDistE0]
    exact le_add_self
  have b1 : a1 ^ 2 ≤ K * Q := by
    refine le_of c1 q1 ?_
    refine dist_sq_range _ _ _ _ fun m hm => ?_
    refine (dist_scaleNorm_sq_le S m
      (fun J s => eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume)
      fun J => dist_measurable hT hS h h' ht _).trans ?_
    exact mul_le_mul' (dist_card_le hm) le_rfl
  have b2 : a2 ^ 2 ≤ K * Q := le_of c0 q2 (one_mul _).symm.le
  have b3 : a3 ^ 2 ≤ K * Q := by
    refine le_of c3 q3 ?_
    refine dist_sq_range _ _ _ _ fun m hm => ?_
    refine (dist_sq_sum _ _).trans (mul_le_mul' (dist_card_le hm) le_rfl)
  have b4 : a4 ^ 2 ≤ K * Q := by
    refine le_of c4 q4 ?_
    exact dist_sq_sum _ _
  have b5 : a5 ^ 2 ≤ K * Q := by
    refine le_of c5 q5 ?_
    refine dist_sq_range _ _ _ _ fun m hm => ?_
    refine (dist_sq_sum _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_assoc]
    change (2 : ℝ≥0∞) * _ ≤ 2 * _
    gcongr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact (dist_sq_sum _ _).trans (mul_le_mul' (dist_card_le hm) le_rfl)
  have b6 : a6 ^ 2 ≤ K * Q := le_of c0 q6 (one_mul _).symm.le
  have hD : distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
      (dslice φ' t) = ∑ i, ![a1, a2, a3, a4, a5, a6] i := by
    simp only [Fin.sum_univ_six, distPathE0, ha1, ha2, ha3, ha4, ha5, ha6]
    simp only [Matrix.cons_val, ← add_assoc]
  have hb : ∀ i, ![a1, a2, a3, a4, a5, a6] i ^ 2 ≤ K * Q := by
    intro i
    fin_cases i
    exacts [b1, b2, b3, b4, b5, b6]
  rw [hD]
  refine (dist_sq_sum _ _).trans ?_
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hb i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul,
    ENNReal.coe_natCast, show ((36 : ℝ≥0) : ℝ≥0∞) = 36 by norm_num,
    show (36 : ℝ≥0∞) = 6 * 6 by norm_num]
  push_cast
  ring

/-! ### Boundedness on `[0, T]` -/

/-- The derivative in `s` at fixed `t` and `x`, up to the boundary of the box. -/
private lemma dist_hasDerivWithinAt_s {f : DSpace → ℝ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r : ℝ => f (r, (t, x))) (dBox T S none f (s, (t, x))) (Icc 0 S) s := by
  have h1 := (hf.differentiableOn (by simp) (s, (t, x)) ⟨hs, ht, mem_univ x⟩).hasFDerivWithinAt
  have h2 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s ((t, x) : HPlane))
  have h3 : MapsTo (fun r : ℝ => ((r, (t, x)) : DSpace)) (Icc 0 S) (dboxClosed T S) :=
    fun r hr => ⟨hr, ht, mem_univ x⟩
  exact h1.comp_hasDerivWithinAt s h2.hasDerivWithinAt h3

/-- `∂_sA_k ∈ C^∞_{t,s} H^∞_x`: it is `∂_kA_s + ∂^lF_{lk}`. -/
private lemma dist_hinfBox_ds (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (k : Fin 2) : HinfBox T S (dBox T S none fun w => A w (dx k)) := by
  set a : Fin 2 → DSpace → ℝ := fun k w => A w (dx k) with ha
  have has : ∀ k, ContDiffOn ℝ ∞ (a k) (dboxClosed T S) := fun k =>
    h.smooth_A.clm_apply contDiffOn_const
  have hsc : ContDiffOn ℝ ∞ (fun w => A w ds) (dboxClosed T S) :=
    h.smooth_A.clm_apply contDiffOn_const
  have hAs : HinfBox T S fun w => A w ds :=
    hinfBox_of_eqOn_dbox hsc h.potential_s fun _ _ => rfl
  have hG : ∀ j k, HinfBox T S (dBox T S (some (some j)) (a k)) := fun j k =>
    hinfBox_of_eqOn_dbox (contDiffOn_dBox hT hS (has k) _) (h.potential_x j k)
      fun z hz => dBox_eq _ hz
  set H : DSpace → ℝ := fun z => dBox T S (some (some k)) (fun w => A w ds) z +
    ∑ l, (dBox T S (some (some l)) (dBox T S (some (some l)) (a k)) z -
      dBox T S (some (some l)) (dBox T S (some (some k)) (a l)) z) with hH
  have hHb : HinfBox T S H := by
    refine (hAs.dBox hT hS _).add ?_
    simp only [Fin.sum_univ_two]
    exact ((((hG 0 k).dBox hT hS _).sub ((hG k 0).dBox hT hS _))).add
      (((hG 1 k).dBox hT hS _).sub ((hG k 1).dBox hT hS _))
  have heq : EqOn (dBox T S none (a k)) H (dbox T S) := by
    intro z hz
    have hd : ∀ (v : DSpace) (u : ℝ) , u = u → True := fun _ _ _ => trivial
    have h1 := (h.heat z hz).gauge (some k)
    have hAd : ∀ w ∈ dbox T S, ∀ v : DSpace,
        fderiv ℝ (fun y => A y v) w = fderiv ℝ (fun y => A y v) w := fun _ _ _ => rfl
    have h2 : ∀ l : Fin 2, fderiv ℝ (curv A (dx l) (dtx (some k))) z (dx l) =
        dBox T S (some (some l)) (dBox T S (some (some l)) (a k)) z -
          dBox T S (some (some l)) (dBox T S (some (some k)) (a l)) z := by
      intro l
      have he : curv A (dx l) (dtx (some k)) =ᶠ[𝓝 z]
          fun w => dBox T S (some (some l)) (a k) w - dBox T S (some (some k)) (a l) w := by
        filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
        rw [dBox_eq _ hw, dBox_eq _ hw]
        rfl
      have hdf : ∀ (i : Option (Option (Fin 2))) (j : Fin 2), DifferentiableAt ℝ
          (dBox T S i (a j)) z := fun i j =>
        ((contDiffOn_dBox hT hS (has j) i).contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt
          (by simp)
      rw [he.fderiv_eq, fderiv_fun_sub (hdf _ _) (hdf _ _), dBox_eq _ hz, dBox_eq _ hz]
      rfl
    rw [Finset.sum_congr rfl fun l _ => h2 l] at h1
    rw [hH]
    dsimp only
    rw [← h1, dBox_eq _ hz, dBox_eq _ hz]
    change fderiv ℝ (a k) z ds = fderiv ℝ (fun w => A w ds) z (dx k) +
      (fderiv ℝ (a k) z ds - fderiv ℝ (fun w => A w ds) z (dx k))
    ring
  have hcl : EqOn (dBox T S none (a k)) H (dboxClosed T S) := by
    refine EqOn.of_subset_closure heq (contDiffOn_dBox hT hS (has k) _).continuousOn
      hHb.1.continuousOn (dbox_subset_closed T S) ?_
    unfold dboxClosed dbox slab
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]
  exact hHb.congr hcl

/-- The potentials at `s = 0` are bounded in `L⁴`, uniformly in `t`. -/
private lemma dist_L4_zero (h : IsSmoothDP lam T S A φ X) (k : Fin 2) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, eLpNorm ((X t 0).a k) 4 volume ≤ B := by
  have key : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T ∩ Icc 0 T,
      eLpNorm ((X t 0).a k) 4 volume ≤ B := by
    refine isCompact_Icc.induction_on (p := fun U => ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ t ∈ U ∩ Icc 0 T, eLpNorm ((X t 0).a k) 4 volume ≤ B) ?_ ?_ ?_ ?_
    · exact ⟨0, ENNReal.zero_ne_top, fun t ht => absurd ht.1 (notMem_empty t)⟩
    · rintro U V hUV ⟨B, hB, hb⟩
      exact ⟨B, hB, fun t ht => hb t ⟨hUV ht.1, ht.2⟩⟩
    · rintro U V ⟨B, hB, hb⟩ ⟨B', hB', hb'⟩
      refine ⟨B + B', ENNReal.add_ne_top.2 ⟨hB, hB'⟩, fun t ht => ?_⟩
      rcases ht.1 with hU | hV
      · exact (hb t ⟨hU, ht.2⟩).trans le_self_add
      · exact (hb' t ⟨hV, ht.2⟩).trans le_add_self
    · intro t ht
      have h1 : ∀ᶠ r in 𝓝[Icc 0 T] t, distE (X r 0) (X t 0) < 1 :=
        (h.continuous t ht).eventually (gt_mem_nhds zero_lt_one)
      refine ⟨_, h1, 1 + eLpNorm ((X t 0).a k) 4 volume, ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, ((X t 0).memLp_a k).eLpNorm_ne_top⟩, fun r hr => ?_⟩
      have h2 : eLpNorm (fun x => (X r 0).a k x - (X t 0).a k x) 4 volume ≤
          distE (X r 0) (X t 0) := by
        refine le_trans ?_ (le_self_add.trans' le_add_self)
        refine le_trans ?_ le_self_add
        exact Finset.single_le_sum (f := fun k => eLpNorm
          (fun x => (X r 0).a k x - (X t 0).a k x) 4 volume) (fun _ _ => zero_le)
          (Finset.mem_univ k)
      have h3 := eLpNorm_add_le
        (f := fun x => (X r 0).a k x - (X t 0).a k x) (g := (X t 0).a k) (μ := volume) (p := 4)
        (by norm_num)
      have h4 : ((fun x => (X r 0).a k x - (X t 0).a k x) + (X t 0).a k) = (X r 0).a k := by
        funext x
        simp
      rw [h4] at h3
      exact h3.trans (add_le_add (h2.trans hr.1.le) le_rfl)
  obtain ⟨B, hB, hb⟩ := key
  exact ⟨B, hB, fun t ht => hb t ⟨ht, ht⟩⟩

/-- All derivatives of positive order of `A_k(t, s)` are bounded in `L²`, uniformly on the closed
box. -/
private lemma dist_grad (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X) (k : Fin 2)
    (J : List (Fin 2)) (j : Fin 2) : ∃ B : ℝ≥0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e (J ++ [j]) fun x : Plane => A (s, (t, x)) (dx k)) 2 volume ≤ B := by
  have has : ContDiffOn ℝ ∞ (fun w => A w (dx k)) (dboxClosed T S) :=
    h.smooth_A.clm_apply contDiffOn_const
  have hG : HinfBox T S (dBox T S (some (some j)) fun w => A w (dx k)) :=
    hinfBox_of_eqOn_dbox (contDiffOn_dBox hT hS has _) (h.potential_x j k)
      fun z hz => dBox_eq _ hz
  obtain ⟨B, hB⟩ := (hG.slice hT hS).2 J
  refine ⟨B, fun s hs t ht => ?_⟩
  have h1 : (iterD e [j] fun x : Plane => A (s, (t, x)) (dx k)) =
      fun x => dBox T S (some (some j)) (fun w => A w (dx k)) (s, (t, x)) :=
    funext fun x => fderiv_slice_box has hs ht x j
  rw [iterD_append, h1]
  exact hB s hs t ht

/-- The potentials at `s = S` are bounded in `L⁴`, uniformly in `t`. -/
private lemma dist_L4 (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X) (k : Fin 2) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => A (S, (t, x)) (dx k)) 4 volume ≤ B := by
  set a : DSpace → ℝ := fun w => A w (dx k) with ha
  have has : ContDiffOn ℝ ∞ a (dboxClosed T S) := h.smooth_A.clm_apply contDiffOn_const
  obtain ⟨B0, hB0, hb0⟩ := dist_L4_zero h k
  have hH := dist_hinfBox_ds hT hS h k
  obtain ⟨MH, hMH⟩ := (hH.slice hT hS).2 []
  have h00 : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  have hSS : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  choose Md hMd using fun j => dist_grad hT hS h k [] j
  obtain ⟨C, hC⟩ := GaugeDiff.sobolev_four
  refine ⟨B0 + C * (MH * ENNReal.ofReal S + ∑ j, ((Md j : ℝ≥0∞) + Md j)),
    ENNReal.add_ne_top.2 ⟨hB0, ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.2
        fun j _ => ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩⟩)⟩,
    fun t ht => ?_⟩
  have hsm : ∀ s ∈ Icc 0 S, ContDiff ℝ ∞ fun x : Plane => a (s, (t, x)) := fun s hs =>
    contDiff_slice_box has hs ht
  set w : Plane → ℝ := fun x => a (S, (t, x)) - a (0, (t, x)) with hw
  have hwsm : ContDiff ℝ ∞ w := (hsm S hSS).sub (hsm 0 h00)
  have hw2 : eLpNorm w 2 volume ≤ MH * ENNReal.ofReal S := by
    have hmaps : MapsTo (fun z : HPlane => ((z.1, (t, z.2)) : DSpace)) (Icc 0 S ×ˢ univ)
        (dboxClosed T S) := fun z hz => ⟨hz.1, ht, mem_univ _⟩
    have hc : ContinuousOn (fun z : HPlane => dBox T S none a (z.1, (t, z.2)))
        (Icc 0 S ×ˢ univ) := hH.1.continuousOn.comp (by fun_prop) hmaps
    have := eLpNorm_two_le_of_le_lintegral (h := fun z : HPlane => dBox T S none a (z.1, (t, z.2)))
      (k := w) (a := 0) (b := S) (M := MH) hc hwsm.continuous.aestronglyMeasurable
      (fun x => ?_) (fun r hr => hMH r (Ioo_subset_Icc_self hr) t ht)
    · rwa [sub_zero] at this
    have hcx : ContinuousOn (fun r => dBox T S none a (r, (t, x))) (Icc 0 S) :=
      hc.comp (f := fun r : ℝ => ((r, x) : HPlane)) (by fun_prop) fun r hr => ⟨hr, mem_univ x⟩
    have hftc : ∫ r in (0 : ℝ)..S, dBox T S none a (r, (t, x)) = w x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun r => a (r, (t, x))) hS.le ?_ (fun r hr => ?_)
        (hcx.intervalIntegrable_of_Icc hS.le)
      · exact fun r hr => (dist_hasDerivWithinAt_s has hr ht x).continuousWithinAt
      · exact (dist_hasDerivWithinAt_s has (Ioo_subset_Icc_self hr) ht x).hasDerivAt
          (Icc_mem_nhds hr.1 hr.2)
    rw [← hftc, intervalIntegral.integral_of_le hS.le]
    exact eNorm_integral_le_lintegral_eNorm _
  have hdw : ∀ j : Fin 2, eLpNorm (fun x => fderiv ℝ w x (e j)) 2 volume ≤
      (Md j : ℝ≥0∞) + Md j := by
    intro j
    have hd : ∀ s ∈ Icc 0 S, Continuous fun x : Plane =>
        fderiv ℝ (fun y => a (s, (t, y))) x (e j) := fun s hs =>
      ((hsm s hs).continuous_fderiv (by simp)).clm_apply continuous_const
    have heq : (fun x => fderiv ℝ w x (e j)) =
        (fun x => fderiv ℝ (fun y => a (S, (t, y))) x (e j)) -
          fun x => fderiv ℝ (fun y => a (0, (t, y))) x (e j) := by
      funext x
      rw [hw, fderiv_fun_sub ((hsm S hSS).differentiable (by simp) x)
        ((hsm 0 h00).differentiable (by simp) x)]
      rfl
    rw [heq]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · exact hMd j S hSS t ht
    · exact hMd j 0 h00 t ht
  have hfin2 : MemLp w 2 volume := by
    unfold MemLp
    rw [inhmgELpNorm_eq_eLpNorm one_le_two]
    exact hw2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hfind : ∀ j : Fin 2, MemLp (fun x => fderiv ℝ w x (e j)) 2 volume := by
    intro j
    unfold MemLp
    rw [inhmgELpNorm_eq_eLpNorm one_le_two]
    exact (hdw j).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)
  have h4 := (hC w hwsm hfin2 hfind).2
  have h0 : (fun x => a (0, (t, x))) = (X t 0).a k := (h.slice_a t ht 0 h00 k).symm
  have hsplit : (fun x : Plane => A (S, (t, x)) (dx k)) = (fun x => a (0, (t, x))) + w := by
    funext x
    simp [hw, ha]
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
  · rw [h0]
    exact hb0 t ht
  · exact h4.trans (mul_le_mul' le_rfl (add_le_add hw2 (Finset.sum_le_sum fun j _ => hdw j)))

/-- The weak distance is bounded on `[0, T]`. -/
theorem exists_sqDistE0_le {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S) (N M : ℕ)
    {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') :
    ∃ C : ℝ≥0, ∀ t ∈ Icc 0 T, sqDistE0 N M S X X' A A' φ φ' t ≤ C := by
  obtain ⟨J1, hJ1, hb⟩ := h.exists_jetNorm_le (N + M + 3)
  obtain ⟨J2, hJ2, hb'⟩ := h'.exists_jetNorm_le (N + M + 3)
  set P := J1 + J2 with hP
  have hPt : P ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hJ1, hJ2⟩
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hSS : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  -- the covariant derivatives
  have jets : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ∀ J : List (Fin 2), J ≠ [] →
      J.length ≤ N + M + 3 → eLpNorm (sl (covDiff A A' φ φ' s J) t) 2 volume ≤ P := by
    intro t ht s hs J hJ hlen
    have hmem : J.length ∈ Finset.Icc 1 (N + M + 3) :=
      Finset.mem_Icc.2 ⟨List.length_pos_iff.2 hJ, hlen⟩
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · exact (dist_le_jetNorm (fun K => iterCovD (A.slice t s) e K (dslice φ t s)) 2 J rfl).trans
        ((hb t ht s hs).2 _ hmem)
    · exact (dist_le_jetNorm (fun K => iterCovD (A'.slice t s) e K (dslice φ' t s)) 2 J rfl).trans
        ((hb' t ht s hs).2 _ hmem)
  have hne : ∀ m (J : Fin (m + 1) → Fin 2), List.ofFn J ≠ [] := fun m J => by simp
  -- the high part
  set H : ℝ≥0∞ := ∑ m ∈ Finset.range (N + 2), ∑ _J : Fin (m + 1) → Fin 2,
    ENNReal.ofReal (S ^ m) * P ^ 2 * volume (Ioo (0 : ℝ) S) with hH
  have hHt : H ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun m _ => ENNReal.sum_ne_top.2 fun J _ => ?_
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hPt)) (by simp)
  have high : ∀ t ∈ Icc 0 T, highDiff N S A A' φ φ' t ≤ H := by
    intro t ht
    refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun J _ => ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    have h1 := jets t ht s (Ioo_subset_Icc_self hs) _ (hne m J)
      (by have := Finset.mem_range.1 hm; rw [List.length_ofFn]; omega)
    have h2 : ENNReal.ofReal (s ^ ((m : ℝ) + 1)) * ENNReal.ofReal s⁻¹ ≤
        ENNReal.ofReal (S ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Nat.cast_add_one, Real.rpow_natCast, pow_succ, mul_assoc,
        mul_inv_cancel₀ hs.1.ne', mul_one]
      exact pow_le_pow_left₀ hs.1.le hs.2.le m
    rw [mul_right_comm]
    exact mul_le_mul' h2 (pow_le_pow_left' h1 2)
  -- the low part
  set L : ℝ≥0∞ := ∑ m ∈ Finset.range (M + 1), ∑ _J : Fin (m + 1) → Fin 2, P ^ 2 with hL
  have hLt : L ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => ENNReal.sum_ne_top.2 fun J _ =>
    ENNReal.pow_ne_top hPt
  have low : ∀ t ∈ Icc 0 T, lowDiff M S A A' φ φ' t ≤ L := by
    intro t ht
    refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun J _ => ?_
    refine pow_le_pow_left' (jets t ht S hSS _ (hne m J) ?_) 2
    have := Finset.mem_range.1 hm
    rw [List.length_ofFn]
    omega
  -- the Gauss tension field
  set G0 := eLpNorm (fun x => (X 0 0).G x - (X' 0 0).G x) 2 volume with hG0
  have hGm : ∀ Y : FEConfig, MemLp Y.G 2 volume := fun Y => by
    have hF : MemLp Y.F 2 volume := (Y.memLp_da 0 1).sub (Y.memLp_da 1 0)
    exact (Y.memLp_charge.const_mul (1 / 2 : ℝ)).sub hF |>.ae_eq
      (Eventually.of_forall fun x => by
        simp only [FEConfig.G, gaussTension, Pi.sub_apply]
        ring)
  have hG0t : G0 ≠ ⊤ := ((hGm (X 0 0)).sub (hGm (X' 0 0))).eLpNorm_ne_top
  have gauss : ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => (X t 0).G x - (X' t 0).G x) 2 volume = G0 := by
    intro t ht
    exact eLpNorm_congr_ae ((h.G_ae_eq hT hS ht).sub (h'.G_ae_eq hT hS ht))
  -- the potentials
  choose B4 hB4t hB4 using fun k => dist_L4 hT hS h k
  choose B4' hB4t' hB4' using fun k => dist_L4 hT hS h' k
  have pot4 : ∀ t ∈ Icc 0 T, ∀ k,
      eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume ≤ B4 k + B4' k := by
    intro t ht k
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add (hB4 k t ht) (hB4' k t ht))
  have grad : ∀ (k : Fin 2) (m : ℕ) (J : Fin (m + 1) → Fin 2), ∃ B : ℝ≥0, ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume ≤ B := by
    intro k m J
    obtain ⟨K, j, hK⟩ : ∃ K j, List.ofFn J = K ++ [j] :=
      ⟨_, _, (List.dropLast_append_getLast (hne m J)).symm⟩
    obtain ⟨B1, hB1⟩ := dist_grad hT hS h k K j
    obtain ⟨B2, hB2⟩ := dist_grad hT hS h' k K j
    refine ⟨B1 + B2, fun t ht => ?_⟩
    have hsm : ∀ {B : DConn}, ContDiffOn ℝ ∞ B (dboxClosed T S) →
        ContDiff ℝ ∞ fun x : Plane => B (S, (t, x)) (dx k) := fun {B} hB =>
      contDiff_slice_box (f := fun w => B w (dx k)) (hB.clm_apply contDiffOn_const) hSS ht
    have heq : (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) =
        (iterD e (List.ofFn J) fun x => A (S, (t, x)) (dx k)) -
          iterD e (List.ofFn J) fun x => A' (S, (t, x)) (dx k) := by
      funext x
      exact congrFun (iterD_fun_sub (d := e) (hsm h.smooth_A) (hsm h'.smooth_A) _) x
    rw [heq, ENNReal.coe_add, hK]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hB1 S hSS t ht) (hB2 S hSS t ht))
  choose Bg hBg using grad
  -- the scalar field at `s = S`
  obtain ⟨Kφ, hKφ⟩ := exists_eLpNorm_dslice_S_top_le hlam hS
  have scal : ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => dslice φ t S x - dslice φ' t S x) ⊤ volume ≤ Kφ + Kφ := by
    intro t ht
    exact (eLpNorm_sub_le le_top).trans
      (add_le_add (hKφ T A φ X t hT h ht) (hKφ T A' φ' X' t hT h' ht))
  set Q : ℝ≥0∞ := H + G0 ^ 2 + L + ∑ k, (B4 k + B4' k) ^ 2 +
    (∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2, (Bg k m J : ℝ≥0∞) ^ 2) +
    ((Kφ : ℝ≥0∞) + Kφ) ^ 2 with hQ
  have hQt : Q ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hHt, ENNReal.pow_ne_top hG0t⟩, hLt⟩, ?_⟩, ?_⟩,
      ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩)⟩
    · exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.pow_ne_top
        (ENNReal.add_ne_top.2 ⟨hB4t k, hB4t' k⟩)
    · exact ENNReal.sum_ne_top.2 fun m _ => ENNReal.sum_ne_top.2 fun k _ =>
        ENNReal.sum_ne_top.2 fun J _ => ENNReal.pow_ne_top ENNReal.coe_ne_top
  refine ⟨Q.toNNReal, fun t ht => ?_⟩
  rw [ENNReal.coe_toNNReal hQt, sqDistE0, hQ, gauss t ht]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (high t ht) le_rfl)
    (low t ht)) ?_) ?_) (pow_le_pow_left' (scal t ht) 2)
  · exact Finset.sum_le_sum fun k _ => pow_le_pow_left' (pot4 t ht k) 2
  · exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun J _ => pow_le_pow_left' (hBg k m J t ht) 2

end Magnetic
