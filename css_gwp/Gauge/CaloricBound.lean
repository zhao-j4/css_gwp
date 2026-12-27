module

public import css_gwp.Gauge.Defs
public import css_gwp.Caloric.ExtDefs
import css_gwp.Gauge.HalfNorm
import css_gwp.Gauge.Helmholtz
import css_gwp.Gauge.CaloricBound.Flow
import css_gwp.Gauge.CaloricBound.High
import css_gwp.Gauge.CaloricBound.Low
import css_gwp.Caloric.Slices
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Caloric.Extension.Existence
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.Helmholtz
import css_gwp.Magnetic.HelmholtzLp
import css_gwp.Picard.ConnBounds.Basic

/-!
# Section 7: the magnetic potential of a caloric extension

* `CaloricExt.df_bound` (Proposition 7.5): the bounds (7.10)–(7.12) for the divergence free part
  `B(s) = ℙ^df A(s)` of the magnetic potential of an `𝔈`-caloric extension. The curl free part
  `C = ℙ^cf A(s)` does not depend on `s`.
* `coulomb_L4_bound`: a configuration of `𝔈(S)` in Coulomb gauge is bounded in `L⁴`.

`B(S)` is the smooth representative of the divergence free part of `A(S)`, and `B(s)` is defined
by adding `A(s) - A(S) = -∫_s^S ∂_r A(r) dr`, where `∂_r A_k = ∂^ℓ F_{ℓk}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open CaloricBound

/-! ### Test functions and Helmholtz decompositions -/

/-- A derivative of a test function times a locally integrable function is integrable. -/
private lemma df_integrable {η g : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (j : Fin 2) (hg : LocallyIntegrable g volume) :
    Integrable fun x => fderiv ℝ η x (e j) * g x := by
  have hc' : Continuous fun x => fderiv ℝ η x (e j) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  simpa only [smul_eq_mul] using
    hg.integrable_smul_left_of_hasCompactSupport hc' (hc.fderiv_apply ℝ (e j))

/-- Helmholtz decompositions in `L⁴` can be added. -/
private lemma df_helmholtz_add {A B C A' B' C' : Fin 2 → Plane → ℝ} (h : IsHelmholtz 4 A B C)
    (h' : IsHelmholtz 4 A' B' C') :
    IsHelmholtz 4 (fun k x => A k x + A' k x) (fun k x => B k x + B' k x)
      (fun k x => C k x + C' k x) := by
  have one4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  refine ⟨fun k => (h.memLp_df k).add (h'.memLp_df k),
    fun k => (h.memLp_cf k).add (h'.memLp_cf k), fun k => ?_, fun η hη hc => ?_,
    fun η hη hc => ?_⟩
  · filter_upwards [h.add k, h'.add k] with x h1 h2
    rw [h1, h2]
    ring
  all_goals
    have hint : ∀ (j : Fin 2) (g : Plane → ℝ), MemLp g 4 volume →
        Integrable fun x => fderiv ℝ η x (e j) * g x := fun j g hg =>
      df_integrable hη hc j (hg.locallyIntegrable one4)
  · have i1 := (hint 0 _ (h.memLp_df 0)).add (hint 1 _ (h.memLp_df 1))
    have i2 := (hint 0 _ (h'.memLp_df 0)).add (hint 1 _ (h'.memLp_df 1))
    have e1 : (fun x => fderiv ℝ η x (e 0) * (B 0 x + B' 0 x) +
          fderiv ℝ η x (e 1) * (B 1 x + B' 1 x)) =
        fun x => (fderiv ℝ η x (e 0) * B 0 x + fderiv ℝ η x (e 1) * B 1 x) +
          (fderiv ℝ η x (e 0) * B' 0 x + fderiv ℝ η x (e 1) * B' 1 x) := by
      funext x
      ring
    simp only [Pi.add_def] at i1 i2
    rw [e1, integral_add i1 i2, h.div_free η hη hc, h'.div_free η hη hc, add_zero]
  · have i1 := (hint 0 _ (h.memLp_cf 1)).sub (hint 1 _ (h.memLp_cf 0))
    have i2 := (hint 0 _ (h'.memLp_cf 1)).sub (hint 1 _ (h'.memLp_cf 0))
    have e1 : (fun x => fderiv ℝ η x (e 0) * (C 1 x + C' 1 x) -
          fderiv ℝ η x (e 1) * (C 0 x + C' 0 x)) =
        fun x => (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) +
          (fderiv ℝ η x (e 0) * C' 1 x - fderiv ℝ η x (e 1) * C' 0 x) := by
      funext x
      ring
    simp only [Pi.sub_def] at i1 i2
    rw [e1, integral_add i1 i2, h.curl_free η hη hc, h'.curl_free η hη hc, add_zero]

/-- A smooth divergence free field in `L⁴` is its own divergence free part. -/
private lemma df_helmholtz_divFree {w : Fin 2 → Plane → ℝ} (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (hwL : ∀ k, MemLp (w k) 4 volume) (hdiv : ∀ x, ∑ k, fderiv ℝ (w k) x (e k) = 0) :
    IsHelmholtz 4 w w 0 := by
  refine ⟨hwL, fun _ => MemLp.zero, fun _ => Eventually.of_forall fun _ => by simp,
    fun η hη hc => ?_, fun _ _ _ => by simp⟩
  have h1 := integral_div_of_contDiff
    (fun k => (hw k).of_le (WithTop.coe_le_coe.2 le_top)) hη hc
  simp only [Fin.sum_univ_two] at hdiv
  simpa only [hdiv, mul_zero, integral_zero, neg_zero] using h1

/-- The gradient of the gauge function is its own curl free part. -/
private lemma df_helmholtz_gauge (g : Gauge) : IsHelmholtz 4 g.dχ 0 g.dχ := by
  have one4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  refine ⟨fun _ => MemLp.zero, g.memLp_d, fun _ => Eventually.of_forall fun _ => by simp,
    fun _ _ _ => by simp, fun η hη hc => ?_⟩
  have ld : ∀ k, LocallyIntegrable (g.dχ k) volume := fun k =>
    (g.memLp_d k).locallyIntegrable one4
  have key : ∀ i k : Fin 2, ∫ x, fderiv ℝ η x (e i) * g.dχ k x =
      -∫ x, iterD e [k, i] η x * g.χ x := by
    intro i k
    have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ η x (e i)) := contDiff_iterD_mag hη [i]
    have h1 := (g.weak_d k).2.2 _ hd (hc.fderiv_apply ℝ (e i)) (subset_univ _)
    simp only [smul_eq_mul] at h1
    change ∫ x, iterD e [k, i] η x * g.χ x = -∫ x, fderiv ℝ η x (e i) * g.dχ k x at h1
    rw [h1, neg_neg]
  rw [integral_sub (df_integrable hη hc 0 (ld 1)) (df_integrable hη hc 1 (ld 0)), key, key]
  simp only [iterD_swap hη 1 0, sub_self]

/-- If `A = b + c` is the Helmholtz decomposition of a `C¹` field with curl `F`, then the
divergence free part `b` has weak curl `F`. -/
private lemma df_weakCurl {A b c : Fin 2 → Plane → ℝ} {F : Plane → ℝ}
    (hA : ∀ k, ContDiff ℝ 1 (A k)) (hbc : IsHelmholtz 4 A b c) (hF : Continuous F)
    (hcurl : ∀ x, fderiv ℝ (A 1) x (e 0) - fderiv ℝ (A 0) x (e 1) = F x) : HasWeakCurl b F := by
  have one4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  refine ⟨hF.locallyIntegrable, fun η hη hc => ?_⟩
  have h1 := integral_curl_of_contDiff hA hη hc
  simp only [hcurl] at h1
  have l4 : ∀ k, LocallyIntegrable (b k) volume := fun k =>
    (hbc.memLp_df k).locallyIntegrable one4
  have lc : ∀ k, LocallyIntegrable (c k) volume := fun k =>
    (hbc.memLp_cf k).locallyIntegrable one4
  have i1 : Integrable fun x => fderiv ℝ η x (e 0) * b 1 x - fderiv ℝ η x (e 1) * b 0 x :=
    (df_integrable hη hc 0 (l4 1)).sub (df_integrable hη hc 1 (l4 0))
  have i2 : Integrable fun x => fderiv ℝ η x (e 0) * c 1 x - fderiv ℝ η x (e 1) * c 0 x :=
    (df_integrable hη hc 0 (lc 1)).sub (df_integrable hη hc 1 (lc 0))
  have e3 : ∫ x, (fderiv ℝ η x (e 0) * A 1 x - fderiv ℝ η x (e 1) * A 0 x) =
      ∫ x, ((fderiv ℝ η x (e 0) * b 1 x - fderiv ℝ η x (e 1) * b 0 x) +
        (fderiv ℝ η x (e 0) * c 1 x - fderiv ℝ η x (e 1) * c 0 x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hbc.add 0, hbc.add 1] with x h0 h1
    rw [h0, h1]
    ring
  rw [e3, integral_add i1 i2, hbc.curl_free η hη hc, add_zero] at h1
  exact h1

/-! ### The steps of Proposition 7.5 -/

/-- The norms `‖∇ⁿ F₁₂(S)‖_{L²}` are bounded, uniformly over smooth extensions. -/
private lemma df_gradNorm_mag {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n : ℕ) :
    ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ),
      IsSmoothExt lam S Y B ψ → gradNorm n 2 (CaloricBound.mag B S) ≤ G := by
  cases n with
  | zero =>
    refine ⟨ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)), ENNReal.ofReal_ne_top, fun Y B ψ h => ?_⟩
    have : gradNorm 0 2 (CaloricBound.mag B S) =
        eLpNorm (CaloricBound.mag B S) 2 volume := by simp [gradNorm]
    rw [this]
    exact (eLpNorm_mag_le h ⟨hS, le_rfl⟩).trans (h.basic hlam).2.2.1
  | succ n =>
    obtain ⟨K, -, hK⟩ := exists_mag_bound hlam S n
    exact ⟨_, ENNReal.ofReal_ne_top, fun Y B ψ h => hK Y B ψ h S ⟨hS, le_rfl⟩⟩

/-- The curl of the connection slice `B(S)` is the magnetic field `F₁₂(S)`. -/
private lemma df_curl_slice {T S : ℝ} {X : FEConfig} {B : HConn} {ψ : HPlane → ℂ}
    (hf : IsCaloricFlow T X B ψ) (hS : S ∈ Ioo 0 T) (x : Plane) :
    fderiv ℝ (fun y : Plane => B (S, y) (ex 1)) x (e 0) -
      fderiv ℝ (fun y : Plane => B (S, y) (ex 0)) x (e 1) = CaloricBound.mag B S x := by
  have hd : ∀ k, fderiv ℝ (fun y : Plane => B (S, y) (ex k)) x =
      (fderiv ℝ (fun w => B w (ex k)) (S, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane) := by
    intro k
    have hdiff : DifferentiableAt ℝ (fun w => B w (ex k)) (S, x) :=
      ((hf.ym.smooth.clm_apply contDiffOn_const).contDiffAt
        ((isOpen_slab T).mem_nhds ⟨hS, mem_univ x⟩)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right S x)).fderiv
  rw [hd, hd]
  rfl

/-- The low frequency part: the divergence free part of `B(S)` has a smooth representative,
whose derivatives are controlled by those of `F₁₂(S)`. -/
private lemma df_low {lam S T : ℝ} (hlam : 0 < lam) (hS : 0 < S) (hST : S < T) {Y : FEConfig}
    {B : HConn} {ψ : HPlane → ℂ} (h : IsSmoothExt lam S Y B ψ) (hf : IsCaloricFlow T Y B ψ)
    {b c : Fin 2 → Plane → ℝ} (hbc : IsHelmholtz 4 (fun k x => B (S, x) (ex k)) b c) :
    ∃ bS : Fin 2 → Plane → ℝ, (∀ k, ContDiff ℝ ∞ (bS k)) ∧ (∀ k, b k =ᵐ[volume] bS k) ∧
      IsHelmholtz 4 (fun k x => B (S, x) (ex k)) bS c ∧
      ∀ n, ∑ k, gradNorm (n + 1) 2 (bS k) ≤ 4 * gradNorm n 2 (CaloricBound.mag B S) := by
  have hHinf : Hinf (CaloricBound.mag B S) := hinf_mag hlam h ⟨hS, le_rfl⟩
  have hA1 : ∀ k, ContDiff ℝ 1 fun x : Plane => B (S, x) (ex k) := fun k =>
    (contDiff_slice (f := fun w => B w (ex k)) (hf.ym.smooth.clm_apply contDiffOn_const)
      ⟨hS, hST⟩).of_le (WithTop.coe_le_coe.2 le_top)
  have hcurl : HasWeakCurl b (CaloricBound.mag B S) :=
    df_weakCurl hA1 hbc hHinf.1.continuous (df_curl_slice hf ⟨hS, hST⟩)
  have hdiv : HasWeakDiv b 0 := by
    refine ⟨(MemLp.zero (p := 1)).locallyIntegrable le_rfl, fun η hη hc => ?_⟩
    simpa using hbc.div_free η hη hc
  obtain ⟨bS, hbS, hbe, -, hbn⟩ := exists_smooth_df hHinf hbc.memLp_df hdiv hcurl
  refine ⟨bS, hbS, hbe, ⟨fun k => (hbc.memLp_df k).ae_eq (hbe k), hbc.memLp_cf, fun k => ?_,
    fun η hη hc => ?_, hbc.curl_free⟩, hbn⟩
  · filter_upwards [hbc.add k, hbe k] with x h1 h2
    rw [h1, h2]
  · rw [← hbc.div_free η hη hc]
    refine integral_congr_ae ?_
    filter_upwards [hbe 0, hbe 1] with x e0 e1
    rw [e0, e1]

/-- The high frequency part `B(s) - B(S)` is bounded in `L⁴`. -/
private lemma df_increment_L4 {lam S : ℝ} (hlam : 0 < lam) {Y : FEConfig} {B : HConn}
    {ψ : HPlane → ℂ} (h : IsSmoothExt lam S Y B ψ) {s : ℝ} (hs : s ∈ Ioc 0 S) (k : Fin 2) :
    eLpNorm (fun x : Plane => B (s, x) (ex k) - B (S, x) (ex k)) 4 volume ≤
      ENNReal.ofReal (8 * S ^ (1 / 4 : ℝ)) * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) := by
  have h1 := h.eLpNorm_conn_slice_increment_le hs.1 hs.2 le_rfl k
  have e1 : (fun x : Plane => B (s, x) (ex k) - B (S, x) (ex k)) =
      -fun x : Plane => B (S, x) (ex k) - B (s, x) (ex k) := by
    funext x
    simp
  rw [e1, eLpNorm_neg]
  refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (h.basic hlam).2.2.1)
  have := Real.rpow_nonneg hs.1.le (1 / 4)
  linarith

/-- The high frequency part `B(s) - B(S)` is divergence free. -/
private lemma df_increment_div {T S s : ℝ} {X : FEConfig} {B : HConn} {ψ : HPlane → ℂ}
    (hf : IsCaloricFlow T X B ψ) (hs : s ∈ Ioc 0 S) (hST : S < T) (x : Plane) :
    ∑ k, fderiv ℝ (fun y : Plane => B (s, y) (ex k) - B (S, y) (ex k)) x (e k) = 0 := by
  rw [Fin.sum_univ_two, fderiv_conn_sub_eq hf hs.1 hs.2 hST 0 0 x,
    fderiv_conn_sub_eq hf hs.1 hs.2 hST 1 1 x]
  have : (∫ r in s..S, sg 1 * iterD e [1, sw 1] (CaloricBound.mag B r) x) =
      -∫ r in s..S, sg 0 * iterD e [0, sw 0] (CaloricBound.mag B r) x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.2] at hr
    have hsm : ContDiff ℝ ∞ (CaloricBound.mag B r) :=
      contDiff_mag hf ⟨hs.1.trans_le hr.1, hr.2.trans_lt hST⟩
    have e0 : sw 0 = 1 := rfl
    have e1 : sw 1 = 0 := rfl
    simp only [e0, e1, iterD_swap hsm 1 0, sg_one, neg_mul]
  rw [this, add_neg_cancel]

/-- `‖∂_j f‖_{H^{1/2}}` by interpolation between `‖∇f‖_{L²} ≤ a` and `‖∇²f‖_{L²} ≤ b`. -/
private lemma df_halfNorm_fderiv {Ki : ℝ≥0} (hKi : ∀ g : Plane → ℝ, ContDiff ℝ 1 g →
      halfNorm g ≤ Ki * (eLpNorm g 2 volume + eLpNorm g 2 volume ^ (1 / 2 : ℝ) *
        (∑ i, eLpNorm (fun x => fderiv ℝ g x (e i)) 2 volume) ^ (1 / 2 : ℝ)))
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ≥0∞} (ha : gradNorm 1 2 f ≤ a)
    (hb : gradNorm 2 2 f ≤ b) (j : Fin 2) :
    halfNorm (fun x => fderiv ℝ f x (e j)) ≤
      Ki * (a + a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
  have hj : ContDiff ℝ ∞ fun x => fderiv ℝ f x (e j) := contDiff_iterD_mag hf [j]
  refine (hKi _ (hj.of_le (WithTop.coe_le_coe.2 le_top))).trans ?_
  have h1 : eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume ≤ a :=
    (eLpNorm_iterD_le_gradNorm [j] f).trans ha
  have h2 : ∑ i, eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i)) 2
      volume ≤ b :=
    (sum_eLpNorm_fderiv_le [j] f).trans hb
  exact mul_le_mul_right (add_le_add h1 (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
    (ENNReal.rpow_le_rpow h2 (by norm_num)))) _

/-- The estimate (7.10), for the increment `w = B(s) - B(S)`. -/
private lemma df_bound_increment {w : Fin 2 → Plane → ℝ} {H : ℝ≥0∞}
    (hw : ∀ k, halfNorm (w k) ≤ H)
    (hwd : ∀ k j : Fin 2, halfNorm (fun x => fderiv ℝ (w k) x (e j)) ≤ H) :
    ∑ k, threeHalvesNorm (w k) ≤ 2 * (3 * H) := by
  have hk : ∀ k, threeHalvesNorm (w k) ≤ 3 * H := by
    intro k
    rw [threeHalvesNorm, Fin.sum_univ_two, show (3 : ℝ≥0∞) * H = H + (H + H) by ring]
    exact add_le_add (le_self_add.trans (hw k)) (add_le_add (hwd k 0) (hwd k 1))
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (hk 0) (hk 1)

/-- The estimate (7.11), for the divergence free part `b` of `B(S)`. -/
private lemma df_bound_low {b : Fin 2 → Plane → ℝ} {N : ℕ} {Kl : ℝ≥0∞} {G : ℕ → ℝ≥0∞}
    (h4 : ∀ k, eLpNorm (b k) 4 volume ≤ Kl)
    (hn : ∀ n, ∑ k, gradNorm (n + 1) 2 (b k) ≤ 4 * G n) :
    ∑ k, eLpNorm (b k) 4 volume + ∑ j, ∑ k, hNorm N (fun x => fderiv ℝ (b k) x (e j)) ≤
      2 * Kl + 2 * ∑ n ∈ Finset.range (N + 1), 4 * G n := by
  refine add_le_add ?_ ?_
  · rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (h4 0) (h4 1)
  have e1 : ∑ j : Fin 2, ∑ k : Fin 2, hNorm N (fun x => fderiv ℝ (b k) x (e j)) =
      ∑ n ∈ Finset.range (N + 1), ∑ k : Fin 2, gradNorm (n + 1) 2 (b k) := by
    unfold hNorm
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => (AffineBounds.gradNorm_succ_last n 2 (b k)).symm
  rw [e1, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => (hn n).trans (le_mul_of_one_le_left zero_le one_le_two)

/-- The estimate (7.12), for `B(s) = b + w`. -/
private lemma df_bound_sum {b w : Fin 2 → Plane → ℝ} {Kl D Q H : ℝ≥0∞}
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (hb4 : ∀ k, eLpNorm (b k) 4 volume ≤ Kl) (hw4 : ∀ k, eLpNorm (w k) 4 volume ≤ D)
    (hbH : ∀ k j : Fin 2, halfNorm (fun x => fderiv ℝ (b k) x (e j)) ≤ Q)
    (hwH : ∀ k j : Fin 2, halfNorm (fun x => fderiv ℝ (w k) x (e j)) ≤ H) :
    ∑ k, eLpNorm (fun x => b k x + w k x) 4 volume +
        ∑ j, ∑ k, halfNorm (fun x => fderiv ℝ (fun y => b k y + w k y) x (e j)) ≤
      2 * (Kl + D) + 4 * (2 * (Q + H)) := by
  refine add_le_add ?_ ?_
  · have hk : ∀ k, eLpNorm (fun x => b k x + w k x) 4 volume ≤ Kl + D := fun k =>
      (eLpNorm_add_le (f := b k) (g := w k) (by norm_num)).trans (add_le_add (hb4 k) (hw4 k))
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hk 0) (hk 1)
  have hk : ∀ j k : Fin 2,
      halfNorm (fun x => fderiv ℝ (fun y => b k y + w k y) x (e j)) ≤ 2 * (Q + H) := by
    intro j k
    have e1 : (fun x => fderiv ℝ (fun y => b k y + w k y) x (e j)) =
        fun x => fderiv ℝ (b k) x (e j) + fderiv ℝ (w k) x (e j) := by
      funext x
      rw [fderiv_fun_add (((hb k).differentiable (by simp)) x)
        (((hw k).differentiable (by simp)) x), add_apply]
    rw [e1]
    refine (halfNorm_add_le (contDiff_iterD_mag (hb k) [j]).continuous
      (contDiff_iterD_mag (hw k) [j]).continuous).trans ?_
    exact mul_le_mul_right (add_le_add (hbH k j) (hwH k j)) _
  have e4 : (4 : ℝ≥0∞) * (2 * (Q + H)) =
      (2 * (Q + H) + 2 * (Q + H)) + (2 * (Q + H) + 2 * (Q + H)) := by ring
  rw [e4, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_le_add (add_le_add (hk 0 0) (hk 0 1)) (add_le_add (hk 1 0) (hk 1 1))

/-- **Proposition 7.5** (`prop:Ax-coulomb`): (7.10), (7.11) and (7.12) for a caloric extension. The
curl free part does not depend on `s`. -/
theorem CaloricExt.df_bound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) : ∃ K : ℝ≥0,
    ∀ E : CaloricExt lam S, ∃ (B : ℝ → Fin 2 → Plane → ℝ) (C : Fin 2 → Plane → ℝ),
      (∀ s ∈ Ioc 0 S, IsHelmholtz 4 (E.conn s) (B s) C ∧ ∀ k, ContDiff ℝ ∞ (B s k)) ∧
      (∀ s ∈ Ioc 0 S, ∑ k, threeHalvesNorm (fun x => B s k x - B S k x) ≤ K) ∧
      (∑ k, eLpNorm (B S k) 4 volume +
        ∑ j, ∑ k, hNorm N (fun x => fderiv ℝ (B S k) x (e j)) ≤ K) ∧
      ∀ s ∈ Ioc 0 S, ∑ k, eLpNorm (B s k) 4 volume +
        ∑ j, ∑ k, halfNorm (fun x => fderiv ℝ (B s k) x (e j)) ≤ K := by
  obtain ⟨H, hH⟩ := exists_high hlam hS
  obtain ⟨Kl, hKl⟩ := exists_low hlam hS
  obtain ⟨Ki, hKi⟩ := halfNorm_le_interpolation
  choose G hGt hG using df_gradNorm_mag hlam hS
  -- the constants
  set D : ℝ≥0∞ := ENNReal.ofReal (8 * S ^ (1 / 4 : ℝ)) *
    ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set Q : ℝ≥0∞ := Ki * (4 * G 0 + (4 * G 0) ^ (1 / 2 : ℝ) * (4 * G 1) ^ (1 / 2 : ℝ)) with hQ
  set K1 : ℝ≥0∞ := 2 * (3 * (H : ℝ≥0∞)) with hK1
  set K2 : ℝ≥0∞ := 2 * (Kl : ℝ≥0∞) + 2 * ∑ n ∈ Finset.range (N + 1), 4 * G n with hK2
  set K3 : ℝ≥0∞ := 2 * ((Kl : ℝ≥0∞) + D) + 4 * (2 * (Q + H)) with hK3
  have hKt : K1 + K2 + K3 ≠ ⊤ := by
    have := hGt 0
    have := hGt 1
    have : ∑ n ∈ Finset.range (N + 1), 4 * G n ≠ ⊤ := ENNReal.sum_ne_top.2 fun n _ =>
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hGt n)
    simp only [hK1, hK2, hK3, hQ]
    finiteness
  refine ⟨(K1 + K2 + K3).toNNReal, fun E => ?_⟩
  rw [ENNReal.coe_toNNReal hKt]
  have h := E.smoothExt
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  have hf := h'.toFlow
  -- Step 1: the divergence free part `bS` of `B(S)`, and its bounds
  obtain ⟨b4, c4, hbc4, hb4⟩ := hKl E.Y E.B E.ψ h
  obtain ⟨bS, hbS, hbe, hbc, hbn⟩ := df_low hlam hS hSS' h hf hbc4
  have hbS4 : ∀ k, eLpNorm (bS k) 4 volume ≤ Kl := fun k => by
    rw [← eLpNorm_congr_ae (hbe k)]
    exact hb4 k
  have hbn' : ∀ n, ∑ k, gradNorm (n + 1) 2 (bS k) ≤ 4 * G n := fun n =>
    (hbn n).trans (mul_le_mul_right (hG n E.Y E.B E.ψ h) _)
  have hbH : ∀ k j : Fin 2, halfNorm (fun x => fderiv ℝ (bS k) x (e j)) ≤ Q := by
    intro k j
    have hgk : ∀ n, gradNorm (n + 1) 2 (bS k) ≤ 4 * G n := fun n =>
      (Finset.single_le_sum (f := fun k => gradNorm (n + 1) 2 (bS k)) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans (hbn' n)
    exact df_halfNorm_fderiv hKi (hbS k) (hgk 0) (hgk 1) j
  -- Step 2: the increment `w(s) = B(s) - B(S)` and its bounds
  set w : ℝ → Fin 2 → Plane → ℝ := fun s k x => E.B (s, x) (ex k) - E.B (S, x) (ex k) with hw
  have hsI : ∀ s ∈ Ioc 0 S, s ∈ Ioo 0 S' := fun s hs => ⟨hs.1, hs.2.trans_lt hSS'⟩
  have hBsm : ∀ s ∈ Ioo 0 S', ∀ k, ContDiff ℝ ∞ fun x : Plane => E.B (s, x) (ex k) :=
    fun s hs k => contDiff_slice (f := fun w => E.B w (ex k))
      (hf.ym.smooth.clm_apply contDiffOn_const) hs
  have hwsm : ∀ s ∈ Ioc 0 S, ∀ k, ContDiff ℝ ∞ (w s k) := fun s hs k =>
    (hBsm s (hsI s hs) k).sub (hBsm S (hsI S ⟨hS, le_rfl⟩) k)
  have hw4 : ∀ s ∈ Ioc 0 S, ∀ k, eLpNorm (w s k) 4 volume ≤ D := fun s hs k =>
    df_increment_L4 hlam h hs k
  have hwH : ∀ s ∈ Ioc 0 S, ∀ k, halfNorm (w s k) ≤ H := by
    intro s hs k
    have e1 : w s k = fun x => ∫ r in s..S, sg k * iterD e [sw k] (CaloricBound.mag E.B r) x :=
      funext fun x => conn_sub_eq hf hs.1 hs.2 hSS' k x
    rw [e1]
    exact hH E.Y E.B E.ψ h s hs [sw k] (Or.inl rfl) _ (abs_sg k)
  have hwdH : ∀ s ∈ Ioc 0 S, ∀ k j : Fin 2, halfNorm (fun x => fderiv ℝ (w s k) x (e j)) ≤ H := by
    intro s hs k j
    have e1 : (fun x => fderiv ℝ (w s k) x (e j)) =
        fun x => ∫ r in s..S, sg k * iterD e [j, sw k] (CaloricBound.mag E.B r) x :=
      funext fun x => fderiv_conn_sub_eq hf hs.1 hs.2 hSS' k j x
    rw [e1]
    exact hH E.Y E.B E.ψ h s hs [j, sw k] (Or.inr rfl) _ (abs_sg k)
  -- Step 3: `B(s) = bS + w(s)` and `C = c4 + dχ`
  set Bf : ℝ → Fin 2 → Plane → ℝ := fun s k x => bS k x + w s k x with hBf
  have hBS : ∀ k, Bf S k = bS k := fun k => by
    funext x
    simp [hBf, hw]
  -- (7.10)
  have B1 : ∀ s ∈ Ioc 0 S, ∑ k, threeHalvesNorm (fun x => Bf s k x - Bf S k x) ≤ K1 := by
    intro s hs
    have e1 : ∀ k, (fun x => Bf s k x - Bf S k x) = w s k := fun k => by
      funext x
      rw [hBS]
      simp [hBf]
    simp only [e1]
    exact df_bound_increment (hwH s hs) (hwdH s hs)
  -- (7.11)
  have B2 : ∑ k, eLpNorm (Bf S k) 4 volume +
      ∑ j, ∑ k, hNorm N (fun x => fderiv ℝ (Bf S k) x (e j)) ≤ K2 := by
    simp only [hBS]
    exact df_bound_low hbS4 hbn'
  -- (7.12)
  have B3 : ∀ s ∈ Ioc 0 S, ∑ k, eLpNorm (Bf s k) 4 volume +
      ∑ j, ∑ k, halfNorm (fun x => fderiv ℝ (Bf s k) x (e j)) ≤ K3 := fun s hs =>
    df_bound_sum hbS (hwsm s hs) hbS4 (hw4 s hs) hbH (hwdH s hs)
  refine ⟨Bf, fun k x => c4 k x + E.g.dχ k x,
    fun s hs => ⟨?_, fun k => (hbS k).add (hwsm s hs k)⟩,
    fun s hs => (B1 s hs).trans (le_self_add.trans le_self_add),
    B2.trans (le_add_self.trans le_self_add), fun s hs => (B3 s hs).trans le_add_self⟩
  -- Step 4: the Helmholtz decomposition `A(s) = B(S) + w(s) + dχ`
  have hwL : ∀ k, MemLp (w s k) 4 volume := fun k =>
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((hw4 s hs k).trans_lt hDt.lt_top)
  have hdec := df_helmholtz_add (df_helmholtz_add hbc (df_helmholtz_divFree (hwsm s hs) hwL
    (df_increment_div hf hs hSS'))) (df_helmholtz_gauge E.g)
  convert hdec using 1
  · funext k x
    simp only [CaloricExt.conn, hw]
    ring
  · funext k x
    simp [hBf]
  · funext k x
    simp

/-- The remark after Proposition 7.5: a configuration of `𝔈(S)` in Coulomb gauge is bounded in
`L⁴`. -/
theorem coulomb_L4_bound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0,
    ∀ X : FEConfig, MemE (1 / 2) lam S X → X.IsCoulomb →
      ∑ k, eLpNorm (X.a k) 4 volume ≤ K := by
  obtain ⟨Kd, hd⟩ := CaloricExt.df_bound hlam hS 0
  obtain ⟨K4, h4⟩ := exists_isHelmholtz (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  set D : ℝ≥0∞ := ENNReal.ofReal (8 * S ^ (1 / 4 : ℝ)) *
    ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hD
  set K : ℝ≥0∞ := 2 * ((Kd : ℝ≥0∞) + K4 * (2 * D)) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top
      ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))⟩)
  refine ⟨K.toNNReal, fun X hX hco => ?_⟩
  rw [ENNReal.coe_toNNReal hKt]
  obtain ⟨E, rfl⟩ := exists_caloricExt hX
  obtain ⟨B, C, hBC, -, -, hb⟩ := hd E
  have hSm : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  have h := E.smoothExt
  have one4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hHel := (hBC S hSm).1
  -- the difference of the data and `A(S)`
  set V' : Fin 2 → Plane → ℝ := fun k x => E.X.a k x - E.conn S k x with hV'
  have hVb : ∀ k, eLpNorm (V' k) 4 volume ≤ D := by
    intro k
    have h1 := h.eLpNorm_conn_slice_sub_data_le hSm k
    have e1 : V' k =ᵐ[volume] -fun x : Plane => E.B (S, x) (ex k) - E.Y.a k x := by
      filter_upwards [E.gauge.a k] with x hx
      simp only [hV', CaloricExt.conn, hx, Pi.neg_apply]
      ring
    rw [eLpNorm_congr_ae e1, eLpNorm_neg]
    exact h1.trans (mul_le_mul_right (h.basic hlam).2.2.1 _)
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hVL : ∀ k, MemLp (V' k) 4 volume := fun k =>
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((hVb k).trans_lt hDt.lt_top)
  obtain ⟨P, Q, hPQ, hPb⟩ := h4 V' hVL
  -- two decompositions of the data
  have lX : ∀ k, LocallyIntegrable (E.X.a k) volume := fun k =>
    (E.X.memLp_a k).locallyIntegrable one4
  have h1 : IsHelmholtz 4 E.X.a E.X.a 0 := by
    refine ⟨E.X.memLp_a, fun _ => MemLp.zero,
      fun _ => Eventually.of_forall fun _ => by simp, fun η hη hc => ?_,
      fun _ _ _ => by simp⟩
    have hw : ∀ j : Fin 2, ∫ x, fderiv ℝ η x (e j) * E.X.a j x =
        -∫ x, η x * E.X.da j j x := by
      intro j
      simpa only [smul_eq_mul] using (E.X.weak_da j j).2.2 η hη hc (subset_univ _)
    have hda : ∀ j : Fin 2, Integrable fun x => η x * E.X.da j j x := by
      intro j
      simpa only [smul_eq_mul] using
        ((E.X.memLp_da j j).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
          hη.continuous hc
    rw [integral_add (df_integrable hη hc 0 (lX 0)) (df_integrable hη hc 1 (lX 1)), hw, hw,
      ← neg_add,
      ← integral_add (hda 0) (hda 1), neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hco] with x hx
    rw [← mul_add, hx, mul_zero, Pi.zero_apply]
  have h2 : IsHelmholtz 4 E.X.a (fun k x => B S k x + P k x) (fun k x => C k x + Q k x) := by
    convert df_helmholtz_add hHel hPQ using 1
    funext k x
    simp only [hV']
    ring
  have hk : ∀ k, eLpNorm (E.X.a k) 4 volume ≤ Kd + K4 * (2 * D) := by
    intro k
    rw [eLpNorm_congr_ae (IsHelmholtz.unique one4 ENNReal.ofNat_ne_top h1 h2 k).1]
    refine (eLpNorm_add_le (f := B S k) (g := P k) one4).trans (add_le_add ?_ ?_)
    · refine le_trans ?_ (le_self_add.trans (hb S hSm))
      exact Finset.single_le_sum (f := fun k => eLpNorm (B S k) 4 volume) (fun _ _ => zero_le)
        (Finset.mem_univ k)
    · refine (hPb k).1.trans (mul_le_mul_right ?_ _)
      rw [Fin.sum_univ_two, two_mul]
      exact add_le_add (hVb 0) (hVb 1)
  rw [Fin.sum_univ_two, hK, two_mul]
  exact add_le_add (hk 0) (hk 1)

end Magnetic
