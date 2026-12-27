module

public import css_gwp.Magnetic.Helmholtz
public import css_gwp.Magnetic.HelmholtzTransport.Basic
public import css_gwp.Magnetic.Heat.HeatBounds
public import css_gwp.Magnetic.Heat.Initial
public import css_gwp.Magnetic.Analysis.H1Density

/-!
# The heat pairing identity for the Helmholtz decomposition

Let `A = B + C` be the Helmholtz decomposition in `L²(ℝ²)` and `g` bounded with compact support.
Along the heat flow `a = e^{sΔ}A`, `c = e^{sΔ}C`, `G = e^{sΔ}g`, one has
`∫ c_j ΔG = -∑_k ∫ ∂_k a_k ∂_j G`, and integrating in `s` over `(0, ∞)` gives
`|∫ C_j g| ≤ 2 ∑_k ∫₀^∞ ∫ |∂_k a_k| |∂_j G| dx ds`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic

open Magnetic.Heat Magnetic.HelmholtzTransport

/-! ### Integration by parts in `L²` -/

private noncomputable def pd (k : Fin 2) (u : Plane → ℝ) : Plane → ℝ :=
  fun x => fderiv ℝ u x (e k)

private lemma contDiff_pd {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (k : Fin 2) :
    ContDiff ℝ ∞ (pd k u) := contDiff_dirD hu (e k)

private lemma int_mul {u w : Plane → ℝ} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun x => u x * w x) := hu.integrable_mul hw

private lemma integral_mul_pd {u w : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (u2 : MemLp u 2 volume) (w2 : MemLp w 2 volume) (k : Fin 2) (du : MemLp (pd k u) 2 volume)
    (dw : MemLp (pd k w) 2 volume) :
    ∫ x, u x * pd k w x = -∫ x, pd k u x * w x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := u) (g := w) (v := e k) (int_mul du w2) (int_mul u2 dw) (int_mul u2 w2)
    (fun x _ => (hu.differentiable (by simp)).differentiableAt)
    (fun x _ => (hw.differentiable (by simp)).differentiableAt)

/-- A weak divergence equation for an `L²` field extends from test functions to smooth functions
in `H¹`. -/
private lemma weak_extend {F : Fin 2 → Plane → ℝ} (hF : ∀ k, MemLp (F k) 2 volume)
    (H : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (pd 0 ψ x * F 0 x + pd 1 ψ x * F 1 x) = 0)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ψ2 : MemLp ψ 2 volume)
    (dψ : ∀ k, MemLp (pd k ψ) 2 volume) :
    (∫ x, pd 0 ψ x * F 0 x) + ∫ x, pd 1 ψ x * F 1 x = 0 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_cutoffFn_le
  set S : Plane → ℝ := fun x => pd 0 ψ x * F 0 x + pd 1 ψ x * F 1 x with hS
  have hSi : Integrable S := (int_mul (dψ 0) (hF 0)).add (int_mul (dψ 1) (hF 1))
  set R : Plane → ℝ := fun x => ‖ψ x * F 0 x‖ + ‖ψ x * F 1 x‖ with hR
  have hRi : Integrable R := (int_mul ψ2 (hF 0)).norm.add (int_mul ψ2 (hF 1)).norm
  have hcut : ∀ n x k, |pd k (cutoffFn n) x| ≤ K / ((n : ℝ) + 1) := by
    intro n x k
    have h := (fderiv ℝ (cutoffFn n) x).le_opNorm (e k)
    rw [norm_e_eq, mul_one, Real.norm_eq_abs] at h
    exact h.trans (hK n x)
  set T : ℕ → Plane → ℝ := fun n x =>
    pd 0 (cutoffFn n) x * (ψ x * F 0 x) + pd 1 (cutoffFn n) x * (ψ x * F 1 x) with hT
  have hTb : ∀ n x, ‖T n x‖ ≤ K / ((n : ℝ) + 1) * R x := by
    intro n x
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (pd 0 (cutoffFn n) x), norm_mul (pd 1 (cutoffFn n) x), hR, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hcut n x 0) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hcut n x 1) (norm_nonneg _))
  have hTm : ∀ n, AEStronglyMeasurable (T n) volume := fun n =>
    (((contDiff_pd (cutoffFn_contDiff n) 0).continuous.aestronglyMeasurable).mul
      (int_mul ψ2 (hF 0)).aestronglyMeasurable).add
    (((contDiff_pd (cutoffFn_contDiff n) 1).continuous.aestronglyMeasurable).mul
      (int_mul ψ2 (hF 1)).aestronglyMeasurable)
  have hTi : ∀ n, Integrable (T n) := fun n =>
    (hRi.const_mul _).mono' (hTm n) (Eventually.of_forall (hTb n))
  have hchi : ∀ n, Integrable (fun x => cutoffFn n x * S x) := fun n =>
    hSi.bdd_mul (c := 1) (cutoffFn_contDiff n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (cutoffFn_nonneg n x)]; exact cutoffFn_le_one n x)
  have hsum : ∀ n, (∫ x, cutoffFn n x * S x) + ∫ x, T n x = 0 := by
    intro n
    rw [← integral_add (hchi n) (hTi n),
      ← H (fun x => cutoffFn n x * ψ x) ((cutoffFn_contDiff n).mul hψ)
        (cutoffFn_hasCompactSupport n).mul_right]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hd : ∀ k, pd k (fun x => cutoffFn n x * ψ x) x
        = cutoffFn n x * pd k ψ x + ψ x * pd k (cutoffFn n) x := by
      intro k
      simp only [pd]
      rw [fderiv_fun_mul (((cutoffFn_contDiff n).differentiable (by simp)) x)
        ((hψ.differentiable (by simp)) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
    simp only [hd, hS, hT]
    ring
  have h1 : Tendsto (fun n => ∫ x, cutoffFn n x * S x) atTop (𝓝 (∫ x, S x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖S x‖)
      (fun n => (hchi n).aestronglyMeasurable) hSi.norm (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (cutoffFn_nonneg n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFn_le_one n x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
      have : ‖x‖ ≤ (n : ℝ) + 1 := by
        have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [cutoffFn_eq_one this, one_mul]
  have h2 : Tendsto (fun n => ∫ x, T n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => K * (1 / ((n : ℝ) + 1)) * ∫ x, R x)
      (fun n => ?_) ?_
    · refine (norm_integral_le_of_norm_le (hRi.const_mul (K / ((n : ℝ) + 1)))
        (Eventually.of_forall (hTb n))).trans_eq ?_
      rw [integral_const_mul]; ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K).mul_const (∫ x, R x)
  have h3 := h1.add h2
  simp only [hsum, add_zero] at h3
  rw [← integral_add (int_mul (dψ 0) (hF 0)) (int_mul (dψ 1) (hF 1))]
  exact tendsto_nhds_unique h3 tendsto_const_nhds

/-! ### The heat flow of an `L²` function -/

private lemma adm {f : Plane → ℝ} (hf : MemLp f 2 volume) : HeatAdm f :=
  heatAdm_of_memLp one_le_two hf

private lemma smooth_heat {f : Plane → ℝ} (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (heat s f) := contDiff_heat (adm hf) hs

private lemma l2_heat {f : Plane → ℝ} (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s) :
    MemLp (heat s f) 2 volume := memLp_heat hs one_le_two le_rfl hf

private lemma l2_pd_heat {f : Plane → ℝ} (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s)
    (k : Fin 2) : MemLp (pd k (heat s f)) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_fderiv_heat_le hf.aestronglyMeasurable hs one_le_two le_rfl k).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hf))

/-- The heat flow commutes with derivatives of `H¹` functions. -/
private lemma pd_heat_comm {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (u2 : MemLp u 2 volume)
    (k : Fin 2) (du : MemLp (pd k u) 2 volume) {s : ℝ} (hs : 0 < s) :
    pd k (heat s u) = heat s (pd k u) := by
  funext x
  refine fderiv_heat_of_hasWeakPartial (adm u2) (adm du)
    ⟨u2.locallyIntegrable one_le_two, du.locallyIntegrable one_le_two, fun ψ hψ hc => ?_⟩ hs x
  simpa only [smul_eq_mul, pd] using integral_fderiv_mul_eq hψ hc hu (e k)

private lemma pd_heat_half {f : Plane → ℝ} (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s)
    (k : Fin 2) : pd k (heat s f) = heat (s / 2) (pd k (heat (s / 2) f)) := by
  have h2 : 0 < s / 2 := half_pos hs
  rw [← pd_heat_comm (smooth_heat hf h2) (l2_heat hf h2) k (l2_pd_heat hf h2 k) h2,
    heat_heat (adm hf) h2 h2, add_halves]

private lemma smooth_pd_heat {f : Plane → ℝ} (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s)
    (k : Fin 2) : ContDiff ℝ ∞ (pd k (heat s f)) := contDiff_pd (smooth_heat hf hs) k

private lemma l2_pd_pd_heat {f : Plane → ℝ} (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s)
    (j k : Fin 2) : MemLp (pd j (pd k (heat s f))) 2 volume := by
  rw [pd_heat_half hf hs k]
  exact l2_pd_heat (l2_pd_heat hf (half_pos hs) k) (half_pos hs) j

/-- The heat operator is symmetric on `L²`. -/
private lemma integral_mul_heat {f h : Plane → ℝ} (hf : MemLp f 2 volume)
    (hh : MemLp h 2 volume) {s : ℝ} (hs : 0 < s) :
    ∫ x, f x * heat s h x = ∫ y, heat s f y * h y := by
  set Φ : Plane × Plane → ℝ := fun q => heatKernel s (q.1 - q.2) * (f q.1 * h q.2) with hΦ
  have hK : Continuous fun q : Plane × Plane => heatKernel s (q.1 - q.2) :=
    (continuous_heatKernel s).comp (continuous_fst.sub continuous_snd)
  have hm : AEStronglyMeasurable Φ (volume.prod volume) :=
    hK.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_fst.mul
      hh.aestronglyMeasurable.comp_snd)
  have hm1 : AEStronglyMeasurable
      (fun q : Plane × Plane => heatKernel s (q.1 - q.2) * f q.1 ^ 2) (volume.prod volume) :=
    hK.aestronglyMeasurable.mul (hf.aestronglyMeasurable.pow 2).comp_fst
  have hm2 : AEStronglyMeasurable
      (fun q : Plane × Plane => heatKernel s (q.1 - q.2) * h q.2 ^ 2) (volume.prod volume) :=
    hK.aestronglyMeasurable.mul (hh.aestronglyMeasurable.pow 2).comp_snd
  have h1 : Integrable (fun q : Plane × Plane => heatKernel s (q.1 - q.2) * f q.1 ^ 2)
      (volume.prod volume) := by
    refine (integrable_prod_iff hm1).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact (integrable_heatKernel_sub hs x).mul_const (f x ^ 2)
    · refine hf.integrable_sq.congr (Eventually.of_forall fun x => ?_)
      have : ∀ y, ‖heatKernel s (x - y) * f x ^ 2‖ = heatKernel s (x - y) * f x ^ 2 := fun y =>
        Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg hs.le _) (sq_nonneg _))
      simp only [this]
      rw [integral_mul_const, integral_heatKernel_sub hs, one_mul]
  have h2 : Integrable (fun q : Plane × Plane => heatKernel s (q.1 - q.2) * h q.2 ^ 2)
      (volume.prod volume) := by
    refine (integrable_prod_iff' hm2).2 ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact ((integrable_heatKernel hs).comp_sub_right y).mul_const (h y ^ 2)
    · refine hh.integrable_sq.congr (Eventually.of_forall fun y => ?_)
      have : ∀ x, ‖heatKernel s (x - y) * h y ^ 2‖ = heatKernel s (x - y) * h y ^ 2 := fun x =>
        Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg hs.le _) (sq_nonneg _))
      simp only [this]
      rw [integral_mul_const, integral_sub_right_eq_self (heatKernel s) y, integral_heatKernel hs,
        one_mul]
  have hΦi : Integrable Φ (volume.prod volume) := by
    refine ((h1.add h2).div_const 2).mono' hm (Eventually.of_forall fun q => ?_)
    have hk := heatKernel_nonneg hs.le (q.1 - q.2)
    have hab : |f q.1 * h q.2| ≤ (f q.1 ^ 2 + h q.2 ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|f q.1| - |h q.2|), sq_abs (f q.1), sq_abs (h q.2)]
    rw [hΦ, norm_mul, Real.norm_of_nonneg hk, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hab hk).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  have e1 : ∫ x, f x * heat s h x = ∫ x, ∫ y, Φ (x, y) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [heat, smul_eq_mul, hΦ]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have e2 : ∫ y, heat s f y * h y = ∫ y, ∫ x, Φ (x, y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [heat, smul_eq_mul, hΦ]
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : heatKernel s (y - x) = heatKernel s (x - y) := by
      rw [← heatKernel_neg, neg_sub]
    simp only [this]
    ring
  rw [e1, e2]
  exact integral_integral_swap hΦi

private lemma lap_eq (u : Plane → ℝ) (x : Plane) :
    lap e u x = pd 0 (pd 0 u) x + pd 1 (pd 1 u) x := by
  simp only [lap, Fin.sum_univ_two]
  rfl

private lemma lap_heat_two {g : Plane → ℝ} (hg : MemLp g 2 volume) {s : ℝ} (hs : 0 < s) :
    lap e (heat (2 * s) g) = heat s (lap e (heat s g)) := by
  have h1 : heat (2 * s) g = heat s (heat s g) := by rw [heat_heat (adm hg) hs hs, two_mul]
  have h2 : ∀ k, pd k (pd k (heat (2 * s) g)) = heat s (pd k (pd k (heat s g))) := by
    intro k
    rw [h1, pd_heat_comm (smooth_heat hg hs) (l2_heat hg hs) k (l2_pd_heat hg hs k) hs,
      pd_heat_comm (smooth_pd_heat hg hs k) (l2_pd_heat hg hs k) k (l2_pd_pd_heat hg hs k k) hs]
  funext x
  have h3 : lap e (heat s g) = pd 0 (pd 0 (heat s g)) + pd 1 (pd 1 (heat s g)) :=
    funext fun y => lap_eq _ y
  rw [lap_eq, h2, h2, h3,
    heat_add (adm (l2_pd_pd_heat hg hs 0 0)) (adm (l2_pd_pd_heat hg hs 1 1)) hs]

/-! ### The identity at a fixed heat time -/

private lemma pairing_fixed_time {A B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz 2 A B C)
    {g : Plane → ℝ} (hg : MemLp g 2 volume) (j : Fin 2) {s : ℝ} (hs : 0 < s) :
    ∫ x, C j x * lap e (heat (2 * s) g) x
      = -((∫ x, pd 0 (heat s (A 0)) x * pd j (heat s g) x)
        + ∫ x, pd 1 (heat s (A 1)) x * pd j (heat s g) x) := by
  have hB := h.memLp_df
  have hC := h.memLp_cf
  have hA : ∀ k, MemLp (A k) 2 volume := fun k =>
    ((hB k).add (hC k)).ae_eq (h.add k).symm
  set G := heat s g with hG
  set c : Fin 2 → Plane → ℝ := fun k => heat s (C k) with hc
  set b : Fin 2 → Plane → ℝ := fun k => heat s (B k) with hb
  set a : Fin 2 → Plane → ℝ := fun k => heat s (A k) with ha
  have Gs : ContDiff ℝ ∞ G := smooth_heat hg hs
  have G2 : MemLp G 2 volume := l2_heat hg hs
  have dG : ∀ k, MemLp (pd k G) 2 volume := fun k => l2_pd_heat hg hs k
  have ddG : ∀ i k, MemLp (pd i (pd k G)) 2 volume := fun i k => l2_pd_pd_heat hg hs i k
  have sdG : ∀ k, ContDiff ℝ ∞ (pd k G) := fun k => contDiff_pd Gs k
  have cs : ∀ k, ContDiff ℝ ∞ (c k) := fun k => smooth_heat (hC k) hs
  have c2 : ∀ k, MemLp (c k) 2 volume := fun k => l2_heat (hC k) hs
  have dc : ∀ i k, MemLp (pd i (c k)) 2 volume := fun i k => l2_pd_heat (hC k) hs i
  -- the heat flow preserves the weak equations
  have hker : ∀ x : Plane, ∀ F : Fin 2 → Plane → ℝ, (∀ k, MemLp (F k) 2 volume) →
      (∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ y, (pd 0 ψ y * F 0 y + pd 1 ψ y * F 1 y) = 0) →
      pd 0 (heat s (F 0)) x + pd 1 (heat s (F 1)) x = 0 := by
    intro x F hF H
    set ψ : Plane → ℝ := fun y => heatKernel s (x - y) with hψ
    have hψs : ContDiff ℝ ∞ ψ :=
      (contDiff_heatKernel s).comp (contDiff_const.sub contDiff_id)
    have hψd : ∀ k, pd k ψ = fun y => -dHeatKernel k s (x - y) := by
      intro k
      funext y
      have h1 : HasFDerivAt ψ
          ((fderiv ℝ (heatKernel s) (x - y)).comp (-ContinuousLinearMap.id ℝ Plane)) y :=
        (((contDiff_heatKernel s).differentiable (by simp)) (x - y)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).const_sub x)
      simp only [pd]
      rw [h1.fderiv]
      simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
        neg_apply, fderiv_heatKernel hs]
    have mp := Measure.measurePreserving_sub_left (volume : Measure Plane) x
    have ψ2 : MemLp ψ 2 volume := by
      have : MemLp (heatKernel s) 2 volume :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
          ((eLpNorm_heatKernel_le hs one_le_two).trans_lt ENNReal.ofReal_lt_top)
      exact this.comp_measurePreserving mp
    have dψ : ∀ k, MemLp (pd k ψ) 2 volume := by
      intro k
      have : MemLp (dHeatKernel k s) 2 volume :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
          ((eLpNorm_dHeatKernel_le hs k one_le_two).trans_lt ENNReal.ofReal_lt_top)
      rw [hψd]
      exact (this.comp_measurePreserving mp).neg
    have key := weak_extend hF H hψs ψ2 dψ
    have hd : ∀ k, pd k (heat s (F k)) x = -∫ y, pd k ψ y * F k y := by
      intro k
      rw [show pd k (heat s (F k)) x = dheat k s (F k) x from
        fderiv_heat_apply (adm (hF k)) hs x k, hψd]
      simp only [dheat, smul_eq_mul, neg_mul, integral_neg, neg_neg]
    rw [hd, hd]
    linear_combination -key
  have hdiv : ∀ x, pd 0 (b 0) x + pd 1 (b 1) x = 0 := fun x =>
    hker x B hB h.div_free
  have hcurl : ∀ x, pd 0 (c 1) x = pd 1 (c 0) x := by
    intro x
    have := hker x ![C 1, -C 0] (fun k => by fin_cases k; exacts [hC 1, (hC 0).neg])
      (fun ψ hψ hcs => by
        rw [← h.curl_free ψ hψ hcs]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [pd, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply]
        ring)
    have e1 : heat s (-C 0) = -c 0 := funext fun y => heat_neg (C 0) s y
    have e2 : ∀ y, pd 1 (-c 0) y = -pd 1 (c 0) y := fun y => by
      simp only [pd, fderiv_neg, neg_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e1, e2] at this
    change pd 0 (c 1) x + -pd 1 (c 0) x = 0 at this
    linarith
  have hcurl' : ∀ i k, pd i (c k) = pd k (c i) := by
    intro i k
    funext x
    fin_cases i <;> fin_cases k
    exacts [rfl, hcurl x, (hcurl x).symm, rfl]
  have hsplit : ∀ k, a k = b k + c k := by
    intro k
    funext x
    have : heat s (A k) x = heat s (B k + C k) x := by
      refine integral_congr_ae ?_
      have := (Measure.measurePreserving_sub_left (volume : Measure Plane) x)
      filter_upwards [h.add k] with y hy
      rw [hy]; rfl
    rw [ha, hb, hc]
    simp only [Pi.add_apply]
    rw [this, heat_add (adm (hB k)) (adm (hC k)) hs]
  have hsum : ∀ x, pd 0 (c 0) x + pd 1 (c 1) x = pd 0 (a 0) x + pd 1 (a 1) x := by
    intro x
    have hd : ∀ k, pd k (a k) x = pd k (b k) x + pd k (c k) x := by
      intro k
      simp only [pd]
      rw [hsplit k, fderiv_add (((smooth_heat (hB k) hs).differentiable (by simp)) x)
        (((cs k).differentiable (by simp)) x)]
      rfl
    rw [hd, hd]
    linear_combination -hdiv x
  -- self-adjointness
  have hlapm : MemLp (lap e G) 2 volume := by
    rw [show lap e G = pd 0 (pd 0 G) + pd 1 (pd 1 G) from funext fun y => lap_eq _ y]
    exact (ddG 0 0).add (ddG 1 1)
  rw [lap_heat_two hg hs, integral_mul_heat (hC j) hlapm hs]
  change ∫ x, c j x * lap e G x = _
  have step : ∀ k, ∫ x, c j x * pd k (pd k G) x = -∫ x, pd k (c k) x * pd j G x := by
    intro k
    rw [integral_mul_pd (cs j) (sdG k) (c2 j) (dG k) k (dc k j) (ddG k k), hcurl' k j,
      ← integral_mul_pd (cs k) (sdG k) (c2 k) (dG k) j (dc j k) (ddG j k)]
    have hsym : pd j (pd k G) = pd k (pd j G) := funext fun x => dirD_comm Gs x _ _
    rw [hsym, integral_mul_pd (cs k) (sdG j) (c2 k) (dG j) k (dc k k) (ddG k j)]
  have e1 : ∫ x, c j x * lap e G x
      = (∫ x, c j x * pd 0 (pd 0 G) x) + ∫ x, c j x * pd 1 (pd 1 G) x := by
    rw [← integral_add (int_mul (c2 j) (ddG 0 0)) (int_mul (c2 j) (ddG 1 1))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [lap_eq]; ring)
  have da : ∀ k, MemLp (pd k (a k)) 2 volume := fun k => l2_pd_heat (hA k) hs k
  change _ = -((∫ x, pd 0 (a 0) x * pd j G x) + ∫ x, pd 1 (a 1) x * pd j G x)
  rw [e1, step, step, ← neg_add, neg_inj,
    ← integral_add (int_mul (dc 0 0) (dG j)) (int_mul (dc 1 1) (dG j)),
    ← integral_add (int_mul (da 0) (dG j)) (int_mul (da 1) (dG j))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [← add_mul, hsum]

/-! ### Integration in the heat time -/

private lemma measurable_slice {f g : Plane → ℝ} (hf : HeatAdm f) (hg : HeatAdm g)
    (k j : Fin 2) :
    AEMeasurable (fun t => ∫⁻ x, ‖pd k (heat t f) x‖ₑ * ‖pd j (heat t g) x‖ₑ)
      (volume.restrict (Ioi 0)) := by
  have hm : ∀ (f : Plane → ℝ), HeatAdm f → ∀ k : Fin 2,
      AEStronglyMeasurable (fun q : ℝ × Plane => dheat k q.1 f q.2)
        ((volume.restrict (Ioi 0)).prod volume) := by
    intro f hf k
    rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict]
    exact (contDiffOn_dheat hf k).continuousOn.aestronglyMeasurable
      (measurableSet_Ioi.prod MeasurableSet.univ)
  refine (((hm f hf k).eNorm.mul (hm g hg j).eNorm).lintegral_prod_right').congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine lintegral_congr fun x => ?_
  simp only [pd, Pi.mul_apply, fderiv_heat_apply hf ht, fderiv_heat_apply hg ht]

private lemma eLpNorm_lap_heat_le {g : Plane → ℝ} (hg : MemLp g 2 volume) {s : ℝ} (hs : 0 < s) :
    eLpNorm (lap e (heat (2 * s) g)) 2 volume
      ≤ ENNReal.ofReal (8 * s⁻¹) * eLpNorm g 2 volume := by
  have h1 : heat (2 * s) g = heat s (heat s g) := by rw [heat_heat (adm hg) hs hs, two_mul]
  have h2 : ∀ k, eLpNorm (pd k (pd k (heat (2 * s) g))) 2 volume
      ≤ ENNReal.ofReal (4 * s⁻¹) * eLpNorm g 2 volume := by
    intro k
    rw [h1, pd_heat_comm (smooth_heat hg hs) (l2_heat hg hs) k (l2_pd_heat hg hs k) hs]
    have e1 := eLpNorm_fderiv_heat_le (l2_pd_heat hg hs k).aestronglyMeasurable hs one_le_two
      le_rfl k
    have e2 := eLpNorm_fderiv_heat_le hg.aestronglyMeasurable hs one_le_two le_rfl k
    rw [sub_self, sub_zero] at e1 e2
    refine e1.trans ((mul_le_mul_right e2 _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have : s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ) = s⁻¹ := by
      rw [← Real.rpow_add hs, ← Real.rpow_neg_one]
      norm_num
    linear_combination 4 * this
  have h3 : lap e (heat (2 * s) g)
      = pd 0 (pd 0 (heat (2 * s) g)) + pd 1 (pd 1 (heat (2 * s) g)) :=
    funext fun y => lap_eq _ y
  rw [h3]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add (h2 0) (h2 1)).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

private lemma enorm_integral_mul_le_L2 {f h : Plane → ℝ} (hf : AEStronglyMeasurable f volume)
    (hh : AEStronglyMeasurable h volume) :
    ‖∫ x, f x * h x‖ₑ ≤ eLpNorm f 2 volume * eLpNorm h 2 volume := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume) hf hh
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hh)] at this
  simpa only [Pi.smul_apply', smul_eq_mul] using this

private lemma pairing_interval {A B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz 2 A B C)
    {g : Plane → ℝ} (hg : MemLp g 2 volume) (j : Fin 2) {M : Fin 2 → ℝ≥0∞}
    (hM : ∀ k, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
      ‖pd k (heat t (A k)) x‖ₑ * ‖pd j (heat t g) x‖ₑ ≤ M k)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht : t0 ≤ t1) :
    ‖(∫ y, C j y * heat (2 * t1) g y) - ∫ y, C j y * heat (2 * t0) g y‖ₑ
      ≤ 2 * (M 0 + M 1) := by
  have hC := h.memLp_cf j
  have hA : ∀ k, MemLp (A k) 2 volume := fun k =>
    ((h.memLp_df k).add (h.memLp_cf k)).ae_eq (h.add k).symm
  set W : ℝ → Plane → ℝ := fun s y => heatOp (kernDt 1) g s y with hW
  have hderiv : ∀ s, 0 < s → ∀ y, HasDerivAt (fun s => heat s g y) (W s y) s := by
    intro s hs y
    have h1 := ((hasFDerivAt_heatOp (adm hg) 1 (q := (s, y)) hs).comp s
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) s y)).hasDerivAt
    exact (h1.congr_deriv (by simp [hW, Fin.sum_univ_two])).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (heatOp_one g s y).symm)
  have hWlap : ∀ s, 0 < s → W s = lap e (heat s g) := by
    intro s hs
    funext y
    exact (hderiv s hs y).unique (hasDerivAt_heat_time (adm hg) hs y)
  have hpos : ∀ s ∈ Icc t0 t1, 0 < s := fun s hs => ht0.trans_le hs.1
  have hWcont : ContinuousOn (fun q : Plane × ℝ => W (2 * q.2) q.1) (univ ×ˢ Ioi 0) := by
    refine (contDiffOn_heatOp (adm hg) (kernDt 1)).continuousOn.comp
      (f := fun q : Plane × ℝ => (2 * q.2, q.1))
      ((continuous_const.mul continuous_snd).prodMk continuous_fst).continuousOn fun q hq => ?_
    exact ⟨mul_pos two_pos hq.2, mem_univ _⟩
  set F : Plane → ℝ → ℝ := fun y s => C j y * (2 * W (2 * s) y) with hF
  set ν : Measure ℝ := volume.restrict (Ioc t0 t1) with hν
  have hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod ν) := by
    refine hC.aestronglyMeasurable.comp_fst.mul (aestronglyMeasurable_const.mul ?_)
    rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), hν, Measure.prod_restrict]
    exact (hWcont.mono (Set.prod_mono subset_rfl (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht0.le)))).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hWl2 : ∀ s, t0 ≤ s → eLpNorm (W (2 * s)) 2 volume
      ≤ ENNReal.ofReal (8 * t0⁻¹) * eLpNorm g 2 volume := by
    intro s hs
    have hs0 := ht0.trans_le hs
    rw [hWlap _ (by positivity)]
    refine (eLpNorm_lap_heat_le hg hs0).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
  have hgfin : eLpNorm g 2 volume < ⊤ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hg
  have hCfin : eLpNorm (C j) 2 volume < ⊤ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hC
  have hWm : ∀ s, 0 < s → MemLp (W (2 * s)) 2 volume := by
    intro s hs
    have h2 : 0 < 2 * s := by positivity
    rw [hWlap _ h2, show lap e (heat (2 * s) g)
      = pd 0 (pd 0 (heat (2 * s) g)) + pd 1 (pd 1 (heat (2 * s) g)) from
      funext fun y => lap_eq _ y]
    exact (l2_pd_pd_heat hg h2 0 0).add (l2_pd_pd_heat hg h2 1 1)
  have hFi : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine (integrable_prod_iff' hFm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact int_mul hC ((hWm s (ht0.trans hs.1)).const_mul 2)
    · set K : ℝ≥0∞ := eLpNorm (C j) 2 volume
        * (2 * (ENNReal.ofReal (8 * t0⁻¹) * eLpNorm g 2 volume)) with hK
      have hKt : K ≠ ⊤ := ENNReal.mul_ne_top hCfin.ne
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgfin.ne))
      refine Integrable.mono' (integrable_const K.toReal)
        hFm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 := ht0.trans hs.1
      have hi : Integrable (fun y => F y s) := int_mul hC ((hWm s hs0).const_mul 2)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine (ENNReal.ofReal_le_iff_le_toReal hKt).1 ?_
      change ENNReal.ofReal (∫ y, ‖F y s‖) ≤ K
      rw [ofReal_integral_norm_eq_lintegral_eNorm hi,
        ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
      have h2W : MemLp (fun y => 2 * W (2 * s) y) 2 volume := (hWm s hs0).const_mul 2
      have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume)
        h2W.aestronglyMeasurable hC.aestronglyMeasurable
      rw [show (fun y => F y s) = (fun y => 2 * W (2 * s) y) • C j from
        funext fun y => by simp only [hF, Pi.smul_apply', smul_eq_mul, mul_comm]]
      refine this.trans ?_
      rw [mul_comm, hK]
      refine mul_le_mul_right ?_ _
      rw [show (fun y => 2 * W (2 * s) y) = (2 : ℝ) • W (2 * s) from rfl,
        eLpNorm_const_smul]
      refine mul_le_mul' (le_of_eq ?_) (hWl2 s hs.1.le)
      rw [← ofReal_norm, Real.norm_two, ENNReal.ofReal_ofNat]
  have hftc : ∀ y, heat (2 * t1) g y - heat (2 * t0) g y = ∫ s, 2 * W (2 * s) y ∂ν := by
    intro y
    have hd : ∀ s ∈ uIcc t0 t1,
        HasDerivAt (fun s => heat (2 * s) g y) (2 * W (2 * s) y) s := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      have h1 := (hderiv (2 * s) (mul_pos two_pos (hpos s hs)) y).comp s
        ((hasDerivAt_id s).const_mul 2)
      exact h1.congr_deriv (by ring)
    have hcont : ContinuousOn (fun s => 2 * W (2 * s) y) (uIcc t0 t1) := by
      rw [uIcc_of_le ht]
      exact continuousOn_const.mul (hWcont.comp (f := fun s : ℝ => (y, s))
        (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨mem_univ _, hpos s hs⟩)
    rw [hν, ← intervalIntegral.integral_of_le ht]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable).symm
  have hint : ∀ t, 0 < t → Integrable (fun y => C j y * heat (2 * t) g y) := fun t ht =>
    int_mul hC (l2_heat hg (by positivity))
  have hI : (∫ y, C j y * heat (2 * t1) g y) - ∫ y, C j y * heat (2 * t0) g y
      = ∫ s, (∫ y, F y s) ∂ν := by
    rw [← integral_sub (hint t1 (ht0.trans_le ht)) (hint t0 ht0), ← integral_integral_swap hFi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF]
    rw [integral_const_mul, ← hftc y, mul_sub]
  set Q : Fin 2 → ℝ → ℝ≥0∞ := fun k t =>
    ∫⁻ x, ‖pd k (heat t (A k)) x‖ₑ * ‖pd j (heat t g) x‖ₑ with hQ
  have hbound : ∀ s, 0 < s → ‖∫ y, F y s‖ₑ ≤ 2 * (Q 0 s + Q 1 s) := by
    intro s hs
    have h1 : ∫ y, F y s = 2 * ∫ y, C j y * lap e (heat (2 * s) g) y := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hF, hWlap (2 * s) (by positivity)]
      ring
    have h2 : ∀ k, ‖∫ x, pd k (heat s (A k)) x * pd j (heat s g) x‖ₑ ≤ Q k s := fun k => by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      simp only [hQ, eNorm_mul]
    rw [h1, pairing_fixed_time h hg j hs, eNorm_mul, eNorm_neg,
      show ‖(2 : ℝ)‖ₑ = 2 by rw [← ofReal_norm, Real.norm_two, ENNReal.ofReal_ofNat]]
    exact mul_le_mul_right ((eNorm_add_le _ _).trans (add_le_add (h2 0) (h2 1))) _
  have hQm : ∀ k, AEMeasurable (Q k) (volume.restrict (Ioi 0)) := fun k =>
    measurable_slice (adm (hA k)) (adm hg) k j
  rw [hI]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hsub : Ioc t0 t1 ⊆ Ioi 0 := fun s hs => ht0.trans hs.1
  calc ∫⁻ s, ‖∫ y, F y s‖ₑ ∂ν
      ≤ ∫⁻ s, 2 * (Q 0 s + Q 1 s) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hbound s (hsub hs)
    _ ≤ ∫⁻ s in Ioi 0, 2 * (Q 0 s + Q 1 s) := lintegral_mono_set hsub
    _ = 2 * ((∫⁻ s in Ioi 0, Q 0 s) + ∫⁻ s in Ioi 0, Q 1 s) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left' (hQm 0)]
    _ ≤ 2 * (M 0 + M 1) := mul_le_mul_right (add_le_add (hM 0) (hM 1)) _

/-! ### The two limits -/

private lemma tendsto_eLpNorm_heat_sub_real {g : Plane → ℝ} (hg : MemLp g 2 volume) :
    Tendsto (fun s : ℝ => eLpNorm (heat s g - g) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  have hgc : MemLp (fun x => (g x : ℂ)) 2 volume := hg.ofReal
  refine (tendsto_eLpNorm_heat_sub hgc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h1 : ∀ x, heat s (fun x => (g x : ℂ)) x = ((heat s g x : ℝ) : ℂ) := fun x =>
    heat_clm (adm hg) Complex.ofRealCLM hs x
  refine eLpNorm_congr_norm_ae
    ((memLp_heat hs one_le_two le_rfl hgc).aestronglyMeasurable.sub hgc.aestronglyMeasurable)
    ((l2_heat hg hs).aestronglyMeasurable.sub hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, h1, ← Complex.ofReal_sub, Complex.norm_real]

/-- **The heat pairing estimate.** If `A = B + C` is the Helmholtz decomposition in `L²` and `g`
is in `L¹ ∩ L²`, then `|∫ C_j g| ≤ 2 ∑_k ∫₀^∞ ∫ |∂_k e^{tΔ} A_k| |∂_j e^{tΔ} g| dx dt`. -/
theorem IsHelmholtz.enorm_integral_cf_mul_le {A B C : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz 2 A B C) {g : Plane → ℝ} (hg1 : MemLp g 1 volume) (hg : MemLp g 2 volume)
    (j : Fin 2) {M : Fin 2 → ℝ≥0∞}
    (hM : ∀ k, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
      ‖fderiv ℝ (heat t (A k)) x (e k)‖ₑ * ‖fderiv ℝ (heat t g) x (e j)‖ₑ ≤ M k) :
    ‖∫ x, C j x * g x‖ₑ ≤ 2 * ∑ k, M k := by
  have hC := h.memLp_cf j
  have hCfin : eLpNorm (C j) 2 volume ≠ ⊤ :=
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hC).ne
  set u : ℝ → ℝ := fun t => ∫ y, C j y * heat (2 * t) g y with hu
  set t0 : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht0
  set t1 : ℕ → ℝ := fun n => (n : ℝ) + 1 with ht1
  have ht0p : ∀ n, 0 < t0 n := fun n => by positivity
  have ht01 : ∀ n, t0 n ≤ t1 n := by
    intro n
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
    exact le_trans (by rw [ht0]; exact (div_le_one (by positivity)).2 h1) h1
  have hlim0 : Tendsto (fun n => u (t0 n)) atTop (𝓝 (∫ x, C j x * g x)) := by
    have h2 : Tendsto (fun n => 2 * t0 n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mul_pos two_pos (ht0p n)⟩
      simpa only [ht0, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    have h3 : Tendsto (fun n => eLpNorm (C j) 2 volume
        * eLpNorm (heat (2 * t0 n) g - g) 2 volume) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul ((tendsto_eLpNorm_heat_sub_real hg).comp h2)
        (Or.inr hCfin)
      simpa only [mul_zero, Function.comp_def] using this
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun n => ?_
    have hl := l2_heat hg (mul_pos two_pos (ht0p n))
    rw [eDist_eq_eNorm_sub, hu]
    simp only
    have i1 : Integrable (fun x => C j x * heat (2 * t0 n) g x) := int_mul hC hl
    have i2 : Integrable (fun x => C j x * g x) := int_mul hC hg
    have e : (∫ x, C j x * heat (2 * t0 n) g x) - (∫ x, C j x * g x)
        = ∫ x, C j x * (heat (2 * t0 n) g - g) x := by
      rw [← integral_sub i1 i2]
      simp only [Pi.sub_apply, mul_sub]
    rw [e]
    exact enorm_integral_mul_le_L2 hC.aestronglyMeasurable (hl.sub hg).aestronglyMeasurable
  have hlim1 : Tendsto (fun n => u (t1 n)) atTop (𝓝 0) := by
    have hg1fin : eLpNorm g 1 volume ≠ ⊤ :=
      ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).1 hg1).ne
    have h3 : Tendsto (fun n => eLpNorm (C j) 2 volume
        * (ENNReal.ofReal ((2 * t1 n) ^ (-(1 / 2) : ℝ)) * eLpNorm g 1 volume)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n => (2 * t1 n) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (Tendsto.const_mul_atTop two_pos
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      have h5 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h4) (Or.inr hg1fin)
      rw [ENNReal.ofReal_zero, zero_mul] at h5
      have h6 := ENNReal.Tendsto.const_mul h5 (Or.inr hCfin)
      rwa [mul_zero] at h6
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun n => ?_
    have h2 : 0 < 2 * t1 n := by positivity
    rw [edist_zero_right]
    refine (enorm_integral_mul_le_L2 hC.aestronglyMeasurable
      (l2_heat hg h2).aestronglyMeasurable).trans (mul_le_mul_right ?_ _)
    refine (eLpNorm_heat_le hg.aestronglyMeasurable h2 le_rfl one_le_two).trans_eq ?_
    congr 3
    norm_num
  have hlim := (hlim1.sub hlim0).eNorm
  rw [zero_sub, eNorm_neg] at hlim
  refine le_of_tendsto' hlim fun n => ?_
  rw [Fin.sum_univ_two]
  exact pairing_interval h hg j hM (ht0p n) (ht01 n)

end Magnetic
