module

public import css_gwp.Picard.LinearEvolution.Bounds
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import css_gwp.Magnetic.Covariant.IterD

/-!
# The limit of the regularised solutions (auxiliary file for `LinearEvolution`)

The regularised solutions converge, with all spatial derivatives, uniformly on `[0, T] × ℝ²`.
The time slices of the limit belong to `H^∞`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LinEvo

/-- `‖ρ_n ⋆ u - u‖_{H^k} ≤ (n+1)⁻¹ C ‖u‖_{H^{k+1}}`. -/
lemma wsum_conv_sub_le (n k : ℕ) {u : Plane → ℂ} (hu : Hinf u) :
    wsum k (fun x => mollify (mrho n) u x - u x) ≤
      ((n : ℝ) + 1)⁻¹ * (2 * (words k).card * wsum (k + 1) u) := by
  set ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hterm : ∀ J ∈ words k, nrm (iterD e J fun x => mollify (mrho n) u x - u x)
      ≤ ε * (2 * wsum (k + 1) u) := by
    intro J hJ
    have hw := hinf_iterD hu J
    have hJk := mem_words.1 hJ
    have e1 : (iterD e J fun x => mollify (mrho n) u x - u x)
        = fun x => mollify (mrho n) (iterD e J u) x - iterD e J u x := by
      rw [iterD_fun_sub (hinf_conv_mol n hu).1 hu.1, iterD_conv_hinf (kernel_mrho n) hu]
    have hd : ∀ j, nrm (pd j (iterD e J u)) ≤ wsum (k + 1) u := fun j => by
      have : pd j (iterD e J u) = iterD e (j :: J) u := rfl
      rw [this]
      exact nrm_iterD_le_wsum (by simpa using hJk) u
    rw [e1]
    have b1 := (nrm_conv_sub_le n hw).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hd 0) (hd 1)) (by positivity : (0 : ℝ) ≤ ε))
    linear_combination b1
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Triangle inequality for `wsum`. -/
lemma wsum_add_le {u w : Plane → ℂ} (hu : Hinf u) (hw : Hinf w) (k : ℕ) :
    wsum k (fun x => u x + w x) ≤ wsum k u + wsum k w := by
  unfold wsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [iterD_fun_add hu.1 hw.1]
  exact nrm_add_le (hinf_memLp (hinf_iterD hu J)) (hinf_memLp (hinf_iterD hw J))

/-- `‖L w‖_{H^k} ≤ C ‖w‖_{H^{k+2}}`. -/
lemma wsum_Lop_le {κ : ℂ} {b : Fin 2 → Plane → ℝ} {c w : Plane → ℂ} {M : ℝ}
    (h : ∀ n, ∃ M, OpBound n M b c) (hw : Hinf w) {k : ℕ} (hM : OpBound k M b c) :
    wsum k (Lop κ b c w) ≤ (words k).card * (2 * ‖κ‖ + 5 * 2 ^ k * M) * wsum (k + 2) w := by
  refine (Finset.sum_le_sum fun J hJ =>
    nrm_iterD_Lop_le h hw hM (mem_words.1 hJ)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- `(n + 1)⁻¹ → 0`. -/
lemma tendsto_eps : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- A sequence with a bound which tends to zero with `n, m` is uniformly Cauchy. -/
lemma uniformCauchySeqOn_of_le {α : Type*} {F : ℕ → α → ℂ} {s : Set α} {β : ℝ → ℝ}
    (hβ : Tendsto β (𝓝 0) (𝓝 0))
    (h : ∀ n m, ∀ z ∈ s, ‖F n z - F m z‖ ≤ β (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹)) :
    UniformCauchySeqOn F atTop s := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro δ hδ
  have h0 : Tendsto (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1)⁻¹ + ((p.2 : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa using (tendsto_eps.comp tendsto_fst).add (tendsto_eps.comp tendsto_snd)
  have h1 := (hβ.comp h0).eventually (gt_mem_nhds hδ)
  obtain ⟨⟨N1, N2⟩, hN⟩ := eventually_atTop.1 h1
  refine ⟨max N1 N2, fun m hm n hn z hz => ?_⟩
  rw [dist_eq_norm]
  exact (h m n z hz).trans_lt
    (hN (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩)

namespace Data

variable (d : Data)

/-! ### Uniform convergence -/

/-- A uniform bound of the `H^N` norms of the regularised solutions. -/
@[expose] noncomputable def S (N : ℕ) : ℝ := Classical.choose (d.exists_bound N)

/-- The uniform bound `S N` is nonnegative. -/
lemma S_nonneg (N : ℕ) : 0 ≤ d.S N := (Classical.choose_spec (d.exists_bound N)).1

/-- `‖u_n(t)‖_{H^N} ≤ S N`. -/
lemma wsum_le_S (N n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (wsum N fun x => d.uJ n [] (t, x)) ≤ d.S N :=
  (Classical.choose_spec (d.exists_bound N)).2 n t ht

/-- `‖∂_J u_n(t)‖₂ ≤ S |J|`. -/
lemma nrm_uJ_le (n : ℕ) (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (nrm fun x => d.uJ n J (t, x)) ≤ d.S J.length := by
  rw [← d.iterD_uJ n ht]
  exact (nrm_iterD_le_wsum le_rfl _).trans (d.wsum_le_S _ n ht)

/-- The `L²` distance of `∂_J u_n` and `∂_J u_m` tends to zero, uniformly in time. -/
lemma exists_nrm_diff_le (J : List (Fin 2)) : ∃ β : ℝ → ℝ, Continuous β ∧ β 0 = 0 ∧
    ∀ n m, ∀ t ∈ Icc 0 d.T,
      (nrm fun x => d.uJ n J (t, x) - d.uJ m J (t, x))
        ≤ β (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) := by
  obtain ⟨Q, hQ, h⟩ := d.exists_cauchy
  set K : ℝ := 2 * d.S (J.reverse ++ J).length with hK
  refine ⟨fun ε => Real.sqrt (Real.sqrt (Q * ε) * K), by fun_prop, by simp, fun n m t ht => ?_⟩
  have hn := d.hinf_uJ_nil n ht
  have hm := d.hinf_uJ_nil m ht
  have hδ := hinf_sub hn hm
  have e1 : ∀ I : List (Fin 2), (iterD e I fun x => d.uJ n [] (t, x) - d.uJ m [] (t, x))
      = fun x => d.uJ n I (t, x) - d.uJ m I (t, x) := fun I => by
    rw [iterD_fun_sub hn.1 hm.1, d.iterD_uJ n ht, d.iterD_uJ m ht]
  have h1 := nrm_iterD_sq_le J hδ
  rw [e1, e1] at h1
  have h2 : (nrm fun x => d.uJ n [] (t, x) - d.uJ m [] (t, x))
      ≤ Real.sqrt (Q * (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹)) :=
    Real.le_sqrt_of_sq_le (h n m t ht)
  have h3 : (nrm fun x => d.uJ n (J.reverse ++ J) (t, x) - d.uJ m (J.reverse ++ J) (t, x))
      ≤ K := by
    have a := hinf_memLp (d.hinf_uJ n ht (J.reverse ++ J))
    have b := hinf_memLp (d.hinf_uJ m ht (J.reverse ++ J))
    have hneg : (nrm fun x => -d.uJ m (J.reverse ++ J) (t, x))
        = nrm fun x => d.uJ m (J.reverse ++ J) (t, x) :=
      congrArg ENNReal.toReal (eLpNorm_neg (fun x => d.uJ m (J.reverse ++ J) (t, x)) 2 volume)
    have b' : MemLp (fun x => -d.uJ m (J.reverse ++ J) (t, x)) 2 volume := b.neg
    have h4 := nrm_add_le a b'
    rw [hneg] at h4
    simp only [← sub_eq_add_neg] at h4
    have c1 := d.nrm_uJ_le n (J.reverse ++ J) ht
    have c2 := d.nrm_uJ_le m (J.reverse ++ J) ht
    linarith
  exact Real.le_sqrt_of_sq_le
    (h1.trans (mul_le_mul h2 h3 (nrm_nonneg _) (Real.sqrt_nonneg _)))

/-- `∂_J u_n` is uniformly Cauchy on `[0, T] × ℝ²`. -/
lemma uniformCauchy_uJ (J : List (Fin 2)) :
    UniformCauchySeqOn (fun n => d.uJ n J) atTop (Icc 0 d.T ×ˢ univ) := by
  obtain ⟨CA, hCA, hA⟩ := exists_norm_le_wsum
  have h := fun I : List (Fin 2) => d.exists_nrm_diff_le (I ++ J)
  choose β hβc hβ0 hβ using h
  have hβt : ∀ I, Tendsto (β I) (𝓝 0) (𝓝 0) := fun I => by
    simpa only [hβ0 I] using (hβc I).tendsto 0
  refine uniformCauchySeqOn_of_le (β := fun ε => CA * ∑ I ∈ words 2, β I ε) ?_ ?_
  · have h0 : Tendsto (fun ε => CA * ∑ I ∈ words 2, β I ε) (𝓝 0)
        (𝓝 (CA * ∑ _I ∈ words 2, (0 : ℝ))) :=
      (tendsto_finsetSum _ fun I _ => hβt I).const_mul CA
    simpa using h0
  rintro n m ⟨t, x⟩ ⟨ht, -⟩
  have hn := d.hinf_uJ n ht J
  have hm := d.hinf_uJ m ht J
  refine (hA _ (hinf_sub hn hm) x).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) hCA)
  have e1 : (iterD e I fun x => d.uJ n J (t, x) - d.uJ m J (t, x))
      = fun x => d.uJ n (I ++ J) (t, x) - d.uJ m (I ++ J) (t, x) := by
    rw [iterD_fun_sub hn.1 hm.1, ← d.iterD_uJ n ht J, ← d.iterD_uJ m ht J, ← iterD_append,
      ← iterD_append, d.iterD_uJ n ht, d.iterD_uJ m ht]
  rw [e1]
  exact hβ I n m t ht

/-- The limit of `∂_J u_n`. -/
@[expose] noncomputable def V (J : List (Fin 2)) (z : HPlane) : ℂ :=
  limUnder atTop fun n => d.uJ n J z

/-- `∂_J u_n → V_J` uniformly on `[0, T] × ℝ²`. -/
lemma tendstoUniformlyOn_uJ (J : List (Fin 2)) :
    TendstoUniformlyOn (fun n => d.uJ n J) (d.V J) atTop (Icc 0 d.T ×ˢ univ) := by
  have h := d.uniformCauchy_uJ J
  refine h.tendstoUniformlyOn_of_tendsto fun z hz => ?_
  exact (h.cauchySeq hz).tendsto_limUnder

/-- Pointwise convergence of `∂_J u_n`. -/
lemma tendsto_uJ (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : Plane) :
    Tendsto (fun n => d.uJ n J (t, x)) atTop (𝓝 (d.V J (t, x))) :=
  (d.tendstoUniformlyOn_uJ J).tendsto_at ⟨ht, mem_univ x⟩

/-- `(t, x) ↦ (∂_J ρ_n ⋆ H(t))(x)` is continuous if `H` is continuous in `L²`. -/
lemma continuousOn_kf (n : ℕ) (J : List (Fin 2)) {H : ℝ → E2} (hH : ContinuousOn H (Icc 0 d.T)) :
    ContinuousOn (fun z : HPlane => kf n J (H z.1) z.2) (Icc 0 d.T ×ˢ univ) := by
  obtain ⟨CA, hCA, hA⟩ := exists_norm_le_wsum
  set C : ℝ := CA * ∑ I ∈ words 2, ‖Kop n (I ++ J)‖ with hC
  have hb : ∀ (g : E2) (x : Plane), ‖kf n J g x‖ ≤ C * ‖g‖ := by
    intro g x
    have hi : Hinf (kf n J g) := by
      rw [← iterD_kf_nil]; exact hinf_iterD (hinf_kf_nil n g) J
    refine (hA _ hi x).trans ?_
    rw [hC, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) hCA
    have e1 : iterD e I (kf n J g) = kf n (I ++ J) g := by
      rw [← iterD_kf_nil n J, ← iterD_append, iterD_kf_nil]
    have e2 : nrm (kf n (I ++ J) g) = ‖Kop n (I ++ J) g‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_Kop n (I ++ J) g)]; rfl
    rw [e1, e2]
    exact (Kop n (I ++ J)).le_opNorm g
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hsub : ∀ (g g' : E2) (y : Plane), kf n J (g - g') y = kf n J g y - kf n J g' y := by
    intro g g' y
    obtain ⟨L, hL⟩ := exists_evalCLM ((kernel_mrho n).wk J) y
    change mollify (wk (mrho n) J) (g - g' : E2) y
      = mollify (wk (mrho n) J) g y - mollify (wk (mrho n) J) g' y
    rw [← hL, ← hL, ← hL, map_sub]
  have hcx : Continuous (kf n J (H t)) := (((kernel_mrho n).wk J).contDiff (H t)).continuous
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z : HPlane => C * ‖H z.1 - H t‖ + ‖kf n J (H t) z.2 - kf n J (H t) x‖)
      (𝓝[Icc 0 d.T ×ˢ univ] (t, x)) (𝓝 (C * 0 + 0)) := by
    refine Tendsto.add (Tendsto.const_mul _ ?_) ?_
    · have h2 : Tendsto (fun z : HPlane => z.1) (𝓝[Icc 0 d.T ×ˢ univ] (t, x))
          (𝓝[Icc 0 d.T] t) :=
        (continuous_fst.continuousWithinAt).tendsto_nhdsWithin fun z hz => hz.1
      exact tendsto_iff_norm_sub_tendsto_zero.1 ((hH t ht).tendsto.comp h2)
    · exact tendsto_iff_norm_sub_tendsto_zero.1
        ((hcx.comp continuous_snd).continuousWithinAt (x := (t, x)))
  rw [mul_zero, add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (kf n J (H t) z.2) _).trans
    (add_le_add ?_ le_rfl)
  rw [← hsub]
  exact hb _ _

/-- `h_n` is continuous on `[0, T]`. -/
lemma continuousOn_h (n : ℕ) : ContinuousOn (d.h n) (Icc 0 d.T) := fun _ ht =>
  (d.hasDerivWithinAt_h n ht).continuousWithinAt

/-- `∂_J u_n` is continuous on `[0, T] × ℝ²`. -/
lemma continuousOn_uJ (n : ℕ) (J : List (Fin 2)) :
    ContinuousOn (d.uJ n J) (Icc 0 d.T ×ˢ univ) :=
  (hinfPath_dsw d.hT d.hinfPath_g J).1.continuousOn.add
    (d.continuousOn_kf n J (d.continuousOn_h n))

/-- The limit `V_J` is continuous on `[0, T] × ℝ²`. -/
lemma continuousOn_V (J : List (Fin 2)) : ContinuousOn (d.V J) (Icc 0 d.T ×ˢ univ) :=
  (d.tendstoUniformlyOn_uJ J).continuousOn
    (Eventually.of_forall fun n => d.continuousOn_uJ n J).frequently

/-! ### The slices of the limit -/

/-- Uniform convergence of the time slices. -/
lemma tendstoUniformly_slice (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    TendstoUniformly (fun n x => d.uJ n J (t, x)) (fun x => d.V J (t, x)) atTop := by
  have h := (d.tendstoUniformlyOn_uJ J).comp fun x : Plane => (t, x)
  have hp : (fun x : Plane => (t, x)) ⁻¹' (Icc 0 d.T ×ˢ univ) = univ :=
    eq_univ_of_forall fun x => ⟨ht, mem_univ x⟩
  rw [hp, tendstoUniformlyOn_univ] at h
  exact h

/-- The derivative of a slice, assembled from its partial derivatives. -/
@[expose] noncomputable def grad (a₀ a₁ : ℂ) : Plane →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight a₀ +
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight a₁

/-- The derivative in terms of the two partial derivatives. -/
lemma fderiv_eq_grad {w : Plane → ℂ} (x : Plane) :
    fderiv ℝ w x = grad (pd 0 w x) (pd 1 w x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

/-- The norm of the difference of two gradients. -/
lemma norm_grad_sub_le (a₀ a₁ b₀ b₁ : ℂ) :
    ‖grad a₀ a₁ - grad b₀ b₁‖ ≤ ‖a₀ - b₀‖ + ‖a₁ - b₁‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h : (grad a₀ a₁ - grad b₀ b₁) v = v 0 • (a₀ - b₀) + v 1 • (a₁ - b₁) := by
    change (v 0 • a₀ + v 1 • a₁) - (v 0 • b₀ + v 1 • b₁) = _
    rw [smul_sub, smul_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖a₀ - b₀‖, mul_comm ‖a₁ - b₁‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 0) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 1) (norm_nonneg _))

/-- The slices of `V_J` are differentiable, with partial derivatives `V_{jJ}`. -/
lemma hasFDerivAt_V (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : Plane) :
    HasFDerivAt (fun x => d.V J (t, x)) (grad (d.V (0 :: J) (t, x)) (d.V (1 :: J) (t, x))) x := by
  refine hasFDerivAt_of_tendstoUniformly (l := atTop)
    (f := fun n x => d.uJ n J (t, x))
    (f' := fun n x => grad (d.uJ n (0 :: J) (t, x)) (d.uJ n (1 :: J) (t, x)))
    (g' := fun x => grad (d.V (0 :: J) (t, x)) (d.V (1 :: J) (t, x))) ?_
    (fun n y => ?_) (fun y => d.tendsto_uJ J ht y) x
  · rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have h0 := Metric.tendstoUniformly_iff.1 (d.tendstoUniformly_slice (0 :: J) ht) (δ / 2)
      (half_pos hδ)
    have h1 := Metric.tendstoUniformly_iff.1 (d.tendstoUniformly_slice (1 :: J) ht) (δ / 2)
      (half_pos hδ)
    filter_upwards [h0, h1] with n a0 a1 y
    rw [dist_eq_norm]
    refine (norm_grad_sub_le _ _ _ _).trans_lt ?_
    have b0 := a0 y
    have b1 := a1 y
    rw [dist_eq_norm] at b0 b1
    linarith
  · have h := (d.hinf_uJ n ht J).1
    have h1 := (differentiable_of_smooth h y).hasFDerivAt
    rw [fderiv_eq_grad] at h1
    have e : ∀ j, pd j (fun x => d.uJ n J (t, x)) = fun x => d.uJ n (j :: J) (t, x) := fun j => by
      rw [← d.iterD_uJ n ht J]
      exact d.iterD_uJ n ht (j :: J)
    rw [e, e] at h1
    exact h1

/-- The slices of `V_J` are smooth. -/
lemma contDiff_V {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    ContDiff ℝ ∞ fun x => d.V J (t, x) := by
  have h : ∀ (n : ℕ) (J : List (Fin 2)), ContDiff ℝ n fun x => d.V J (t, x) := by
    intro n
    induction n with
    | zero =>
      intro J
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
        (d.hasFDerivAt_V J ht x).continuousAt)
    | succ n ih =>
      intro J
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (d.hasFDerivAt_V J ht x).differentiableAt, by simp, ?_⟩
      have e : fderiv ℝ (fun x => d.V J (t, x))
          = fun x => grad (d.V (0 :: J) (t, x)) (d.V (1 :: J) (t, x)) :=
        funext fun x => (d.hasFDerivAt_V J ht x).fderiv
      rw [e]
      exact (contDiff_const.smulRight (ih (0 :: J))).add
        (contDiff_const.smulRight (ih (1 :: J)))
  exact contDiff_infty.2 fun n => h n J

/-- `∂_J V(t) = V_J(t)`. -/
lemma iterD_V {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    iterD e J (fun x => d.V [] (t, x)) = fun x => d.V J (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J fun x => d.V [] (t, x)) x (e j) = _
    rw [ih, (d.hasFDerivAt_V J ht x).fderiv]
    fin_cases j <;> simp [grad, e]

/-- The `L²` norm of `∂_J u_n(t)` is finite. -/
lemma eLpNorm_uJ (n : ℕ) (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    eLpNorm (fun x => d.uJ n J (t, x)) 2 volume
      = ENNReal.ofReal (nrm fun x => d.uJ n J (t, x)) :=
  (ENNReal.ofReal_toReal (hinf_memLp (d.hinf_uJ n ht J)).eLpNorm_ne_top).symm

/-- `‖V_J(t)‖₂ ≤ S |J|`. -/
lemma eLpNorm_V_le (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    eLpNorm (fun x => d.V J (t, x)) 2 volume ≤ ENNReal.ofReal (d.S J.length) := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n x => d.uJ n J (t, x))
    (fun n => (hinf_memLp (d.hinf_uJ n ht J)).aestronglyMeasurable) _
    (d.contDiff_V ht J).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => d.tendsto_uJ J ht x)).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
  rw [d.eLpNorm_uJ n J ht]
  exact ENNReal.ofReal_le_ofReal (d.nrm_uJ_le n J ht)

/-- `V_J(t) ∈ L²`. -/
lemma memLp_V (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    MemLp (fun x => d.V J (t, x)) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((d.eLpNorm_V_le J ht).trans_lt ENNReal.ofReal_lt_top)

/-- `‖V_J(t)‖₂ ≤ S |J|`, as real numbers. -/
lemma nrm_V_le (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (nrm fun x => d.V J (t, x)) ≤ d.S J.length := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (d.eLpNorm_V_le J ht)
  rwa [ENNReal.toReal_ofReal (d.S_nonneg _)] at h

/-- The time slices of the limit belong to `H^∞`. -/
lemma hinf_V {t : ℝ} (ht : t ∈ Icc 0 d.T) : Hinf fun x => d.V [] (t, x) :=
  ⟨d.contDiff_V ht [], fun J => by rw [d.iterD_V ht]; exact d.memLp_V J ht⟩

/-- Uniform bound of `‖V(t)‖_{H^k}`. -/
lemma wsum_V_le (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (wsum k fun x => d.V [] (t, x)) ≤ ∑ J ∈ words k, d.S J.length :=
  Finset.sum_le_sum fun J _ => by
    rw [d.iterD_V ht]
    exact d.nrm_V_le J ht

/-- `‖u_n(t) - V(t)‖_{H^k} → 0`, uniformly in time. -/
lemma exists_wsum_diff_le (k : ℕ) : ∃ β : ℝ → ℝ, Tendsto β (𝓝 0) (𝓝 0) ∧
    ∀ n, ∀ t ∈ Icc 0 d.T,
      (wsum k fun x => d.uJ n [] (t, x) - d.V [] (t, x)) ≤ β (((n : ℝ) + 1)⁻¹) := by
  have h := fun J : List (Fin 2) => d.exists_nrm_diff_le J
  choose β hβc hβ0 hβ using h
  refine ⟨fun ε => ∑ J ∈ words k, β J ε, ?_, fun n t ht => Finset.sum_le_sum fun J _ => ?_⟩
  · have hc : Continuous fun ε => ∑ J ∈ words k, β J ε := continuous_finsetSum _ fun J _ => hβc J
    simpa [hβ0] using hc.tendsto 0
  have hn := d.hinf_uJ_nil n ht
  have e1 : (iterD e J fun x => d.uJ n [] (t, x) - d.V [] (t, x))
      = fun x => d.uJ n J (t, x) - d.V J (t, x) := by
    rw [iterD_fun_sub hn.1 (d.hinf_V ht).1, d.iterD_uJ n ht, d.iterD_V ht]
  rw [e1]
  -- Fatou in `m`
  have hm : ∀ m, MemLp (fun x => d.uJ n J (t, x) - d.uJ m J (t, x)) 2 volume := fun m =>
    (hinf_memLp (d.hinf_uJ n ht J)).sub (hinf_memLp (d.hinf_uJ m ht J))
  have hlim : Tendsto (fun m : ℕ => ((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) atTop
      (𝓝 (((n : ℝ) + 1)⁻¹ + 0)) := tendsto_const_nhds.add tendsto_eps
  rw [add_zero] at hlim
  have hβlim := ENNReal.tendsto_ofReal (((hβc J).tendsto _).comp hlim)
  have hmV : AEStronglyMeasurable (fun x => d.uJ n J (t, x) - d.V J (t, x)) volume :=
    (hinf_memLp (d.hinf_uJ n ht J)).aestronglyMeasurable.sub
      (d.memLp_V J ht).aestronglyMeasurable
  have hF : eLpNorm (fun x => d.uJ n J (t, x) - d.V J (t, x)) 2 volume
      ≤ ENNReal.ofReal (β J (((n : ℝ) + 1)⁻¹)) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (f := fun m x => d.uJ n J (t, x) - d.uJ m J (t, x))
      (fun m => (hm m).aestronglyMeasurable) _ hmV
      (Eventually.of_forall fun x => tendsto_const_nhds.sub (d.tendsto_uJ J ht x))).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun m => ?_)).trans_eq hβlim.liminf_eq
    change eLpNorm _ 2 volume ≤ ENNReal.ofReal (β J (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹))
    rw [← ENNReal.ofReal_toReal (hm m).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hβ J n m t ht)
  have hβ0' : 0 ≤ β J (((n : ℝ) + 1)⁻¹) := by
    have h := ((hβc J).tendsto _).comp hlim
    exact ge_of_tendsto' h fun m => (nrm_nonneg _).trans (hβ J n m t ht)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
  rwa [ENNReal.toReal_ofReal hβ0'] at this

end Data

end Magnetic.LinEvo
