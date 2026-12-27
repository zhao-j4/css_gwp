module

public import css_gwp.Picard.ConnBounds.Sum
import css_gwp.Magnetic.Covariant.IterD

/-!
# The top order bound for the magnetic potential

Proposition C.3, (C.9): `iterate_conn_top`.  On a short time interval the derivatives of orders
`1, …, N` of the new potential are controlled by those of the initial one, and those of orders
`2, …, N + 1` in `L²` in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace AffineBounds

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- All derivatives of the zero function vanish. -/
private theorem gradNorm_fun_zero (n : ℕ) : gradNorm n 2 (fun _ : Plane => (0 : ℝ)) = 0 := by
  have h0 : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : ℝ)) = fun _ => 0 := by
    exact iterD_fun_zero
  simp [gradNorm, h0]

/-- The initial curl free part is bounded by the initial potential. -/
theorem gradNorm_c_init_le (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T)
    {Cd : ℝ≥0} (hCd : ∀ (v : Fin 2 → Plane → ℝ), (∀ k, Hinf (v k)) → ∀ n,
      ∑ k, gradNorm (n + 1) 2 (v k) ≤
        Cd * (gradNorm n 2 (fun x => fderiv ℝ (v 1) x (e 0) - fderiv ℝ (v 0) x (e 1)) +
          gradNorm n 2 (fun x => fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1))))
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ k, gradNorm m 2 (fun x => acf k (0, x)) ≤ Cd * ∑ k, gradNorm m 2 (aI k) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have haI : ∀ k, ContDiff ℝ ∞ (aI k) := h.datum.contDiff_a h.back
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 := hCd (fun k x => acf k (0, x)) (fun k => hinf_c h hT h0 k) n
  have hcurl : (fun x => fderiv ℝ (fun y => acf 1 (0, y)) x (e 0) -
      fderiv ℝ (fun y => acf 0 (0, y)) x (e 1)) = fun _ => (0 : ℝ) :=
    funext fun x => curl_c h hT h0 x
  have hdiv : (fun x => fderiv ℝ (fun y => acf 0 (0, y)) x (e 0) +
      fderiv ℝ (fun y => acf 1 (0, y)) x (e 1)) =
      fun x => fderiv ℝ (aI 0) x (e 0) + fderiv ℝ (aI 1) x (e 1) :=
    funext fun x => div_c_init h hT x
  rw [hcurl, hdiv, gradNorm_fun_zero, zero_add] at h1
  refine h1.trans (mul_le_mul' le_rfl ?_)
  refine (gradNorm_add_le (contDiff_dirD (haI 0) (e 0)) (contDiff_dirD (haI 1) (e 1)) n
    one_le_two).trans ?_
  rw [Fin.sum_univ_two]
  exact add_le_add (gradNorm_fderiv_le _ _ _ _) (gradNorm_fderiv_le _ _ _ _)

/-- The change in time of the divergence free part is small. -/
theorem gradNorm_w_sub_le (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T)
    (hT1 : T ≤ 1) {Cd F : ℝ≥0} (hCd : ∀ (v : Fin 2 → Plane → ℝ), (∀ k, Hinf (v k)) → ∀ n,
      ∑ k, gradNorm (n + 1) 2 (v k) ≤
        Cd * (gradNorm n 2 (fun x => fderiv ℝ (v 1) x (e 0) - fderiv ℝ (v 0) x (e 1)) +
          gradNorm n 2 (fun x => fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1))))
    {N : ℕ} (hN : 2 ≤ N)
    (hρn : ∀ t ∈ Icc 0 T, ∀ n ≤ N, gradNorm n 2 (fun x => chargeField φ (t, x)) ≤ F)
    (hKn : ∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
      gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ F)
    {t : ℝ} (ht : t ∈ Icc 0 T) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ k, gradNorm m 2 (fun x => wPart X₀ adf acf k (t, x) - wPart X₀ adf acf k (0, x)) ≤
      Cd * (2 ^ N * (2 * F) * ENNReal.ofReal T ^ (1 / (N : ℝ))) := by
  have hTo : ENNReal.ofReal T ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hT1
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set τ : ℝ≥0∞ := ENNReal.ofReal T ^ (1 / (N : ℝ)) with hτ
  have hρP : HinfPath T (chargeField φ) := (IsAffinePath.fields hT h.back h.path).2.2.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set d : Plane → ℝ := fun x => chargeField φ (t, x) - chargeField φ (0, x) with hd
  have hdH : Hinf d := hinf_sub (hρP.slice hT t ht) (hρP.slice hT 0 h0)
  have h1 := hCd (fun k x => wPart X₀ adf acf k (t, x) - wPart X₀ adf acf k (0, x))
    (fun k => hinf_sub (hinf_w h hT ht k) (hinf_w h hT h0 k)) n
  have hsplit : ∀ (k : Fin 2) (v x : Plane),
      fderiv ℝ (fun y => wPart X₀ adf acf k (t, y) - wPart X₀ adf acf k (0, y)) x v =
        fderiv ℝ (fun y => wPart X₀ adf acf k (t, y)) x v -
          fderiv ℝ (fun y => wPart X₀ adf acf k (0, y)) x v := by
    intro k v x
    rw [fderiv_fun_sub ((hinf_w h hT ht k).1.differentiable (by simp) x)
      ((hinf_w h hT h0 k).1.differentiable (by simp) x)]
    rfl
  have hcurl : (fun x => fderiv ℝ
        (fun y => wPart X₀ adf acf 1 (t, y) - wPart X₀ adf acf 1 (0, y)) x (e 0) -
      fderiv ℝ (fun y => wPart X₀ adf acf 0 (t, y) - wPart X₀ adf acf 0 (0, y)) x (e 1)) =
      d := by
    funext x
    rw [hsplit, hsplit, hd]
    linear_combination curl_w h hT ht x - curl_w h hT h0 x
  have hdiv : (fun x => fderiv ℝ
        (fun y => wPart X₀ adf acf 0 (t, y) - wPart X₀ adf acf 0 (0, y)) x (e 0) +
      fderiv ℝ (fun y => wPart X₀ adf acf 1 (t, y) - wPart X₀ adf acf 1 (0, y)) x (e 1)) =
      fun _ => (0 : ℝ) := by
    funext x
    rw [hsplit, hsplit]
    linear_combination div_w h hT ht x - div_w h hT h0 x
  rw [hcurl, hdiv, gradNorm_fun_zero, add_zero] at h1
  refine h1.trans (mul_le_mul' le_rfl ?_)
  -- interpolation
  have hdN : gradNorm N 2 d ≤ 2 * F := by
    refine (gradNorm_sub_le (hρP.slice hT t ht).1 (hρP.slice hT 0 h0).1 N one_le_two).trans ?_
    rw [two_mul]
    exact add_le_add (hρn t ht N le_rfl) (hρn 0 h0 N le_rfl)
  have hd0 : eLpNorm d 2 volume ≤ 2 * F * ENNReal.ofReal T := by
    refine (charge_sub_le h hT (B := (F : ℝ≥0∞))
      (fun r hr k => hKn r hr 1 (by omega) k) ht).trans ?_
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ht.2)
  have hnN : n ≤ N := by omega
  have hθ : (n : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hnN)
  have hθ0 : (0 : ℝ) ≤ (n : ℝ) / N := by positivity
  have hθ1 : 1 / (N : ℝ) ≤ 1 - (n : ℝ) / N := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hN0]
    exact_mod_cast (by omega : 1 + n ≤ N)
  refine (gradNorm_interpolation hdH hnN).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul' (pow_le_pow_right₀ one_le_two hnN) ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hd0 (sub_nonneg.2 hθ))
    (ENNReal.rpow_le_rpow hdN hθ0)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hθ), mul_right_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hθ) hθ0, sub_add_cancel, ENNReal.rpow_one]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_ge hTo hθ1)

/-- The derivatives of orders `1, …, N` of the new potential. -/
theorem gradNorm_hat_le (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T)
    {Cd F : ℝ≥0} {N m : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T) (hm : 1 ≤ m) (hmN : m ≤ N)
    (hτ2 : ENNReal.ofReal T ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal T ^ (1 / (N : ℝ)))
    (hGn : ∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ F)
    (hKn : ∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
      gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ F)
    (hc0 : ∑ k, gradNorm m 2 (fun x => acf k (0, x)) ≤ Cd * ∑ k, gradNorm m 2 (aI k))
    (hδw : ∑ k, gradNorm m 2 (fun x => wPart X₀ adf acf k (t, x) - wPart X₀ adf acf k (0, x)) ≤
      Cd * (2 ^ N * (2 * F) * ENNReal.ofReal T ^ (1 / (N : ℝ)))) :
    ∑ k, gradNorm m 2 ((hat adf acf).at t k) ≤
      (1 + 2 * Cd) * (∑ k, gradNorm m 2 (aI k)) +
        (2 * 2 ^ N * (3 * F) + Cd * 2 ^ N * (2 * F) : ℝ≥0) *
          ENNReal.ofReal T ^ (1 / (N : ℝ)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have haI : ∀ k, ContDiff ℝ ∞ (aI k) := h.datum.contDiff_a h.back
  set τ : ℝ≥0∞ := ENNReal.ofReal T ^ (1 / (N : ℝ)) with hτ
  set P : ℕ → ℝ≥0∞ := fun m => ∑ k, gradNorm m 2 (aI k) with hP
  change _ ≤ (1 + 2 * (Cd : ℝ≥0∞)) * P m + _
  replace hc0 : ∑ k, gradNorm m 2 (fun x => acf k (0, x)) ≤ Cd * P m := hc0
  have hsm : ∀ s ∈ Icc 0 T, ∀ k, ContDiff ℝ ∞ (fun x => acf k (s, x)) ∧
      ContDiff ℝ ∞ (fun x => wPart X₀ adf acf k (s, x)) :=
    fun s hs k => ⟨(hinf_c h hT hs k).1, (hinf_w h hT hs k).1⟩
  have hk : ∀ k, gradNorm m 2 ((hat adf acf).at t k) ≤
      gradNorm m 2 (aI k) + gradNorm m 2 (fun x => acf k (0, x)) +
        (gradNorm m 2 (fun x => acf k (0, x)) +
          2 ^ m * (3 * F * ENNReal.ofReal T ^ (1 / 2 : ℝ))) +
        gradNorm m 2 (fun x => wPart X₀ adf acf k (t, x) - wPart X₀ adf acf k (0, x)) := by
    intro k
    have e1 : (hat adf acf).at t k = fun x => ((aI k x - acf k (0, x)) + acf k (t, x)) +
        (wPart X₀ adf acf k (t, x) - wPart X₀ adf acf k (0, x)) := by
      funext x
      have h1 := init_sum h hT k x
      have h2 : (hat adf acf).at t k x =
          wPart X₀ adf acf k (t, x) + X₀.a k x + acf k (t, x) := by
        simp only [Pot.at, wPart, Magnetic.hat]
        ring
      rw [h2]
      linear_combination h1
    have s1 := (haI k).sub (hsm 0 h0 k).1
    have s2 := s1.add (hsm t ht k).1
    have s3 := (hsm t ht k).2.sub (hsm 0 h0 k).2
    rw [e1]
    refine (gradNorm_add_le s2 s3 m one_le_two).trans (add_le_add ?_ le_rfl)
    refine (gradNorm_add_le s1 (hsm t ht k).1 m one_le_two).trans (add_le_add ?_ ?_)
    · exact gradNorm_sub_le (haI k) (hsm 0 h0 k).1 m one_le_two
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact gradNorm_c_le h hT hmN hGn hKn ht k
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (add_le_add (add_le_add (add_le_add le_rfl hc0)
    (add_le_add hc0 (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_right₀ one_le_two hmN)
      (mul_le_mul' le_rfl hτ2)))))
    hδw).trans_eq ?_
  change P m + Cd * P m + (Cd * P m + _) + _ = _
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  push_cast
  ring

/-- The derivatives of orders `2, …, N + 1` of the new potential: all but the top order of the curl
free part are bounded uniformly in time. -/
theorem gradNorm_top_le (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T)
    {Cd' F : ℝ≥0} (hCd' : ∀ (a : Fin 2 → Plane → ℝ), (∀ k, ContDiff ℝ ∞ (a k)) →
      (∀ j k, Hinf fun x => fderiv ℝ (a k) x (e j)) → ∀ n,
      ∑ k, gradNorm (n + 2) 2 (a k) ≤
        Cd' * (gradNorm (n + 1) 2 (fun x => fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1)) +
          gradNorm (n + 1) 2 (fun x => fderiv ℝ (a 0) x (e 0) + fderiv ℝ (a 1) x (e 1))))
    {N : ℕ} (hN : 1 ≤ N)
    (hGn : ∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ F)
    (hρn : ∀ t ∈ Icc 0 T, ∀ n ≤ N, gradNorm n 2 (fun x => chargeField φ (t, x)) ≤ F)
    {B1 : ℝ≥0∞} {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hsup : ∑ k, ∑ n ∈ Finset.Icc 1 N, gradNorm n 2 ((hat adf acf).at t k) ≤ B1) :
    ∑ k, ∑ n ∈ Finset.Icc 2 (N + 1), gradNorm n 2 ((hat adf acf).at t k) ≤
      B1 + (Cd' * (2 * F) : ℝ≥0) + ∑ k, gradNorm (N + 1) 2 (fun x => acf k (t, x)) := by
  have hρP : HinfPath T (chargeField φ) := (IsAffinePath.fields hT h.back h.path).2.2.1
  have htI := Ioo_subset_Icc_self ht
  have hadf : ∀ k, adf.at t k = fun x => wPart X₀ adf acf k (t, x) + X₀.a k x := by
    intro k
    funext x
    simp only [Pot.at, wPart, Magnetic.hat]
    ring
  have hws : ∀ k, ContDiff ℝ ∞ (fun x => wPart X₀ adf acf k (t, x)) :=
    fun k => (hinf_w h hT htI k).1
  have hbg : ∀ j k : Fin 2, Hinf fun x => fderiv ℝ (X₀.a k) x (e j) := by
    intro j k
    refine ⟨contDiff_dirD (h.back.smooth_a k) (e j), fun J => ?_⟩
    unfold MemLp
    rw [inhmgELpNorm_eq_eLpNorm one_le_two, ← iterD_concat]
    refine (term_le_gradNorm _ 2 _).trans_lt (h.back.gradNorm_a.2 _ ?_ k)
    simp
  have hds : ∀ j k : Fin 2, (fun x => fderiv ℝ (adf.at t k) x (e j)) = fun x =>
      fderiv ℝ (fun y => wPart X₀ adf acf k (t, y)) x (e j) + fderiv ℝ (X₀.a k) x (e j) := by
    intro j k
    funext x
    rw [hadf, fderiv_fun_add ((hws k).differentiable (by simp) x)
      ((h.back.smooth_a k).differentiable (by simp) x)]
    rfl
  have hsm : ∀ k, ContDiff ℝ ∞ (adf.at t k) := fun k => by
    rw [hadf]
    exact (hws k).add (h.back.smooth_a k)
  have h1 := hCd' (adf.at t) hsm (fun j k => by
    rw [hds]
    exact hinf_add ((hinf_w h hT htI k).dirD j) (hbg j k)) (N - 1)
  rw [show N - 1 + 2 = N + 1 by omega, show N - 1 + 1 = N by omega] at h1
  have hcurl : (fun x => fderiv ℝ (adf.at t 1) x (e 0) - fderiv ℝ (adf.at t 0) x (e 1)) =
      fun x => chargeField φ (t, x) - gaussI aI φI x := by
    funext x
    rw [congrFun (hds 0 1) x, congrFun (hds 1 0) x]
    have h2 := curl_w h hT htI x
    unfold bgCurl at h2
    linear_combination h2
  have hdiv : (fun x => fderiv ℝ (adf.at t 0) x (e 0) + fderiv ℝ (adf.at t 1) x (e 1)) =
      fun _ => (0 : ℝ) := by
    funext x
    rw [congrFun (hds 0 0) x, congrFun (hds 1 1) x]
    have h2 := h.back.div_eq_zero x
    rw [Fin.sum_univ_two] at h2
    linear_combination div_w h hT htI x + h2
  rw [hcurl, hdiv, gradNorm_fun_zero, add_zero] at h1
  have h2 : ∑ k, gradNorm (N + 1) 2 (adf.at t k) ≤ (Cd' * (2 * F) : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    refine h1.trans (mul_le_mul' le_rfl ?_)
    refine (gradNorm_sub_le (hρP.slice hT t htI).1 h.contDiff_gaussI N one_le_two).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul]
    exact add_le_add (hρn t htI N le_rfl) (hGn N le_rfl)
  have h3 : ∀ k, ∑ n ∈ Finset.Icc 2 (N + 1), gradNorm n 2 ((hat adf acf).at t k) ≤
      ∑ n ∈ Finset.Icc 1 N, gradNorm n 2 ((hat adf acf).at t k) +
        (gradNorm (N + 1) 2 (adf.at t k) + gradNorm (N + 1) 2 (fun x => acf k (t, x))) := by
    intro k
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1)]
    refine add_le_add (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) le_rfl)) ?_
    exact gradNorm_add_le (hsm k) (hinf_c h hT htI k).1 (N + 1) one_le_two
  refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc B1]
  exact add_le_add hsup (add_le_add h2 le_rfl)

end AffineBounds

open AffineBounds

/-- Proposition C.3, (C.9): the top order bound for the magnetic potential. The constant depends
only on `N`. -/
theorem iterate_conn_top (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∃ C : ℝ≥0, ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < E → T ≤ T₀ E →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → covEnergy N (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, ∑ k, ∑ n ∈ Finset.Icc 1 N, gradNorm n 2 ((hat adf acf).at t k) ≤
        C * (1 + ∑ k, ∑ n ∈ Finset.Icc 1 N, gradNorm n 2 (aI k))) ∧
      (∫⁻ t in Ioo 0 T, (∑ k, ∑ n ∈ Finset.Icc 2 (N + 1),
        gradNorm n 2 ((hat adf acf).at t k)) ^ 2) ^ (1 / 2 : ℝ) ≤
        C * (1 + ∑ k, ∑ n ∈ Finset.Icc 1 N, gradNorm n 2 (aI k)) := by
  obtain ⟨C1, hC1⟩ := field_bounds N hN
  obtain ⟨Cd, hCd⟩ := gradNorm_div_curl
  obtain ⟨Cd', hCd'⟩ := gradNorm_div_curl'
  set F : ℝ → ℝ≥0 := fun E => C1 (2 * E).toNNReal with hF
  set Z0 : ℝ → ℝ≥0 := fun E => 2 * 2 ^ N * (3 * F E) + Cd * 2 ^ N * (2 * F E) with hZ0
  set Z : ℝ → ℝ≥0 := fun E => N * Z0 E + Cd' * (2 * F E) + 2 ^ (N + 2) * (3 * F E) with hZ
  refine ⟨fun E => min 1 ((1 / ((Z E : ℝ) + 1)) ^ N), fun E => lt_min one_pos (by positivity),
    4 * Cd + 2, ?_⟩
  intro E T X₀ aI φI a adf acf φ ψ hE hTE h hG hen
  set P : ℕ → ℝ≥0∞ := fun m => ∑ k, gradNorm m 2 (aI k) with hP
  set Q := ∑ k, ∑ n ∈ Finset.Icc 1 N, gradNorm n 2 (aI k) with hQ
  have hQP : Q = ∑ n ∈ Finset.Icc 1 N, P n := Finset.sum_comm
  have hfinal : ∀ x : ℝ≥0∞, x ≤ (1 + 4 * Cd) * Q + 1 →
      x ≤ ((4 * Cd + 2 : ℝ≥0) : ℝ≥0∞) * (1 + Q) := by
    intro x hx
    refine hx.trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_ofNat, mul_add, mul_one,
      add_comm ((4 * (Cd : ℝ≥0∞) + 2))]
    refine add_le_add (mul_le_mul' ?_ le_rfl) (le_add_left one_le_two)
    rw [add_comm (4 * (Cd : ℝ≥0∞))]
    exact add_le_add one_le_two le_rfl
  rcases lt_or_ge 0 T with hT | hT
  swap
  · refine ⟨fun t ht => ?_, ?_⟩
    · have ht0 : t = 0 := le_antisymm (ht.2.trans hT) ht.1
      subst ht0
      have e : ∀ k, (hat adf acf).at 0 k = aI k := fun k => hat_zero h ht k
      simp only [e]
      refine hfinal _ (le_add_right (le_mul_of_one_le_left zero_le ?_))
      exact le_self_add
    · rw [Ioo_eq_empty (not_lt.2 hT)]
      simp
  have hT1 : T ≤ 1 := hTE.trans (min_le_left _ _)
  have hTo : ENNReal.ofReal T ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hT1
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set τ : ℝ≥0∞ := ENNReal.ofReal T ^ (1 / (N : ℝ)) with hτ
  have hτ2 : ENNReal.ofReal T ^ (1 / 2 : ℝ) ≤ τ :=
    ENNReal.rpow_le_rpow_of_exponent_ge hTo (one_div_le_one_div_of_le two_pos
      (by exact_mod_cast (by omega : 2 ≤ N)))
  have hτ1 : ENNReal.ofReal T ^ (1 / 2 : ℝ) ≤ 1 := ENNReal.rpow_le_one hTo (by norm_num)
  have hZτ : (Z E : ℝ≥0∞) * τ ≤ 1 := by
    have h1 : T ^ (1 / (N : ℝ)) ≤ 1 / ((Z E : ℝ) + 1) := by
      have h2 := Real.rpow_le_rpow hT.le (hTE.trans (min_le_right _ _))
        (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      rw [one_div (N : ℝ), Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h2
      rwa [one_div (N : ℝ)]
    have h3 : (Z E : ℝ) * T ^ (1 / (N : ℝ)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left h1 (Z E).2).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      exact le_add_of_nonneg_right zero_le_one
    rw [hτ, ENNReal.ofReal_rpow_of_pos hT, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg (Z E)), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h3
  obtain ⟨hGn, hρn, hKn⟩ := hC1 _ T X₀ aI φI a φ hT h.back h.path
    (hG.trans (ENNReal.ofReal_le_ofReal (by linarith : E ≤ 2 * E))) hen
  have hc0 := fun m (hm : 1 ≤ m) => gradNorm_c_init_le h hT hCd hm
  have hδw := fun t (ht : t ∈ Icc 0 T) m (hm : 1 ≤ m) (hmN : m ≤ N) =>
    gradNorm_w_sub_le h hT hT1 hCd (by omega : 2 ≤ N) hρn hKn ht hm hmN
  -- the orders up to `N`
  have hmain : ∀ t ∈ Icc 0 T, ∀ m, 1 ≤ m → m ≤ N →
      ∑ k, gradNorm m 2 ((hat adf acf).at t k) ≤ (1 + 2 * Cd) * P m + Z0 E * τ :=
    fun t ht m hm hmN =>
      gradNorm_hat_le h hT ht hm hmN hτ2 hGn hKn (hc0 m hm) (hδw t ht m hm hmN)
  set B1 : ℝ≥0∞ := (1 + 2 * Cd) * Q + (N * Z0 E : ℝ≥0) * τ with hB1
  have hsup : ∀ t ∈ Icc 0 T,
      ∑ k, ∑ n ∈ Finset.Icc 1 N, gradNorm n 2 ((hat adf acf).at t k) ≤ B1 := by
    intro t ht
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun m hm =>
      hmain t ht m (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hQP, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, hB1, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]
  have hZsum : ((N * Z0 E : ℝ≥0) : ℝ≥0∞) * τ + (Cd' * (2 * F E) : ℝ≥0) * τ +
      (2 ^ (N + 2) * (3 * F E) : ℝ≥0) * τ ≤ 1 := by
    rw [← add_mul, ← add_mul, ← ENNReal.coe_add, ← ENNReal.coe_add]
    exact hZτ
  have hQle : (1 + 2 * (Cd : ℝ≥0∞)) * Q ≤ (1 + 4 * Cd) * Q :=
    mul_le_mul' (add_le_add le_rfl (mul_le_mul' (by norm_num) le_rfl)) le_rfl
  refine ⟨fun t ht => hfinal _ ((hsup t ht).trans (add_le_add hQle ?_)), hfinal _ ?_⟩
  · exact le_self_add.trans (le_self_add.trans hZsum)
  -- the top order
  change tNorm T (fun t => ∑ k, ∑ n ∈ Finset.Icc 2 (N + 1),
    gradNorm n 2 ((hat adf acf).at t k)) ≤ _
  set B2 : ℝ≥0∞ := B1 + (Cd' * (2 * F E) : ℝ≥0) with hB2
  have htop : ∀ t ∈ Ioo 0 T, ∑ k, ∑ n ∈ Finset.Icc 2 (N + 1),
      gradNorm n 2 ((hat adf acf).at t k) ≤
        B2 + ∑ k, gradNorm (N + 1) 2 (fun x => acf k (t, x)) := fun t ht =>
    gradNorm_top_le h hT hCd' (by omega : 1 ≤ N) hGn hρn ht (hsup t (Ioo_subset_Icc_self ht))
  have hm : ∀ k, AEMeasurable (fun t => gradNorm (N + 1) 2 fun x => acf k (t, x))
      (volume.restrict (Ioo 0 T)) := fun k => aemeasurable_gradNorm hT (h.path_cf k) _
  have h2 : ∑ k, tNorm T (fun t => gradNorm (N + 1) 2 fun x => acf k (t, x)) ≤
      2 * (Cd * Q) + (2 ^ (N + 2) * (3 * F E) : ℝ≥0) * τ := by
    have h3 : ∑ k, gradNorm N 2 (fun x => acf k (0, x)) ≤ Cd * Q := by
      refine (hc0 N (by omega)).trans (mul_le_mul' le_rfl ?_)
      rw [hQP]
      exact Finset.single_le_sum (f := P) (fun _ _ => zero_le)
        (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    refine (Finset.sum_le_sum fun k _ => tNorm_gradNorm_c h hT (by omega) hGn hKn k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    refine add_le_add (mul_le_mul' le_rfl h3) ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hτ2))).trans_eq ?_
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
    rw [show (2 : ℝ≥0∞) ^ (N + 2) = 2 ^ (N + 1) * 2 from pow_succ _ _]
    push_cast
    ring
  have h4 : tNorm T (fun _ => B2) ≤
      (1 + 2 * Cd) * Q + (N * Z0 E : ℝ≥0) * τ + (Cd' * (2 * F E) : ℝ≥0) * τ := by
    refine (tNorm_const T _).le.trans ?_
    rw [hB2, hB1, add_mul, add_mul]
    refine add_le_add (add_le_add (mul_le_of_le_one_right' hτ1) ?_) (mul_le_mul' le_rfl hτ2)
    exact (mul_le_of_le_one_right' hτ1)
  refine (tNorm_mono htop).trans ((tNorm_add_le aemeasurable_const
    (Finset.aemeasurable_fun_sum _ fun k _ => hm k)).trans ?_)
  refine (add_le_add h4 ((tNorm_sum_le _ fun k _ => hm k).trans h2)).trans ?_
  have e4 : (1 + 2 * (Cd : ℝ≥0∞)) * Q + (N * Z0 E : ℝ≥0) * τ + (Cd' * (2 * F E) : ℝ≥0) * τ +
      (2 * (Cd * Q) + (2 ^ (N + 2) * (3 * F E) : ℝ≥0) * τ) =
      (1 + 4 * Cd) * Q + (((N * Z0 E : ℝ≥0) : ℝ≥0∞) * τ + (Cd' * (2 * F E) : ℝ≥0) * τ +
        (2 ^ (N + 2) * (3 * F E) : ℝ≥0) * τ) := by ring
  rw [e4]
  exact add_le_add le_rfl hZsum

end Magnetic
