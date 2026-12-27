module

public import css_gwp.Picard.LinearEvolution.Data
public import css_gwp.Picard.LinearEvolution.ODE
import css_gwp.Magnetic.Covariant.IterD

/-!
# The regularised equation (auxiliary file for `LinearEvolution`)

For the mollification `P_n g = ρ_n ⋆ g` we solve `u = g + P_n h`, `h' = L(t) P_n u`, `h(0) = 0`,
so that `∂_t u = f + P_n L(t) P_n u`, and record the equations for the derivatives of `u`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LinEvo

open Magnetic.SobolevScalar

/-- The operator `g ↦ (∂_J ρ_n) ⋆ g`. -/
@[expose] noncomputable def Kop (n : ℕ) (J : List (Fin 2)) : E2 →L[ℂ] E2 :=
  convOp ((kernel_mrho n).wk J)

/-- The function `(∂_J ρ_n) ⋆ g`. -/
@[expose] noncomputable def kf (n : ℕ) (J : List (Fin 2)) (g : E2) : Plane → ℂ :=
  mollify (wk (mrho n) J) g

/-- `Kop n J g` is represented by `(∂_J ρ_n) ⋆ g`. -/
lemma coeFn_Kop (n : ℕ) (J : List (Fin 2)) (g : E2) : Kop n J g =ᵐ[volume] kf n J g :=
  coeFn_convOp _ g

/-- `∂_J (ρ_n ⋆ g) = (∂_J ρ_n) ⋆ g`. -/
lemma iterD_kf_nil (n : ℕ) (J : List (Fin 2)) (g : E2) : iterD e J (kf n [] g) = kf n J g :=
  iterD_conv (kernel_mrho n) g J

/-- `ρ_n ⋆ g ∈ H^∞` for `g ∈ L²`. -/
lemma hinf_kf_nil (n : ℕ) (g : E2) : Hinf (kf n [] g) := hinf_conv (kernel_mrho n) g

/-- `(∂_J ρ_n) ⋆ w = ρ_n ⋆ ∂_J w` for `w ∈ H^∞` representing an element of `L²`. -/
lemma kf_of_ae (n : ℕ) (J : List (Fin 2)) {g : E2} {w : Plane → ℂ} (hw : Hinf w)
    (h : g =ᵐ[volume] w) : kf n J g = mollify (mrho n) (iterD e J w) := by
  have h1 : kf n [] g = mollify (mrho n) w := conv_congr h
  rw [← iterD_kf_nil, h1, iterD_conv_hinf (kernel_mrho n) hw]

namespace Data

variable (d : Data)

/-! ### The operators -/

/-- The slices of a bounded smooth coefficient are bounded and continuous. -/
lemma bdd_slice {a : HPlane → ℂ} (ha : ContDiffOn ℝ ∞ a (Icc 0 d.T ×ˢ univ))
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane, ‖a (t, x)‖ ≤ M) (t : ℝ) :
    Bdd fun x => a (d.π t, x) := by
  obtain ⟨M, _, hM⟩ := hM
  exact ⟨(contDiff_slice_closed ha (d.π_mem t)).continuous, M, hM _ (d.π_mem t)⟩

/-- Multiplication by the slices of a `C_b^∞` coefficient is continuous in time. -/
lemma continuous_mulOp_slice {a : HPlane → ℂ} (ha : CbPath d.T a)
    (h : ∀ t, Bdd fun x => a (d.π t, x)) : Continuous fun t => mulOp _ (h t) := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_time d.hT ha
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun t s => ?_).continuous
  rw [dist_eq_norm, Real.coe_toNNReal _ hL0, Real.dist_eq]
  refine norm_mulOp_sub_le (h t) (h s) fun x => ?_
  exact (hL _ (d.π_mem s) _ (d.π_mem t) x).trans
    (mul_le_mul_of_nonneg_left (d.abs_π_sub s t) hL0)

/-- The coefficient `2 b_k`, as a complex function. -/
@[expose] noncomputable def b2 (k : Fin 2) (z : HPlane) : ℂ := 2 * (d.b k z : ℂ)

/-- `2 b_k ∈ C_b^∞`. -/
lemma cbPath_b2 (k : Fin 2) : CbPath d.T (d.b2 k) := by
  have h2 : CbPath d.T fun _ : HPlane => (2 : ℂ) :=
    cbPath_space (g := fun _ : Plane => (2 : ℂ)) contDiff_const fun n => by
      unfold gradNorm
      refine ENNReal.sum_lt_top.2 fun J _ => ?_
      have : ∀ K : List (Fin 2), ∃ z : ℂ, iterD e K (fun _ : Plane => (2 : ℂ)) = fun _ => z := by
        intro K
        induction K with
        | nil => exact ⟨2, rfl⟩
        | cons j K ih =>
          obtain ⟨z, hz⟩ := ih
          refine ⟨0, ?_⟩
          funext x
          change fderiv ℝ (iterD e K fun _ : Plane => (2 : ℂ)) x (e j) = 0
          rw [hz, fderiv_fun_const]
          rfl
      obtain ⟨z, hz⟩ := this (List.ofFn J)
      rw [hz]
      exact (memLp_top_const z).eLpNorm_lt_top
  have h := CbPath.bilin ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (ContinuousLinearMap.id ℝ ℂ) Complex.ofRealCLM) h2 (d.hb k)
  exact h

/-- The slices of `2 b_k` are bounded. -/
lemma bdd_b2 (k : Fin 2) (t : ℝ) : Bdd fun x => d.b2 k (d.π t, x) :=
  d.bdd_slice (d.cbPath_b2 k).1 (exists_norm_le_closed d.hT (d.cbPath_b2 k)) t

/-- The slices of `c` are bounded. -/
lemma bdd_c (t : ℝ) : Bdd fun x => d.c (d.π t, x) :=
  d.bdd_slice d.hc.1 (exists_norm_le_closed d.hT d.hc) t

/-- The regularisation `A_n(t) g = L(t) (ρ_n ⋆ g)`. -/
@[expose] noncomputable def A (n : ℕ) (t : ℝ) : E2 →L[ℂ] E2 :=
  d.κ • (Kop n [0, 0] + Kop n [1, 1]) +
    ((mulOp _ (d.bdd_b2 0 t)).comp (Kop n [0]) + (mulOp _ (d.bdd_b2 1 t)).comp (Kop n [1])) +
    (mulOp _ (d.bdd_c t)).comp (Kop n [])

/-- `A_n(t)` is continuous in `t`. -/
lemma continuous_A (n : ℕ) : Continuous (d.A n) := by
  have hb := fun k => d.continuous_mulOp_slice (d.cbPath_b2 k) (d.bdd_b2 k)
  have hc := d.continuous_mulOp_slice d.hc d.bdd_c
  unfold A
  exact (continuous_const.add (((hb 0).clm_comp continuous_const).add
    ((hb 1).clm_comp continuous_const))).add (hc.clm_comp continuous_const)

/-- `A_n(t) g = L(t) (ρ_n ⋆ g)` almost everywhere. -/
lemma coeFn_A (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (g : E2) :
    d.A n t g =ᵐ[volume] Lop d.κ (d.bs t) (d.cs t) (kf n [] g) := by
  have hπ := d.π_of_mem ht
  set P := Kop n [0, 0] g
  set Q := Kop n [1, 1] g
  set R0 := mulOp _ (d.bdd_b2 0 t) (Kop n [0] g)
  set R1 := mulOp _ (d.bdd_b2 1 t) (Kop n [1] g)
  set S := mulOp _ (d.bdd_c t) (Kop n [] g)
  have e0 : d.A n t g = d.κ • (P + Q) + (R0 + R1) + S := rfl
  rw [e0]
  filter_upwards [Lp.coeFn_add (d.κ • (P + Q) + (R0 + R1)) S,
    Lp.coeFn_add (d.κ • (P + Q)) (R0 + R1), Lp.coeFn_smul d.κ (P + Q), Lp.coeFn_add P Q,
    Lp.coeFn_add R0 R1, coeFn_Kop n [0, 0] g, coeFn_Kop n [1, 1] g,
    coeFn_mulOp (d.bdd_b2 0 t) (Kop n [0] g), coeFn_mulOp (d.bdd_b2 1 t) (Kop n [1] g),
    coeFn_mulOp (d.bdd_c t) (Kop n [] g), coeFn_Kop n [0] g, coeFn_Kop n [1] g,
    coeFn_Kop n [] g] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.add_apply, h5, Pi.add_apply,
    h6, h7, h8, h9, h10, h11, h12, h13]
  have p : ∀ j, pd j (kf n [] g) = kf n [j] g := fun j => iterD_kf_nil n [j] g
  have q : ∀ j, pd j (kf n [j] g) = kf n [j, j] g := fun j => by
    rw [← p]; exact iterD_kf_nil n [j, j] g
  simp only [Lop, p, q, b2, bs, cs, hπ, smul_eq_mul]
  ring

/-! ### The approximate solutions -/

/-- The source of the equation for `h`. -/
@[expose] noncomputable def r (n : ℕ) (t : ℝ) : E2 := d.A n t (sl2 d.g (d.π t))

/-- The regularised equation has a solution. -/
lemma exists_h (n : ℕ) : ∃ h : ℝ → E2, h 0 = 0 ∧ ∀ t ∈ Icc 0 d.T,
    HasDerivWithinAt h (d.A n t (sl2 d.g t + Kop n [] (h t))) (Icc 0 d.T) t := by
  set B : ℝ → E2 →L[ℝ] E2 := fun t => ((d.A n t).comp (Kop n [])).restrictScalars ℝ with hB
  have hBc : Continuous B :=
    (ContinuousLinearMap.restrictScalarsL ℂ E2 E2 ℝ ℝ).continuous.comp
      ((d.continuous_A n).clm_comp continuous_const)
  have hrc : Continuous (d.r n) := by
    refine (ContinuousLinearMap.restrictScalarsL ℂ E2 E2 ℝ ℝ).continuous.comp
      (d.continuous_A n) |>.clm_apply ?_
    exact (continuousOn_sl2 d.hT d.hinfPath_g).comp_continuous d.continuous_π d.π_mem
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t, ‖B t‖ ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d.T)).exists_bound_of_continuousOn
      hBc.continuousOn
    refine ⟨K, fun t => ?_⟩
    have : B t = B (d.π t) := by
      have h1 : d.A n (d.π t) = d.A n t := by
        have h : d.π (d.π t) = d.π t := d.π_of_mem (d.π_mem t)
        unfold A
        simp only [h]
      simp only [hB, h1]
    rw [this]
    exact hK _ (d.π_mem t)
  obtain ⟨h, h0, hd⟩ := exists_linear_ode d.hT.le hBc hrc hK
  refine ⟨h, h0, fun t ht => (hd t ht).congr_deriv ?_⟩
  rw [map_add, add_comm]
  change d.A n t (sl2 d.g (d.π t)) + d.A n t (Kop n [] (h t)) = _
  rw [d.π_of_mem ht]

/-- The auxiliary unknown `h_n`. -/
@[expose] noncomputable def h (n : ℕ) : ℝ → E2 := Classical.choose (d.exists_h n)

/-- `h_n(0) = 0`. -/
lemma h_zero (n : ℕ) : d.h n 0 = 0 := (Classical.choose_spec (d.exists_h n)).1

/-- `u_n(t)` as an element of `L²`. -/
@[expose] noncomputable def U (n : ℕ) (t : ℝ) : E2 := sl2 d.g t + Kop n [] (d.h n t)

/-- `h_n' = A_n(t) u_n(t)`. -/
lemma hasDerivWithinAt_h (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    HasDerivWithinAt (d.h n) (d.A n t (d.U n t)) (Icc 0 d.T) t :=
  (Classical.choose_spec (d.exists_h n)).2 t ht

/-- `∂_J u_n`. -/
@[expose] noncomputable def uJ (n : ℕ) (J : List (Fin 2)) (z : HPlane) : ℂ :=
  dsw d.T J d.g z + kf n J (d.h n z.1) z.2

/-- `u_n(t) = g(t) + ρ_n ⋆ h_n(t)`. -/
lemma slice_uJ_nil (n : ℕ) (t : ℝ) :
    (fun x => d.uJ n [] (t, x)) = fun x => d.g (t, x) + kf n [] (d.h n t) x := rfl

/-- `u_n(t) ∈ H^∞`. -/
lemma hinf_uJ_nil (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) : Hinf fun x => d.uJ n [] (t, x) := by
  rw [d.slice_uJ_nil]
  exact hinf_add (HinfPath.slice d.hT d.hinfPath_g t ht) (hinf_kf_nil n _)

/-- `uJ n J` is the derivative `∂_J u_n`. -/
lemma iterD_uJ (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    iterD e J (fun x => d.uJ n [] (t, x)) = fun x => d.uJ n J (t, x) := by
  rw [d.slice_uJ_nil, iterD_fun_add (HinfPath.slice d.hT d.hinfPath_g t ht).1 (hinf_kf_nil n _).1,
    iterD_kf_nil, iterD_slice_dsw d.hT d.hinfPath_g.1 ht]
  rfl

/-- `∂_J u_n(t) ∈ H^∞`. -/
lemma hinf_uJ (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    Hinf fun x => d.uJ n J (t, x) := by
  rw [← d.iterD_uJ n ht]
  exact hinf_iterD (d.hinf_uJ_nil n ht) J

/-- The element `∂_J u_n(t)` of `L²`. -/
@[expose] noncomputable def Uw (n : ℕ) (J : List (Fin 2)) (t : ℝ) : E2 :=
  sl2 (dsw d.T J d.g) t + Kop n J (d.h n t)

/-- `Uw n J t` is represented by `∂_J u_n(t)`. -/
lemma coeFn_Uw (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    d.Uw n J t =ᵐ[volume] fun x => d.uJ n J (t, x) := by
  have hm := memLp_slice d.hT (hinfPath_dsw d.hT d.hinfPath_g J) ht
  filter_upwards [Lp.coeFn_add (sl2 (dsw d.T J d.g) t) (Kop n J (d.h n t)), sl2_coeFn hm,
    coeFn_Kop n J (d.h n t)] with x h1 h2 h3
  unfold Uw
  rw [h1, Pi.add_apply, h2, h3]
  rfl

/-- The norm of `Uw n J t`. -/
lemma norm_Uw (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    ‖d.Uw n J t‖ = nrm fun x => d.uJ n J (t, x) := by
  rw [Lp.norm_def, eLpNorm_congr_ae (d.coeFn_Uw n ht J)]
  rfl

/-- `U` is `Uw` for the empty word. -/
lemma U_eq_Uw (n : ℕ) (t : ℝ) : d.U n t = d.Uw n [] t := rfl

/-- `v = ρ_n ⋆ u_n(t)`. -/
@[expose] noncomputable def v (n : ℕ) (t : ℝ) : Plane → ℂ :=
  mollify (mrho n) fun x => d.uJ n [] (t, x)

/-- `ρ_n ⋆ u_n(t) ∈ H^∞`. -/
lemma hinf_v (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) : Hinf (d.v n t) :=
  hinf_conv_mol n (d.hinf_uJ_nil n ht)

/-- `ρ_n ⋆ U_n(t) = v_n(t)`. -/
lemma kf_U (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) : kf n [] (d.U n t) = d.v n t :=
  conv_congr (d.coeFn_Uw n ht [])

/-- `L(t) v`, the right hand side of the regularised equation before mollification. -/
@[expose] noncomputable def Lv (n : ℕ) (t : ℝ) : Plane → ℂ :=
  Lop d.κ (d.bs t) (d.cs t) (d.v n t)

/-- `L(t) v_n(t) ∈ H^∞`. -/
lemma hinf_Lv (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) : Hinf (d.Lv n t) :=
  Lop_hinf (d.opBound_all ht) (d.hinf_v n ht)

/-- `A_n(t) U_n(t) = L(t) v_n(t)` almost everywhere. -/
lemma coeFn_AU (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.A n t (d.U n t) =ᵐ[volume] d.Lv n t := by
  have h := d.coeFn_A n ht (d.U n t)
  rwa [d.kf_U n ht] at h

/-- The derivatives of `ρ_n ⋆ L(t) v_n(t)`. -/
lemma kf_AU (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    kf n J (d.A n t (d.U n t)) = mollify (mrho n) (iterD e J (d.Lv n t)) :=
  kf_of_ae n J (d.hinf_Lv n ht) (d.coeFn_AU n ht)

/-- `Kop n J` applied to `A_n(t) U_n(t)`. -/
lemma coeFn_Kop_AU (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    Kop n J (d.A n t (d.U n t)) =ᵐ[volume] mollify (mrho n) (iterD e J (d.Lv n t)) := by
  rw [← d.kf_AU n ht]
  exact coeFn_Kop _ _ _

/-- `∂_t ∂_J u_n = ∂_J f + ρ_n ⋆ ∂_J L v_n` in `L²`. -/
lemma hasDerivWithinAt_Uw (n : ℕ) (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    HasDerivWithinAt (d.Uw n J) (sl2 (dsw d.T J d.f) t + Kop n J (d.A n t (d.U n t)))
      (Icc 0 d.T) t := by
  refine HasDerivWithinAt.add ?_ ?_
  · exact hasDerivWithinAt_sl2 d.hT (hinfPath_dsw d.hT d.hinfPath_g J)
      (hinfPath_dsw d.hT d.hf J) (fun s hs t ht x => d.dsw_g_sub J hs ht x) ht
  · exact ((Kop n J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (d.hasDerivWithinAt_h n ht)

/-- The pointwise equation for `∂_J u_n`. -/
lemma hasDerivWithinAt_uJ (n : ℕ) (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : Plane) :
    HasDerivWithinAt (fun r => d.uJ n J (r, x))
      (dsw d.T J d.f (t, x) + mollify (mrho n) (iterD e J (d.Lv n t)) x) (Icc 0 d.T) t := by
  obtain ⟨L, hL⟩ := exists_evalCLM ((kernel_mrho n).wk J) x
  have h1 := L.hasFDerivAt.comp_hasDerivWithinAt t (d.hasDerivWithinAt_h n ht)
  have h2 : (L ∘ d.h n) = fun r => kf n J (d.h n r) x := funext fun r => hL _
  have h3 : L (d.A n t (d.U n t)) = mollify (mrho n) (iterD e J (d.Lv n t)) x := by
    rw [hL, ← d.kf_AU n ht]
    rfl
  rw [h2, h3] at h1
  exact (d.hasDerivWithinAt_dsw_g J ht x).add h1

/-- `u_n(0) = u₀`. -/
lemma uJ_zero (n : ℕ) (x : Plane) : d.uJ n [] (0, x) = d.u₀ x := by
  have h : kf n [] (d.h n 0) x = 0 := by
    have h0 : kf n [] (0 : E2) x = 0 := by
      obtain ⟨L, hL⟩ := exists_evalCLM (kernel_mrho n) x
      change mollify (mrho n) (0 : E2) x = 0
      rw [← hL, map_zero]
    rw [d.h_zero, h0]
  change d.g (0, x) + kf n [] (d.h n 0) x = d.u₀ x
  rw [h, add_zero]
  simp [g]

end Data

end Magnetic.LinEvo
