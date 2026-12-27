module

public import css_gwp.Picard.ScalarBounds.Equiv
import css_gwp.Magnetic.Covariant.IterD

/-!
# Covariant derivatives of products on the plane

Linearity and the Leibniz rule for `𝐃_J`, and the bound of `𝐃_J (g ψ)` from the tame estimate.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.AffineBounds

variable {b : Fin 2 → Plane → ℝ} {f g : Plane → ℂ}

/-- `𝐃_J (f + g) = 𝐃_J f + 𝐃_J g`. -/
theorem iterCovD_conn_add (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (J : List (Fin 2)) :
    iterCovD (conn b) e J (fun x => f x + g x) =
      fun x => iterCovD (conn b) e J f x + iterCovD (conn b) e J g x := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have h1 := (contDiff_iterCovD_conn hb hf J).differentiable (by simp) x
    have h2 := (contDiff_iterCovD_conn hb hg J).differentiable (by simp) x
    change covD (conn b) (e j) (iterCovD (conn b) e J fun x => f x + g x) x =
      covD (conn b) (e j) (iterCovD (conn b) e J f) x +
        covD (conn b) (e j) (iterCovD (conn b) e J g) x
    rw [ih]
    unfold covD
    rw [fderiv_fun_add h1 h2, add_apply]
    ring

/-- `𝐃_J (c f) = c 𝐃_J f`. -/
theorem iterCovD_conn_const_mul (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hf : ContDiff ℝ ∞ f) (c : ℂ)
    (J : List (Fin 2)) :
    iterCovD (conn b) e J (fun x => c * f x) = fun x => c * iterCovD (conn b) e J f x := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have h1 := (contDiff_iterCovD_conn hb hf J).differentiable (by simp) x
    change covD (conn b) (e j) (iterCovD (conn b) e J fun x => c * f x) x =
      c * covD (conn b) (e j) (iterCovD (conn b) e J f) x
    rw [ih]
    unfold covD
    rw [fderiv_const_mul h1, smul_apply, smul_eq_mul]
    ring

/-- `𝐃_J (f - g) = 𝐃_J f - 𝐃_J g`. -/
theorem iterCovD_conn_sub (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (J : List (Fin 2)) :
    iterCovD (conn b) e J (fun x => f x - g x) =
      fun x => iterCovD (conn b) e J f x - iterCovD (conn b) e J g x := by
  have e1 : (fun x => f x - g x) = fun x => f x + (-1) * g x := by funext x; ring
  have h2 : ContDiff ℝ ∞ fun x => (-1) * g x := contDiff_const.mul hg
  rw [e1, iterCovD_conn_add hb hf h2, iterCovD_conn_const_mul hb hg]
  funext x
  ring

private theorem covD_list_map_sum (A : Plane → Plane →L[ℝ] ℝ) (v x : Plane)
    {ι : Type*} (l : List ι) (F G : ι → Plane → ℂ)
    (hF : ∀ i ∈ l, DifferentiableAt ℝ (F i) x) (hG : ∀ i ∈ l, covD A v (F i) x = G i x) :
    DifferentiableAt ℝ (fun y => (l.map fun i => F i y).sum) x ∧
      covD A v (fun y => (l.map fun i => F i y).sum) x = (l.map fun i => G i x).sum := by
  induction l with
  | nil => exact ⟨differentiableAt_const 0, by simp [covD]⟩
  | cons i l ih =>
    have h1 := hF i List.mem_cons_self
    obtain ⟨h2, h3⟩ := ih (fun j hj => hF j (List.mem_cons_of_mem i hj))
      (fun j hj => hG j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨h1.fun_add h2, ?_⟩
    rw [← hG i List.mem_cons_self, ← h3]
    unfold covD
    rw [fderiv_fun_add h1 h2, add_apply]
    ring

/-- The Leibniz rule for `𝐃_J (g ψ)` with `g` real. -/
theorem iterCovD_conn_mul (hb : ∀ k, ContDiff ℝ ∞ (b k)) {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ) (J : List (Fin 2)) :
    iterCovD (conn b) e J (fun x => (g x : ℂ) * ψ x) =
      leibJet (fun K => iterD e K g) (fun L => iterCovD (conn b) e L ψ) J := by
  induction J with
  | nil =>
    funext x
    rw [leibJet_nil]
    rfl
  | cons j J ih =>
    funext x
    change covD (conn b) (e j) (iterCovD (conn b) e J fun x => (g x : ℂ) * ψ x) x = _
    rw [ih, leibJet_cons]
    have hV : ∀ K : List (Fin 2), DifferentiableAt ℝ (iterD e K g) x := fun K =>
      (contDiff_iterD hg K).differentiable (by simp) x
    have hVc : ∀ K : List (Fin 2), DifferentiableAt ℝ (fun y => ((iterD e K g y : ℝ) : ℂ)) x :=
      fun K =>
      Complex.ofRealCLM.differentiableAt.comp x (hV K)
    have hU : ∀ L : List (Fin 2), DifferentiableAt ℝ (iterCovD (conn b) e L ψ) x := fun L =>
      (contDiff_iterCovD_conn hb hψ L).differentiable (by simp) x
    refine (covD_list_map_sum (conn b) (e j) x (jetSplits J)
      (fun p y => ((iterD e p.1 g y : ℝ) : ℂ) * iterCovD (conn b) e p.2 ψ y)
      (fun p y => ((iterD e (j :: p.1) g y : ℝ) : ℂ) * iterCovD (conn b) e p.2 ψ y +
        ((iterD e p.1 g y : ℝ) : ℂ) * iterCovD (conn b) e (j :: p.2) ψ y)
      (fun p _ => (hVc p.1).fun_mul (hU p.2)) fun p _ => ?_).2
    have hf : fderiv ℝ (fun y => ((iterD e p.1 g y : ℝ) : ℂ)) x (e j) =
        ((iterD e (j :: p.1) g x : ℝ) : ℂ) := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp x (hV p.1).hasFDerivAt
      rw [show (fun y => ((iterD e p.1 g y : ℝ) : ℂ)) = Complex.ofRealCLM ∘ iterD e p.1 g from rfl,
        h.fderiv]
      rfl
    change _ = ((iterD e (j :: p.1) g x : ℝ) : ℂ) * iterCovD (conn b) e p.2 ψ x +
      ((iterD e p.1 g x : ℝ) : ℂ) * covD (conn b) (e j) (iterCovD (conn b) e p.2 ψ) x
    unfold covD
    rw [fderiv_fun_mul (hVc p.1) (hU p.2), add_apply, smul_apply, smul_apply, hf]
    simp only [smul_eq_mul]
    ring

/-- `‖𝐃_J (g ψ)‖_{L²} ≤ C (A X + B Y)` for `|J| ≤ N`, where `A` bounds `g` in `L^∞ ∩ Ḣ¹`, `B`
bounds `ψ` in `L^∞` and `𝐃ψ` in `L²`, `X` the covariant derivatives of `ψ` and `Y` the derivatives
of `g`. -/
theorem product_le (N : ℕ) : ∃ C : ℝ≥0, ∀ (b : Fin 2 → Plane → ℝ) (g : Plane → ℝ) (ψ : Plane → ℂ)
    (A B X Y : ℝ≥0∞), (∀ k, ContDiff ℝ ∞ (b k)) → ContDiff ℝ ∞ g → ContDiff ℝ ∞ ψ →
    eLpNorm g ⊤ volume + gradNorm 1 2 g ≤ A →
    eLpNorm ψ ⊤ volume + jetNorm (fun J => iterCovD (conn b) e J ψ) 1 2 ≤ B →
    (∀ n, 1 ≤ n → n ≤ N → jetNorm (fun J => iterCovD (conn b) e J ψ) n 2 ≤ X) → X < ⊤ →
    (∀ n ≤ N, gradNorm n 2 g ≤ Y) → Y < ⊤ → ∀ J : List (Fin 2), J.length ≤ N →
    eLpNorm (iterCovD (conn b) e J fun x => (g x : ℂ) * ψ x) 2 volume ≤ C * (A * X + B * Y) := by
  choose Ct hCt using tame_product
  set C0 : ℝ≥0 := 1 + ∑ m ∈ Finset.range (N + 1), Ct m with hC0
  refine ⟨2 ^ N * C0, fun b g ψ A B X Y hb hg hψ hA hB hX hXt hY hYt J hJ => ?_⟩
  rw [iterCovD_conn_mul hb hg hψ]
  have key : ∀ q ∈ jetSplits J, eLpNorm (fun x => ((iterD e q.1 g x : ℝ) : ℂ) *
      iterCovD (conn b) e q.2 ψ x) 2 volume ≤ (C0 : ℝ≥0∞) * (A * X + B * Y) := by
    intro q hq
    have hlen := length_of_mem_jetSplits q hq
    rcases Nat.eq_zero_or_pos J.length with h0 | h0
    · have h1 : q.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : q.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [h1, h2]
      have hgm : eLpNorm (fun x => (g x : ℂ)) 2 volume ≤ Y := by
        refine le_trans (le_of_eq ?_) (hY 0 (Nat.zero_le _))
        rw [gradNorm_zero_eq]
        exact eLpNorm_congr_norm_ae
          (Complex.continuous_ofReal.comp hg.continuous).aestronglyMeasurable
          hg.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
      have h3 := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := 2) (q := ⊤) (r := 2) (f := ψ)
        (φ := fun x => (g x : ℂ))
        (Complex.continuous_ofReal.comp hg.continuous).aestronglyMeasurable
        hψ.continuous.aestronglyMeasurable
      change eLpNorm ((fun x => (g x : ℂ)) • ψ) 2 volume ≤ _
      have h4 : eLpNorm (fun x => (g x : ℂ)) 2 volume * eLpNorm ψ ⊤ volume ≤ Y * B :=
        mul_le_mul' hgm (le_self_add.trans hB)
      refine (h3.trans h4).trans ?_
      rw [mul_comm]
      exact (le_add_self : B * Y ≤ A * X + B * Y).trans
        (le_mul_of_one_le_left zero_le (ENNReal.coe_le_coe.2 le_self_add))
    · have hfin : ∀ n, 1 ≤ n → n ≤ J.length → gradNorm n 2 g < ⊤ := fun n _ h2 =>
        (hY n (h2.trans hJ)).trans_lt hYt
      have hfin2 : ∀ n, 1 ≤ n → n ≤ J.length →
          jetNorm (fun J => iterCovD (conn b) e J ψ) n 2 < ⊤ := fun n h1 h2 =>
        (hX n h1 (h2.trans hJ)).trans_lt hXt
      refine (hCt J.length b g ψ q.1 q.2 hlen hb hg hψ hfin hfin2).trans ?_
      refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) (add_le_add
        (mul_le_mul' hA (hX _ h0 hJ)) (mul_le_mul' hB (hY _ hJ)))
      exact (Finset.single_le_sum (f := Ct) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hJ))).trans le_add_self
  refine (eLpNorm_leibJet_le one_le_two _ _ J _ key).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul' (pow_le_pow_right₀ one_le_two hJ) le_rfl

end Magnetic.AffineBounds
