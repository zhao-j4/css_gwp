module

public import css_gwp.Picard.ScalarBounds.Product
public import css_gwp.Picard.ConnBounds
import css_gwp.Magnetic.Covariant.IterD

/-!
# The forcing term of the equation for the perturbation `u = ψ - φ̊`

The bound of `𝐃_J (𝐃^j 𝐃_j φ̊ + (div a + V) φ̊)` for `|J| ≤ N`, where `a = Å + v`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.AffineBounds

/-- `‖∂_J (c f)‖`. -/
theorem gradNorm_const_mul_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (n : ℕ) :
    gradNorm n 2 (fun x => c * f x) ≤ ‖c‖ₑ * gradNorm n 2 f := by
  unfold gradNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  have h : iterD e (List.ofFn J) (fun x => c * f x) =
      c • iterD e (List.ofFn J) f := iterD_clm hf (c • ContinuousLinearMap.id ℝ ℝ) _
  rw [h, eLpNorm_const_smul]

/-- A single derivative of order `n` of a covariant derivative is a covariant derivative. -/
theorem jetNorm_comp_le (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ) (I : List (Fin 2)) (n : ℕ)
    {B : ℝ≥0∞} (h : jetNorm (fun J => iterCovD A e J Φ) (n + I.length) 2 ≤ B) :
    jetNorm (fun J => iterCovD A e J (iterCovD A e I Φ)) n 2 ≤ 2 ^ n * B := by
  refine (Finset.sum_le_card_nsmul Finset.univ _ B fun J _ => ?_).trans_eq
    (by simp [nsmul_eq_mul])
  change eLpNorm (iterCovD A e (List.ofFn J) (iterCovD A e I Φ)) 2 volume ≤ B
  rw [← iterCovD_append]
  refine le_trans ?_ h
  have hlen : (List.ofFn J ++ I).length = n + I.length := by simp
  rw [← hlen]
  have h1 := Finset.single_le_sum
    (f := fun K : Fin (List.ofFn J ++ I).length → Fin 2 =>
      eLpNorm (iterCovD A e (List.ofFn K) Φ) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ (List.ofFn J ++ I).get)
  simpa only [jetNorm, List.ofFn_get] using h1

/-- One term of a jet norm. -/
theorem term_le_jetNorm (U : List (Fin 2) → Plane → ℂ) (J : List (Fin 2)) :
    eLpNorm (U J) 2 volume ≤ jetNorm U J.length 2 := by
  have h := Finset.single_le_sum
    (f := fun K : Fin J.length → Fin 2 => eLpNorm (U (List.ofFn K)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ J.get)
  simpa only [jetNorm, List.ofFn_get] using h

/-- The forcing term, decomposed: `a = Å + v`, `W_j = 𝐃_Åj Φ`. -/
theorem forcing_eq {A b v : Fin 2 → Plane → ℝ} (hA : ∀ k, ContDiff ℝ ∞ (A k))
    (hv : ∀ k, ContDiff ℝ ∞ (v k)) (hb : ∀ k x, b k x = A k x + v k x)
    {Φ : Plane → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (g0 : Plane → ℝ) (x : Plane) :
    covLap (conn b) e Φ x +
        (((fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) + g0 x : ℝ)) : ℂ) * Φ x =
      (iterCovD (conn A) e [0, 0] Φ x + iterCovD (conn A) e [1, 1] Φ x) +
        (-2 * Complex.I) * (((v 0 x : ℝ) : ℂ) * iterCovD (conn A) e [0] Φ x +
          ((v 1 x : ℝ) : ℂ) * iterCovD (conn A) e [1] Φ x) +
        (1 - Complex.I) *
          (((fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) : ℝ) : ℂ) * Φ x) +
        ((g0 x - v 0 x * v 0 x - v 1 x * v 1 x : ℝ) : ℂ) * Φ x := by
  have key : ∀ j : Fin 2, covD (conn b) (e j) (covD (conn b) (e j) Φ) x =
      covD (conn A) (e j) (covD (conn A) (e j) Φ) x -
        2 * Complex.I * (v j x : ℂ) * covD (conn A) (e j) Φ x -
        Complex.I * (fderiv ℝ (v j) x (e j) : ℂ) * Φ x - (v j x : ℂ) * (v j x : ℂ) * Φ x := by
    intro j
    set W : Plane → ℂ := covD (conn A) (e j) Φ with hW
    have hWs : ContDiff ℝ ∞ W := contDiff_iterCovD_conn hA hΦ [j]
    have hWd : DifferentiableAt ℝ W x := hWs.differentiable (by simp) x
    have hΦd : DifferentiableAt ℝ Φ x := hΦ.differentiable (by simp) x
    have hvd : DifferentiableAt ℝ (v j) x := (hv j).differentiable (by simp) x
    have hvc : DifferentiableAt ℝ (fun y => (v j y : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hvd
    have hdv : fderiv ℝ (fun y => (v j y : ℂ)) x (e j) = (fderiv ℝ (v j) x (e j) : ℂ) := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp x hvd.hasFDerivAt
      rw [show (fun y => (v j y : ℂ)) = Complex.ofRealCLM ∘ v j from rfl, h.fderiv]
      rfl
    have e1 : covD (conn b) (e j) Φ =
        fun y => W y - Complex.I * ((v j y : ℂ) * Φ y) := by
      funext y
      simp only [hW, covD, conn_apply_basis, hb]
      push_cast
      ring
    have hp : DifferentiableAt ℝ (fun y => (v j y : ℂ) * Φ y) x := hvc.fun_mul hΦd
    rw [e1]
    unfold covD
    rw [fderiv_fun_sub hWd (hp.const_mul Complex.I), sub_apply,
      fderiv_const_mul hp Complex.I, smul_apply, fderiv_fun_mul hvc hΦd, add_apply,
      smul_apply, smul_apply, hdv]
    simp only [hW, covD, conn_apply_basis, hb, smul_eq_mul]
    push_cast
    linear_combination ((v j x : ℂ) * (v j x : ℂ) * Φ x) * Complex.I_sq
  unfold covLap
  rw [Fin.sum_univ_two, key 0, key 1]
  change _ = covD (conn A) (e 0) (covD (conn A) (e 0) Φ) x +
      covD (conn A) (e 1) (covD (conn A) (e 1) Φ) x +
    (-2 * Complex.I) * ((v 0 x : ℂ) * covD (conn A) (e 0) Φ x +
      (v 1 x : ℂ) * covD (conn A) (e 1) Φ x) + _ + _
  push_cast
  ring
/-! ### The steps of the bound of the forcing term

Throughout, `b = Å + v` is a perturbation of the potential of a background `(Å, φ̊)`, and
`Φ = φ̊`. -/

/-- The assumptions on the background and on the perturbation `v = b - Å` of its potential. -/
private structure Pert (N : ℕ) (M : ℝ≥0) (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ) : Prop where
  bg : IsBackground X₀
  cov : covEnergy (N + 2) (conn X₀.a) X₀.φ ≤ M
  split : ∀ k x, b k x = X₀.a k x + v k x
  hinf : ∀ k, Hinf (v k)
  le : ∀ k, ∀ n ≤ N, gradNorm n 2 (v k) ≤ M

private theorem Pert.smooth_b {N : ℕ} {M : ℝ≥0} {X₀ : FEConfig} {b v : Fin 2 → Plane → ℝ}
    (p : Pert N M X₀ b v) (k : Fin 2) : ContDiff ℝ ∞ (b k) := by
  have e1 : b k = fun x => X₀.a k x + v k x := funext (p.split k)
  rw [e1]
  exact (p.bg.smooth_a k).add (p.hinf k).1

private theorem Pert.sub_eq {N : ℕ} {M : ℝ≥0} {X₀ : FEConfig} {b v : Fin 2 → Plane → ℝ}
    (p : Pert N M X₀ b v) (k : Fin 2) : (fun x => b k x - X₀.a k x) = v k := by
  funext x; rw [p.split]; ring

/-- The covariant derivatives of orders `1, …, N + 2` of the background field are bounded by
`M + 1`, by the energy bound. -/
private theorem jet_background_le {N : ℕ} {M : ℝ≥0} {X₀ : FEConfig}
    (hcov : covEnergy (N + 2) (conn X₀.a) X₀.φ ≤ M) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ N + 2) :
    jetNorm (fun J => iterCovD (conn X₀.a) e J X₀.φ) n 2 ≤ ((M + 1 : ℝ≥0) : ℝ≥0∞) := by
  refine le_succ_of_sq_le (le_trans (le_add_left ?_) hcov)
  exact Finset.single_le_sum
    (f := fun n => jetNorm (fun J => iterCovD (conn X₀.a) e J X₀.φ) n 2 ^ 2)
    (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- Change of potential: a function whose `𝐃_Å` derivatives of orders `≤ N` are bounded by
`2^N · 2 (M + 1)` has bounded `𝐃_b` derivatives. -/
private theorem change_potential (N : ℕ) (hN : 3 ≤ N) : ∃ Z : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ), Pert N M X₀ b v → ∀ w : Plane → ℂ, Hinf w →
    (∀ n ≤ N, jetNorm (fun J => iterCovD (conn X₀.a) e J w) n 2 ≤
      2 ^ N * (2 * ((M + 1 : ℝ≥0) : ℝ≥0∞))) →
    ∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn b) e J w) n 2 ≤ Z M := by
  obtain ⟨Ce, hCe⟩ := iterate_equiv N (by omega)
  obtain ⟨Cb, hCb⟩ := background_bound (N + 2) (by omega)
  set Ke : ℝ≥0 → ℝ≥0 := fun M => Cb M + 2 * N * M with hKe
  set Cq : ℝ≥0 → ℝ≥0 := fun M => Ce (Ke M) with hCq
  set S0 : ℝ≥0 → ℝ≥0 := fun M => 2 * (N + 1) * 2 ^ N * (M + 1) with hS0
  refine ⟨fun M => Cq M * (Cq M * S0 M), fun M X₀ b v p w hw h => ?_⟩
  have hbg := hCb M X₀ p.bg p.cov
  -- the equivalence of norms
  have hKsum : ∑ k, (eLpNorm (X₀.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N - 1),
      gradNorm n 2 (X₀.a k)) + ∑ k, hNorm (N - 1) (fun x => b k x - X₀.a k x) ≤
      (Ke M : ℝ≥0∞) := by
    rw [hKe, ENNReal.coe_add]
    refine add_le_add (le_trans (Finset.sum_le_sum fun k _ => add_le_add le_rfl
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by omega)))) hbg) ?_
    have h1 : ∀ k, hNorm (N - 1) (fun x => b k x - X₀.a k x) ≤
        ∑ _n ∈ Finset.range N, (M : ℝ≥0∞) := by
      intro k
      rw [p.sub_eq, hNorm, show N - 1 + 1 = N by omega]
      exact Finset.sum_le_sum fun n hn => p.le k n (Finset.mem_range.1 hn).le
    refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  have hbv : ∀ k, Hinf fun x => b k x - X₀.a k x := fun k => by
    rw [p.sub_eq]
    exact p.hinf k
  have heq := hCe (Ke M) X₀ b w p.bg hbv hw hKsum
  have hsum : ∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn X₀.a) e J w) n 2 ≤
      ((S0 M : ℝ≥0) : ℝ≥0∞) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ N * (2 * ((M + 1 : ℝ≥0) : ℝ≥0∞))) fun n hn =>
      h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
    simp only [hS0]
    push_cast
    ring
  have h1 := heq.1.1.trans (mul_le_mul' le_rfl (heq.2.2.trans (mul_le_mul' le_rfl hsum)))
  rwa [← ENNReal.coe_mul, ← ENNReal.coe_mul] at h1

/-- The covariant derivatives `W_j = 𝐃_Åj Φ` and the unperturbed Laplacian `𝐃_Å^j 𝐃_Åj Φ` of
the background have bounded `𝐃_b` derivatives. -/
private theorem background_terms (N : ℕ) (hN : 3 ≤ N) : ∃ Z : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ), Pert N M X₀ b v →
    (∀ (j : Fin 2), ∀ n ≤ N,
      jetNorm (fun J => iterCovD (conn b) e J (iterCovD (conn X₀.a) e [j] X₀.φ)) n 2 ≤ Z M) ∧
    ∀ J : List (Fin 2), J.length ≤ N → eLpNorm (iterCovD (conn b) e J fun x =>
      iterCovD (conn X₀.a) e [0, 0] X₀.φ x + iterCovD (conn X₀.a) e [1, 1] X₀.φ x) 2 volume ≤
        Z M := by
  obtain ⟨Z, hZ⟩ := change_potential N hN
  refine ⟨Z, fun M X₀ b v p => ?_⟩
  set Φ := X₀.φ with hΦdef
  have hA : ∀ k, ContDiff ℝ ∞ (X₀.a k) := p.bg.smooth_a
  have hWs : ∀ j : Fin 2, Hinf (iterCovD (conn X₀.a) e [j] Φ) := fun j =>
    p.bg.hinf_iterCovD [j] (by simp)
  have hHs : ∀ j : Fin 2, Hinf (iterCovD (conn X₀.a) e [j, j] Φ) := fun j =>
    p.bg.hinf_iterCovD [j, j] (by simp)
  have hWA : ∀ (I : List (Fin 2)), 1 ≤ I.length → I.length ≤ 2 → ∀ n ≤ N,
      jetNorm (fun J => iterCovD (conn X₀.a) e J (iterCovD (conn X₀.a) e I Φ)) n 2 ≤
        2 ^ N * ((M + 1 : ℝ≥0) : ℝ≥0∞) := by
    intro I h1 h2 n hn
    refine (jetNorm_comp_le _ _ I n (jet_background_le p.cov _ (by omega) (by omega))).trans ?_
    exact mul_le_mul' (pow_le_pow_right₀ one_le_two hn) le_rfl
  refine ⟨fun j n hn => ?_, fun J hJ => ?_⟩
  · refine le_trans ?_ (hZ M X₀ b v p _ (hWs j) fun n hn =>
      (hWA [j] (by simp) (by simp) n hn).trans (mul_le_mul' le_rfl
        (le_mul_of_one_le_left zero_le one_le_two)))
    exact Finset.single_le_sum
      (f := fun n => jetNorm (fun J => iterCovD (conn b) e J (iterCovD (conn X₀.a) e [j] Φ)) n 2)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  set H : Plane → ℂ := fun x =>
    iterCovD (conn X₀.a) e [0, 0] Φ x + iterCovD (conn X₀.a) e [1, 1] Φ x with hHdef
  have h1 : ∀ n ≤ N, jetNorm (fun J => iterCovD (conn X₀.a) e J H) n 2 ≤
      2 ^ N * (2 * ((M + 1 : ℝ≥0) : ℝ≥0∞)) := by
    intro n hn
    have h2 : jetNorm (fun J => iterCovD (conn X₀.a) e J H) n 2 ≤
        jetNorm (fun J => iterCovD (conn X₀.a) e J (iterCovD (conn X₀.a) e [0, 0] Φ)) n 2 +
        jetNorm (fun J => iterCovD (conn X₀.a) e J (iterCovD (conn X₀.a) e [1, 1] Φ)) n 2 := by
      unfold jetNorm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun I _ => ?_
      beta_reduce
      rw [hHdef, iterCovD_conn_add hA (hHs 0).1 (hHs 1).1]
      exact eLpNorm_add_le one_le_two
    refine h2.trans ?_
    rw [two_mul, mul_add]
    exact add_le_add (hWA [0, 0] (by simp) (by simp) n hn)
      (hWA [1, 1] (by simp) (by simp) n hn)
  refine (term_le_jetNorm (fun J => iterCovD (conn b) e J H) J).trans
    (le_trans ?_ (hZ M X₀ b v p H (hinf_add (hHs 0) (hHs 1)) h1))
  exact Finset.single_le_sum
    (f := fun n => jetNorm (fun J => iterCovD (conn b) e J H) n 2) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hJ))

/-- The sup norm of the perturbation of the potential (Agmon). -/
private theorem sup_perturbation : ∃ Cg : ℝ≥0, ∀ {N : ℕ} {M : ℝ≥0} {X₀ : FEConfig}
    {b v : Fin 2 → Plane → ℝ}, Pert N M X₀ b v → 2 ≤ N → ∀ k,
    eLpNorm (v k) ⊤ volume ≤ ((2 * Cg * M : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨Cg, hCg⟩ := sup_le_gradNorm
  refine ⟨Cg, fun {N M X₀ b v} p hN k => ?_⟩
  refine (hCg _ (p.hinf k)).trans ?_
  rw [← gradNorm_zero_eq 2 (v k)]
  refine (mul_le_mul' le_rfl (add_le_add (p.le k 0 (by omega)) (p.le k 2 hN))).trans_eq ?_
  push_cast; ring

/-- The background field `Φ` is bounded, and `𝐃_b Φ` is bounded in `L²`. -/
private theorem sup_background (N : ℕ) (hN : 3 ≤ N) : ∃ B : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ), Pert N M X₀ b v →
    eLpNorm X₀.φ ⊤ volume + jetNorm (fun J => iterCovD (conn b) e J X₀.φ) 1 2 ≤ B M := by
  obtain ⟨S, hCs⟩ := magEnergy_sup
  refine ⟨fun M => S M + 2 * (M + 1 + M * S M), fun M X₀ b v p => ?_⟩
  set Φ := X₀.φ with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := p.bg.smooth_φ
  have hA : ∀ k, ContDiff ℝ ∞ (X₀.a k) := p.bg.smooth_a
  have hΦsup : eLpNorm Φ ⊤ volume ≤ S M := by
    refine (hCs M X₀.a Φ hA hΦ ?_).1
    rw [ENNReal.ofReal_coe_nnreal]
    have h0 : eLpNorm (fun x => (1 - ‖Φ x‖ ^ 2) / 2) 2 volume ^ 2 ≤
        eLpNorm (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume ^ 2 := by
      refine pow_le_pow_left' (eLpNorm_mono_ae
        (g := fun x => 1 - ‖Φ x‖ ^ 2) ((continuous_const.sub
          (hΦ.continuous.norm.pow 2)).div_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)) 2
      rw [norm_div, Real.norm_ofNat]
      exact half_le_self (norm_nonneg _)
    refine le_trans (add_le_add h0 (Finset.sum_le_sum_of_subset
      (Finset.Icc_subset_Icc le_rfl (by omega : 3 ≤ N + 2)))) (le_trans ?_ p.cov)
    exact add_le_add le_self_add le_rfl
  have hΦjet1 : jetNorm (fun J => iterCovD (conn b) e J Φ) 1 2 ≤
      ((2 * (M + 1 + M * S M) : ℝ≥0) : ℝ≥0∞) := by
    have h1 : ∀ J : Fin 1 → Fin 2, eLpNorm (iterCovD (conn b) e (List.ofFn J) Φ) 2 volume ≤
        ((M + 1 + M * S M : ℝ≥0) : ℝ≥0∞) := by
      intro J
      set j := J 0 with hj
      have e0 : List.ofFn J = [j] := by simp [hj]
      have e1 : iterCovD (conn b) e [j] Φ = fun x => iterCovD (conn X₀.a) e [j] Φ x -
          Complex.I * ((v j x : ℂ) * Φ x) := by
        funext x
        change covD (conn b) (e j) Φ x = covD (conn X₀.a) (e j) Φ x - _
        simp only [covD, conn_apply_basis, p.split]
        push_cast
        ring
      rw [e0, e1, ENNReal.coe_add, ENNReal.coe_mul]
      have hvc : Continuous fun x => (v j x : ℂ) :=
        Complex.continuous_ofReal.comp (p.hinf j).1.continuous
      refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
      · refine (term_le_jetNorm (fun J => iterCovD (conn X₀.a) e J Φ) [j]).trans ?_
        exact jet_background_le p.cov 1 le_rfl (by omega)
      have h2 : eLpNorm (fun x => Complex.I * ((v j x : ℂ) * Φ x)) 2 volume =
          eLpNorm ((fun x => (v j x : ℂ)) • Φ) 2 volume :=
        eLpNorm_congr_norm_ae
          (continuous_const.mul (hvc.mul hΦ.continuous)).aestronglyMeasurable
          (hvc.smul hΦ.continuous).aestronglyMeasurable
          (Eventually.of_forall fun x => by simp)
      rw [h2]
      refine (eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := 2) (q := ⊤) (r := 2) (f := Φ)
        (φ := fun x => (v j x : ℂ)) hvc.aestronglyMeasurable
        hΦ.continuous.aestronglyMeasurable).trans (mul_le_mul' ?_ hΦsup)
      have h3 : eLpNorm (fun x => (v j x : ℂ)) 2 volume = eLpNorm (v j) 2 volume :=
        eLpNorm_congr_norm_ae hvc.aestronglyMeasurable (p.hinf j).1.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by simp)
      rw [h3, ← gradNorm_zero_eq]
      exact p.le j 0 (by omega)
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun J _ => h1 J).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one,
      nsmul_eq_mul, ENNReal.coe_mul 2]
    norm_num
  rw [ENNReal.coe_add]
  exact add_le_add hΦsup hΦjet1

/-- `‖𝐃_b^J (v_j 𝐃_Åj Φ)‖ ≤ C`, by the product estimate. -/
private theorem transport_term (N : ℕ) (hN : 3 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ), Pert N M X₀ b v → ∀ (j : Fin 2)
    (J : List (Fin 2)), J.length ≤ N → eLpNorm (iterCovD (conn b) e J fun x =>
      (v j x : ℂ) * iterCovD (conn X₀.a) e [j] X₀.φ x) 2 volume ≤ C M := by
  obtain ⟨Cp, hCp⟩ := product_le N
  obtain ⟨Z, hZ⟩ := background_terms N hN
  obtain ⟨Cg, hCg⟩ := sup_perturbation
  obtain ⟨Ca, hCa⟩ := magnetic_agmon
  set A0 : ℝ≥0 → ℝ≥0 := fun M => 2 * Cg * M + M with hA0
  refine ⟨fun M => Cp * (A0 M * Z M + (Ca * Z M + Z M) * M), fun M X₀ b v p j J hJ => ?_⟩
  have hbs := p.smooth_b
  set w := iterCovD (conn X₀.a) e [j] X₀.φ with hw
  have hwb : Hinf w := p.bg.hinf_iterCovD [j] (by simp)
  have hjw := (hZ M X₀ b v p).1 j
  have hwsup : eLpNorm w ⊤ volume ≤ ((Ca * Z M : ℝ≥0) : ℝ≥0∞) := by
      have hjet : IsCovJet (conn b) 2 w (fun J => iterCovD (conn b) e J w) :=
        isCovJet_of_contDiff (contDiff_conn_of hbs) hwb.1 2
      have hloc : ∀ k, MemLpLoc (b k) 2 := fun k K hK => by
        have : IsFiniteMeasure (volume.restrict K) :=
          isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
        obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hbs k).continuous.continuousOn
        exact MemLp.of_bound (hbs k).continuous.aestronglyMeasurable c
          (ae_restrict_of_forall_mem hK.measurableSet hc)
      have h := hCa (conn b) w _ (memLpLoc_conn hloc) ⟨hjet,
        fun m hm => (hjw m (by omega)).trans_lt ENNReal.coe_lt_top⟩
      have h0 : eLpNorm w 2 volume ≤ Z M := by
        refine le_trans ?_ (hjw 0 (by omega))
        exact term_le_jetNorm (fun J => iterCovD (conn b) e J w) []
      refine h.trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      refine (mul_le_mul' (ENNReal.rpow_le_rpow h0 (by norm_num))
        (ENNReal.rpow_le_rpow (hjw 2 (by omega)) (by norm_num))).trans_eq ?_
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
  have hA0' : eLpNorm (v j) ⊤ volume + gradNorm 1 2 (v j) ≤ A0 M := by
    rw [hA0, ENNReal.coe_add]
    exact add_le_add (hCg p (by omega) j) (p.le j 1 (by omega))
  have hB' : eLpNorm w ⊤ volume + jetNorm (fun J => iterCovD (conn b) e J w) 1 2 ≤
      ((Ca * Z M + Z M : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact add_le_add hwsup (hjw 1 (by omega))
  have h := hCp b (v j) w (A0 M) (Ca * Z M + Z M : ℝ≥0) (Z M) M hbs (p.hinf j).1 hwb.1 hA0' hB'
    (fun n _ hn => hjw n hn) ENNReal.coe_lt_top (p.le j) ENNReal.coe_lt_top J hJ
  refine h.trans (le_of_eq ?_)
  simp only [ENNReal.coe_mul, ENNReal.coe_add]

/-- Absorption of a constant and of `X` into `1 + X + Y`. -/
private theorem add_le_succ_mul (c X Y : ℝ≥0∞) : c + X ≤ (c + 1) * (1 + X + Y) := by
  rw [add_mul, one_mul]
  exact add_le_add (le_mul_of_one_le_right zero_le (le_self_add.trans le_self_add))
    (le_add_self.trans le_self_add)

/-- Absorption of a constant and of `Y` into `1 + X + Y`. -/
private theorem add_le_succ_mul' (c X Y : ℝ≥0∞) : c + Y ≤ (c + 1) * (1 + X + Y) := by
  rw [add_mul, one_mul]
  exact add_le_add (le_mul_of_one_le_right zero_le (le_self_add.trans le_self_add)) le_add_self

/-- `‖𝐃_b^J ((div v) Φ)‖ ≤ C (1 + X + Y)`. -/
private theorem divergence_term (N : ℕ) (hN : 3 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ), Pert N M X₀ b v → ∀ X Y : ℝ≥0∞,
    (∀ n, 1 ≤ n → n ≤ N → jetNorm (fun J => iterCovD (conn b) e J X₀.φ) n 2 ≤ M + X) →
    X < ⊤ → ∑ k, gradNorm (N + 1) 2 (v k) ≤ Y → Y < ⊤ → ∀ J : List (Fin 2), J.length ≤ N →
    eLpNorm (iterCovD (conn b) e J fun x =>
      ((fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) : ℝ) : ℂ) * X₀.φ x) 2 volume ≤
      C M * (1 + X + Y) := by
  obtain ⟨Cp, hCp⟩ := product_le N
  obtain ⟨Cg, hCg⟩ := sup_le_gradNorm
  obtain ⟨B, hB⟩ := sup_background N hN
  set A1 : ℝ≥0 → ℝ≥0 := fun M => 4 * Cg * M + 2 * M with hA1
  refine ⟨fun M => Cp * (A1 M * (M + 1) + B M * (2 * M + 1)),
    fun M X₀ b v p X Y hΦjet hXt hY hYt J hJ => ?_⟩
  have hv := p.hinf
  have hvn := p.le
  set d : Plane → ℝ := fun x => fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) with hd
  have hdH : Hinf d := hinf_add ((hv 0).dirD 0) ((hv 1).dirD 1)
  have hdn : ∀ n, gradNorm n 2 d ≤ gradNorm (n + 1) 2 (v 0) + gradNorm (n + 1) 2 (v 1) :=
    fun n => (gradNorm_add_le ((hv 0).dirD 0).1 ((hv 1).dirD 1).1 n one_le_two).trans
      (add_le_add (gradNorm_fderiv_le _ _ _ _) (gradNorm_fderiv_le _ _ _ _))
  have hdY : ∀ n ≤ N, gradNorm n 2 d ≤ 2 * M + Y := by
    intro n hn
    refine (hdn n).trans ?_
    rcases hn.lt_or_eq with h | h
    · rw [two_mul]
      exact le_trans (add_le_add (hvn 0 _ h) (hvn 1 _ h)) le_self_add
    · rw [h]
      rw [Fin.sum_univ_two] at hY
      exact hY.trans le_add_self
  have hdlow : ∀ n, n + 1 ≤ N → gradNorm n 2 d ≤ 2 * M := fun n hn => by
    rw [two_mul]
    exact (hdn n).trans (add_le_add (hvn 0 _ hn) (hvn 1 _ hn))
  have hMY : (2 : ℝ≥0∞) * M + Y < ⊤ := ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top, hYt⟩
  have hMX : (M : ℝ≥0∞) + X < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, hXt⟩
  have h3 : eLpNorm (iterCovD (conn b) e J fun x => (d x : ℂ) * X₀.φ x) 2 volume ≤
      Cp * (A1 M * (M + X) + B M * (2 * M + Y)) := by
    have hA1' : eLpNorm d ⊤ volume + gradNorm 1 2 d ≤ A1 M := by
      have h1 : eLpNorm d ⊤ volume ≤ ((4 * Cg * M : ℝ≥0) : ℝ≥0∞) := by
        refine (hCg _ hdH).trans ?_
        rw [← gradNorm_zero_eq 2 d]
        refine (mul_le_mul' le_rfl (add_le_add (hdlow 0 (by omega))
          (hdlow 2 (by omega)))).trans_eq ?_
        push_cast; ring
      refine (add_le_add h1 (hdlow 1 (by omega))).trans_eq ?_
      simp only [hA1, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
    exact hCp b d X₀.φ (A1 M) (B M) (M + X) (2 * M + Y) p.smooth_b hdH.1 p.bg.smooth_φ hA1'
      (hB M X₀ b v p) hΦjet hMX hdY hMY J hJ
  refine h3.trans ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_ofNat, ENNReal.coe_one]
  rw [mul_assoc, add_mul (A1 M * ((M : ℝ≥0∞) + 1)), mul_assoc (A1 M : ℝ≥0∞),
    mul_assoc (B M : ℝ≥0∞)]
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (add_le_succ_mul _ _ _))
    (mul_le_mul' le_rfl (add_le_succ_mul' _ _ _)))

/-- `‖∂^{(n)} (v_k²)‖ ≤ C` for `n ≤ N`: the product estimate with zero potential. -/
private theorem square_le (N : ℕ) (hN : 3 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ), Pert N M X₀ b v → ∀ (k : Fin 2), ∀ n ≤ N,
    gradNorm n 2 (fun x => v k x * v k x) ≤ C M := by
  obtain ⟨Cp, hCp⟩ := product_le N
  obtain ⟨Cg, hCg⟩ := sup_perturbation
  set A0 : ℝ≥0 → ℝ≥0 := fun M => 2 * Cg * M + M with hA0
  refine ⟨fun M => 2 ^ N * (Cp * (A0 M * M + A0 M * M)), fun M X₀ b v p k n hn => ?_⟩
  have hv := p.hinf
  have hvn := p.le
  set b0 : Fin 2 → Plane → ℝ := fun _ _ => 0 with hb0
  have hb0s : ∀ i, ContDiff ℝ ∞ (b0 i) := fun _ => contDiff_const
  have h0 : conn b0 = 0 := by
    funext x
    simp [conn, hb0]
  set w : Plane → ℂ := fun x => (v k x : ℂ) with hw
  have hwc : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp (hv k).1
  have hit : ∀ (I : List (Fin 2)) (f : Plane → ℝ), ContDiff ℝ ∞ f →
      eLpNorm (iterCovD (conn b0) e I fun x => (f x : ℂ)) 2 volume =
        eLpNorm (iterD e I f) 2 volume := by
    intro I f hf
    have h1 := iterD_clm hf Complex.ofRealCLM I
    simp only [Complex.ofRealCLM_apply] at h1
    rw [h0, iterCovD_zero, h1]
    exact eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp (contDiff_iterD hf I).continuous).aestronglyMeasurable
      (contDiff_iterD hf I).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  have hjw : ∀ m, jetNorm (fun J => iterCovD (conn b0) e J w) m 2 = gradNorm m 2 (v k) :=
    fun m => Finset.sum_congr rfl fun I _ => hit _ _ (hv k).1
  have hwsup : eLpNorm w ⊤ volume = eLpNorm (v k) ⊤ volume :=
    eLpNorm_congr_norm_ae hwc.continuous.aestronglyMeasurable
      (hv k).1.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by simp [hw])
  have hA0' : eLpNorm (v k) ⊤ volume + gradNorm 1 2 (v k) ≤ A0 M := by
    rw [hA0, ENNReal.coe_add]
    exact add_le_add (hCg p (by omega) k) (hvn k 1 (by omega))
  have hB' : eLpNorm w ⊤ volume + jetNorm (fun J => iterCovD (conn b0) e J w) 1 2 ≤ A0 M := by
    rw [hwsup, hjw]
    exact hA0'
  refine (gradNorm_le_of_forall (B := ((Cp * (A0 M * M + A0 M * M) : ℝ≥0) : ℝ≥0∞))
    fun I hI => ?_).trans ?_
  swap
  · rw [ENNReal.coe_mul (2 ^ N), ENNReal.coe_pow, ENNReal.coe_ofNat]
    exact mul_le_mul' (pow_le_pow_right₀ one_le_two hn) le_rfl
  have h := hCp b0 (v k) w (A0 M) (A0 M) M M hb0s (hv k).1 hwc hA0' hB'
    (fun m _ hm => (hjw m).le.trans (hvn k m hm)) ENNReal.coe_lt_top (hvn k)
    ENNReal.coe_lt_top I (hI ▸ hn)
  have e1 : (fun x => (v k x : ℂ) * w x) = fun x => ((v k x * v k x : ℝ) : ℂ) := by
    funext x; simp [hw]
  rw [e1] at h
  rw [hit I (fun x => v k x * v k x) ((hv k).1.mul (hv k).1)] at h
  refine h.trans (le_of_eq ?_)
  simp only [ENNReal.coe_mul, ENNReal.coe_add]

/-- `‖𝐃_b^J ((g₀ - |v|²) Φ)‖ ≤ C (1 + X + Y)`. -/
private theorem potential_term (N : ℕ) (hN : 3 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (X₀ : FEConfig) (b v : Fin 2 → Plane → ℝ), Pert N M X₀ b v → ∀ g0 : Plane → ℝ, Hinf g0 →
    (∀ n ≤ N, gradNorm n 2 g0 ≤ M) → ∀ X Y : ℝ≥0∞,
    (∀ n, 1 ≤ n → n ≤ N → jetNorm (fun J => iterCovD (conn b) e J X₀.φ) n 2 ≤ M + X) →
    X < ⊤ → ∀ J : List (Fin 2), J.length ≤ N →
    eLpNorm (iterCovD (conn b) e J fun x =>
      ((g0 x - v 0 x * v 0 x - v 1 x * v 1 x : ℝ) : ℂ) * X₀.φ x) 2 volume ≤
      C M * (1 + X + Y) := by
  obtain ⟨Cp, hCp⟩ := product_le N
  obtain ⟨Cg, hCg⟩ := sup_le_gradNorm
  obtain ⟨B, hB⟩ := sup_background N hN
  obtain ⟨Csq, hsq⟩ := square_le N hN
  set G4 : ℝ≥0 → ℝ≥0 := fun M => M + 2 * Csq M with hG4
  set A4 : ℝ≥0 → ℝ≥0 := fun M => 2 * Cg * G4 M + G4 M with hA4
  refine ⟨fun M => Cp * (A4 M * (M + 1) + B M * G4 M),
    fun M X₀ b v p g0 hg0 hg0n X Y hΦjet hXt J hJ => ?_⟩
  have hv := p.hinf
  have hMX : (M : ℝ≥0∞) + X < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, hXt⟩
  set g : Plane → ℝ := fun x => g0 x - v 0 x * v 0 x - v 1 x * v 1 x with hg
  have hsqs : ∀ k : Fin 2, ContDiff ℝ ∞ fun x => v k x * v k x := fun k => (hv k).1.mul (hv k).1
  have hsqH : ∀ k : Fin 2, Hinf fun x => v k x * v k x := by
    intro k
    refine ⟨hsqs k, fun I => ?_⟩
    have h := (term_le_gradNorm I 2 (fun x => v k x * v k x))
    have hfin : gradNorm I.length 2 (fun x => v k x * v k x) < ⊤ := by
      have hp : HinfPath 1 fun z : HPlane => v k z.2 := hinfPath_space (hv k)
      have hq : HinfPath 1 fun z : HPlane => v k z.2 * v k z.2 :=
        CbPath.bilin_hinf (ContinuousLinearMap.mul ℝ ℝ) (hp.cb one_pos) hp
      exact hinf_gradNorm_lt_top (hq.slice one_pos 0 ⟨le_rfl, zero_le_one⟩) _
    unfold MemLp
    rw [inhmgELpNorm_eq_eLpNorm one_le_two]
    exact h.trans_lt hfin
  have hgH : Hinf g := hinf_sub (hinf_sub hg0 (hsqH 0)) (hsqH 1)
  have hgn : ∀ n ≤ N, gradNorm n 2 g ≤ G4 M := by
    intro n hn
    refine (gradNorm_sub_le (hg0.1.sub (hsqs 0)) (hsqs 1) n one_le_two).trans ?_
    refine (add_le_add (gradNorm_sub_le hg0.1 (hsqs 0) n one_le_two) le_rfl).trans ?_
    refine (add_le_add (add_le_add (hg0n n hn) (hsq M X₀ b v p 0 n hn))
      (hsq M X₀ b v p 1 n hn)).trans_eq ?_
    simp only [hG4, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  have h4 : eLpNorm (iterCovD (conn b) e J fun x => (g x : ℂ) * X₀.φ x) 2 volume ≤
      Cp * (A4 M * (M + X) + B M * G4 M) := by
    have hA4' : eLpNorm g ⊤ volume + gradNorm 1 2 g ≤ A4 M := by
      have h1 : eLpNorm g ⊤ volume ≤ ((2 * Cg * G4 M : ℝ≥0) : ℝ≥0∞) := by
        refine (hCg _ hgH).trans ?_
        rw [← gradNorm_zero_eq 2 g]
        refine (mul_le_mul' le_rfl (add_le_add (hgn 0 (by omega))
          (hgn 2 (by omega)))).trans_eq ?_
        push_cast; ring
      refine (add_le_add h1 (hgn 1 (by omega))).trans_eq ?_
      simp only [hA4, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
    exact hCp b g X₀.φ (A4 M) (B M) (M + X) (G4 M) p.smooth_b hgH.1 p.bg.smooth_φ hA4'
      (hB M X₀ b v p) hΦjet hMX hgn ENNReal.coe_lt_top J hJ
  refine h4.trans ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
  rw [mul_assoc, add_mul (A4 M * ((M : ℝ≥0∞) + 1)), mul_assoc (A4 M : ℝ≥0∞)]
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (add_le_succ_mul _ _ _))
    (le_mul_of_one_le_right zero_le (le_self_add.trans le_self_add)))

/-- The triangle inequality for `𝐃_J (H - 2i (P₀ + P₁) + (1 - i) Q + R)`. -/
private theorem four_terms_le {b : Fin 2 → Plane → ℝ} (hbs : ∀ k, ContDiff ℝ ∞ (b k))
    {H Q R : Plane → ℂ} {P : Fin 2 → Plane → ℂ} (hH : ContDiff ℝ ∞ H)
    (hP : ∀ j, ContDiff ℝ ∞ (P j)) (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (J : List (Fin 2)) :
    eLpNorm (iterCovD (conn b) e J fun x =>
        H x + (-2 * Complex.I) * (P 0 x + P 1 x) + (1 - Complex.I) * Q x + R x) 2 volume ≤
      eLpNorm (iterCovD (conn b) e J H) 2 volume +
        2 * (eLpNorm (iterCovD (conn b) e J (P 0)) 2 volume +
          eLpNorm (iterCovD (conn b) e J (P 1)) 2 volume) +
        2 * eLpNorm (iterCovD (conn b) e J Q) 2 volume +
        eLpNorm (iterCovD (conn b) e J R) 2 volume := by
  have hPP : ContDiff ℝ ∞ fun x => P 0 x + P 1 x := (hP 0).add (hP 1)
  have hP2 : ContDiff ℝ ∞ fun x => (-2 * Complex.I) * (P 0 x + P 1 x) := contDiff_const.mul hPP
  have hQ2 : ContDiff ℝ ∞ fun x => (1 - Complex.I) * Q x := contDiff_const.mul hQ
  have eJ : iterCovD (conn b) e J (fun x =>
        H x + (-2 * Complex.I) * (P 0 x + P 1 x) + (1 - Complex.I) * Q x + R x) =
      fun x => iterCovD (conn b) e J H x +
        (-2 * Complex.I) * (iterCovD (conn b) e J (P 0) x + iterCovD (conn b) e J (P 1) x) +
        (1 - Complex.I) * iterCovD (conn b) e J Q x + iterCovD (conn b) e J R x := by
    rw [iterCovD_conn_add hbs ((hH.add hP2).add hQ2) hR,
      iterCovD_conn_add hbs (hH.add hP2) hQ2, iterCovD_conn_add hbs hH hP2,
      iterCovD_conn_const_mul hbs hPP, iterCovD_conn_const_mul hbs hQ,
      iterCovD_conn_add hbs (hP 0) (hP 1)]
  have hc1 : ‖(-2 * Complex.I)‖ₑ = 2 := by
    rw [← ofReal_norm]; simp
  have hc2 : ‖(1 - Complex.I)‖ₑ ≤ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
    norm_num
  rw [eJ]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
  · have e1 : (fun x => (-2 * Complex.I) *
        (iterCovD (conn b) e J (P 0) x + iterCovD (conn b) e J (P 1) x)) =
        (-2 * Complex.I) • fun x =>
          iterCovD (conn b) e J (P 0) x + iterCovD (conn b) e J (P 1) x := rfl
    rw [e1, eLpNorm_const_smul, hc1]
    exact mul_le_mul' le_rfl (eLpNorm_add_le one_le_two)
  · have e1 : (fun x => (1 - Complex.I) * iterCovD (conn b) e J Q x) =
        (1 - Complex.I) • iterCovD (conn b) e J Q := rfl
    rw [e1, eLpNorm_const_smul]
    exact mul_le_mul' hc2 le_rfl

/-- The bound of the forcing term, linear in the norm `X` of `u` and the norm `Y` of the top order
derivatives of `v`. -/
theorem forcing_le (N : ℕ) (hN : 3 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0) (X₀ : FEConfig)
    (b v : Fin 2 → Plane → ℝ) (g0 : Plane → ℝ) (u : Plane → ℂ) (X Y : ℝ≥0∞),
    IsBackground X₀ → covEnergy (N + 2) (conn X₀.a) X₀.φ ≤ M →
    (∀ k x, b k x = X₀.a k x + v k x) → (∀ k, Hinf (v k)) →
    (∀ k, ∀ n ≤ N, gradNorm n 2 (v k) ≤ M) → Hinf g0 → (∀ n ≤ N, gradNorm n 2 g0 ≤ M) → Hinf u →
    (∀ n, 1 ≤ n → n ≤ N →
      jetNorm (fun J => iterCovD (conn b) e J fun x => X₀.φ x + u x) n 2 ≤ M) →
    (∀ n ≤ N, jetNorm (fun J => iterCovD (conn b) e J u) n 2 ≤ X) → X < ⊤ →
    ∑ k, gradNorm (N + 1) 2 (v k) ≤ Y → Y < ⊤ → ∀ J : List (Fin 2), J.length ≤ N →
    eLpNorm (iterCovD (conn b) e J fun x => covLap (conn b) e X₀.φ x +
        (((fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) + g0 x : ℝ)) : ℂ) * X₀.φ x) 2 volume ≤
      C M * (1 + X + Y) := by
  obtain ⟨Cp, hCp⟩ := product_le N
  obtain ⟨Ce, hCe⟩ := iterate_equiv N (by omega)
  obtain ⟨Cb, hCb⟩ := background_bound (N + 2) (by omega)
  obtain ⟨Cs, hCs⟩ := magEnergy_sup
  obtain ⟨Cg, hCg⟩ := sup_le_gradNorm
  obtain ⟨Ca, hCa⟩ := magnetic_agmon
  set Ke : ℝ≥0 → ℝ≥0 := fun M => Cb M + 2 * N * M with hKe
  set Cq : ℝ≥0 → ℝ≥0 := fun M => Ce (Ke M) with hCq
  set S0 : ℝ≥0 → ℝ≥0 := fun M => 2 * (N + 1) * 2 ^ N * (M + 1) with hS0
  set Z : ℝ≥0 → ℝ≥0 := fun M => Cq M * (Cq M * S0 M) with hZ
  set S : ℝ≥0 → ℝ≥0 := fun M => Cs M with hS
  set B : ℝ≥0 → ℝ≥0 := fun M => S M + 2 * (M + 1 + M * S M) with hB
  set A0 : ℝ≥0 → ℝ≥0 := fun M => 2 * Cg * M + M with hA0
  set A1 : ℝ≥0 → ℝ≥0 := fun M => 4 * Cg * M + 2 * M with hA1
  set G4 : ℝ≥0 → ℝ≥0 := fun M => M + 2 * (2 ^ N * (Cp * (A0 M * M + A0 M * M))) with hG4
  set A4 : ℝ≥0 → ℝ≥0 := fun M => 2 * Cg * G4 M + G4 M with hA4
  set W2 : ℝ≥0 → ℝ≥0 := fun M => Cp * (A0 M * Z M + (Ca * Z M + Z M) * M) with hW2
  set D : ℝ≥0 → ℝ≥0 := fun M => Z M + 4 * W2 M + 2 * (Cp * (A1 M * (M + 1) + B M * (2 * M + 1))) +
    Cp * (A4 M * (M + 1) + B M * G4 M) with hD
  obtain ⟨Z, hZ⟩ := background_terms N hN
  obtain ⟨Ct, hCt⟩ := transport_term N hN
  obtain ⟨Cd, hCd⟩ := divergence_term N hN
  obtain ⟨Cq, hCq⟩ := potential_term N hN
  refine ⟨fun M => Z M + 4 * Ct M + 2 * Cd M + Cq M,
    fun M X₀ b v g0 u X Y hX₀ hcov hb hv hvn hg0 hg0n hu hψ hX hXt hY hYt J hJ => ?_⟩
  have p : Pert N M X₀ b v := ⟨hX₀, hcov, hb, hv, hvn⟩
  have hbs := p.smooth_b
  set Φ := X₀.φ with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := hX₀.smooth_φ
  -- Step 1: the `𝐃_b` derivatives of `Φ` are bounded by `M + X`
  have hΦjet : ∀ n, 1 ≤ n → n ≤ N →
      jetNorm (fun J => iterCovD (conn b) e J Φ) n 2 ≤ M + X := by
    intro n h1 h2
    refine le_trans ?_ (add_le_add (hψ n h1 h2) (hX n h2))
    unfold jetNorm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    have hs : ContDiff ℝ ∞ fun x => Φ x + u x := hΦ.add hu.1
    have e1 : Φ = fun x => (Φ x + u x) - u x := by funext x; ring
    conv_lhs => rw [e1]
    beta_reduce
    rw [iterCovD_conn_sub hbs hs hu.1]
    exact eLpNorm_sub_le one_le_two
  have hMX : (M : ℝ≥0∞) + X < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, hXt⟩
  -- Step 2: rewrite the forcing term as `H - 2i v^j W_j + (1 - i) (div v) Φ + (g₀ - |v|²) Φ`
  set H : Plane → ℂ := fun x =>
    iterCovD (conn X₀.a) e [0, 0] Φ x + iterCovD (conn X₀.a) e [1, 1] Φ x with hHdef
  set P : Fin 2 → Plane → ℂ := fun j x => (v j x : ℂ) * iterCovD (conn X₀.a) e [j] Φ x with hP
  set Q : Plane → ℂ := fun x =>
    ((fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) : ℝ) : ℂ) * Φ x with hQ
  set R : Plane → ℂ := fun x => ((g0 x - v 0 x * v 0 x - v 1 x * v 1 x : ℝ) : ℂ) * Φ x with hR
  have eF : (fun x => covLap (conn b) e Φ x +
        (((fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) + g0 x : ℝ)) : ℂ) * Φ x) =
      fun x => H x + (-2 * Complex.I) * (P 0 x + P 1 x) + (1 - Complex.I) * Q x + R x :=
    funext fun x => forcing_eq hX₀.smooth_a (fun k => (hv k).1) hb hΦ g0 x
  have hHs : ContDiff ℝ ∞ H :=
    (hX₀.hinf_iterCovD [0, 0] (by simp)).1.add (hX₀.hinf_iterCovD [1, 1] (by simp)).1
  have hPs : ∀ j, ContDiff ℝ ∞ (P j) := fun j =>
    (Complex.ofRealCLM.contDiff.comp (hv j).1).mul (hX₀.hinf_iterCovD [j] (by simp)).1
  have hQs : ContDiff ℝ ∞ Q := (Complex.ofRealCLM.contDiff.comp
    (hinf_add ((hv 0).dirD 0) ((hv 1).dirD 1)).1).mul hΦ
  have hsq : ∀ k : Fin 2, ContDiff ℝ ∞ fun x => v k x * v k x := fun k => (hv k).1.mul (hv k).1
  have hRs : ContDiff ℝ ∞ R :=
    (Complex.ofRealCLM.contDiff.comp ((hg0.1.sub (hsq 0)).sub (hsq 1))).mul hΦ
  rw [eF]
  refine (four_terms_le hbs hHs hPs hQs hRs J).trans ?_
  -- Step 3: estimate the four terms
  have h1w : (1 : ℝ≥0∞) ≤ 1 + X + Y := le_self_add.trans le_self_add
  have hconst : ∀ c : ℝ≥0∞, c ≤ c * (1 + X + Y) := fun c => le_mul_of_one_le_right zero_le h1w
  refine (add_le_add (add_le_add (add_le_add (((hZ M X₀ b v p).2 J hJ).trans (hconst _))
    (mul_le_mul' le_rfl (add_le_add ((hCt M X₀ b v p 0 J hJ).trans (hconst _))
      ((hCt M X₀ b v p 1 J hJ).trans (hconst _)))))
    (mul_le_mul' le_rfl (hCd M X₀ b v p X Y hΦjet hXt hY hYt J hJ)))
    (hCq M X₀ b v p g0 hg0 hg0n X Y hΦjet hXt J hJ)).trans_eq ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

end Magnetic.AffineBounds
