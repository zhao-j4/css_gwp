module

public import css_gwp.Difference.Defs
public import css_gwp.Tension.Schrodinger.Leibniz
public import css_gwp.Tension.SchrodingerDiff.Terms
import css_gwp.Caloric.MagneticDiff.Energy

/-!
# Section 10: the source as a sum of products of factors

The right side of the equation for `𝐃_J φ(s)` without the Schrödinger tension field, as a function
of its factors (the weighted derivatives of the electric and magnetic fields and of `φ`), and the
`L²` bounds for it and for differences of it in terms of the bounds for the factors.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace Magnetic

/-- The source without `𝐃_J CSS`, for the factors `qE j K` (derivatives of `F_{tj}`), `qF K`
(derivatives of `F₁₂`) and `f L` (derivatives of `φ`), with `|J| = n + 1`. -/
@[expose] def srcSum {α : Type*} (lam : ℝ) (n : ℕ) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) (J : List (Fin 2)) (qE : Fin 2 → List (Fin 2) → α → ℂ)
    (qF f : List (Fin 2) → α → ℂ) (x : α) : ℂ :=
  (∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
      c (List.ofFn K) (List.ofFn L) j * qE j (List.ofFn K) x * f (List.ofFn L) x) +
    (∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
      d (List.ofFn K) (List.ofFn L) * qF (List.ofFn K) x * f (List.ofFn L) x) -
    (lam / 2 : ℂ) * (f J x -
      ((tripleSplits J).map fun t => conj (f t.1 x) * f t.2.1 x * f t.2.2 x).sum)

/-- The constant of `srcSum`: it only depends on `lam`, `n` and the coefficients. -/
@[expose] noncomputable def srcConst (lam : ℝ) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ) : ℝ≥0 :=
  (∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
      ‖c (List.ofFn K) (List.ofFn L) j‖₊) +
    (∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
      ‖d (List.ofFn K) (List.ofFn L)‖₊) +
    ‖(lam / 2 : ℂ)‖₊ * (1 + 4 ^ (n + 1))

private theorem continuousOn_list_sum' {α β : Type*} [TopologicalSpace α] {s : Set α}
    (g : β → α → ℂ) : ∀ L : List β, (∀ b ∈ L, ContinuousOn (g b) s) →
      ContinuousOn (fun x => (L.map fun b => g b x).sum) s
  | [], _ => by simpa using continuousOn_const
  | b :: L, h => by
      simp only [List.map_cons, List.sum_cons]
      exact (h b List.mem_cons_self).add
        (continuousOn_list_sum' g L fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- `srcSum` of continuous factors is continuous. -/
theorem continuousOn_srcSum {α : Type*} [TopologicalSpace α] {s : Set α} (lam : ℝ) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    (J : List (Fin 2)) {qE : Fin 2 → List (Fin 2) → α → ℂ} {qF f : List (Fin 2) → α → ℂ}
    (hE : ∀ j K, ContinuousOn (qE j K) s) (hF : ∀ K, ContinuousOn (qF K) s)
    (hf : ∀ L, ContinuousOn (f L) s) : ContinuousOn (srcSum lam n c d J qE qF f) s := by
  unfold srcSum
  refine ((continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun K _ =>
    continuousOn_finsetSum _ fun L _ => continuousOn_finsetSum _ fun j _ =>
      (continuousOn_const.mul (hE _ _)).mul (hf _)).add
    (continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun K _ =>
      continuousOn_finsetSum _ fun L _ => (continuousOn_const.mul (hF _)).mul (hf _))).sub
    (continuousOn_const.mul ((hf J).sub ?_))
  refine continuousOn_list_sum'
    (fun (t : List (Fin 2) × List (Fin 2) × List (Fin 2)) x =>
      conj (f t.1 x) * f t.2.1 x * f t.2.2 x) _ fun t _ => ?_
  exact ((Complex.continuous_conj.comp_continuousOn (hf t.1)).mul (hf t.2.1)).mul (hf t.2.2)

/-- `srcSum` of vanishing factors vanishes. -/
theorem srcSum_zero {α : Type*} (lam : ℝ) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    (J : List (Fin 2)) (x : α) : srcSum lam n c d J 0 0 0 x = 0 := by
  have h : ∀ L : List (List (Fin 2) × List (Fin 2) × List (Fin 2)),
      (L.map fun _ => (0 : ℂ)).sum = 0 := fun L => by simp
  simp [srcSum]

private theorem norm_const_mul_sub_le (z : ℂ) (F F' : Plane → ℂ) {Y : ℝ≥0∞}
    (h : eLpNorm (fun x => F x - F' x) 2 volume ≤ Y) :
    eLpNorm (fun x => z * F x - z * F' x) 2 volume ≤ ‖z‖₊ * Y := by
  have e : (fun x => z * F x - z * F' x) = z • fun x => F x - F' x := by
    funext x
    simp [mul_sub]
  rw [e]
  exact eLpNorm_const_smul_le.trans (mul_le_mul' le_rfl h)

private theorem norm_sum_sub_le {ι : Type*} (t : Finset ι) (F F' : ι → Plane → ℂ)
    (B : ι → ℝ≥0) (Y : ℝ≥0∞)
    (h : ∀ i ∈ t, eLpNorm (fun x => F i x - F' i x) 2 volume ≤ B i * Y) :
    eLpNorm (fun x => (∑ i ∈ t, F i x) - ∑ i ∈ t, F' i x) 2 volume ≤ (∑ i ∈ t, B i : ℝ≥0) * Y := by
  have e : (fun x => (∑ i ∈ t, F i x) - ∑ i ∈ t, F' i x) = ∑ i ∈ t, fun x => F i x - F' i x := by
    funext x
    simp [Finset.sum_sub_distrib]
  rw [e, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum h)

private theorem norm_add_sub_le {F F' G G' : Plane → ℂ} {a b : ℝ≥0} {Y : ℝ≥0∞}
    (h : eLpNorm (fun x => F x - F' x) 2 volume ≤ a * Y)
    (h' : eLpNorm (fun x => G x - G' x) 2 volume ≤ b * Y) :
    eLpNorm (fun x => (F x + G x) - (F' x + G' x)) 2 volume ≤ (a + b : ℝ≥0) * Y := by
  have e : (fun x => (F x + G x) - (F' x + G' x)) =
      (fun x => F x - F' x) + fun x => G x - G' x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [e, ENNReal.coe_add, add_mul]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add h h')

/-- **The bookkeeping of the source**: if the difference of every single term is bounded by `Y`,
then the difference of the sources is bounded by `srcConst · Y`. -/
theorem eLpNorm_srcSum_sub_le_of_terms (lam : ℝ) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    {J : List (Fin 2)} (hJ : J.length = n + 1) {qE qE' : Fin 2 → List (Fin 2) → Plane → ℂ}
    {qF qF' f f' : List (Fin 2) → Plane → ℂ} (hf : ∀ L, Continuous (f L))
    (hf' : ∀ L, Continuous (f' L)) {Y : ℝ≥0∞}
    (hE : ∀ j K L, K.length + L.length = n →
      eLpNorm (fun x => qE j K x * f L x - qE' j K x * f' L x) 2 volume ≤ Y)
    (hF : ∀ K L, K.length + L.length = n + 1 →
      eLpNorm (fun x => qF K x * f L x - qF' K x * f' L x) 2 volume ≤ Y)
    (hC : ∀ t ∈ tripleSplits J, eLpNorm (fun x => conj (f t.1 x) * f t.2.1 x * f t.2.2 x -
      conj (f' t.1 x) * f' t.2.1 x * f' t.2.2 x) 2 volume ≤ Y)
    (hL : eLpNorm (fun x => f J x - f' J x) 2 volume ≤ Y) :
    eLpNorm (fun x => srcSum lam n c d J qE qF f x - srcSum lam n c d J qE' qF' f' x) 2 volume ≤
      srcConst lam n c d * Y := by
  set T : Plane → ℂ := fun x =>
    ((tripleSplits J).map fun t => conj (f t.1 x) * f t.2.1 x * f t.2.2 x).sum with hT
  set T' : Plane → ℂ := fun x =>
    ((tripleSplits J).map fun t => conj (f' t.1 x) * f' t.2.1 x * f' t.2.2 x).sum with hT'
  have hTb : eLpNorm (fun x => T x - T' x) 2 volume ≤ (4 ^ (n + 1) : ℝ≥0) * Y := by
    refine (eLpNorm_listSum_sub_le (tripleSplits J)
      (fun t x => conj (f t.1 x) * f t.2.1 x * f t.2.2 x)
      (fun t x => conj (f' t.1 x) * f' t.2.1 x * f' t.2.2 x) Y
      (fun t _ => ((Complex.continuous_conj.comp (hf _)).mul (hf _)).mul (hf _))
      (fun t _ => ((Complex.continuous_conj.comp (hf' _)).mul (hf' _)).mul (hf' _)) hC).trans ?_
    refine mul_le_mul' ?_ le_rfl
    have := length_tripleSplits_le J
    rw [hJ] at this
    exact_mod_cast this
  have h3 : eLpNorm (fun x => (lam / 2 : ℂ) * (T x + -(f J x)) -
      (lam / 2 : ℂ) * (T' x + -(f' J x))) 2 volume ≤
        (‖(lam / 2 : ℂ)‖₊ * (1 + 4 ^ (n + 1)) : ℝ≥0) * Y := by
    rw [ENNReal.coe_mul, mul_assoc]
    refine norm_const_mul_sub_le _ _ _ ?_
    rw [add_comm (1 : ℝ≥0)]
    refine norm_add_sub_le (G := fun x => -(f J x)) (G' := fun x => -(f' J x)) hTb ?_
    have e : (fun x => -(f J x) - -(f' J x)) = -fun x => f J x - f' J x := by
      funext x
      simp only [Pi.neg_apply]
      ring
    rw [ENNReal.coe_one, one_mul, e, eLpNorm_neg]
    exact hL
  have esrc : ∀ (qE : Fin 2 → List (Fin 2) → Plane → ℂ) (qF f : List (Fin 2) → Plane → ℂ) x,
      srcSum lam n c d J qE qF f x =
        ((∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
            c (List.ofFn K) (List.ofFn L) j * (qE j (List.ofFn K) x * f (List.ofFn L) x)) +
          ∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
            d (List.ofFn K) (List.ofFn L) * (qF (List.ofFn K) x * f (List.ofFn L) x)) +
        (lam / 2 : ℂ) * (((tripleSplits J).map fun t =>
          conj (f t.1 x) * f t.2.1 x * f t.2.2 x).sum + -(f J x)) := by
    intro qE qF f x
    simp only [srcSum, mul_assoc]
    ring
  simp only [esrc]
  unfold srcConst
  refine norm_add_sub_le (norm_add_sub_le ?_ ?_) h3
  · refine norm_sum_sub_le _ _ _ _ _ fun m hm => ?_
    refine norm_sum_sub_le _ _ _ _ _ fun K _ => ?_
    refine norm_sum_sub_le _ _ _ _ _ fun L _ => ?_
    refine norm_sum_sub_le _ _ _ _ _ fun j _ => ?_
    refine norm_const_mul_sub_le _ _ _ (hE j _ _ ?_)
    simpa using Finset.mem_antidiagonal.1 hm
  · refine norm_sum_sub_le _ _ _ _ _ fun m hm => ?_
    refine norm_sum_sub_le _ _ _ _ _ fun K _ => ?_
    refine norm_sum_sub_le _ _ _ _ _ fun L _ => ?_
    refine norm_const_mul_sub_le _ _ _ (hF _ _ ?_)
    simpa using Finset.mem_antidiagonal.1 hm

/-! ### Products of factors -/

/-- The difference of a product of a field `Q` and an undifferentiated factor `V`:
`‖QV - Q'V'‖₂ ≤ ‖Q - Q'‖₂ ‖V‖_∞ + ‖V - V'‖_{L² + L^∞} (‖Q'‖_∞ + ‖Q'‖₂)`. -/
private theorem bi_zero {Q Q' V V' : Plane → ℂ} (hQ : Continuous Q) (hQ' : Continuous Q')
    (hV : Continuous V) {dq M q r ρ : ℝ≥0∞} (hq : q ≠ ⊤) (hr : r ≠ ⊤)
    (h1 : eLpNorm (fun x => Q x - Q' x) 2 volume ≤ dq) (h2 : eLpNorm V ⊤ volume ≤ M)
    (h3 : eLpNorm Q' ⊤ volume ≤ q) (h4 : eLpNorm Q' 2 volume ≤ r)
    (h5 : normL2Linf (fun x => V x - V' x) ≤ ρ) :
    eLpNorm (fun x => Q x * V x - Q' x * V' x) 2 volume ≤ dq * M + ρ * (q + r) := by
  have h : (fun x => Q x * V x - Q' x * V' x) =
      (fun x => (Q x - Q' x) * V x) + fun x => (V x - V' x) * Q' x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [h]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_mul_le_two_top (hQ.sub hQ') hV).trans (mul_le_mul' h1 h2)
  · exact (eLpNorm_mul_le_normL2Linf _ Q' hQ' (ne_top_of_le_ne_top hr h4)
      (ne_top_of_le_ne_top hq h3)).trans (mul_le_mul' h5 (add_le_add h3 h4))

/-- The difference of a product of three factors, the first of which carries a derivative. -/
private theorem tri {M g h Δ ρ : ℝ≥0∞} {e2 e3 : Bool} {f1 f1' f2 f2' f3 f3' : Plane → ℂ}
    (hM : M ≠ ⊤) (hg : g ≠ ⊤) (hh : h ≠ ⊤) (H1 : IsDiffFactor M g h Δ ρ true f1 f1')
    (H2 : IsDiffFactor M g h Δ ρ e2 f2 f2') (H3 : IsDiffFactor M g h Δ ρ e3 f3 f3') :
    eLpNorm (fun x => f1 x * f2 x * f3 x - f1' x * f2' x * f3' x) 2 volume ≤
      3 * M ^ 2 * Δ + 2 * ρ * M * (g + h) := by
  obtain ⟨-, h1t', -, h1two', h1d⟩ := H1.der rfl
  have c1 := H1.cont
  have c1' := H1.cont'
  have c2 := H2.cont
  have c2' := H2.cont'
  have c3 := H3.cont
  have c3' := H3.cont'
  have hsplit : (fun x => f1 x * f2 x * f3 x - f1' x * f2' x * f3' x) =
      (fun x => (f1 x - f1' x) * (f2 x * f3 x)) + ((fun x => (f2 x - f2' x) * (f1' x * f3 x)) +
        fun x => (f3 x - f3' x) * (f1' x * f2' x)) := by
    funext x
    simp only [Pi.add_apply]
    ring
  have other : ∀ (e : Bool) (u u' V : Plane → ℂ), IsDiffFactor M g h Δ ρ e u u' → Continuous V →
      eLpNorm V ⊤ volume ≤ M * M → eLpNorm V ⊤ volume ≤ g * M → eLpNorm V 2 volume ≤ h * M →
      eLpNorm (fun x => (u x - u' x) * V x) 2 volume ≤ M ^ 2 * Δ + ρ * M * (g + h) := by
    intro e u u' V H hV hVM hVg hV2
    cases e with
    | true =>
      obtain ⟨-, -, -, -, hd⟩ := H.der rfl
      refine le_add_right ?_
      refine (eLpNorm_mul_le_two_top (H.cont.sub H.cont') hV).trans ?_
      exact (mul_le_mul' hd hVM).trans_eq (by ring)
    | false =>
      refine le_add_left ?_
      refine (eLpNorm_mul_le_normL2Linf _ V hV
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hh hM) hV2)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hg hM) hVg)).trans ?_
      exact (mul_le_mul' (H.zero rfl) (add_le_add hVg hV2)).trans_eq (by ring)
  have T1 : eLpNorm (fun x => (f1 x - f1' x) * (f2 x * f3 x)) 2 volume ≤ M ^ 2 * Δ := by
    refine (eLpNorm_mul_le_two_top (c1.sub c1') (c2.mul c3)).trans ?_
    exact (mul_le_mul' h1d ((eLpNorm_mul_le_top_top c2 c3).trans
      (mul_le_mul' H2.top H3.top))).trans_eq (by ring)
  have T2 := other e2 f2 f2' (fun x => f1' x * f3 x) H2 (c1'.mul c3)
    ((eLpNorm_mul_le_top_top c1' c3).trans (mul_le_mul' H1.top' H3.top))
    ((eLpNorm_mul_le_top_top c1' c3).trans (mul_le_mul' h1t' H3.top))
    ((eLpNorm_mul_le_two_top c1' c3).trans (mul_le_mul' h1two' H3.top))
  have T3 := other e3 f3 f3' (fun x => f1' x * f2' x) H3 (c1'.mul c2')
    ((eLpNorm_mul_le_top_top c1' c2').trans (mul_le_mul' H1.top' H2.top'))
    ((eLpNorm_mul_le_top_top c1' c2').trans (mul_le_mul' h1t' H2.top'))
    ((eLpNorm_mul_le_two_top c1' c2').trans (mul_le_mul' h1two' H2.top'))
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add T1 ((eLpNorm_add_le one_le_two).trans
    (add_le_add T2 T3))).trans_eq ?_)
  ring

/-- **The difference of two sources at one heat-time**, from bounds for the factors:
`M` bounds `φ` and its derivatives in `L^∞`; `g, h` the derivatives (of order `≥ 1`) in `L^∞`,
`L²`; `Δ` their differences in `L²`; `ρ` the difference of `φ` in `L² + L^∞`; `Z` the fields in
`L^∞`; `a` their differences in `L²`; `F0` the difference of `F₁₂` in `L²`; `q, r` the fields of
top order in `L^∞`, `L²`. -/
theorem eLpNorm_srcSum_sub_le (lam : ℝ) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    {J : List (Fin 2)} (hJ : J.length = n + 1) {qE qE' : Fin 2 → List (Fin 2) → Plane → ℂ}
    {qF qF' f f' : List (Fin 2) → Plane → ℂ} {M g h Δ ρ Z a F0 q r : ℝ≥0∞}
    (hM : M ≠ ⊤) (hg : g ≠ ⊤) (hh : h ≠ ⊤) (hq : q ≠ ⊤) (hr : r ≠ ⊤)
    (hf : ∀ L, Continuous (f L)) (hf' : ∀ L, Continuous (f' L))
    (cE : ∀ j K, Continuous (qE j K)) (cE' : ∀ j K, Continuous (qE' j K))
    (cF : ∀ K, Continuous (qF K)) (cF' : ∀ K, Continuous (qF' K))
    (Hf : ∀ w : List (Fin 2), w.length ≤ n + 1 →
      IsDiffFactor M g h Δ ρ (!w.isEmpty) (f w) (f' w))
    (hE : ∀ j (K : List (Fin 2)), K.length ≤ n → eLpNorm (qE' j K) ⊤ volume ≤ Z ∧
      eLpNorm (fun x => qE j K x - qE' j K x) 2 volume ≤ a)
    (hEtop : ∀ j (K : List (Fin 2)), K.length = n →
      eLpNorm (qE' j K) ⊤ volume ≤ q ∧ eLpNorm (qE' j K) 2 volume ≤ r)
    (hF : ∀ K : List (Fin 2), K.length ≤ n + 1 → eLpNorm (qF' K) ⊤ volume ≤ Z)
    (hFd : ∀ K : List (Fin 2), K ≠ [] → K.length ≤ n + 1 →
      eLpNorm (fun x => qF K x - qF' K x) 2 volume ≤ a)
    (hF0 : eLpNorm (fun x => qF [] x - qF' [] x) 2 volume ≤ F0)
    (hFtop : ∀ K : List (Fin 2), K.length = n + 1 →
      eLpNorm (qF' K) ⊤ volume ≤ q ∧ eLpNorm (qF' K) 2 volume ≤ r) :
    eLpNorm (fun x => srcSum lam n c d J qE qF f x - srcSum lam n c d J qE' qF' f' x) 2 volume ≤
      srcConst lam n c d * (a * M + F0 * g + (Z + 3 * M ^ 2 + 1) * Δ + ρ * (q + r) +
        2 * ρ * M * (g + h)) := by
  set Y : ℝ≥0∞ := a * M + F0 * g + (Z + 3 * M ^ 2 + 1) * Δ + ρ * (q + r) +
    2 * ρ * M * (g + h) with hY
  have eY : Y = a * M + F0 * g + Z * Δ + 3 * M ^ 2 * Δ + Δ + ρ * (q + r) +
      2 * ρ * M * (g + h) := by
    rw [hY]
    ring
  have i1 : a * M + ρ * (q + r) ≤ Y := by
    rw [eY]
    exact le_add_right (add_le_add (le_add_right (le_add_right (le_add_right le_self_add)))
      le_rfl)
  have i2 : a * M + Z * Δ ≤ Y := by
    rw [eY]
    exact le_add_right (le_add_right (le_add_right (le_add_right
      (add_le_add le_self_add le_rfl))))
  have i3 : F0 * g + Z * Δ ≤ Y := by
    rw [eY]
    exact le_add_right (le_add_right (le_add_right (le_add_right
      (add_le_add le_add_self le_rfl))))
  have i4 : 3 * M ^ 2 * Δ + 2 * ρ * M * (g + h) ≤ Y := by
    rw [eY]
    exact add_le_add (le_add_right (le_add_right le_add_self)) le_rfl
  have i5 : Δ ≤ Y := by
    rw [eY]
    exact le_add_right (le_add_right le_add_self)
  have der : ∀ w : List (Fin 2), w ≠ [] → w.length ≤ n + 1 →
      IsDiffFactor M g h Δ ρ true (f w) (f' w) := by
    intro w hw hl
    have := Hf w hl
    have e : (!w.isEmpty) = true := by simpa using hw
    rwa [e] at this
  have zero : ∀ w : List (Fin 2), w = [] →
      normL2Linf (fun x => f w x - f' w x) ≤ ρ ∧ eLpNorm (f w) ⊤ volume ≤ M := by
    intro w hw
    subst hw
    have := Hf [] (by simp)
    exact ⟨this.zero rfl, this.top⟩
  have lin : ∀ w : List (Fin 2), w ≠ [] → w.length ≤ n + 1 →
      eLpNorm (fun x => f w x - f' w x) 2 volume ≤ Δ := fun w h1 h2 =>
    ((der w h1 h2).der rfl).2.2.2.2
  refine eLpNorm_srcSum_sub_le_of_terms lam n c d hJ hf hf' ?_ ?_ ?_ ?_
  · intro j K L hKL
    by_cases hL : L = []
    · have hK : K.length = n := by simpa [hL] using hKL
      exact (bi_zero (cE j K) (cE' j K) (hf L) hq hr (hE j K hK.le).2 (zero L hL).2
        (hEtop j K hK).1 (hEtop j K hK).2 (zero L hL).1).trans i1
    · have H := der L hL (by omega)
      exact (eLpNorm_bi_sub_le (cE j K) (cE' j K) (hf L) (hf' L) (hE j K (by omega)).2 H.top
        (hE j K (by omega)).1 (lin L hL (by omega))).trans i2
  · intro K L hKL
    by_cases hK : K = []
    · have hL : L ≠ [] := by
        rintro rfl
        simp [hK] at hKL
      have H := der L hL (by omega)
      subst hK
      exact (eLpNorm_bi_sub_le (cF []) (cF' []) (hf L) (hf' L) hF0 (H.der rfl).1
        (hF [] (by simp)) (lin L hL (by omega))).trans i3
    by_cases hL : L = []
    · have hK' : K.length = n + 1 := by simpa [hL] using hKL
      exact (bi_zero (cF K) (cF' K) (hf L) hq hr (hFd K hK hK'.le) (zero L hL).2
        (hFtop K hK').1 (hFtop K hK').2 (zero L hL).1).trans i1
    · have H := der L hL (by omega)
      exact (eLpNorm_bi_sub_le (cF K) (cF' K) (hf L) (hf' L) (hFd K hK (by omega)) H.top
        (hF K (by omega)) (lin L hL (by omega))).trans i2
  · intro t ht
    have hl := length_of_mem_tripleSplits J t ht
    have key : ∀ (e2 e3 : Bool) (f1 f1' f2 f2' f3 f3' : Plane → ℂ),
        IsDiffFactor M g h Δ ρ true f1 f1' → IsDiffFactor M g h Δ ρ e2 f2 f2' →
        IsDiffFactor M g h Δ ρ e3 f3 f3' →
        eLpNorm (fun x => f1 x * f2 x * f3 x - f1' x * f2' x * f3' x) 2 volume ≤ Y :=
      fun e2 e3 f1 f1' f2 f2' f3 f3' H1 H2 H3 => (tri hM hg hh H1 H2 H3).trans i4
    have H1 := (Hf t.1 (by omega)).conj
    have H2 := Hf t.2.1 (by omega)
    have H3 := Hf t.2.2 (by omega)
    by_cases h1 : t.1 = []
    · by_cases h2 : t.2.1 = []
      · have h3 : t.2.2 ≠ [] := by
          intro h3
          simp [h1, h2, h3, hJ] at hl
        have e : (fun x => conj (f t.1 x) * f t.2.1 x * f t.2.2 x -
            conj (f' t.1 x) * f' t.2.1 x * f' t.2.2 x) =
            fun x => f t.2.2 x * conj (f t.1 x) * f t.2.1 x -
              f' t.2.2 x * conj (f' t.1 x) * f' t.2.1 x := by
          funext x
          ring
        rw [e]
        exact key _ _ _ _ _ _ _ _ (der _ h3 (by omega)) H1 H2
      · have e : (fun x => conj (f t.1 x) * f t.2.1 x * f t.2.2 x -
            conj (f' t.1 x) * f' t.2.1 x * f' t.2.2 x) =
            fun x => f t.2.1 x * conj (f t.1 x) * f t.2.2 x -
              f' t.2.1 x * conj (f' t.1 x) * f' t.2.2 x := by
          funext x
          ring
        rw [e]
        exact key _ _ _ _ _ _ _ _ (der _ h2 (by omega)) H1 H3
    · exact key _ _ _ _ _ _ _ _ (der _ h1 (by omega)).conj H2 H3
  · have hJ0 : J ≠ [] := by
      rintro rfl
      simp at hJ
    exact (lin J hJ0 hJ.le).trans i5

/-- **One source at one heat-time**: `M` bounds `φ` and its derivatives in `L^∞`, `h` the
derivatives in `L²`, `z` the fields (other than `F₁₂` itself) in `L²` and `Q` bounds `F₁₂` in
`L^∞`. -/
theorem eLpNorm_srcSum_le (lam : ℝ) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    {J : List (Fin 2)} (hJ : J.length = n + 1) {qE : Fin 2 → List (Fin 2) → Plane → ℂ}
    {qF f : List (Fin 2) → Plane → ℂ} {M h z Q : ℝ≥0∞}
    (hf : ∀ L, Continuous (f L)) (cE : ∀ j K, Continuous (qE j K))
    (cF : ∀ K, Continuous (qF K))
    (htop : ∀ w : List (Fin 2), w.length ≤ n + 1 → eLpNorm (f w) ⊤ volume ≤ M)
    (htwo : ∀ w : List (Fin 2), w ≠ [] → w.length ≤ n + 1 → eLpNorm (f w) 2 volume ≤ h)
    (hE : ∀ j (K : List (Fin 2)), K.length ≤ n → eLpNorm (qE j K) 2 volume ≤ z)
    (hF : ∀ K : List (Fin 2), K ≠ [] → K.length ≤ n + 1 → eLpNorm (qF K) 2 volume ≤ z)
    (hF0 : eLpNorm (qF []) ⊤ volume ≤ Q) :
    eLpNorm (srcSum lam n c d J qE qF f) 2 volume ≤
      srcConst lam n c d * (z * M + Q * h + M ^ 2 * h + h) := by
  set Y : ℝ≥0∞ := z * M + Q * h + M ^ 2 * h + h with hY
  have i1 : z * M ≤ Y := le_add_right (le_add_right le_self_add)
  have i2 : Q * h ≤ Y := le_add_right (le_add_right le_add_self)
  have i3 : M ^ 2 * h ≤ Y := le_add_right le_add_self
  have i4 : h ≤ Y := le_add_self
  have key := eLpNorm_srcSum_sub_le_of_terms lam n c d hJ (qE := qE) (qF := qF) (f := f)
    (qE' := 0) (qF' := 0) (f' := 0) (Y := Y) hf (fun _ => continuous_const) ?_ ?_ ?_ ?_
  · simpa only [srcSum_zero, sub_zero] using key
  · intro j K L hKL
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    refine (eLpNorm_mul_le_two_top (cE j K) (hf L)).trans ?_
    exact (mul_le_mul' (hE j K (by omega)) (htop L (by omega))).trans i1
  · intro K L hKL
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    by_cases hK : K = []
    · subst hK
      have hL : L ≠ [] := by
        rintro rfl
        simp at hKL
      refine (eLpNorm_mul_le_top_two (cF []) (hf L)).trans ?_
      exact (mul_le_mul' hF0 (htwo L hL (by simp at hKL; omega))).trans i2
    · refine (eLpNorm_mul_le_two_top (cF K) (hf L)).trans ?_
      exact (mul_le_mul' (hF K hK (by omega)) (htop L (by omega))).trans i1
  · intro t ht
    have hl := length_of_mem_tripleSplits J t ht
    simp only [Pi.zero_apply, map_zero, mul_zero, sub_zero]
    have c1 : Continuous fun x => conj (f t.1 x) := Complex.continuous_conj.comp (hf _)
    have n1 : ∀ p, eLpNorm (fun x => conj (f t.1 x)) p volume = eLpNorm (f t.1) p volume :=
      fun p => eLpNorm_conj_comp (hf _) p
    have goal : ∀ u v w : Plane → ℂ, Continuous u → Continuous v → Continuous w →
        eLpNorm u 2 volume ≤ h → eLpNorm v ⊤ volume ≤ M → eLpNorm w ⊤ volume ≤ M →
        eLpNorm (fun x => u x * v x * w x) 2 volume ≤ Y := by
      intro u v w cu cv cw hu hv hw
      refine (eLpNorm_mul_le_two_top (cu.mul cv) cw).trans ?_
      refine (mul_le_mul' ((eLpNorm_mul_le_two_top cu cv).trans (mul_le_mul' hu hv)) hw).trans ?_
      have e : h * M * M = M ^ 2 * h := by ring
      rw [e]
      exact i3
    have T1 : eLpNorm (fun x => conj (f t.1 x)) ⊤ volume ≤ M := (n1 ⊤).le.trans (htop _ (by omega))
    by_cases h1 : t.1 = []
    · by_cases h2 : t.2.1 = []
      · have h3 : t.2.2 ≠ [] := by
          intro h3
          simp [h1, h2, h3, hJ] at hl
        have e : (fun x => conj (f t.1 x) * f t.2.1 x * f t.2.2 x) =
            fun x => f t.2.2 x * conj (f t.1 x) * f t.2.1 x := by
          funext x
          ring
        rw [e]
        exact goal _ _ _ (hf _) c1 (hf _) (htwo _ h3 (by omega)) T1 (htop _ (by omega))
      · have e : (fun x => conj (f t.1 x) * f t.2.1 x * f t.2.2 x) =
            fun x => f t.2.1 x * conj (f t.1 x) * f t.2.2 x := by
          funext x
          ring
        rw [e]
        exact goal _ _ _ (hf _) c1 (hf _) (htwo _ h2 (by omega)) T1 (htop _ (by omega))
    · exact goal _ _ _ c1 (hf _) (hf _) ((n1 2).le.trans (htwo _ h1 (by omega)))
        (htop _ (by omega)) (htop _ (by omega))
  · have hJ0 : J ≠ [] := by
      rintro rfl
      simp at hJ
    simp only [Pi.zero_apply, sub_zero]
    exact (htwo J hJ0 hJ.le).trans i4

end Magnetic
