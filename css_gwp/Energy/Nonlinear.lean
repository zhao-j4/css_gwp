module

public import css_gwp.Energy.Defs
public import css_gwp.Tension.Defs
public import css_gwp.Strichartz.Defs
public import css_gwp.Paradifferential.Defs
import css_gwp.Energy.Nonlinear.Instance
import css_gwp.Strichartz.Commutator
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Tension.Schrodinger.Leibniz
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Proposition 9.3: the right side of the covariant Schrödinger equation is perturbative

`word_source_bound` bounds `(i𝐃_t + 𝐃^j𝐃_j) 𝐃_L φ(s)`, for every word `L` of length `k + 2`, in
`L²` with `n` further covariant derivatives. `nonlinear_bound` is the case `k = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private theorem eLpNorm_sum_weighted {ι : Type*} (t : Finset ι) (f : ι → Plane → ℂ)
    (w Y : ℝ≥0∞) (b : ι → ℝ≥0∞) (h : ∀ i ∈ t, w * eLpNorm (f i) 2 volume ≤ b i * Y) :
    w * eLpNorm (fun x => ∑ i ∈ t, f i x) 2 volume ≤ (∑ i ∈ t, b i) * Y := by
  have e1 : (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by
    funext x
    rw [Finset.sum_apply]
  rw [e1]
  refine (mul_le_mul_right (eLpNorm_sum_le one_le_two) w).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum h

private theorem eLpNorm_add_weighted {f g : Plane → ℂ} {w Y a b : ℝ≥0∞}
    (hf : w * eLpNorm f 2 volume ≤ a * Y) (hg : w * eLpNorm g 2 volume ≤ b * Y) :
    w * eLpNorm (fun x => f x + g x) 2 volume ≤ (a + b) * Y := by
  have h : eLpNorm (fun x => f x + g x) 2 volume ≤ eLpNorm f 2 volume + eLpNorm g 2 volume :=
    eLpNorm_add_le one_le_two
  refine (mul_le_mul_right h w).trans ?_
  rw [mul_add, add_mul]
  exact add_le_add hf hg

private theorem eLpNorm_const_weighted (z : ℂ) {f : Plane → ℂ} {w Y a : ℝ≥0∞}
    (hf : w * eLpNorm f 2 volume ≤ a * Y) :
    w * eLpNorm (fun x => z * f x) 2 volume ≤ (‖z‖ₑ * a) * Y := by
  have h : eLpNorm (fun x => z * f x) 2 volume = ‖z‖ₑ * eLpNorm f 2 volume :=
    eLpNorm_const_smul z f 2 volume
  rw [h, mul_left_comm, mul_assoc]
  exact mul_le_mul_right hf _

private theorem eLpNorm_list_weighted {β : Type*} (g : β → Plane → ℂ) (w Y a : ℝ≥0∞) :
    ∀ L : List β, (∀ b ∈ L, w * eLpNorm (g b) 2 volume ≤ a * Y) →
      w * eLpNorm (fun x => (L.map fun b => g b x).sum) 2 volume ≤ (L.length * a) * Y
  | [], _ => by simp
  | b :: L, h => by
      have h1 := eLpNorm_add_weighted (h b List.mem_cons_self)
        (eLpNorm_list_weighted g w Y a L fun c hc => h c (List.mem_cons_of_mem _ hc))
      have e1 : (fun x => ((b :: L).map fun b => g b x).sum) =
          fun x => g b x + (L.map fun b => g b x).sum := by
        funext x; simp
      rw [e1, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul _ 1, one_mul,
        add_comm (_ * a)]
      exact h1

/-- The commutator sum of (8.4) with `|K| + |M| + |R| + 1 = N`, applied to `𝐃_R φ`. -/
private theorem comm_sum_bound (K : ℝ≥0) (C : ℝ≥0) (n0 : ℕ)
    (cc : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (dd : List (Fin 2) → List (Fin 2) → ℂ)
    (hC : ∀ (N : ℕ) (s : ℝ) (a : Plane → Plane →L[ℝ] ℝ) (u v : Plane → ℂ) (F : Plane → ℝ)
      (E : Fin 2 → Plane → ℝ) (m D Q c σ : ℝ≥0∞), NonlinFactors K N s a u v F E m D Q c σ →
      2 ≤ N →
      (∀ (j : Fin 2) (p q : List (Fin 2)), p.length + q.length + 1 = N →
        parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
          iterCovD 0 e p (fun y => (E j y : ℂ)) x * iterCovD a e q u x) 2 volume ≤ C * (Q * c)) ∧
      (∀ (p q : List (Fin 2)), p.length + q.length = N →
        parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
          iterCovD 0 e p (fun y => (F y : ℂ)) x * iterCovD a e q u x) 2 volume ≤ C * (Q * c))) :
    ∃ C' : ℝ≥0, ∀ (N : ℕ) (s : ℝ) (a : Plane → Plane →L[ℝ] ℝ) (u v : Plane → ℂ)
      (F : Plane → ℝ) (E : Fin 2 → Plane → ℝ) (m D Q c σ : ℝ≥0∞),
      NonlinFactors K N s a u v F E m D Q c σ → 2 ≤ N → ∀ R : List (Fin 2),
      n0 + R.length + 1 = N →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
        (∑ q ∈ Finset.antidiagonal n0, ∑ K' : Fin q.1 → Fin 2, ∑ M : Fin q.2 → Fin 2, ∑ j,
          cc (List.ofFn K') (List.ofFn M) j *
            (iterCovD 0 e (List.ofFn K') (fun y => (E j y : ℂ)) x *
              iterCovD a e (List.ofFn M ++ R) u x)) +
        ∑ q ∈ Finset.antidiagonal (n0 + 1), ∑ K' : Fin q.1 → Fin 2, ∑ M : Fin q.2 → Fin 2,
          dd (List.ofFn K') (List.ofFn M) *
            (iterCovD 0 e (List.ofFn K') (fun y => (F y : ℂ)) x *
              iterCovD a e (List.ofFn M ++ R) u x)) 2 volume ≤ C' * (Q * c) := by
  set W : ℝ≥0∞ :=
    (∑ q ∈ Finset.antidiagonal n0, ∑ K' : Fin q.1 → Fin 2, ∑ M : Fin q.2 → Fin 2, ∑ j,
      ‖cc (List.ofFn K') (List.ofFn M) j‖ₑ * C) +
    ∑ q ∈ Finset.antidiagonal (n0 + 1), ∑ K' : Fin q.1 → Fin 2, ∑ M : Fin q.2 → Fin 2,
      ‖dd (List.ofFn K') (List.ofFn M)‖ₑ * C with hW
  have hWtop : W ≠ ⊤ := by
    simp [hW, ENNReal.sum_eq_top, ENNReal.add_eq_top, ENNReal.mul_eq_top]
  refine ⟨W.toNNReal, fun N s a u v F E m D Q c σ H hN R hR => ?_⟩
  obtain ⟨h1, h2⟩ := hC N s a u v F E m D Q c σ H hN
  rw [ENNReal.coe_toNNReal hWtop, hW]
  refine eLpNorm_add_weighted ?_ ?_
  · refine eLpNorm_sum_weighted _ _ _ _ _ fun q hq => ?_
    refine eLpNorm_sum_weighted _ _ _ _ _ fun K' _ => ?_
    refine eLpNorm_sum_weighted _ _ _ _ _ fun M _ => ?_
    refine eLpNorm_sum_weighted _ _ _ _ _ fun j _ => ?_
    refine eLpNorm_const_weighted _ (h1 j _ _ ?_)
    rw [Finset.mem_antidiagonal] at hq
    simp only [List.length_append, List.length_ofFn]
    omega
  · refine eLpNorm_sum_weighted _ _ _ _ _ fun q hq => ?_
    refine eLpNorm_sum_weighted _ _ _ _ _ fun K' _ => ?_
    refine eLpNorm_sum_weighted _ _ _ _ _ fun M _ => ?_
    refine eLpNorm_const_weighted _ (h2 _ _ ?_)
    rw [Finset.mem_antidiagonal] at hq
    simp only [List.length_append, List.length_ofFn]
    omega

private theorem contDiffOn_paraOp {T : ℝ} {A : HConn} {u : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hu : ContDiffOn ℝ ∞ u (slab T)) :
    ContDiffOn ℝ ∞ (paraOp A u) (slab T) := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  exact (contDiffOn_const.mul (contDiffOn_covD hΩ hA hu es)).add (contDiffOn_covLap hΩ hA hu ex)

/-- `paraOp` depends on the values on the open slab only. -/
private theorem paraOp_congr {T : ℝ} {A : HConn} {u v : HPlane → ℂ} (h : EqOn u v (slab T)) :
    EqOn (paraOp A u) (paraOp A v) (slab T) := by
  intro z hz
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  unfold paraOp covLap
  rw [covD_congr hΩ h es hz]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  exact covD_congr hΩ (fun y hy => covD_congr hΩ h (ex j) hy) (ex j) hz

/-- `𝐃_M` of `(i𝐃_t + 𝐃^j𝐃_j) φ = CSS - (lam/2)(1 - |φ|²) φ`. -/
private theorem iterCovD_paraOp_eq (lam : ℝ) {T : ℝ} {A : HConn} {Φ : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hΦ : ContDiffOn ℝ ∞ Φ (slab T)) (M : List (Fin 2))
    {z : HPlane} (hz : z ∈ slab T) :
    iterCovD A ex M (paraOp A Φ) z =
      iterCovD A ex M (schrTension lam A es ex Φ) z +
        ((-(lam / 2) : ℝ) : ℂ) * iterCovD A ex M Φ z +
          ((lam / 2 : ℝ) : ℂ) * ((tripleSplits M).map fun t =>
            conj (iterCovD A ex t.1 Φ z) * iterCovD A ex t.2.1 Φ z *
              iterCovD A ex t.2.2 Φ z).sum := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  set W : HPlane → ℂ := fun w => conj (Φ w) * Φ w * Φ w with hW
  have hWs : ContDiffOn ℝ ∞ W (slab T) :=
    ((Complex.conjCLE.contDiff.comp_contDiffOn hΦ).mul hΦ).mul hΦ
  have hS : ContDiffOn ℝ ∞ (schrTension lam A es ex Φ) (slab T) := by
    have h1 : ContDiffOn ℝ ∞ (fun w => ((lam / 2 * (1 - ‖Φ w‖ ^ 2) : ℝ) : ℂ)) (slab T) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_const.mul (contDiffOn_const.sub (hΦ.norm_sq ℝ)))
    exact ((contDiffOn_const.mul (contDiffOn_covD hΩ hA hΦ es)).add
      (contDiffOn_covLap hΩ hA hΦ ex)).add (h1.mul hΦ)
  have hscal : ∀ (k : ℂ) (g : HPlane → ℂ), ContDiffOn ℝ ∞ g (slab T) →
      EqOn (iterCovD A ex M (fun w => k * g w)) (fun w => k * iterCovD A ex M g w) (slab T) := by
    intro k g hg
    have := iterCovD_const_mul_sum (d := ex) hΩ hA k (g := fun _ : Unit => g) (fun _ => hg) M
    simpa using this
  have e1 : paraOp A Φ = fun w => (schrTension lam A es ex Φ w + ((-(lam / 2) : ℝ) : ℂ) * Φ w) +
      ((lam / 2 : ℝ) : ℂ) * W w := by
    funext w
    have h2 : conj (Φ w) * Φ w = ((‖Φ w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    simp only [paraOp, schrTension, hW, h2]
    push_cast
    ring
  have s1 : ContDiffOn ℝ ∞ (fun w => ((-(lam / 2) : ℝ) : ℂ) * Φ w) (slab T) :=
    contDiffOn_const.mul hΦ
  have s2 : ContDiffOn ℝ ∞ (fun w => ((lam / 2 : ℝ) : ℂ) * W w) (slab T) :=
    contDiffOn_const.mul hWs
  have h3 := iterCovD_add_of_contDiffOn (d := ex) hΩ hA (hS.add s1) s2 M hz
  have h4 := iterCovD_add_of_contDiffOn (d := ex) hΩ hA hS s1 M hz
  have h5 := hscal ((-(lam / 2) : ℝ) : ℂ) _ hΦ hz
  have h6 := hscal ((lam / 2 : ℝ) : ℂ) _ hWs hz
  have h7 := iterCovD_conj_mul_mul hA hΦ hΦ hΦ M hz
  rw [e1]
  refine h3.trans ?_
  refine congrArg₂ (· + ·) (h4.trans (congrArg₂ (· + ·) rfl h5)) (h6.trans ?_)
  exact congrArg _ h7

/-- One word `J` of length `n` applied to `(i𝐃_t + 𝐃^j𝐃_j) 𝐃_L φ(s)`. -/
private theorem single_word_bound {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n k : ℕ)
    (J : Fin n → Fin 2) (L : Fin (k + 2) → Fin 2) : ∃ C : ℝ≥0,
    ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞) (t s : ℝ),
    0 < S → IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    parWeight s ((((n + k + 2 : ℕ) : ℝ) - 1) / 2) *
        eLpNorm (iterCovD (A.slice t s) e (List.ofFn J)
          (sl (paraOp (A.atS s) (covPath A φ s (List.ofFn L))) t)) 2 volume ≤
      C * (cSharp S X φ t s * c s) := by
  obtain ⟨K', hF⟩ := exists_nonlinFactors hlam K (n + k + 2)
  obtain ⟨C0, hC⟩ := exists_nonlin_term_bounds K'
  have hC2 := fun N s a u v F E m D Q c σ H hN =>
    let h := hC N s a u v F E m D Q c σ H hN
    (⟨h.1, h.2.1⟩ : _ ∧ _)
  -- the commutator with `𝐃_{JL}`
  obtain ⟨cc, dd, h1⟩ := low_high_commutator (n + k + 1)
    (Fin.append J L : Fin (n + (k + 2)) → Fin 2)
  obtain ⟨C1, hC1⟩ := comm_sum_bound K' C0 (n + k + 1) cc dd hC2
  -- the commutator with `𝐃_J`
  have comm2 : ∃ C2 : ℝ≥0, ∀ (N : ℕ) (s : ℝ) (a : Plane → Plane →L[ℝ] ℝ) (u v : Plane → ℂ)
      (F : Plane → ℝ) (E : Fin 2 → Plane → ℝ) (m D Q c σ : ℝ≥0∞),
      NonlinFactors K' N s a u v F E m D Q c σ → N = n + k + 2 →
      ∀ (T : ℝ) (Af : HConn) (U : HPlane → ℂ), ContDiffOn ℝ ∞ Af (slab T) →
      ContDiffOn ℝ ∞ U (slab T) → ∀ t ∈ Ioo 0 T,
      (∀ (M : List (Fin 2)) x, iterCovD Af ex M U (t, x) =
        iterCovD a e (M ++ List.ofFn L) u x) →
      (∀ (j : Fin 2) (M : List (Fin 2)) x,
        iterD ex M (fun w => (curv Af es (ex j) w : ℂ)) (t, x) =
          iterCovD 0 e M (fun y => (E j y : ℂ)) x) →
      (∀ (M : List (Fin 2)) x, iterD ex M (fun w => (curv Af (ex 0) (ex 1) w : ℂ)) (t, x) =
          iterCovD 0 e M (fun y => (F y : ℂ)) x) →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
        paraOp Af (iterCovD Af ex (List.ofFn J) U) (t, x) -
          iterCovD Af ex (List.ofFn J) (paraOp Af U) (t, x)) 2 volume ≤ C2 * (Q * c) := by
    cases n with
    | zero =>
      refine ⟨0, fun N s a u v F E m D Q c σ _ _ T Af U _ _ t _ _ _ _ => ?_⟩
      have h0 : (fun x : Plane => paraOp Af (iterCovD Af ex (List.ofFn J) U) (t, x) -
          iterCovD Af ex (List.ofFn J) (paraOp Af U) (t, x)) = 0 := by
        funext x
        exact sub_self _
      rw [h0, eLpNorm_zero, mul_zero]
      exact zero_le
    | succ n' =>
      obtain ⟨cc', dd', h2⟩ := low_high_commutator n' J
      obtain ⟨C2, hC2'⟩ := comm_sum_bound K' C0 n' cc' dd' hC2
      refine ⟨C2, fun N s a u v F E m D Q c σ H hN T Af U hAf hU t ht eU eE eF => ?_⟩
      have key := hC2' N s a u v F E m D Q c σ H (by omega) (List.ofFn L)
        (by rw [List.length_ofFn]; omega)
      refine le_of_eq_of_le ?_ key
      refine congrArg (fun f => _ * eLpNorm f 2 volume) (funext fun x => ?_)
      rw [h2 T Af U hAf hU (t, x) ⟨ht, mem_univ x⟩]
      simp only [eU, eE, eF, mul_assoc]
  obtain ⟨C2, hC2''⟩ := comm2
  set splitsC : ℝ≥0 := ((tripleSplits (List.ofFn J ++ List.ofFn L)).length : ℝ≥0) with hsp
  refine ⟨C0 + ‖((-(lam / 2) : ℝ) : ℂ)‖₊ * C0 + ‖((lam / 2 : ℝ) : ℂ)‖₊ * (splitsC * C0) + C1 + C2,
    fun T S A φ X c t s hS h ht hs hc => ?_⟩
  have H := hF T S A φ X c t s hS h ht hs hc
  set N := n + k + 2 with hN
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  set Af := A.atS s with hAfdef
  set Φ : HPlane → ℂ := fun w => φ (s, w) with hΦdef
  set a := A.slice t s with ha
  set u := dslice φ t s with hu
  set JL := List.ofFn J ++ List.ofFn L with hJL
  have hJLlen : JL.length = N := by
    rw [hJL, List.length_append, List.length_ofFn, List.length_ofFn, hN, add_assoc]
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hAf : ContDiffOn ℝ ∞ Af (slab T) := h.contDiffOn_atS hsI
  have hΦ : ContDiffOn ℝ ∞ Φ (slab T) :=
    h.smooth_φ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨hsI, Ioo_subset_Icc_self hy.1, mem_univ _⟩
  set U := iterCovD Af ex (List.ofFn L) Φ with hUdef
  have hU : ContDiffOn ℝ ∞ U (slab T) := contDiffOn_iterCovD hΩ hAf hΦ ex _
  -- the planar forms of the factors
  have eΦ : ∀ (M : List (Fin 2)) x, iterCovD Af ex M Φ (t, x) = iterCovD a e M u x :=
    fun M x => iterCovD_slice hAf hΦ ht M x
  have eU : ∀ (M : List (Fin 2)) x, iterCovD Af ex M U (t, x) =
      iterCovD a e (M ++ List.ofFn L) u x := by
    intro M x
    rw [hUdef, ← iterCovD_append, eΦ]
  have eE : ∀ (j : Fin 2) (M : List (Fin 2)) x,
      iterD ex M (fun w => (curv Af es (ex j) w : ℂ)) (t, x) =
        iterCovD 0 e M (fun y => (A.elec t s j y : ℂ)) x := fun j M x => by
    rw [iterCovD_zero_conn_ofReal (H.smooth_E j)]
    exact congrFun (iterD_elec_slice h hsI ht j M) x
  have eF : ∀ (M : List (Fin 2)) x,
      iterD ex M (fun w => (curv Af (ex 0) (ex 1) w : ℂ)) (t, x) =
        iterCovD 0 e M (fun y => (A.mag t s y : ℂ)) x := fun M x => by
    rw [iterCovD_zero_conn_ofReal H.smooth_F]
    exact congrFun (iterD_mag_slice h hsI ht M) x
  have eS : ∀ (M : List (Fin 2)) x, iterCovD Af ex M (schrTension lam Af es ex Φ) (t, x) =
      iterCovD a e M (schrSlice lam A φ t s) x := by
    intro M x
    have hSs : ContDiffOn ℝ ∞ (schrTension lam Af es ex Φ) (slab T) := by
      have h1 : ContDiffOn ℝ ∞ (fun w => ((lam / 2 * (1 - ‖Φ w‖ ^ 2) : ℝ) : ℂ)) (slab T) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          (contDiffOn_const.mul (contDiffOn_const.sub (hΦ.norm_sq ℝ)))
      exact ((contDiffOn_const.mul (contDiffOn_covD hΩ hAf hΦ es)).add
        (contDiffOn_covLap hΩ hAf hΦ ex)).add (h1.mul hΦ)
    exact iterCovD_slice hAf hSs ht M x
  -- the identity
  have hpath : EqOn (covPath A φ s (List.ofFn L)) U (slab T) := by
    intro z hz
    exact (iterCovD_slice hAf hΦ hz.1 (List.ofFn L) z.2).symm
  have hid : iterCovD a e (List.ofFn J)
        (sl (paraOp Af (covPath A φ s (List.ofFn L))) t) =
      fun x => ((((iterCovD a e JL (schrSlice lam A φ t s) x +
          ((-(lam / 2) : ℝ) : ℂ) * iterCovD a e JL u x) +
          ((lam / 2 : ℝ) : ℂ) * ((tripleSplits JL).map fun q =>
            conj (iterCovD a e q.1 u x) * iterCovD a e q.2.1 u x *
              iterCovD a e q.2.2 u x).sum) +
          (paraOp Af (iterCovD Af ex JL Φ) (t, x) -
            iterCovD Af ex JL (paraOp Af Φ) (t, x))) +
          (-1 : ℂ) * (paraOp Af (iterCovD Af ex (List.ofFn J) U) (t, x) -
            iterCovD Af ex (List.ofFn J) (paraOp Af U) (t, x))) := by
    funext x
    have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
    have e1 : sl (paraOp Af (covPath A φ s (List.ofFn L))) t =
        fun y => paraOp Af U (t, y) :=
      funext fun y => paraOp_congr hpath ⟨ht, mem_univ y⟩
    have e0 : iterCovD a e (List.ofFn J) (fun y => paraOp Af U (t, y)) x =
        iterCovD Af ex (List.ofFn J) (paraOp Af U) (t, x) :=
      (iterCovD_slice hAf (contDiffOn_paraOp hAf hU) ht _ x).symm
    rw [e1, e0]
    have e2 : iterCovD Af ex (List.ofFn J) U = iterCovD Af ex JL Φ := by
      rw [hUdef, ← iterCovD_append]
    have e3 := iterCovD_paraOp_eq lam hAf hΦ JL hz
    rw [eS] at e3
    simp only [eΦ] at e3
    rw [e2]
    linear_combination e3
  -- the bounds
  obtain ⟨-, -, hcub, hlin, hschr⟩ :=
    hC N s a u _ _ _ _ _ _ _ _ H (by omega)
  have b1 := hschr JL hJLlen
  have b2 := eLpNorm_const_weighted ((-(lam / 2) : ℝ) : ℂ) (hlin JL hJLlen)
  have b3 := eLpNorm_const_weighted ((lam / 2 : ℝ) : ℂ)
    (eLpNorm_list_weighted (fun (q : List (Fin 2) × List (Fin 2) × List (Fin 2)) x =>
        conj (iterCovD a e q.1 u x) * iterCovD a e q.2.1 u x * iterCovD a e q.2.2 u x)
      (parWeight s (((N : ℝ) - 1) / 2)) (cSharp S X φ t s * c s) C0 (tripleSplits JL)
      fun q hq => hcub _ _ _ ((length_of_mem_tripleSplits JL q hq).trans hJLlen))
  have b4 : parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
        paraOp Af (iterCovD Af ex JL Φ) (t, x) -
          iterCovD Af ex JL (paraOp Af Φ) (t, x)) 2 volume ≤
      C1 * (cSharp S X φ t s * c s) := by
    have key := hC1 N s a u _ _ _ _ _ _ _ _ H (by omega) [] rfl
    refine le_of_eq_of_le ?_ key
    refine congrArg (fun f => _ * eLpNorm f 2 volume) (funext fun x => ?_)
    have e4 : List.ofFn (Fin.append J L) = JL := List.ofFn_fin_append J L
    have h4 := h1 T Af Φ hAf hΦ (t, x) ⟨ht, mem_univ x⟩
    rw [e4] at h4
    rw [h4]
    simp only [eΦ, eE, eF, mul_assoc, List.append_nil]
    rfl
  have b5 := eLpNorm_const_weighted (-1 : ℂ)
    (hC2'' N s a u _ _ _ _ _ _ _ _ H rfl T Af U hAf hU t ht eU eE eF)
  rw [hid]
  refine (eLpNorm_add_weighted (eLpNorm_add_weighted (eLpNorm_add_weighted
    (eLpNorm_add_weighted b1 b2) b3) b4) b5).trans_eq ?_
  have hn1 : ‖(-1 : ℂ)‖ₑ = 1 := by rw [eNorm_neg, eNorm_one]
  have hnn : ∀ z : ℂ, ‖z‖ₑ = (‖z‖₊ : ℝ≥0∞) := fun _ => rfl
  rw [hn1, one_mul, hnn, hnn, hsp]
  push_cast
  rfl

/-- The bound of `prop:non-linear` for `𝐃_L φ(s)` with any word `L` of length `k + 2`. -/
theorem word_source_bound {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n k : ℕ) : ∃ C : ℝ≥0,
    ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞) (t s : ℝ),
    0 < S → IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    ENNReal.ofReal (s ^ (((n : ℝ) + k + 1) / 2)) * ∑ L : Fin (k + 2) → Fin 2,
        planeNorm (A.slice t s) n 2 (sl (paraOp (A.atS s) (covPath A φ s (List.ofFn L))) t) ≤
      C * cSharp S X φ t s * c s := by
  choose C hC using fun (L : Fin (k + 2) → Fin 2) (J : Fin n → Fin 2) =>
    single_word_bound hlam K n k J L
  refine ⟨∑ L, ∑ J, C L J, fun T S A φ X c t s hS h ht hs hc => ?_⟩
  have e1 : ((n : ℝ) + k + 1) / 2 = (((n + k + 2 : ℕ) : ℝ) - 1) / 2 := by push_cast; ring
  rw [e1, mul_assoc, Finset.mul_sum]
  push_cast only [ENNReal.ofNNReal_finsetSum]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun L _ => ?_
  rw [planeNorm, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun J _ => hC L J T S A φ X c t s hS h ht hs hc

/-- **Proposition 9.3** (`prop:non-linear`): the right side of the covariant Schrödinger equation
(5.1) for the covariant Hessian is perturbative. By `hessian_paraOp` this right side is
`s (i𝐃_t + 𝐃^j𝐃_j) 𝐃_a𝐃_b φ(s)`. -/
theorem nonlinear_bound {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞) (t s : ℝ), 0 < S →
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    ENNReal.ofReal (s ^ (-(1 / 2) + (n : ℝ) / 2 + 1)) * ∑ a, ∑ b,
        planeNorm (A.slice t s) n 2 (sl (paraOp (A.atS s) (covPath A φ s [a, b])) t) ≤
      C * cSharp S X φ t s * c s := by
  obtain ⟨C, hC⟩ := word_source_bound hlam K n 0
  refine ⟨C, fun T S A φ X c t s hS h ht hs hc => ?_⟩
  have key := hC T S A φ X c t s hS h ht hs hc
  have e1 : -(1 / 2) + (n : ℝ) / 2 + 1 = ((n : ℝ) + (0 : ℕ) + 1) / 2 := by push_cast; ring
  rw [e1]
  refine le_of_eq_of_le (congrArg _ ?_) key
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _ _ fun L => ?_).symm
  simp [List.ofFn_succ]

end Magnetic
