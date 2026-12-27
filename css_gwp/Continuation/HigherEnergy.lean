module

public import css_gwp.Continuation.Comparable
import css_gwp.Continuation.HigherEnergy.Estimate
import css_gwp.Continuation.L2Lipschitz
import css_gwp.Continuation.Commutator
import css_gwp.Conservation.Conservation.Bounds
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The higher-order energy estimates (Proposition 4.7)

`|d/dt ‖𝐃^{(n)} φ‖²_{L²}| ≤ C 𝓒[A, φ] (‖∇^{(n)} G‖²_{L²} + ‖𝐃^{(n)} φ‖²_{L²})` for smooth solutions.
Lemma 4.5 is applied to the equation of `𝐃_J φ` given by Lemma 4.6, and its right side is estimated
by interpolation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T t : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-- The control parameter of a smooth solution is finite, for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.controlAt_lt_top (h : IsSmoothSolution lam T A φ X) (ht : t ∈ Icc 0 T) :
    controlAt A φ t < ⊤ := by
  obtain ⟨B, _, hB⟩ := h.exists_norm_iterCovD_le []
  obtain ⟨B', _, hB'⟩ := h.exists_norm_iterD_slG_le []
  have hG : eLpNorm (slG A φ t) ⊤ volume < ⊤ :=
    (memLp_top_of_bound (h.contDiff_slG ht).continuous.aestronglyMeasurable B'
      (Eventually.of_forall fun x => hB' t ht x)).eLpNorm_lt_top
  have hφ : eLpNorm (sl φ t) ⊤ volume < ⊤ :=
    (memLp_top_of_bound (h.contDiff_sl ht).continuous.aestronglyMeasurable B
      (Eventually.of_forall fun x => hB t ht x)).eLpNorm_lt_top
  have hD : ∀ j, eLpNorm (covD (sliceA A t) (e j) (sl φ t)) 2 volume < ⊤ := fun j =>
    (h.memLp_iterCovD_sl ht (J := [j]) (List.cons_ne_nil _ _)).eLpNorm_lt_top
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hG⟩,
    ENNReal.sum_lt_top.2 fun j _ => ENNReal.pow_lt_top (hD j)⟩, ENNReal.pow_lt_top hφ⟩

/-- A sum of `L²` norms over the words of length `n` is controlled by the sum of the squares. -/
private lemma sq_toReal_sum_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (v : (Fin n → Fin 2) → Plane → F) (hv : ∀ J, MemLp (v J) 2 volume) :
    (∑ J, eLpNorm (v J) 2 volume).toReal ^ 2 ≤ 2 ^ n * ∑ J, ∫ x, ‖v J x‖ ^ 2 := by
  rw [ENNReal.toReal_sum fun J _ => (hv J).eLpNorm_ne_top]
  refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
  have e : ∀ J, (eLpNorm (v J) 2 volume).toReal ^ 2 = ∫ x, ‖v J x‖ ^ 2 := by
    intro J
    rw [← ENNReal.toReal_pow, eLpNorm_two_sq_eq_ofReal_integral (hv J),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  simp only [e, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- Proposition 4.7: the higher-order energy estimates. -/
theorem higher_energy (lam : ℝ) (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig), IsSmoothSolution lam T A φ X →
      ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s => covSq n (sliceA A s) (sl φ s)) t ∧
        |deriv (fun s => covSq n (sliceA A s) (sl φ s)) t| ≤
          C * (controlAt A φ t).toReal *
            (gradSq n (slG A φ t) + covSq n (sliceA A t) (sl φ t)) := by
  have hw : ∀ J : Fin n → Fin 2, (List.ofFn J).length = n := fun J => List.length_ofFn
  have hne : ∀ J : Fin n → Fin 2, List.ofFn J ≠ [] := fun J => by
    rw [← List.length_pos_iff_ne_nil, hw]; omega
  choose c₁ c₂ c₃ h₁ h₂ h₃ heq using fun J : Fin n → Fin 2 => higher_schrodinger lam (List.ofFn J)
  have hb := fun J : Fin n → Fin 2 => exists_forcing_bound hn (c₁ J) (c₂ J) (c₃ J)
    (fun K hK => (h₁ J K hK).trans (hw J)) (fun τ hτ => (h₂ J τ hτ).trans (hw J))
    (fun τ hτ => (h₃ J τ hτ).trans (hw J))
  choose C hC using hb
  set S : ℝ := ∑ J : Fin n → Fin 2, (C J : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun J _ => (C J).coe_nonneg
  refine ⟨3 * 2 ^ n * S, by positivity, fun T A φ X h t ht => ?_⟩
  have htI := Ioo_subset_Icc_self ht
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  set As := sliceA A t with hAs
  set Φ := sl φ t with hΦ
  set G := slG A φ t with hG
  have hAc : ContDiff ℝ ∞ As := h.contDiff_sliceA htI
  have hΦc : ContDiff ℝ ∞ Φ := h.contDiff_sl htI
  have hGH : Hinf G := ⟨h.contDiff_slG htI, fun J => h.memLp_iterD_slG htI J⟩
  set U : List (Fin 2) → Plane → ℂ := fun K => iterCovD As e K Φ with hU
  have hUm : ∀ K : List (Fin 2), K ≠ [] → MemLp (U K) 2 volume := fun K hK =>
    h.memLp_iterCovD_sl htI hK
  -- the right side of the equation on the time slice
  set f : (Fin n → Fin 2) → HPlane → ℂ := fun J z =>
    (c₁ J).sum (fun K w => w * iterCovD A ex K φ z) +
    (c₂ J).sum (fun τ w => w * (conj (iterCovD A ex τ.1 φ z) * iterCovD A ex τ.2.1 φ z *
      iterCovD A ex τ.2.2 φ z)) +
    (c₃ J).sum fun τ w => w * ((iterD ex τ.1 (gaussTension φ (magField A)) z : ℝ) : ℂ) *
      iterCovD A ex τ.2 φ z with hf
  have hslice : ∀ (K : List (Fin 2)) (x : Plane), iterCovD A ex K φ (t, x) = U K x :=
    fun K x => iterCovD_slice hA hφ ht K x
  have hGslab : ContDiffOn ℝ ∞ (gaussTension φ (magField A)) (slab T) :=
    ((contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2).sub (contDiffOn_magField hopen hA)
  have hGslice : (fun y : Plane => gaussTension φ (magField A) (t, y)) = G := by
    funext y
    have hz : slab T ∈ 𝓝 ((t, y) : HPlane) := hopen.mem_nhds ⟨ht, mem_univ y⟩
    rw [hG, slG, gaussTension, gaussTension,
      curv_sliceA_eq_magField ((hA.contDiffAt hz).differentiableAt (by simp))]
    rfl
  have hDG : ∀ (K : List (Fin 2)) (x : Plane),
      iterD ex K (gaussTension φ (magField A)) (t, x) = iterD e K G x := fun K x => by
    rw [iterD_slice hGslab ht K x, hGslice]
  have hder := fun J : Fin n → Fin 2 => h.hasDerivAt_integral_iterCovD (hne J) ht (f := f J)
    (fun z hz => heq J (slab T) A φ hopen hA hφ h.eq z hz)
  set Y := jetNorm U n 2 with hY
  set Z := gradNorm n 2 G with hZ
  set κ := controlAt A φ t with hκ
  have hκtop : κ ≠ ⊤ := (h.controlAt_lt_top htI).ne
  have hYtop : Y ≠ ⊤ := ENNReal.sum_ne_top.2 fun J _ => (hUm _ (hne J)).eLpNorm_ne_top
  have hZtop : Z ≠ ⊤ := ENNReal.sum_ne_top.2 fun J _ => (hGH.2 _).eLpNorm_ne_top
  have hfb : ∀ J : Fin n → Fin 2,
      (eLpNorm (fun x : Plane => f J (t, x)) 2 volume).toReal ≤
        C J * κ.toReal * (Y.toReal + Z.toReal) := by
    intro J
    have hF := hC J As Φ hAc hΦc (fun K hK _ => hUm K hK) hGH
    have e1 : (fun x : Plane => f J (t, x)) = fun x =>
        (c₁ J).sum (fun K w => w * U K x) +
        (c₂ J).sum (fun τ w => w * (conj (U τ.1 x) * U τ.2.1 x * U τ.2.2 x)) +
        (c₃ J).sum fun τ w => w * ((iterD e τ.1 G x : ℝ) : ℂ) * U τ.2 x := by
      funext x
      simp only [hf, hslice, hDG]
    rw [e1]
    have htop : (C J : ℝ≥0∞) * κ * (Y + Z) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hκtop)
        (ENNReal.add_ne_top.2 ⟨hYtop, hZtop⟩)
    refine (ENNReal.toReal_mono htop hF).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add hYtop hZtop,
      ENNReal.coe_toReal]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun J (_ : J ∈ Finset.univ) => (hder J).1
  refine ⟨hsum.differentiableAt, ?_⟩
  change |deriv (fun s => ∑ J : Fin n → Fin 2,
    ∫ x, ‖iterCovD (sliceA A s) e (List.ofFn J) (sl φ s) x‖ ^ 2) t| ≤ _
  rw [hsum.deriv]
  set y := Y.toReal with hy
  set z := Z.toReal with hz
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have hterm : ∀ J : Fin n → Fin 2,
      |2 * ∫ x, (conj (iterCovD A ex (List.ofFn J) φ (t, x)) * f J (t, x)).im| ≤
        2 * y * (C J * κ.toReal * (y + z)) := by
    intro J
    rw [← (hder J).1.deriv]
    refine (hder J).2.trans ?_
    have hu : (eLpNorm (U (List.ofFn J)) 2 volume).toReal ≤ y :=
      ENNReal.toReal_mono hYtop (Finset.single_le_sum
        (f := fun J : Fin n → Fin 2 => eLpNorm (U (List.ofFn J)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ J))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu zero_le_two) (hfb J) ENNReal.toReal_nonneg
      (by positivity)
  have hy2 : y ^ 2 ≤ 2 ^ n * covSq n As Φ :=
    sq_toReal_sum_le (fun J => U (List.ofFn J)) fun J => hUm _ (hne J)
  have hz2 : z ^ 2 ≤ 2 ^ n * gradSq n G := by
    have h := sq_toReal_sum_le (fun J : Fin n → Fin 2 => iterD e (List.ofFn J) G)
      fun J => hGH.2 _
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun J _ => hterm J).trans ?_)
  have e : ∑ J : Fin n → Fin 2, 2 * y * (C J * κ.toReal * (y + z)) =
      S * κ.toReal * (2 * y * (y + z)) := by
    rw [hS, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by ring
  rw [e]
  have h3 : 2 * y * (y + z) ≤ 3 * 2 ^ n * (gradSq n G + covSq n As Φ) := by
    have hg : 0 ≤ (2 : ℝ) ^ n * gradSq n G := (sq_nonneg z).trans hz2
    nlinarith [sq_nonneg (y - z)]
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hS0 ENNReal.toReal_nonneg)).trans_eq ?_
  ring

end Magnetic
