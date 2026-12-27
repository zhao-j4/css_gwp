module

public import css_gwp.Caloric.MetricDefs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Complex.Basic
import css_gwp.Caloric.MagneticDiff.Energy

/-!
# Section 6: norm bounds for differences of products

Bounds in `L²(ℝ²)` for the differences of the products of two and three factors which appear in the
source of the equation for the Schrödinger tension field.
-/

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

public section

namespace Magnetic

/-- `‖f g‖₂ ≤ ‖f‖_∞ ‖g‖₂`. -/
theorem eLpNorm_mul_le_top_two {f g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f ⊤ volume * eLpNorm g 2 volume :=
  eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2) hf.aestronglyMeasurable
    hg.aestronglyMeasurable

/-- `‖f g‖₂ ≤ ‖f‖₂ ‖g‖_∞`. -/
theorem eLpNorm_mul_le_two_top {f g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f 2 volume * eLpNorm g ⊤ volume :=
  eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := ⊤) (r := 2) hf.aestronglyMeasurable
    hg.aestronglyMeasurable

/-- `‖f g‖_∞ ≤ ‖f‖_∞ ‖g‖_∞`. -/
theorem eLpNorm_mul_le_top_top {f g : Plane → ℂ} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => f x * g x) ⊤ volume ≤ eLpNorm f ⊤ volume * eLpNorm g ⊤ volume :=
  eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := ⊤) (r := ⊤) hf.aestronglyMeasurable
    hg.aestronglyMeasurable

/-- Complex conjugation does not change the `L^p` norm. -/
theorem eLpNorm_conj_comp {f : Plane → ℂ} (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm (fun x => conj (f x)) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_conj.comp hf).aestronglyMeasurable
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => RCLike.norm_conj (f x))

/-- Complex conjugation does not increase the `L² + L^∞` norm. -/
theorem normL2Linf_conj_le (f : Plane → ℂ) :
    normL2Linf (fun x => conj (f x)) ≤ normL2Linf f := by
  refine le_iInf fun g => ?_
  refine (iInf_le _ (fun x => conj (g x))).trans (le_of_eq ?_)
  have h : ∀ u : Plane → ℂ, ∀ p, eLpNorm (fun x => conj (u x)) p volume = eLpNorm u p volume := by
    intro u p
    by_cases hu : AEStronglyMeasurable u volume
    · exact eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hu) hu
        (Filter.Eventually.of_forall fun x => RCLike.norm_conj (u x))
    · have hc : ¬ AEStronglyMeasurable (fun x => conj (u x)) volume := fun h => hu (by
        simpa [Function.comp_def] using Complex.continuous_conj.comp_aestronglyMeasurable h)
      rw [eLpNorm_of_not_aestronglyMeasurable hu, eLpNorm_of_not_aestronglyMeasurable hc]
  have e : (fun x => conj (f x) - conj (g x)) = fun x => conj (f x - g x) := by
    simp only [map_sub]
  rw [h, e, h (fun x => f x - g x)]

/-- The difference of products of two factors:
`‖Q V - Q' V'‖₂ ≤ ‖Q - Q'‖₂ ‖V‖_∞ + ‖Q'‖_∞ ‖V - V'‖₂`. -/
theorem eLpNorm_bi_sub_le {Q Q' V V' : Plane → ℂ} (hQ : Continuous Q) (hQ' : Continuous Q')
    (hV : Continuous V) (hV' : Continuous V') {dq g q Δ : ℝ≥0∞}
    (hdq : eLpNorm (fun x => Q x - Q' x) 2 volume ≤ dq) (hg : eLpNorm V ⊤ volume ≤ g)
    (hq : eLpNorm Q' ⊤ volume ≤ q) (hΔ : eLpNorm (fun x => V x - V' x) 2 volume ≤ Δ) :
    eLpNorm (fun x => Q x * V x - Q' x * V' x) 2 volume ≤ dq * g + q * Δ := by
  have h : (fun x => Q x * V x - Q' x * V' x) =
      (fun x => (Q x - Q' x) * V x) + fun x => Q' x * (V x - V' x) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [h]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_mul_le_two_top (hQ.sub hQ') hV).trans (mul_le_mul' hdq hg)
  · exact (eLpNorm_mul_le_top_two hQ' (hV.sub hV')).trans (mul_le_mul' hq hΔ)

/-- A factor of a triple product and its counterpart: both are continuous and bounded by `P`. If
the factor carries a derivative (`e = true`), both are bounded by `g` in `L^∞` and by `h` in `L²`,
and their difference by `Δ` in `L²`; otherwise the difference is bounded by `ρ` in `L² + L^∞`. -/
structure IsDiffFactor (P g h Δ ρ : ℝ≥0∞) (e : Bool) (f f' : Plane → ℂ) : Prop where
  cont : Continuous f
  cont' : Continuous f'
  top : eLpNorm f ⊤ volume ≤ P
  top' : eLpNorm f' ⊤ volume ≤ P
  der : e = true → eLpNorm f ⊤ volume ≤ g ∧ eLpNorm f' ⊤ volume ≤ g ∧ eLpNorm f 2 volume ≤ h ∧
    eLpNorm f' 2 volume ≤ h ∧ eLpNorm (fun x => f x - f' x) 2 volume ≤ Δ
  zero : e = false → normL2Linf (fun x => f x - f' x) ≤ ρ

/-- The conjugate of a factor is a factor. -/
theorem IsDiffFactor.conj {P g h Δ ρ : ℝ≥0∞} {e : Bool} {f f' : Plane → ℂ}
    (H : IsDiffFactor P g h Δ ρ e f f') :
    IsDiffFactor P g h Δ ρ e (fun x => conj (f x)) (fun x => conj (f' x)) := by
  have hs : (fun x => conj (f x) - conj (f' x)) = fun x => conj (f x - f' x) := by
    simp only [map_sub]
  refine ⟨Complex.continuous_conj.comp H.cont, Complex.continuous_conj.comp H.cont', ?_, ?_,
    fun he => ?_, fun he => ?_⟩
  · rw [eLpNorm_conj_comp H.cont]
    exact H.top
  · rw [eLpNorm_conj_comp H.cont']
    exact H.top'
  · obtain ⟨h1, h2, h3, h4, h5⟩ := H.der he
    rw [eLpNorm_conj_comp H.cont, eLpNorm_conj_comp H.cont', eLpNorm_conj_comp H.cont,
      eLpNorm_conj_comp H.cont', hs,
      eLpNorm_conj_comp (f := fun x => f x - f' x) (H.cont.sub H.cont')]
    exact ⟨h1, h2, h3, h4, h5⟩
  · rw [hs]
    exact (normL2Linf_conj_le fun x => f x - f' x).trans (H.zero he)

/-- The difference of products of three factors, two of which carry a derivative. -/
theorem eLpNorm_tri_sub_le {P g h Δ ρ : ℝ≥0∞} {e : Bool} {f1 f1' f2 f2' f3 f3' : Plane → ℂ}
    (hg : g ≠ ⊤) (hh : h ≠ ⊤) (H1 : IsDiffFactor P g h Δ ρ true f1 f1')
    (H2 : IsDiffFactor P g h Δ ρ true f2 f2') (H3 : IsDiffFactor P g h Δ ρ e f3 f3') :
    eLpNorm (fun x => f1 x * f2 x * f3 x - f1' x * f2' x * f3' x) 2 volume ≤
      3 * (P * g * Δ) + ρ * (g * g + g * h) := by
  obtain ⟨h1t, h1t', -, h1two', h1d⟩ := H1.der rfl
  obtain ⟨h2t, h2t', -, h2two', h2d⟩ := H2.der rfl
  have hc1 := H1.cont
  have hc1' := H1.cont'
  have hc2 := H2.cont
  have hc2' := H2.cont'
  have hc3 := H3.cont
  have hc3' := H3.cont'
  have hsplit : (fun x => f1 x * f2 x * f3 x - f1' x * f2' x * f3' x) =
      (fun x => (f1 x - f1' x) * (f2 x * f3 x)) + ((fun x => (f2 x - f2' x) * (f1' x * f3 x)) +
        fun x => (f3 x - f3' x) * (f1' x * f2' x)) := by
    funext x
    simp only [Pi.add_apply]
    ring
  have T1 : eLpNorm (fun x => (f1 x - f1' x) * (f2 x * f3 x)) 2 volume ≤ P * g * Δ := by
    refine (eLpNorm_mul_le_two_top (hc1.sub hc1') (hc2.mul hc3)).trans ?_
    refine (mul_le_mul' h1d ((eLpNorm_mul_le_top_top hc2 hc3).trans
      (mul_le_mul' h2t H3.top))).trans (le_of_eq ?_)
    ring
  have T2 : eLpNorm (fun x => (f2 x - f2' x) * (f1' x * f3 x)) 2 volume ≤ P * g * Δ := by
    refine (eLpNorm_mul_le_two_top (hc2.sub hc2') (hc1'.mul hc3)).trans ?_
    refine (mul_le_mul' h2d ((eLpNorm_mul_le_top_top hc1' hc3).trans
      (mul_le_mul' h1t' H3.top))).trans (le_of_eq ?_)
    ring
  have T3 : eLpNorm (fun x => (f3 x - f3' x) * (f1' x * f2' x)) 2 volume ≤
      P * g * Δ + ρ * (g * g + g * h) := by
    cases e with
    | true =>
      obtain ⟨-, -, -, -, h3d⟩ := H3.der rfl
      refine le_add_right ?_
      refine (eLpNorm_mul_le_two_top (hc3.sub hc3') (hc1'.mul hc2')).trans ?_
      refine (mul_le_mul' h3d ((eLpNorm_mul_le_top_top hc1' hc2').trans
        (mul_le_mul' h1t' H2.top'))).trans (le_of_eq ?_)
      ring
    | false =>
      refine le_add_left ?_
      have ht : eLpNorm (fun x => f1' x * f2' x) ⊤ volume ≤ g * g :=
        (eLpNorm_mul_le_top_top hc1' hc2').trans (mul_le_mul' h1t' h2t')
      have h2 : eLpNorm (fun x => f1' x * f2' x) 2 volume ≤ g * h :=
        (eLpNorm_mul_le_top_two hc1' hc2').trans (mul_le_mul' h1t' h2two')
      refine (eLpNorm_mul_le_normL2Linf _ (fun x => f1' x * f2' x) (hc1'.mul hc2')
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hg hh) h2)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hg hg) ht)).trans ?_
      exact mul_le_mul' (H3.zero rfl) (add_le_add ht h2)
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add T1 ((eLpNorm_add_le one_le_two).trans
    (add_le_add T2 T3))).trans (le_of_eq ?_))
  ring

/-- The difference of two sums over the same list is bounded by the length times a bound for
each term. -/
theorem eLpNorm_listSum_sub_le {β : Type*} (L : List β) (f f' : β → Plane → ℂ) (B : ℝ≥0∞)
    (hf : ∀ b ∈ L, Continuous (f b)) (hf' : ∀ b ∈ L, Continuous (f' b))
    (hb : ∀ b ∈ L, eLpNorm (fun x => f b x - f' b x) 2 volume ≤ B) :
    eLpNorm (fun x => (L.map fun b => f b x).sum - (L.map fun b => f' b x).sum) 2 volume ≤
      L.length * B := by
  suffices H : Continuous (fun x => (L.map fun b => f b x).sum - (L.map fun b => f' b x).sum) ∧
      eLpNorm (fun x => (L.map fun b => f b x).sum - (L.map fun b => f' b x).sum) 2 volume ≤
        L.length * B from H.2
  induction L with
  | nil => simp [continuous_const]
  | cons a L ih =>
    have ih := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (fun b hb => hf' b (List.mem_cons_of_mem _ hb)) (fun b h => hb b (List.mem_cons_of_mem _ h))
    have ha : Continuous fun x => f a x - f' a x :=
      (hf a List.mem_cons_self).sub (hf' a List.mem_cons_self)
    have e : (fun x => ((a :: L).map fun b => f b x).sum - ((a :: L).map fun b => f' b x).sum) =
        (fun x => f a x - f' a x) +
          fun x => (L.map fun b => f b x).sum - (L.map fun b => f' b x).sum := by
      funext x
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      ring
    rw [e]
    refine ⟨ha.add ih.1, (eLpNorm_add_le one_le_two).trans ?_⟩
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * B)]
    exact add_le_add (hb a List.mem_cons_self) ih.2

end Magnetic
