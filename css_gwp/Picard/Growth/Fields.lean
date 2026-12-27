module

public import css_gwp.Picard.Commutator
public import css_gwp.Picard.Tame
public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Picard.Algebra
import css_gwp.Picard.Background
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import css_gwp.Magnetic.Covariant.IterD

/-!
# `L²` bounds of the fields in the commutators (Appendix C)

Bounds at a fixed time for the derivatives of the charge density, of the flux `K` and of the Gauss
tension field, linear in the norms of the highest order.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace Growth

/-- `‖∂_J(c f + d g)‖` splits for smooth `f`, `g`. -/
theorem iterD_lin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c d : ℝ) (J : List (Fin 2)) :
    iterD e J (fun x => c • f x + d • g x) =
      fun x => c • iterD e J f x + d • iterD e J g x := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterD_cons, ih, iterD_cons, iterD_cons]
    have h1 : DifferentiableAt ℝ (iterD e J f) x :=
      ((contDiff_iterD hf J).differentiable (by simp)) x
    have h2 : DifferentiableAt ℝ (iterD e J g) x :=
      ((contDiff_iterD hg J).differentiable (by simp)) x
    beta_reduce
    rw [fderiv_fun_add (h1.fun_const_smul c) (h2.fun_const_smul d), fderiv_fun_const_smul h1,
      fderiv_fun_const_smul h2]
    rfl

/-- `‖∇^{(k)}(c f + d g)‖ ≤ |c| ‖∇^{(k)} f‖ + |d| ‖∇^{(k)} g‖`. -/
theorem gradNorm_lin_le {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c d : ℝ) (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    gradNorm k p (fun x => c * f x + d * g x) ≤
      ‖c‖ₑ * gradNorm k p f + ‖d‖ₑ * gradNorm k p g := by
  simp only [gradNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  have h := iterD_lin hf hg c d (List.ofFn J)
  simp only [smul_eq_mul] at h
  rw [h]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_const_smul c (iterD e (List.ofFn J) f) p volume).le
  · exact (eLpNorm_const_smul d (iterD e (List.ofFn J) g) p volume).le

/-- A combination of products `conj (𝐃_L q) 𝐃_M q`, `|L| + |M| = m`, is linear in `‖𝐃^{(m)} q‖`. -/
theorem pair_sum_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A : Fin 2 → Plane → ℝ) (q : Plane → ℂ) (M : ℝ≥0)
    (c : List (Fin 2) × List (Fin 2) →₀ ℂ), (∀ p ∈ c.support, p.1.length + p.2.length = m) →
    (∀ k, ContDiff ℝ ∞ (A k)) → ContDiff ℝ ∞ q → eLpNorm q ⊤ volume ≤ M →
    jetNorm (fun J => iterCovD (conn A) e J q) 1 2 ≤ M →
    (∀ n, 1 ≤ n → n ≤ m → jetNorm (fun J => iterCovD (conn A) e J q) n 2 < ⊤) →
    eLpNorm (fun x => ∑ p ∈ c.support, c p *
        (conj (iterCovD (conn A) e p.1 q x) * iterCovD (conn A) e p.2 q x)) 2 volume ≤
      (∑ p ∈ c.support, ‖c p‖ₑ) * (C * M * jetNorm (fun J => iterCovD (conn A) e J q) m 2) := by
  obtain ⟨C, hC⟩ := tame_product_cov m
  refine ⟨4 * C, fun A q M c hc hA hq hinf h1 hfin => ?_⟩
  set X := jetNorm (fun J => iterCovD (conn A) e J q) m 2 with hX
  have hterm : ∀ p ∈ c.support, eLpNorm (fun x => c p *
      (conj (iterCovD (conn A) e p.1 q x) * iterCovD (conn A) e p.2 q x)) 2 volume ≤
      ‖c p‖ₑ * ((4 * C : ℝ≥0) * M * X) := by
    intro p hp
    refine (eLpNorm_const_smul (c p) (fun x => conj (iterCovD (conn A) e p.1 q x) *
      iterCovD (conn A) e p.2 q x) 2 volume).le.trans (mul_le_mul' le_rfl ?_)
    have e1 : eLpNorm (fun x => conj (iterCovD (conn A) e p.1 q x) *
          iterCovD (conn A) e p.2 q x) 2 volume =
        eLpNorm (fun x => iterCovD (conn A) e p.1 q x * iterCovD (conn A) e p.2 q x) 2 volume :=
      eLpNorm_congr_norm_ae
        ((contDiff_iterCovD_conn hA hq p.1).continuous.star.mul
          (contDiff_iterCovD_conn hA hq p.2).continuous).aestronglyMeasurable
        ((contDiff_iterCovD_conn hA hq p.1).continuous.mul
          (contDiff_iterCovD_conn hA hq p.2).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => by simp only [norm_mul, RCLike.norm_conj])
    rw [e1]
    refine (hC A A q q p.1 p.2 (hc p hp) hA hA hq hq hfin hfin).trans ?_
    calc (C : ℝ≥0∞) * ((eLpNorm q ⊤ volume + jetNorm (fun J => iterCovD (conn A) e J q) 1 2) * X +
          (eLpNorm q ⊤ volume + jetNorm (fun J => iterCovD (conn A) e J q) 1 2) * X)
        ≤ C * ((M + M) * X + (M + M) * X) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' (add_le_add hinf h1) le_rfl)
            (mul_le_mul' (add_le_add hinf h1) le_rfl))
      _ = (4 * C : ℝ≥0) * M * X := by
          push_cast
          ring
  have e2 : (fun x => ∑ p ∈ c.support, c p *
      (conj (iterCovD (conn A) e p.1 q x) * iterCovD (conn A) e p.2 q x)) =
      ∑ p ∈ c.support, fun x => c p *
        (conj (iterCovD (conn A) e p.1 q x) * iterCovD (conn A) e p.2 q x) := by
    funext x
    rw [Finset.sum_apply]
  rw [e2]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum hterm

section Slice

variable {T r : ℝ} {a : Pot} {φ : HPlane → ℂ}

/-- The data which the slice bounds need: smoothness on the slab, and the covariant derivatives of
the slice at time `r`. -/
structure SliceData (T r : ℝ) (a : Pot) (φ : HPlane → ℂ) : Prop where
  time : r ∈ Ioo 0 T
  smooth_a : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T)
  smooth_φ : ContDiffOn ℝ ∞ φ (slab T)
  jet : ∀ L x, iterCovD (spConn a) ex L φ (r, x) = iterCovD (conn (a.at r)) e L (sl φ r) x

/-- The potential of the slice is smooth. -/
theorem SliceData.contDiff_a (h : SliceData T r a φ) (k : Fin 2) : ContDiff ℝ ∞ (a.at r k) :=
  contDiff_slice (h.smooth_a k) h.time

/-- The scalar field of the slice is smooth. -/
theorem SliceData.contDiff_φ (h : SliceData T r a φ) : ContDiff ℝ ∞ (sl φ r) :=
  contDiff_slice h.smooth_φ h.time

/-- Points of the slice lie in the open slab. -/
theorem SliceData.mem (h : SliceData T r a φ) (x : Plane) : ((r, x) : HPlane) ∈ slab T :=
  ⟨h.time, mem_univ x⟩

/-- **Derivatives of the charge density**: `‖∇^{(m)} ½(1 - |q|²)‖ ≤ C M ‖𝐃^{(m)} q‖`, `m ≥ 1`. -/
theorem charge_le (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ≥0, ∀ (T r : ℝ) (a : Pot) (φ : HPlane → ℂ)
    (M : ℝ≥0), SliceData T r a φ → eLpNorm (sl φ r) ⊤ volume ≤ M →
    jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) 1 2 ≤ M →
    (∀ n, 1 ≤ n → n ≤ m → jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) n 2 < ⊤) →
    gradNorm m 2 (fun x => (1 - ‖sl φ r x‖ ^ 2) / 2) ≤
      C * M * jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) m 2 := by
  obtain ⟨C, hC⟩ := pair_sum_le m
  choose c hc hid using fun J : Fin m → Fin 2 => iterate_charge_deriv (List.ofFn J)
  set c' : (Fin m → Fin 2) → (List (Fin 2) × List (Fin 2) →₀ ℂ) :=
    fun J => (c J).mapRange (fun n : ℕ => (n : ℂ)) Nat.cast_zero with hc'
  refine ⟨∑ J, (∑ p ∈ (c' J).support, ‖c' J p‖₊) * C, fun T r a φ M h hinf h1 hfin => ?_⟩
  set X := jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) m 2 with hX
  have hJ : ∀ J : Fin m → Fin 2,
      eLpNorm (iterD e (List.ofFn J) fun x => (1 - ‖sl φ r x‖ ^ 2) / 2) 2 volume ≤
        (∑ p ∈ (c' J).support, ‖c' J p‖ₑ) * (C * M * X) := by
    intro J
    have hlen : (List.ofFn J).length = m := List.length_ofFn
    have hq2 : ContDiff ℝ ∞ fun x => ‖sl φ r x‖ ^ 2 := (contDiff_norm_sq ℝ).comp h.contDiff_φ
    have hsub : iterD e (List.ofFn J) (fun x => (1 - ‖sl φ r x‖ ^ 2) / 2) =
        fun x => (-(1 / 2) : ℝ) * iterD e (List.ofFn J) (fun x => ‖sl φ r x‖ ^ 2) x := by
      have hne : List.ofFn J ≠ [] := fun h0 => by
        rw [h0] at hlen
        simp at hlen
        omega
      have key : ∀ K : List (Fin 2), K ≠ [] →
          iterD e K (fun x => (1 - ‖sl φ r x‖ ^ 2) / 2) =
            fun x => (-(1 / 2) : ℝ) * iterD e K (fun x => ‖sl φ r x‖ ^ 2) x := by
        intro K
        induction K with
        | nil => exact fun h => absurd rfl h
        | cons j K ih =>
          intro _
          funext x
          rw [iterD_cons, iterD_cons]
          rcases eq_or_ne K [] with rfl | hK
          · simp only [iterD_nil]
            have e1 : (fun x => (1 - ‖sl φ r x‖ ^ 2) / 2) =
                fun x => 1 / 2 + (-(1 / 2) : ℝ) * ‖sl φ r x‖ ^ 2 := by
              funext y
              ring
            rw [e1, fderiv_const_add,
              fderiv_const_mul ((hq2.differentiable (by simp)) x)]
            rfl
          · beta_reduce
            rw [ih hK, fderiv_const_mul
              (((contDiff_iterD hq2 K).differentiable (by simp)) x)]
            rfl
      exact key _ hne
    have hpt : ∀ x, ((iterD e (List.ofFn J) (fun x => ‖sl φ r x‖ ^ 2) x : ℝ) : ℂ) =
        ∑ p ∈ (c' J).support, c' J p * (conj (iterCovD (conn (a.at r)) e p.1 (sl φ r) x) *
          iterCovD (conn (a.at r)) e p.2 (sl φ r) x) := by
      intro x
      have hs : ContDiffOn ℝ ∞ (fun w => ‖φ w‖ ^ 2) (slab T) :=
        (contDiff_norm_sq ℝ).comp_contDiffOn h.smooth_φ
      have h2 := hid J (slab T) a φ (isOpen_slab_picard T) h.smooth_a h.smooth_φ (r, x) (h.mem x)
      rw [iterD_slice hs h.time] at h2
      refine h2.trans ?_
      change (c J).sum _ = (c' J).sum fun p w => w *
        (conj (iterCovD (conn (a.at r)) e p.1 (sl φ r) x) *
          iterCovD (conn (a.at r)) e p.2 (sl φ r) x)
      rw [hc', Finsupp.sum_mapRange_index (fun p => zero_mul _)]
      simp only [h.jet]
    have hcsupp : ∀ p ∈ (c' J).support, p.1.length + p.2.length = m := by
      intro p hp
      rw [hc J p (Finsupp.support_mapRange hp), hlen]
    refine le_trans ?_ (hC (a.at r) (sl φ r) M (c' J) hcsupp h.contDiff_a h.contDiff_φ hinf h1 hfin)
    refine (eLpNorm_mono_ae ?_ ?_)
    · rw [hsub]
      exact ((contDiff_iterD hq2 _).continuous.const_mul _).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [hsub, ← hpt x, Complex.norm_real, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  calc gradNorm m 2 (fun x => (1 - ‖sl φ r x‖ ^ 2) / 2)
      ≤ ∑ J : Fin m → Fin 2, (∑ p ∈ (c' J).support, ‖c' J p‖ₑ) * (C * M * X) :=
        Finset.sum_le_sum fun J _ => hJ J
    _ = _ := by
        rw [← Finset.sum_mul]
        push_cast
        simp only [eNorm_eq_nnNorm]
        rw [← Finset.sum_mul]
        ring

/-- **Derivatives of the flux**: `‖∇^{(m)} K_j‖ ≤ C M ‖𝐃^{(m+1)} q‖`. -/
theorem flux_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (T r : ℝ) (a : Pot) (φ : HPlane → ℂ) (M : ℝ≥0)
    (j : Fin 2), SliceData T r a φ → eLpNorm (sl φ r) ⊤ volume ≤ M →
    jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) 1 2 ≤ M →
    (∀ n, 1 ≤ n → n ≤ m + 1 →
      jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) n 2 < ⊤) →
    gradNorm m 2 (fun x => fluxK a φ j (r, x)) ≤
      C * M * jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) (m + 1) 2 := by
  obtain ⟨C, hC⟩ := pair_sum_le (m + 1)
  choose c hc hid using fun (J : Fin m → Fin 2) (j : Fin 2) => iterate_flux_deriv (List.ofFn J) j
  refine ⟨∑ J, ∑ j, (∑ p ∈ (c J j).support, ‖c J j p‖₊) * C, fun T r a φ M j h hinf h1 hfin => ?_⟩
  set X := jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) (m + 1) 2 with hX
  have hsm : ContDiffOn ℝ ∞ (fluxK a φ j) (slab T) := by
    have hΩ := isOpen_slab_picard T
    have hA := contDiffOn_spConn (n := ∞) h.smooth_a
    have hD : ∀ v, ContDiffOn ℝ ∞ (covD (spConn a) v φ) (slab T) := fun v =>
      contDiffOn_covD hΩ hA h.smooth_φ v
    have hcur : ∀ v, ContDiffOn ℝ ∞ (current (spConn a) φ v) (slab T) := fun v =>
      Complex.imCLM.contDiff.comp_contDiffOn ((Complex.conjCLE.contDiff.comp_contDiffOn
        h.smooth_φ).mul (hD v))
    have hmom : ContDiffOn ℝ ∞ (moment a φ j) (slab T) :=
      Complex.reCLM.contDiff.comp_contDiffOn ((Complex.conjCLE.contDiff.comp_contDiffOn
        h.smooth_φ).mul (hD (ex j)))
    exact ((ContDiffOn.sum fun k _ => contDiffOn_const.mul (hcur (ex k))).neg).add hmom
  have hJ : ∀ J : Fin m → Fin 2,
      eLpNorm (iterD e (List.ofFn J) fun x => fluxK a φ j (r, x)) 2 volume ≤
        (∑ p ∈ (c J j).support, ‖c J j p‖ₑ) * (C * M * X) := by
    intro J
    have hlen : (List.ofFn J).length = m := List.length_ofFn
    have hpt : ∀ x, ((iterD e (List.ofFn J) (fun x => fluxK a φ j (r, x)) x : ℝ) : ℂ) =
        ∑ p ∈ (c J j).support, c J j p * (conj (iterCovD (conn (a.at r)) e p.1 (sl φ r) x) *
          iterCovD (conn (a.at r)) e p.2 (sl φ r) x) := by
      intro x
      have h2 := hid J j (slab T) a φ (isOpen_slab_picard T) h.smooth_a h.smooth_φ (r, x) (h.mem x)
      rw [iterD_slice hsm h.time] at h2
      refine h2.trans ?_
      simp only [Finsupp.sum, h.jet]
    have hcsupp : ∀ p ∈ (c J j).support, p.1.length + p.2.length = m + 1 := by
      intro p hp
      rw [hc J j p hp, hlen]
    refine le_trans ?_ (hC (a.at r) (sl φ r) M (c J j) hcsupp h.contDiff_a h.contDiff_φ hinf h1
      hfin)
    refine (eLpNorm_mono_ae ?_ ?_)
    · exact (contDiff_iterD (contDiff_slice hsm h.time) _).continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [← hpt x, Complex.norm_real]
  calc gradNorm m 2 (fun x => fluxK a φ j (r, x))
      ≤ ∑ J : Fin m → Fin 2, (∑ p ∈ (c J j).support, ‖c J j p‖ₑ) * (C * M * X) :=
        Finset.sum_le_sum fun J _ => hJ J
    _ ≤ ∑ J : Fin m → Fin 2, ∑ j, (∑ p ∈ (c J j).support, ‖c J j p‖ₑ) * (C * M * X) :=
        Finset.sum_le_sum fun J _ => Finset.single_le_sum
          (f := fun j => (∑ p ∈ (c J j).support, ‖c J j p‖ₑ) * (C * M * X))
          (fun _ _ => zero_le) (Finset.mem_univ j)
    _ = _ := by
        simp only [← Finset.sum_mul]
        push_cast
        simp only [eNorm_eq_nnNorm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun p _ => ?_
        ring

end Slice

end Growth

end Magnetic
