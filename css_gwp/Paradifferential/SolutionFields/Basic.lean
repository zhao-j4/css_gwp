module

public import css_gwp.Continuation.AffinePath.Calculus
public import css_gwp.Picard.Background.Jet
import css_gwp.Configurations.SmoothRep
import css_gwp.Picard.Path.Sup
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.IterD

/-!
# Fields of a smooth solution of (CSS): auxiliary lemmas

Functions on `ℝ²` which are bounded with all their derivatives (`BddD`), and two facts about paths
on `[0, T]`, used in the proof of `IsSmoothSolution.fields_of_solution` (Section 5 of the paper).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.SolutionFieldsAux

open Magnetic.Iterates Magnetic.AffinePathAux

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-- All derivatives of `g : ℝ² → F` are bounded. -/
@[expose] def BddD (g : Plane → F) : Prop :=
  ∀ J : List (Fin 2), ∃ M : ℝ, ∀ x, ‖iterD e J g x‖ ≤ M

/-- Functions in `H^∞` are bounded with all their derivatives. -/
theorem bddD_of_hinf [FiniteDimensional ℝ F] {g : Plane → F} (hg : Hinf g) : BddD g := by
  intro J
  have hP : HinfPath 1 fun z : HPlane => g z.2 := hinfPath_space hg
  obtain ⟨M, hM⟩ := cbPath_bdd one_pos (cbPath_iterSD one_pos (hP.cb one_pos) J)
  refine ⟨M, fun x => ?_⟩
  have h1 := congrFun (iterD_slice_eq_iterSD J (fun z : HPlane => g z.2) 0) x
  rw [h1]
  exact hM (0, x) ⟨⟨le_rfl, zero_le_one⟩, mem_univ x⟩

/-- A smooth function of `x` which is bounded with all its derivatives is a bounded smooth path,
constant in time. -/
theorem cbPath_of_bddD {g : Plane → F} (hg : ContDiff ℝ ∞ g) (h : BddD g) :
    CbPath T fun z : HPlane => g z.2 := by
  refine cbPath_space hg fun n => ?_
  refine ENNReal.sum_lt_top.2 fun J _ => ?_
  obtain ⟨M, hM⟩ := h (List.ofFn J)
  exact (memLp_top_of_bound (contDiff_iterD hg _).continuous.aestronglyMeasurable M
    (Eventually.of_forall hM)).eLpNorm_lt_top

/-- A product has bounded derivatives up to order `n` if one factor has bounded derivatives of all
orders and the other one up to order `n`. -/
theorem bdd_mul (n : ℕ) : ∀ f g : Plane → ℂ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → BddD f →
    (∀ J : List (Fin 2), J.length ≤ n → ∃ M : ℝ, ∀ x, ‖iterD e J g x‖ ≤ M) →
    ∀ J : List (Fin 2), J.length ≤ n → ∃ M : ℝ, ∀ x, ‖iterD e J (fun y => f y * g y) x‖ ≤ M := by
  have h0 : ∀ f g : Plane → ℂ, BddD f → (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) →
      ∃ M : ℝ, ∀ x, ‖f x * g x‖ ≤ M := by
    intro f g hf hg
    obtain ⟨M, hM⟩ := hf []
    obtain ⟨N, hN⟩ := hg
    refine ⟨M * N, fun x => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hM x) (hN x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))
  induction n with
  | zero =>
    intro f g _ _ hfb hgb J hJ
    obtain rfl : J = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hJ)
    exact h0 f g hfb (hgb [] le_rfl)
  | succ n ih =>
    intro f g hf hg hfb hgb J hJ
    rcases List.eq_nil_or_concat' J with rfl | ⟨K, j, rfl⟩
    · exact h0 f g hfb (hgb [] (Nat.zero_le _))
    simp only [List.length_append, List.length_singleton] at hJ
    have hd : ∀ u : Plane → ℂ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ fun x => fderiv ℝ u x (e j) :=
      fun u hu => (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have he : (fun x => fderiv ℝ (fun y => f y * g y) x (e j)) =
        fun x => fderiv ℝ f x (e j) * g x + f x * fderiv ℝ g x (e j) := by
      funext x
      rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    obtain ⟨M, hM⟩ := ih _ g (hd f hf) hg
      (fun I => by rw [← iterD_concat]; exact hfb _) (fun I hI => hgb I (by omega)) K (by omega)
    obtain ⟨N, hN⟩ := ih f _ hf (hd g hg) hfb
      (fun I hI => by rw [← iterD_concat]; exact hgb _ (by simp; omega)) K (by omega)
    refine ⟨M + N, fun x => ?_⟩
    rw [iterD_concat, he, iterD_fun_add (f := fun x => fderiv ℝ f x (e j) * g x)
      (g := fun x => f x * fderiv ℝ g x (e j)) ((hd f hf).mul hg) (hf.mul (hd g hg))]
    exact (norm_add_le _ _).trans (add_le_add (hM x) (hN x))

/-- If `∂_j g = D_j + i a_j g` with `a_j`, `D_j` bounded with all their derivatives and `g`
bounded, then all derivatives of `g` are bounded. -/
theorem bddD_of_deriv {g : Plane → ℂ} {a D : Fin 2 → Plane → ℂ} (hg : ContDiff ℝ ∞ g)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hD : ∀ j, ContDiff ℝ ∞ (D j)) (hab : ∀ j, BddD (a j))
    (hDb : ∀ j, BddD (D j)) (h0 : ∃ M : ℝ, ∀ x, ‖g x‖ ≤ M)
    (he : ∀ j x, fderiv ℝ g x (e j) = D j x + Complex.I * (a j x * g x)) : BddD g := by
  have key : ∀ n, ∀ J : List (Fin 2), J.length ≤ n → ∃ M : ℝ, ∀ x, ‖iterD e J g x‖ ≤ M := by
    intro n
    induction n with
    | zero =>
      intro J hJ
      obtain rfl : J = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hJ)
      exact h0
    | succ n ih =>
      intro J hJ
      rcases List.eq_nil_or_concat' J with rfl | ⟨K, j, rfl⟩
      · exact h0
      simp only [List.length_append, List.length_singleton] at hJ
      obtain ⟨M, hM⟩ := hDb j K
      obtain ⟨N, hN⟩ := bdd_mul n (a j) g (ha j) hg (hab j) ih K (by omega)
      refine ⟨M + N, fun x => ?_⟩
      have h1 : ContDiff ℝ ∞ fun y => a j y * g y := (ha j).mul hg
      have h2 : ContDiff ℝ ∞ fun y => Complex.I * (a j y * g y) := contDiff_const.mul h1
      have h3 : iterD e K (fun y => Complex.I * (a j y * g y)) =
          fun y => Complex.I * iterD e K (fun y => a j y * g y) y :=
        iterD_clm_comp e (ContinuousLinearMap.mul ℝ ℂ Complex.I) h1 K
      rw [iterD_concat, funext (he j), iterD_fun_add (hD j) h2, h3]
      refine (norm_add_le _ _).trans (add_le_add (hM x) ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
      exact hN x
  exact fun J => key _ J le_rfl

/-- A smooth function in `L⁴(ℝ²)` with `∇g ∈ H^∞` is bounded with all its derivatives. -/
theorem bddD_of_memLp_four {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (h4 : MemLp g 4 volume)
    (hd : ∀ j : Fin 2, Hinf fun x => fderiv ℝ g x (e j)) : BddD g := by
  intro J
  rcases List.eq_nil_or_concat' J with rfl | ⟨K, j, rfl⟩
  swap
  · obtain ⟨M, hM⟩ := bddD_of_hinf (hd j) K
    exact ⟨M, fun x => by rw [iterD_concat]; exact hM x⟩
  have hw : ∀ {u : Plane → ℝ}, ContDiff ℝ ∞ u → ∀ i : Fin 2,
      HasWeakDeriv univ (e i) u (fun x => fderiv ℝ u x (e i)) := fun hu i =>
    hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      (hu.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e i)
  have h1 : ∀ j : Fin 2, MemLp (fun x => fderiv ℝ g x (e j)) 4 volume := by
    intro j
    obtain ⟨C, hC⟩ := eLpNorm_four_le_of_weak
    exact (hC _ (fun i x => fderiv ℝ (fun y => fderiv ℝ g y (e j)) x (e i)) ((hd j).2 [])
      (fun i => (hd j).2 [i]) fun i => hw (hd j).1 i).1
  obtain ⟨C, hC⟩ := eLpNorm_top_le_of_weak
  have htop : eLpNorm g ⊤ volume < ⊤ := by
    refine (hC g _ h4 h1 fun j => hw hg j).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
      ⟨h4.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun j _ => (h1 j).eLpNorm_lt_top⟩)
  exact ⟨_, norm_le_of_eLpNorm_top_le_aux hg.continuous htop.ne⟩
where
  norm_le_of_eLpNorm_top_le_aux {g : Plane → ℝ} (hg : Continuous g)
      (h : eLpNorm g ⊤ volume ≠ ⊤) : ∀ x, ‖g x‖ ≤ (eLpNorm g ⊤ volume).toReal := by
    have hae : ∀ᵐ x : Plane, ‖g x‖ ≤ (eLpNorm g ⊤ volume).toReal := by
      have h1 := ae_le_eLpNormEssSup (f := g) (μ := volume)
      rw [eLpNorm_exponent_top hg.aestronglyMeasurable] at h ⊢
      filter_upwards [h1] with x hx
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono h hx
    intro x
    have hcl : IsClosed {x : Plane | ‖g x‖ ≤ (eLpNorm g ⊤ volume).toReal} :=
      isClosed_le hg.norm continuous_const
    have := hcl.closure_eq ▸ (Measure.dense_of_ae hae) x
    exact this

/-! ### Paths -/

/-- A function which vanishes at `t = 0` and whose time derivative is bounded in `L²` on `(0, T)` is
bounded in `L²`, uniformly on `[0, T]`. -/
theorem spaceBound_zero_of_tderiv [CompleteSpace F] (hT : 0 < T) {f : HPlane → F}
    (hf : Smooth T f) (h0 : ∀ x, f (0, x) = 0) (M : ℝ≥0) (hM : ∀ r ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => tderiv T f (r, x)) 2 volume ≤ M) : SpaceBound T 0 f := by
  refine ⟨hf, fun J hJ => ?_⟩
  obtain rfl : J = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hJ)
  refine ⟨M * T.toNNReal, fun t ht => ?_⟩
  have hg : ContinuousOn (tderiv T f) (cslab T) := (smooth_tderiv hT hf).continuousOn
  have hsub : Icc 0 t ×ˢ (univ : Set Plane) ⊆ cslab T :=
    prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl
  have hle : eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤ M * ENNReal.ofReal (t - 0) := by
    refine eLpNorm_two_le_of_le_lintegral (h := tderiv T f) (hg.mono hsub)
      (contDiff_slice_closed hf ht).continuous.aestronglyMeasurable (fun x => ?_)
      (fun r hr => hM r ⟨hr.1, hr.2.trans_le ht.2⟩)
    have hm : MapsTo (fun r : ℝ => ((r, x) : HPlane)) (Icc 0 t) (cslab T) := fun r hr =>
      ⟨Icc_subset_Icc_right ht.2 hr, mem_univ x⟩
    have hcont : ContinuousOn (fun r => tderiv T f (r, x)) (Icc 0 t) :=
      hg.comp (by fun_prop) hm
    have hftc : ∫ r in (0 : ℝ)..t, tderiv T f (r, x) = f (t, x) - f (0, x) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun r => f (r, x)) ht.1 (hf.continuousOn.comp (by fun_prop) hm)
        (fun r hr => ?_) (hcont.intervalIntegrable_of_Icc ht.1)
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
      exact (hasDerivWithinAt_tderiv hf (z := (r, x))
        ⟨Ioo_subset_Icc_self hrT, mem_univ x⟩).hasDerivAt (Icc_mem_nhds hrT.1 hrT.2)
    rw [h0 x, sub_zero, intervalIntegral.integral_of_le ht.1] at hftc
    rw [← hftc]
    exact eNorm_integral_le_lintegral_eNorm _
  change eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤ _
  refine hle.trans ?_
  rw [ENNReal.coe_mul, sub_zero]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ht.2)

/-- A function which is smooth on the closed slab and agrees on the open slab with a function of
`C^∞_t H^∞_x` is in `C^∞([0, T]; H^∞)`. -/
theorem hinfPath_of_eqOn {f g : HPlane → F} (hf : Smooth T f) (hg : BoundedHinf T g)
    (h : EqOn f g (slab T)) : HinfPath T f := by
  refine ⟨hf, fun J => ?_⟩
  obtain ⟨M, hM, hgM⟩ := hg J
  refine ⟨M, hM, fun t ht => ?_⟩
  have e1 : (fun x : Plane => iterD etx J f (t, x)) = fun x => iterD etx J g (t, x) :=
    funext fun x => iterD_congr (isOpen_slab_path T) h J ⟨ht, mem_univ x⟩
  rw [e1]
  exact hgM t ht

end Magnetic.SolutionFieldsAux
