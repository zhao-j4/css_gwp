module

public import css_gwp.Picard.Background.Bounded
public import css_gwp.Picard.Background.Bound
public import css_gwp.Picard.Path.Basic
import css_gwp.Picard.Path
import css_gwp.Configurations.SmoothRep
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import css_gwp.Magnetic.Covariant.IterD

/-!
# The background configuration and affine paths

The background configuration `(Å, φ̊)` is bounded (`IsBackground.bounded`, `background_bound`), and
for an affine path `(a, φ) ∈ (Å, φ̊) + C^∞([0, T]; H^∞)` the gauge invariant quantities belong to
`C^∞([0, T]; H^∞)` (`IsAffinePath.fields`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `∂_J (g h) ∈ L²` if all derivatives of `g` are bounded and those of `h`, up to the order of
`J`, are in `L²`. -/
theorem memLp_iterD_mul (J : List (Fin 2)) {g h : Plane → ℂ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hgb : ∀ I, MemLp (iterD e I g) ⊤ volume)
    (hhb : ∀ I : List (Fin 2), I.length ≤ J.length → MemLp (iterD e I h) 2 volume) :
    MemLp (iterD e J fun x => g x * h x) 2 volume := by
  induction J using List.reverseRecOn generalizing g h with
  | nil =>
    have := (hhb [] le_rfl).mul (r := 2) (hgb [])
    exact this.ae_eq (Eventually.of_forall fun x => by simp [mul_comm])
  | append_singleton J j ih =>
    have hd : ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => fderiv ℝ f x (e j) :=
      fun f hf => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have he : (fun x => fderiv ℝ (fun y => g y * h y) x (e j)) =
        fun x => fderiv ℝ g x (e j) * h x + g x * fderiv ℝ h x (e j) := by
      funext x
      rw [fderiv_fun_mul (hg.differentiable (by simp) x) (hh.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [iterD_concat, he, iterD_fun_add (f := fun x => fderiv ℝ g x (e j) * h x)
      (g := fun x => g x * fderiv ℝ h x (e j)) ((hd g hg).mul hh) (hg.mul (hd h hh))]
    refine MemLp.add (ih (hd g hg) hh (fun I => ?_) fun I hI => hhb I ?_)
      (ih hg (hd h hh) hgb fun I hI => ?_)
    · rw [← iterD_concat]
      exact hgb _
    · simp
      omega
    · rw [← iterD_concat]
      exact hhb _ (by simp; omega)

namespace IsBackground

variable {X₀ : FEConfig}

/-- The derivatives of every order of `𝐃_M φ̊`, `M ≠ []`, are in `L²`. -/
theorem hinf_iterCovD (h : IsBackground X₀) (M : List (Fin 2)) (hM : M ≠ []) :
    Hinf (iterCovD (conn X₀.a) e M X₀.φ) := by
  have hsm := contDiff_iterCovD_conn h.smooth_a h.smooth_φ
  refine ⟨hsm M, fun J => ?_⟩
  have hac : ∀ j : Fin 2, ContDiff ℝ ∞ fun x => Complex.ofRealCLM (X₀.a j x) := fun j =>
    Complex.ofRealCLM.contDiff.comp (h.smooth_a j)
  have hab : ∀ (j : Fin 2) (I : List (Fin 2)),
      MemLp (iterD e I fun x => Complex.ofRealCLM (X₀.a j x)) ⊤ volume := by
    intro j I
    have h1 : MemLp (iterD e I (X₀.a j)) ⊤ volume := by
      refine (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (lt_of_le_of_lt ?_
        (h.gradNorm_a.1 I.length j))
      have := Finset.single_le_sum (f := fun K : Fin I.length → Fin 2 =>
          eLpNorm (iterD e (List.ofFn K) (X₀.a j)) ⊤ volume) (fun _ _ => zero_le)
        (Finset.mem_univ I.get)
      simpa [gradNorm, List.ofFn_get] using this
    rw [iterD_clm_comp e Complex.ofRealCLM (h.smooth_a j)]
    exact Complex.ofRealCLM.comp_memLp' h1
  have key : ∀ n, ∀ J : List (Fin 2), J.length = n → ∀ M : List (Fin 2), M ≠ [] →
      MemLp (iterD e J (iterCovD (conn X₀.a) e M X₀.φ)) 2 volume := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro J hJ M hM
      rcases List.eq_nil_or_concat' J with rfl | ⟨J', j, rfl⟩
      · exact h.memLp_iterCovD M hM
      simp only [List.length_append, List.length_singleton] at hJ
      set D := iterCovD (conn X₀.a) e M X₀.φ with hD
      have he : (fun x => fderiv ℝ D x (e j)) = fun x =>
          iterCovD (conn X₀.a) e (j :: M) X₀.φ x +
            Complex.I * (Complex.ofRealCLM (X₀.a j x) * D x) := by
        funext x
        have hc : conn X₀.a x (e j) = X₀.a j x := by
          fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
        change _ = (fderiv ℝ D x (e j) - Complex.I * (conn X₀.a x (e j) : ℂ) * D x) + _
        rw [hc, Complex.ofRealCLM_apply]
        ring
      have h1 : ContDiff ℝ ∞ fun x => Complex.ofRealCLM (X₀.a j x) * D x := (hac j).mul (hsm M)
      have h2 : ContDiff ℝ ∞ fun x => Complex.I * (Complex.ofRealCLM (X₀.a j x) * D x) :=
        contDiff_const.mul h1
      have hI : iterD e J' (fun x => Complex.I * (Complex.ofRealCLM (X₀.a j x) * D x)) =
          fun x => Complex.I * iterD e J' (fun x => Complex.ofRealCLM (X₀.a j x) * D x) x :=
        iterD_clm_comp e (ContinuousLinearMap.mul ℝ ℂ Complex.I) h1 J'
      rw [iterD_concat, he, iterD_fun_add (hsm (j :: M)) h2, hI]
      refine (ih J'.length (by omega) J' rfl (j :: M) (List.cons_ne_nil _ _)).add
        (MemLp.const_mul ?_ Complex.I)
      exact memLp_iterD_mul J' (hac j) (hsm M) (hab j)
        fun I hI => ih I.length (by omega) I rfl M hM
  exact key _ J rfl M hM

end IsBackground

/-- Gauge invariant quantities of an affine path are paths in `C^∞_t H^∞_x`, and its fields are
bounded with all derivatives. -/
theorem IsAffinePath.fields {T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX₀ : IsBackground X₀) {a : Pot}
    {φ : HPlane → ℂ} (h : IsAffinePath T X₀ a φ) :
    (∀ k, CbPath T (a k)) ∧ CbPath T φ ∧ HinfPath T (chargeField φ) ∧
      HinfPath T (fun z => sderiv 0 (a 1) z - sderiv 1 (a 0) z) ∧ HinfPath T (sdiv a) ∧
      (∀ j, HinfPath T fun z => sderiv j φ z - Complex.I * (a j z : ℂ) * φ z) ∧
      (∀ j, ∃ K : HPlane → ℝ, HinfPath T K ∧ ∀ z ∈ slab T, fluxK a φ j z = K z) ∧
      ∀ J, J ≠ [] → ∃ U : HPlane → ℂ, HinfPath T U ∧
        (∀ z ∈ slab T, iterCovD (spConn a) ex J φ z = U z) ∧
        ∀ t ∈ Icc 0 T, ∀ x, iterCovD (conn (a.at t)) e J (sl φ t) x = U (t, x) := by
  set v : Fin 2 → HPlane → ℝ := fun k z => a k z - X₀.a k z.2 with hvdef
  set u : HPlane → ℂ := fun z => φ z - X₀.φ z.2 with hudef
  have hv : ∀ k, HinfPath T (v k) := h.a
  have hu : HinfPath T u := h.φ
  have hA : ∀ k, CbPath T fun z : HPlane => X₀.a k z.2 := fun k =>
    cbPath_space (hX₀.smooth_a k) fun n => hX₀.gradNorm_a.1 n k
  have hΦ : CbPath T fun z : HPlane => X₀.φ z.2 := cbPath_space hX₀.smooth_φ hX₀.gradNorm_φ
  have ha : ∀ k, CbPath T (a k) := fun k => by
    have e1 : a k = fun z => v k z + X₀.a k z.2 := by
      funext z; simp only [hvdef]; ring
    rw [e1]
    exact ((hv k).cb hT).add (hA k)
  have hφ : CbPath T φ := by
    have e1 : φ = fun z => u z + X₀.φ z.2 := by
      funext z; simp only [hudef]; ring
    rw [e1]
    exact (hu.cb hT).add hΦ
  have hcharge : HinfPath T (chargeField φ) := by
    have h0 : Hinf fun x => (1 - ‖X₀.φ x‖ ^ 2) / 2 :=
      ⟨(contDiff_const.sub (hX₀.smooth_φ.norm_sq ℝ)).div_const 2, hX₀.memLp_iterD_charge⟩
    have h1 := CbPath.bilin_hinf (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) hΦ hu
    have h2 := CbPath.bilin_hinf (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hu.cb hT) hu
    have e1 : chargeField φ = fun z => (1 - ‖X₀.φ z.2‖ ^ 2) / 2 -
        (innerSL ℝ (X₀.φ z.2) (u z) + (1 / 2 : ℝ) • innerSL ℝ (u z) (u z)) := by
      funext z
      have e2 : φ z = X₀.φ z.2 + u z := by simp only [hudef]; ring
      simp only [chargeField, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, e2,
        norm_add_sq_real]
      ring
    rw [e1]
    exact (hinfPath_space h0).sub (h1.add (h2.clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)))
  -- derivatives of the slices
  have hsa : ∀ (j k : Fin 2), ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane),
      sderiv j (a k) z = sderiv j (v k) z + fderiv ℝ (X₀.a k) z.2 (e j) := by
    rintro j k ⟨t, x⟩ hz
    have h1 : DifferentiableAt ℝ (fun y => v k (t, y)) x :=
      (contDiff_slice_closed (hv k).1 hz.1).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (X₀.a k) x := (hX₀.smooth_a k).differentiable (by simp) x
    have e1 : (fun y => a k (t, y)) = fun y => v k (t, y) + X₀.a k y := by
      funext y; simp only [hvdef]; ring
    change fderiv ℝ (fun y => a k (t, y)) x (e j) = fderiv ℝ (fun y => v k (t, y)) x (e j) + _
    rw [e1, fderiv_fun_add h1 h2]
    rfl
  have hcurv : Hinf fun x => fderiv ℝ (X₀.a 1) x (e 0) - fderiv ℝ (X₀.a 0) x (e 1) := by
    have e1 : (fun x => fderiv ℝ (X₀.a 1) x (e 0) - fderiv ℝ (X₀.a 0) x (e 1)) =
        curv (conn X₀.a) (e 0) (e 1) := by
      have hc : ∀ k : Fin 2, (fun y => conn X₀.a y (e k)) = X₀.a k := by
        intro k
        funext y
        fin_cases k <;> simp [conn, e, Fin.sum_univ_two]
      funext x
      simp only [curv, hc]
    refine ⟨(((hX₀.smooth_a 1).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (((hX₀.smooth_a 0).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const), fun J => ?_⟩
    rw [e1]
    exact hX₀.memLp_iterD_curv J
  have hcurl : HinfPath T fun z => sderiv 0 (a 1) z - sderiv 1 (a 0) z := by
    refine ((hinfPath_space hcurv).add
      (((hv 1).sderiv hT 0).sub ((hv 0).sderiv hT 1))).congr fun z hz => ?_
    rw [hsa 0 1 z hz, hsa 1 0 z hz]
    ring
  have hdiv : HinfPath T (sdiv a) := by
    refine (((hv 0).sderiv hT 0).add ((hv 1).sderiv hT 1)).congr fun z hz => ?_
    have h1 : sdiv a z = sderiv 0 (a 0) z + sderiv 1 (a 1) z := by
      simp only [sdiv, Fin.sum_univ_two]
      rfl
    have h2 := hX₀.div_eq_zero z.2
    rw [Fin.sum_univ_two] at h2
    rw [h1, hsa 0 0 z hz, hsa 1 1 z hz]
    linear_combination h2
  -- one covariant derivative
  have hD : ∀ j, HinfPath T fun z => sderiv j φ z - Complex.I * (a j z : ℂ) * φ z := by
    intro j
    set B : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hB
    have h1 := hinfPath_space (T := T) (hX₀.hinf_iterCovD [j] (List.cons_ne_nil _ _))
    have h2 := CbPath.bilin_hinf B (ha j) hu
    have h3 := CbPath.bilin_hinf B.flip hΦ (hv j)
    refine (((h1.add (hu.sderiv hT j)).sub (h2.clm (ContinuousLinearMap.mul ℝ ℂ Complex.I))).sub
      (h3.clm (ContinuousLinearMap.mul ℝ ℂ Complex.I))).congr ?_
    rintro ⟨t, x⟩ hz
    have hc : conn X₀.a x (e j) = X₀.a j x := by
      fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
    have d1 : DifferentiableAt ℝ (fun y => u (t, y)) x :=
      (contDiff_slice_closed hu.1 hz.1).differentiable (by simp) x
    have d2 : DifferentiableAt ℝ X₀.φ x := hX₀.smooth_φ.differentiable (by simp) x
    have e1 : (fun y => φ (t, y)) = fun y => u (t, y) + X₀.φ y := by
      funext y; simp only [hudef]; ring
    have e2 : sderiv j φ (t, x) = sderiv j u (t, x) + fderiv ℝ X₀.φ x (e j) := by
      change fderiv ℝ (fun y => φ (t, y)) x (e j) = fderiv ℝ (fun y => u (t, y)) x (e j) + _
      rw [e1, fderiv_fun_add d1 d2]
      rfl
    have e3 : iterCovD (conn X₀.a) e [j] X₀.φ x =
        fderiv ℝ X₀.φ x (e j) - Complex.I * (X₀.a j x : ℂ) * X₀.φ x := by
      change covD (conn X₀.a) (e j) X₀.φ x = _
      rw [covD, hc]
    have e4 : φ (t, x) = u (t, x) + X₀.φ x := congrFun e1 x
    have e5 : a j (t, x) = v j (t, x) + X₀.a j x := by simp only [hvdef]; ring
    have hBa : ∀ (r : ℝ) (w : ℂ), B r w = (r : ℂ) * w := fun r w => Complex.real_smul
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, hBa, e2, e3, e4, e5,
      Complex.ofReal_add]
    ring
  have hslabD : ∀ j, ∀ z ∈ slab T, covD (spConn a) (ex j) φ z =
      sderiv j φ z - Complex.I * (a j z : ℂ) * φ z := by
    intro j z hz
    have hc : spConn a z (ex j) = a j z := by
      fin_cases j <;> simp [spConn, ex, e, Fin.sum_univ_two]
    rw [covD, hc, sderiv_eq hφ.1 j z hz]
  refine ⟨ha, hφ, hcharge, hcurl, hdiv, hD, fun j => ?_, fun J hJ => ?_⟩
  · set B2 : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap with hB2
    have hP : ∀ k, HinfPath T fun z => B2 (φ z)
        (sderiv k φ z - Complex.I * (a k z : ℂ) * φ z) := fun k =>
      CbPath.bilin_hinf B2 hφ (hD k)
    refine ⟨_, (((hP 0).clm ((-eps j 0) • Complex.imCLM)).add
      ((hP 1).clm ((-eps j 1) • Complex.imCLM))).add ((hP j).clm Complex.reCLM), fun z hz => ?_⟩
    have hB : ∀ x y : ℂ, B2 x y = conj x * y := fun x y => rfl
    simp only [fluxK, current, moment, hslabD _ z hz, Fin.sum_univ_two, smul_apply,
      Complex.imCLM_apply, Complex.reCLM_apply, hB, smul_eq_mul]
    ring
  set W : List (Fin 2) → HPlane → ℂ := fun J => List.rec (motive := fun _ => HPlane → ℂ) φ
    (fun j _ f z => sderiv j f z - Complex.I * (a j z : ℂ) * f z) J with hW
  have hW0 : W [] = φ := rfl
  have hW1 : ∀ j J, W (j :: J) =
      fun z => sderiv j (W J) z - Complex.I * (a j z : ℂ) * W J z := fun _ _ => rfl
  have hWp : ∀ J, J ≠ [] → HinfPath T (W J) := by
    intro J
    induction J with
    | nil => exact fun h => absurd rfl h
    | cons j J ih =>
      intro _
      rcases eq_or_ne J [] with rfl | hJ
      · exact hD j
      have h1 := ih hJ
      have h2 := CbPath.bilin_hinf (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
        (ha j) h1
      refine ((h1.sderiv hT j).sub (h2.clm (ContinuousLinearMap.mul ℝ ℂ Complex.I))).congr
        fun z _ => ?_
      rw [hW1]
      simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply,
        Complex.real_smul]
      ring
  have hWs : ∀ J, ContDiffOn ℝ ∞ (W J) (Icc 0 T ×ˢ univ) := fun J => by
    rcases eq_or_ne J [] with rfl | hJ
    · exact hφ.1
    · exact (hWp J hJ).1
  refine ⟨W J, hWp J hJ, ?_, fun t _ => ?_⟩
  · clear hJ
    induction J with
    | nil => exact fun _ _ => rfl
    | cons j J ih =>
      intro z hz
      have he : iterCovD (spConn a) ex J φ =ᶠ[𝓝 z] W J := by
        filter_upwards [(isOpen_slab_path T).mem_nhds hz] with w hw using ih w hw
      have hc : spConn a z (ex j) = a j z := by
        fin_cases j <;> simp [spConn, ex, e, Fin.sum_univ_two]
      change covD (spConn a) (ex j) (iterCovD (spConn a) ex J φ) z = _
      rw [covD, he.fderiv_eq, he.eq_of_nhds, hc, hW1, ← sderiv_eq (hWs J) j z hz]
  · have key : ∀ I : List (Fin 2),
        iterCovD (conn (a.at t)) e I (sl φ t) = fun x => W I (t, x) := by
      intro I
      induction I with
      | nil => rfl
      | cons j I ih =>
        funext x
        have hc : conn (a.at t) x (e j) = a j (t, x) := by
          fin_cases j <;> simp [conn, Pot.at, e, Fin.sum_univ_two]
        change covD (conn (a.at t)) (e j) (iterCovD (conn (a.at t)) e I (sl φ t)) x = _
        rw [covD, ih, hc]
        rfl
    exact fun x => congrFun (key J) x

end Magnetic
