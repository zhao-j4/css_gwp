module

public import css_gwp.Picard.SmoothSolution.Construction.Basic
public import css_gwp.Picard.Background
public import css_gwp.Picard.Fields
import css_gwp.Picard.Algebra
import css_gwp.Picard.Contraction.Commutators
import css_gwp.Picard.Path.Bounded
import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.Covariant.IterD

/-!
# The equations of the Picard iterates and the bounds of their time derivatives (Appendix C)

`iterate_equations`: the iterates satisfy a heat and a Schrödinger equation on the slab, and by
induction on the number of time derivatives all derivatives of the iterates converge uniformly and
are bounded in `L²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Iterates

variable {T : ℝ}

/-! ### The background -/

/-- The background potential is a bounded smooth path. -/
theorem _root_.Magnetic.IsBackground.cbPath_a {X₀ : FEConfig} (hX : IsBackground X₀) (k : Fin 2) :
    CbPath T fun z : HPlane => X₀.a k z.2 :=
  cbPath_space (hX.smooth_a k) fun n => hX.bounded.1 n k

/-- The background field is a bounded smooth path. -/
theorem _root_.Magnetic.IsBackground.cbPath_φ {X₀ : FEConfig} (hX : IsBackground X₀) :
    CbPath T fun z : HPlane => X₀.φ z.2 :=
  cbPath_space hX.smooth_φ hX.bounded.2.2.1

/-- `Å + v_n` is the potential of the `(n+1)`-st iterate. -/
theorem potS_vS_eq (X₀ : FEConfig) (adf acf : ℕ → Pot) (k : Fin 2) (n : ℕ) :
    potS X₀ (vS X₀ adf acf) k n = hat (adf (n + 1)) (acf (n + 1)) k := by
  funext z
  simp only [potS, vS, add_sub_cancel]

/-- `φ̊ + u_n` is the field of the `(n+1)`-st iterate. -/
theorem phiS_uS_eq (X₀ : FEConfig) (φ : ℕ → HPlane → ℂ) (n : ℕ) :
    phiS X₀ (uS X₀ φ) n = φ (n + 1) := by
  funext z
  simp only [phiS, uS, add_sub_cancel]

/-! ### Calculus on the open slab -/

/-- The space-time Laplacian `lap ex` is `∂₀∂₀ + ∂₁∂₁`. -/
theorem lap_ex_eq_sderiv (hT : 0 < T) {c : HPlane → ℝ} (hc : Smooth T c) {z : HPlane}
    (hz : z ∈ slab T) :
    lap ex c z = sderiv 0 (sderiv 0 c) z + sderiv 1 (sderiv 1 c) z := by
  have h1 : ∀ l : Fin 2, fderiv ℝ (fun y => fderiv ℝ c y (ex l)) z (ex l) =
      sderiv l (sderiv l c) z := by
    intro l
    have h2 : (fun y => fderiv ℝ c y (ex l)) =ᶠ[𝓝 z] sderiv l c :=
      Filter.eventuallyEq_of_mem ((isOpen_slab_path T).mem_nhds hz) fun y hy =>
        (sderiv_eq hc l y hy).symm
    rw [h2.fderiv_eq, sderiv_eq (smooth_sderiv hT hc l) l z hz]
  unfold lap
  rw [Fin.sum_univ_two, h1, h1]

/-- The magnetic field of a path of potentials is `∂₀c₁ - ∂₁c₀`. -/
theorem magField_spConn_eq_sderiv {c : Pot} (hc : ∀ k, Smooth T (c k)) {z : HPlane}
    (hz : z ∈ slab T) : magField (spConn c) z = sderiv 0 (c 1) z - sderiv 1 (c 0) z := by
  rw [magField, curv_spConn_ex, sderiv_eq (hc 1) 0 z hz, sderiv_eq (hc 0) 1 z hz]

/-- Adding a smooth function of `x` alone does not change the time derivative. -/
theorem fderiv_space_add_es {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Plane → F}
    (hg : ContDiff ℝ ∞ g) {f : HPlane → F} (hf : Smooth T f) {z : HPlane} (hz : z ∈ slab T) :
    fderiv ℝ (fun w => g w.2 + f w) z es = tderiv T f z := by
  have d1 : DifferentiableAt ℝ f z :=
    ((hf.mono (slab_subset_closed T)).differentiableOn (by simp)).differentiableAt
      ((isOpen_slab_path T).mem_nhds hz)
  have hg' : DifferentiableAt ℝ g z.2 := hg.differentiable (by simp) _
  have d2 : HasFDerivAt (fun w : HPlane => g w.2)
      ((fderiv ℝ g z.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) z :=
    hg'.hasFDerivAt.comp z hasFDerivAt_snd
  rw [tderiv_eq hf z hz, fderiv_fun_add d2.differentiableAt d1, add_apply, d2.fderiv,
    ContinuousLinearMap.comp_apply]
  simp [es]

/-- The Laplacian of a background plus a perturbation. -/
theorem lap_ex_space_add (hT : 0 < T) {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) {f : HPlane → ℝ}
    (hf : Smooth T f) {z : HPlane} (hz : z ∈ slab T) :
    lap ex (fun w => g w.2 + f w) z =
      sderiv 0 (sderiv 0 f) z + sderiv 1 (sderiv 1 f) z + lap e g z.2 := by
  have sg : Smooth T fun w : HPlane => g w.2 := (hg.comp contDiff_snd).contDiffOn
  have hz' := slab_subset_closed T hz
  have h1 : ∀ l : Fin 2, sderiv l (sderiv l fun w => g w.2 + f w) z =
      sderiv l (sderiv l fun w : HPlane => g w.2) z + sderiv l (sderiv l f) z := by
    intro l
    rw [sderiv_congr (sderiv_add sg hf l) l hz']
    exact sderiv_add (smooth_sderiv hT sg l) (smooth_sderiv hT hf l) l hz'
  have h2 : lap e g z.2 = sderiv 0 (sderiv 0 fun w : HPlane => g w.2) z +
      sderiv 1 (sderiv 1 fun w : HPlane => g w.2) z := by
    simp only [lap, Fin.sum_univ_two]
    rfl
  have sum : Smooth T fun w => g w.2 + f w := sg.add hf
  rw [lap_ex_eq_sderiv hT sum hz, h1, h1, h2]
  ring

/-! ### Identities satisfied by the iterates -/

variable {X₀ : FEConfig} {v : Fin 2 → ℕ → HPlane → ℝ} {u : ℕ → HPlane → ℂ}

/-- With `A = Å + v` and `Φ = φ̊ + u`:
`D_j Φ = D_j φ̊ + ∂_j u - i A_j u - i v_j φ̊`. -/
private theorem dPhiS_eq (hX : IsBackground X₀) (hup : ∀ n, HinfPath T (u n)) (j : Fin 2) (n : ℕ) :
    EqOn (dPhiS X₀ v u j n) (fun z => covD (conn X₀.a) (e j) X₀.φ z.2 + sderiv j (u n) z -
      Complex.I * ((potS X₀ v j n z : ℂ) * u n z) - Complex.I * ((v j n z : ℂ) * X₀.φ z.2))
      (cslab T) := by
  intro z hz
  have h1 : sderiv j (phiS X₀ u n) z =
      sderiv j (fun w : HPlane => X₀.φ w.2) z + sderiv j (u n) z :=
    sderiv_add (hX.cbPath_φ (T := T)).1 (hup n).1 j hz
  have h2 : conn X₀.a z.2 (e j) = X₀.a j z.2 := by
    fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
  have h3 : covD (conn X₀.a) (e j) X₀.φ z.2 = sderiv j (fun w : HPlane => X₀.φ w.2) z -
      Complex.I * (X₀.a j z.2 : ℂ) * X₀.φ z.2 := by
    simp only [covD, h2]
    rfl
  change sderiv j (phiS X₀ u n) z - Complex.I * (potS X₀ v j n z : ℂ) * phiS X₀ u n z = _
  beta_reduce
  rw [h1, h3]
  simp only [phiS, potS]
  push_cast
  ring

/-- The expansion of `½(1 - |φ̊ + u|²)` around the background. -/
private theorem rhoS_eq (n : ℕ) (z : HPlane) :
    rhoS X₀ u n z = (1 - ‖X₀.φ z.2‖ ^ 2) / 2 - (conj (X₀.φ z.2) * u n z).re -
      (1 / 2 : ℝ) * (conj (u n z) * u n z).re := by
  simp only [rhoS, chargeField, phiS, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The background is in Coulomb gauge, so `div A = div v`. -/
private theorem sdiv_potS_eq (hX : IsBackground X₀) (hvp : ∀ k n, HinfPath T (v k n)) (n : ℕ) :
    EqOn (sdiv fun k => potS X₀ v k n) (divS v n) (cslab T) := by
  intro z hz
  have h1 : ∀ j, sderiv j (potS X₀ v j n) z =
      fderiv ℝ (X₀.a j) z.2 (e j) + sderiv j (v j n) z :=
    fun j => sderiv_add (hX.cbPath_a (T := T) j).1 (hvp j n).1 j hz
  have h2 := hX.bounded.2.2.2.1 z.2
  rw [Fin.sum_univ_two] at h2
  change ∑ j, sderiv j (potS X₀ v j n) z = _
  rw [Fin.sum_univ_two, h1, h1]
  simp only [divS]
  linear_combination h2

/-- The Laplacian of the background potential is in `H^∞`. -/
private theorem hinf_lap_background (hX : IsBackground X₀) (j : Fin 2) :
    Hinf fun x => lap e (X₀.a j) x := by
  have h2 : ∀ l : Fin 2, Hinf (iterD e [l, l] (X₀.a j)) := by
    intro l
    refine ⟨contDiff_iterD (hX.smooth_a j) [l, l], fun J => ?_⟩
    rw [iterD_iterD]
    have hfin := hX.bounded.2.1 (J ++ [l, l]).length (by simp) j
    have hlt : eLpNorm (iterD e (J ++ [l, l]) (X₀.a j)) 2 volume < ⊤ :=
      (le_gradNorm_of_length rfl 2 _).trans_lt hfin
    unfold MemLp
    rw [inhmgELpNorm_eq_eLpNorm one_le_two]
    exact hlt
  have e1 : (fun x => lap e (X₀.a j) x) =
      fun x => iterD e [0, 0] (X₀.a j) x + iterD e [1, 1] (X₀.a j) x := by
    funext x
    simp only [lap, Fin.sum_univ_two]
    rfl
  rw [e1]
  exact AffineBounds.hinf_add (h2 0) (h2 1)

/-! ### The equations of the iterates -/

variable {lam : ℝ} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {adf acf : ℕ → Pot}
  {φ : ℕ → HPlane → ℂ}

/-- The Gauss constraint of the iterates: `curl A_{n+1} = ½(1 - |Φ_n|²) - g`. -/
private theorem curl_potS_eq (hX : IsBackground X₀)
    (hstep : ∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1))
      (acf (n + 1)) (φ (n + 1))) (n : ℕ) {z : HPlane} (hz : z ∈ slab T) :
    sderiv 0 (potS X₀ (vS X₀ adf acf) 1 (n + 1)) z -
      sderiv 1 (potS X₀ (vS X₀ adf acf) 0 (n + 1)) z =
        rhoS X₀ (uS X₀ φ) n z - gaussI aI φI z.2 := by
  have sA : ∀ k, Smooth T (potS X₀ (vS X₀ adf acf) k (n + 1)) := fun k =>
    (hX.cbPath_a k).1.add ((hstep (n + 1)).path_hat.a k).1
  have h := iterate_curv (hstep (n + 1)) z hz
  have e1 : hat (adf (n + 2)) (acf (n + 2)) =
      fun k => potS X₀ (vS X₀ adf acf) k (n + 1) := by
    funext k
    rw [potS_vS_eq]
  rw [e1, magField_spConn_eq_sderiv sA hz] at h
  rw [h]
  simp only [rhoS, phiS_uS_eq]

/-- `∂_l (½(1 - |Φ_n|²) - g) = -Re(conj Φ_n D_l Φ_n) - ∂_l g`. -/
private theorem fderiv_rhoS_sub (hX : IsBackground X₀) (hup : ∀ n, HinfPath T (u n))
    {g : HPlane → ℝ} (gg : HinfPath T g) (n : ℕ) {z : HPlane} (hz : z ∈ slab T) (l : Fin 2) :
    fderiv ℝ (fun y => rhoS X₀ u n y - g y) z (ex l) =
      -(conj (phiS X₀ u n z) * dPhiS X₀ v u l n z).re - sderiv l g z := by
  have hslab : slab T ⊆ cslab T := slab_subset_closed T
  have hO := isOpen_slab_path T
  have hΦs : Smooth T (phiS X₀ u n) := (hX.cbPath_φ (T := T)).1.add (hup n).1
  have dΦ : DifferentiableAt ℝ (phiS X₀ u n) z :=
    (hΦs.mono hslab |>.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have dρ : DifferentiableAt ℝ (rhoS X₀ u n) z := by
    have h2 : DifferentiableAt ℝ (fun y => (1 - ‖phiS X₀ u n y‖ ^ 2) * 2⁻¹) z :=
      ((differentiableAt_const (1 : ℝ)).sub (dΦ.norm_sq ℝ)).mul_const _
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => div_eq_mul_inv _ _)
  have dg : DifferentiableAt ℝ g z :=
    ((gg.1.mono hslab).differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  rw [fderiv_fun_sub dρ dg, sub_apply, ← sderiv_eq gg.1 l z hz]
  congr 1
  have h1 := Contraction.fderiv_chargeField (a := fun k => potS X₀ v k n) dΦ l
  refine h1.trans ?_
  simp only [moment, dPhiS, covD_eq_covSD hΦs l hz]
  rfl

/-- The heat equation of the iterates, solved for `∂_t v_{n+1}`: the equation for the electric
field, together with `-Δa_j = -∂_j div a + ε_{jl} ∂_l curl a` and the Gauss constraint. -/
private theorem tderiv_vS_eq (hT : 0 < T) (hX : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI)
    (hstep : ∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1))
      (acf (n + 1)) (φ (n + 1))) (j : Fin 2) (n : ℕ) {z : HPlane} (hz : z ∈ slab T) :
    tderiv T (vS X₀ adf acf j (n + 1)) z =
      rhsA X₀ (vS X₀ adf acf) (uS X₀ φ) (fun w => gaussI aI φI w.2) j n z := by
  set v : Fin 2 → ℕ → HPlane → ℝ := vS X₀ adf acf with hvS
  set u : ℕ → HPlane → ℂ := uS X₀ φ with huS
  have hvp : ∀ k n, HinfPath T (v k n) := fun k n => (hstep n).path_hat.a k
  have hup : ∀ n, HinfPath T (u n) := fun n => (hstep n).path_hat.φ
  set g : HPlane → ℝ := fun w => gaussI aI φI w.2 with hg
  have gg : HinfPath T g := hinfPath_space (hI.hinf_gaussI hX)
  have hO := isOpen_slab_path T
  have hAs : ∀ k n, Smooth T (potS X₀ v k n) := fun k n => (hX.cbPath_a k).1.add (hvp k n).1
  have hΦs : Smooth T (phiS X₀ u n) := (hX.cbPath_φ (T := T)).1.add (hup n).1
  have e1 : hat (adf (n + 2)) (acf (n + 2)) = fun k => potS X₀ v k (n + 1) := by
    funext k
    rw [hvS, potS_vS_eq]
  have e2 : hat (adf (n + 1)) (acf (n + 1)) = fun k => potS X₀ v k n := by
    funext k
    rw [hvS, potS_vS_eq]
  -- the electric field of the step
  have hV : SolvesPrev T (hat (adf (n + 1)) (acf (n + 1))) (φ (n + 1)) :=
    ⟨_, fun w hw => (hstep n).iterate.schrodinger w hw⟩
  have hel := iterate_electric (hstep (n + 1)) hV z hz j
  rw [e1, e2, ← phiS_uS_eq X₀ φ n, ← huS] at hel
  -- the identity for the Laplacian
  set c : Pot := fun k => potS X₀ v k (n + 1) with hc
  have hcs : ∀ k, ContDiffOn ℝ ∞ (c k) (slab T) := fun k =>
    (hAs k (n + 1)).mono (slab_subset_closed T)
  have hlap := lap_eq_grad_div_add_rot_curl hO hcs hz j
  have hdiv : (fun y => fderiv ℝ (c 0) y (ex 0) + fderiv ℝ (c 1) y (ex 1)) =ᶠ[𝓝 z]
      sdiv c := by
    refine Filter.eventuallyEq_of_mem (hO.mem_nhds hz) fun y hy => ?_
    have hd : ∀ k, DifferentiableAt ℝ (c k) y := fun k =>
      ((hcs k).differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)
    rw [sdiv_eq_sum_fderiv hd, Fin.sum_univ_two]
  have hcurl : (fun y => fderiv ℝ (c 1) y (ex 0) - fderiv ℝ (c 0) y (ex 1)) =ᶠ[𝓝 z]
      fun y => rhoS X₀ u n y - g y := by
    refine Filter.eventuallyEq_of_mem (hO.mem_nhds hz) fun y hy => ?_
    have h := curl_potS_eq hX hstep n hy
    rw [← hvS, ← huS, sderiv_eq (hAs 1 (n + 1)) 0 y hy, sderiv_eq (hAs 0 (n + 1)) 1 y hy] at h
    exact h
  rw [hdiv.fderiv_eq, hcurl.fderiv_eq] at hlap
  have hcu : curv (dtConn c) es (ex j) z =
      fderiv ℝ (c j) z es - fderiv ℝ (sdiv c) z (ex j) := by
    rw [curv_apply]
    simp only [dtConn_ex, dtConn_es]
  have hcj : fderiv ℝ (c j) z es = tderiv T (v j (n + 1)) z :=
    fderiv_space_add_es (hX.smooth_a j) (hvp j (n + 1)).1 hz
  have hlapc : lap ex (c j) z = sderiv 0 (sderiv 0 (v j (n + 1))) z +
      sderiv 1 (sderiv 1 (v j (n + 1))) z + lap e (X₀.a j) z.2 :=
    lap_ex_space_add hT (hX.smooth_a j) (hvp j (n + 1)).1 hz
  have hj : fluxK (fun k => potS X₀ v k n) (phiS X₀ u n) j z =
      -(eps j 0 * (conj (phiS X₀ u n z) * dPhiS X₀ v u 0 n z).im +
        eps j 1 * (conj (phiS X₀ u n z) * dPhiS X₀ v u 1 n z).im) +
        (conj (phiS X₀ u n z) * dPhiS X₀ v u j n z).re := by
    have hc' : ∀ l, covD (spConn fun k => potS X₀ v k n) (ex l) (phiS X₀ u n) z =
        dPhiS X₀ v u l n z := fun l => covD_eq_covSD hΦs l hz
    simp only [fluxK, current, moment, hc', Fin.sum_univ_two]
  have hgj : fderiv ℝ (gaussI aI φI) z.2 (e j) = sderiv j g z := rfl
  rw [hcu, hj, hgj, hcj] at hel
  rw [Fin.sum_univ_two, fderiv_rhoS_sub (v := v) hX hup gg n hz,
    fderiv_rhoS_sub (v := v) hX hup gg n hz] at hlap
  simp only [rhsA, srcS]
  linear_combination hel + hlapc - hlap

/-- The Schrödinger equation of the iterates, solved for `∂_t u_{n+1}`. -/
private theorem tderiv_uS_eq (hT : 0 < T) (hX : IsBackground X₀)
    (hstep : ∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1))
      (acf (n + 1)) (φ (n + 1))) (n : ℕ) {z : HPlane} (hz : z ∈ slab T) :
    tderiv T (uS X₀ φ (n + 1)) z = rhsPhi X₀ lam (vS X₀ adf acf) (uS X₀ φ) n z := by
  set v : Fin 2 → ℕ → HPlane → ℝ := vS X₀ adf acf with hvS
  set u : ℕ → HPlane → ℂ := uS X₀ φ with huS
  have hvp : ∀ k n, HinfPath T (v k n) := fun k n => (hstep n).path_hat.a k
  have hup : ∀ n, HinfPath T (u n) := fun n => (hstep n).path_hat.φ
  have hO := isOpen_slab_path T
  have hAs : ∀ k n, Smooth T (potS X₀ v k n) := fun k n => (hX.cbPath_a k).1.add (hvp k n).1
  have hΦs : ∀ n, Smooth T (phiS X₀ u n) := fun n => (hX.cbPath_φ (T := T)).1.add (hup n).1
  have h := (hstep (n + 1)).iterate.schrodinger z hz
  have e1 : hat (adf (n + 2)) (acf (n + 2)) = fun k => potS X₀ v k (n + 1) := by
    funext k
    rw [hvS, potS_vS_eq]
  rw [e1, ← phiS_uS_eq X₀ φ (n + 1), ← phiS_uS_eq X₀ φ n, ← huS] at h
  set c : Pot := fun k => potS X₀ v k (n + 1) with hc
  have hcov : ∀ l : Fin 2,
      covD (spConn c) (ex l) (covD (spConn c) (ex l) (phiS X₀ u (n + 1))) z =
        sderiv l (dPhiS X₀ v u l (n + 1)) z -
          Complex.I * ((potS X₀ v l (n + 1) z : ℂ) * dPhiS X₀ v u l (n + 1) z) := by
    intro l
    have h1 : covD (spConn c) (ex l) (phiS X₀ u (n + 1)) =ᶠ[𝓝 z] dPhiS X₀ v u l (n + 1) :=
      Filter.eventuallyEq_of_mem (hO.mem_nhds hz) fun y hy =>
        covD_eq_covSD (hΦs (n + 1)) l hy
    have sD : Smooth T (dPhiS X₀ v u l (n + 1)) :=
      (smooth_sderiv hT (hΦs (n + 1)) l).sub ((contDiffOn_const (c := Complex.I).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hAs l (n + 1)))).mul (hΦs (n + 1)))
    rw [covD, spConn_ex, h1.fderiv_eq, h1.eq_of_nhds, sderiv_eq sD l z hz]
    simp only [hc]
    ring
  have hdt : fderiv ℝ (phiS X₀ u (n + 1)) z es = tderiv T (u (n + 1)) z :=
    fderiv_space_add_es hX.smooth_φ (hup (n + 1)).1 hz
  have hsd : sdiv c z = divS v (n + 1) z :=
    sdiv_potS_eq hX hvp (n + 1) (slab_subset_closed T hz)
  have hpot : higgsV lam (phiS X₀ u n) z = lam * rhoS X₀ u n z := by
    simp only [higgsV, rhoS, chargeField]
    ring
  simp only [schrOp, covLap, Fin.sum_univ_two, hcov, hdt, hsd, hpot] at h
  simp only [rhsPhi]
  push_cast at h ⊢
  linear_combination (-Complex.I) * h + tderiv T (u (n + 1)) z * Complex.I_mul_I

/-! ### Bounds of the quantities of the equations, at a given number of time derivatives -/

/-- `D_j Φ_n` is controlled to time order `m` if `v` and `u` are. -/
private theorem good_dPhiS (hT : 0 < T) (hX : IsBackground X₀) (hup : ∀ n, HinfPath T (u n))
    {m : ℕ} (hv : ∀ k, Good T m (v k)) (hu : Good T m u) (j : Fin 2) :
    Good T m (dPhiS X₀ v u j) := by
  have hA : Conv T m (potS X₀ v j) :=
    Conv.add hT (conv_const hT m (hX.cbPath_a j)) (hv j).conv
  set mR : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hmR
  set mI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I with hmI
  have t1 : Good T m fun (_ : ℕ) (z : HPlane) => covD (conn X₀.a) (e j) X₀.φ z.2 :=
    good_const hT m (hinfPath_space (hX.hinf_iterCovD (M := [j]) (by simp)))
  have t2 := Good.sderiv hT hu j
  have t3 := Good.clm hT (Good.bilin' hT mR hA hu) mI
  have t4 := Good.clm hT (Good.bilin hT mR (hv j) (conv_const hT m hX.cbPath_φ)) mI
  refine (Good.sub hT (Good.sub hT (Good.add hT t1 t2) t3) t4).congr fun n z hz => ?_
  rw [dPhiS_eq hX hup j n hz]
  simp only [hmR, hmI, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
    Complex.real_smul]

/-- `½(1 - |Φ_n|²)` is controlled to time order `m` if `u` is. -/
private theorem good_rhoS (hT : 0 < T) (hX : IsBackground X₀) {m : ℕ} (hu : Good T m u) :
    Good T m (rhoS X₀ u) := by
  have hρ0i : Hinf fun x => (1 - ‖X₀.φ x‖ ^ 2) / 2 :=
    ⟨(contDiff_const.sub (hX.smooth_φ.norm_sq ℝ)).div_const 2, hX.bounded.2.2.2.2.2.1⟩
  set mC : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hmC
  set cj : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hcj
  have t1 : Good T m fun (_ : ℕ) (z : HPlane) => (1 - ‖X₀.φ z.2‖ ^ 2) / 2 :=
    good_const hT m (hinfPath_space hρ0i)
  have t2 := Good.clm hT (Good.bilin' hT mC (Conv.clm hT (conv_const hT m hX.cbPath_φ) cj) hu)
    Complex.reCLM
  have t3 := Good.clm hT (Good.bilin hT mC (Good.clm hT hu cj) hu.conv)
    ((1 / 2 : ℝ) • Complex.reCLM)
  refine (Good.sub hT (Good.sub hT t1 t2) t3).congr fun n z _ => ?_
  rw [rhoS_eq n z]
  rfl

/-- The source term of the heat equation is controlled to time order `m`. -/
private theorem good_srcS (hT : 0 < T) (hX : IsBackground X₀) {g : HPlane → ℝ} (gg : HinfPath T g)
    {m : ℕ} (hu : Good T m u) (gDD : ∀ j, Good T m (dPhiS X₀ v u j)) (j : Fin 2) :
    Good T m (srcS X₀ v u g j) := by
  have hΦ : Conv T m (phiS X₀ u) := Conv.add hT (conv_const hT m hX.cbPath_φ) hu.conv
  have gP : ∀ j, Good T m fun n z => conj (phiS X₀ u n z) * dPhiS X₀ v u j n z := fun j =>
    (Good.bilin' hT (ContinuousLinearMap.mul ℝ ℂ)
      (Conv.clm hT hΦ Complex.conjCLE.toContinuousLinearMap) (gDD j)).congr fun _ _ _ => rfl
  have gg' : ∀ j, Good T m fun (_ : ℕ) => sderiv j g := fun j =>
    Good.sderiv hT (good_const hT m gg) j
  have gim : ∀ l (c : ℝ), Good T m fun n z =>
      c * (conj (phiS X₀ u n z) * dPhiS X₀ v u l n z).im := fun l c =>
    Good.clm hT (gP l) (c • Complex.imCLM)
  have gre : ∀ l, Good T m fun n z => (conj (phiS X₀ u n z) * dPhiS X₀ v u l n z).re := fun l =>
    Good.clm hT (gP l) Complex.reCLM
  have gsm : ∀ l (c : ℝ), Good T m fun n z =>
      c * ((conj (phiS X₀ u n z) * dPhiS X₀ v u l n z).re + sderiv l g z) := fun l c =>
    Good.clm hT (Good.add hT (gre l) (gg' l)) (c • ContinuousLinearMap.id ℝ ℝ)
  have h := Good.add hT (Good.add hT (Good.add hT
    (Good.clm hT (Good.add hT (gim 0 (eps j 0)) (gim 1 (eps j 1)))
      (-ContinuousLinearMap.id ℝ ℝ)) (gre j)) (gg' j))
    (Good.add hT (gsm 0 (eps 0 j)) (gsm 1 (eps 1 j)))
  exact h.congr fun _ _ _ => rfl

/-- The right side of the heat equation is controlled to time order `m`. -/
private theorem good_rhsA (hT : 0 < T) (hX : IsBackground X₀) {g : HPlane → ℝ} (gg : HinfPath T g)
    {m : ℕ} (hv : ∀ k, Good T m (v k)) (hu : Good T m u)
    (gDD : ∀ j, Good T m (dPhiS X₀ v u j)) (j : Fin 2) : Good T m (rhsA X₀ v u g j) := by
  have gv' : Good T m fun n => v j (n + 1) := good_shift (hv j)
  have t1 := Good.sderiv hT (Good.sderiv hT gv' 0) 0
  have t2 := Good.sderiv hT (Good.sderiv hT gv' 1) 1
  have t3 : Good T m fun (_ : ℕ) (z : HPlane) => lap e (X₀.a j) z.2 :=
    good_const hT m (hinfPath_space (hinf_lap_background hX j))
  exact (Good.add hT (Good.add hT (Good.add hT t1 t2) t3)
    (good_srcS hT hX gg hu gDD j)).congr fun _ _ _ => rfl

/-- The right side of the Schrödinger equation is controlled to time order `m`. -/
private theorem good_rhsPhi (hT : 0 < T) (hX : IsBackground X₀) (lam : ℝ) {m : ℕ}
    (hv : ∀ k, Good T m (v k)) (hu : Good T m u) (gDD : ∀ j, Good T m (dPhiS X₀ v u j)) :
    Good T m (rhsPhi X₀ lam v u) := by
  set mR : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hmR
  set mI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I with hmI
  have gv' : ∀ k, Good T m fun n => v k (n + 1) := fun k => good_shift (hv k)
  have gDD' : ∀ j, Good T m fun n => dPhiS X₀ v u j (n + 1) := fun j => good_shift (gDD j)
  have gΦ' : Conv T m fun n => phiS X₀ u (n + 1) :=
    Conv.add hT (conv_const hT m hX.cbPath_φ) (good_shift hu).conv
  have gA' : ∀ k, Conv T m fun n => potS X₀ v k (n + 1) := fun k =>
    Conv.add hT (conv_const hT m (hX.cbPath_a k)) (gv' k).conv
  have gL : ∀ l : Fin 2, Good T m fun n z => sderiv l (dPhiS X₀ v u l (n + 1)) z -
      Complex.I * ((potS X₀ v l (n + 1) z : ℂ) * dPhiS X₀ v u l (n + 1) z) := by
    intro l
    refine (Good.sub hT (Good.sderiv hT (gDD' l) l)
      (Good.clm hT (Good.bilin' hT mR (gA' l) (gDD' l)) mI)).congr fun n z _ => ?_
    simp only [hmR, hmI, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
      Complex.real_smul]
  have gdv : Good T m fun n => divS v (n + 1) :=
    Good.add hT (Good.sderiv hT (gv' 0) 0) (Good.sderiv hT (gv' 1) 1)
  have t1 := Good.bilin hT mR gdv gΦ'
  have t2 := Good.bilin hT mR
    (Good.clm hT (good_rhoS hT hX hu) (lam • ContinuousLinearMap.id ℝ ℝ)) gΦ'
  refine (Good.clm hT (Good.add hT (Good.add hT (gL 0) (gL 1)) (Good.add hT t1 t2)) mI).congr
    fun n z _ => ?_
  simp only [rhsPhi, hmR, hmI, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.mul_apply', Complex.real_smul, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]

/-- The equations of the iterates, and the convergence of all their derivatives. -/
theorem iterate_equations {lam : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX : IsBackground X₀)
    {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} (hI : IsAffineDatum X₀ aI φI)
    {adf acf : ℕ → Pot} {φ : ℕ → HPlane → ℂ}
    (hstep : ∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1))
      (acf (n + 1)) (φ (n + 1)))
    (gv0 : ∀ k, Good T 0 (vS X₀ adf acf k)) (gu0 : Good T 0 (uS X₀ φ)) :
    (∀ k m, Good T m (vS X₀ adf acf k)) ∧ (∀ m, Good T m (uS X₀ φ)) ∧
    (∀ j m, Good T m (dPhiS X₀ (vS X₀ adf acf) (uS X₀ φ) j)) ∧
    (∀ m, Good T m (rhoS X₀ (uS X₀ φ))) ∧
    (∀ n, EqOn (sdiv fun k => potS X₀ (vS X₀ adf acf) k n) (divS (vS X₀ adf acf) n)
      (cslab T)) ∧
    (∀ n, ∀ z ∈ slab T, sderiv 0 (potS X₀ (vS X₀ adf acf) 1 (n + 1)) z -
      sderiv 1 (potS X₀ (vS X₀ adf acf) 0 (n + 1)) z =
        rhoS X₀ (uS X₀ φ) n z - gaussI aI φI z.2) ∧
    (∀ j n, ∀ z ∈ slab T, tderiv T (vS X₀ adf acf j (n + 1)) z =
      rhsA X₀ (vS X₀ adf acf) (uS X₀ φ) (fun w => gaussI aI φI w.2) j n z) ∧
    ∀ n, ∀ z ∈ slab T, tderiv T (uS X₀ φ (n + 1)) z =
      rhsPhi X₀ lam (vS X₀ adf acf) (uS X₀ φ) n z := by
  have hvp : ∀ k n, HinfPath T (vS X₀ adf acf k n) := fun k n => (hstep n).path_hat.a k
  have hup : ∀ n, HinfPath T (uS X₀ φ n) := fun n => (hstep n).path_hat.φ
  have gg : HinfPath T fun w => gaussI aI φI w.2 := hinfPath_space (hI.hinf_gaussI hX)
  -- Step 1: the equations of the iterates, solved for the time derivatives
  have heatn := fun j n z (hz : z ∈ slab T) => tderiv_vS_eq hT hX hI hstep j n hz
  have schn := fun n z (hz : z ∈ slab T) => tderiv_uS_eq hT hX hstep n hz
  -- Step 2: all time derivatives, one order at a time
  have gall : ∀ m, (∀ k, Good T m (vS X₀ adf acf k)) ∧ Good T m (uS X₀ φ) := by
    intro m
    induction m with
    | zero => exact ⟨gv0, gu0⟩
    | succ m ih =>
      have gDD := good_dPhiS hT hX hup ih.1 ih.2
      have gRv := good_rhsA hT hX gg ih.1 ih.2 gDD
      have gRu := good_rhsPhi hT hX lam ih.1 ih.2 gDD
      refine ⟨fun k => good_unshift hT (hvp k) (Good.succ (good_shift (gv0 k)) ?_),
        good_unshift hT hup (Good.succ (good_shift gu0) ?_)⟩
      · refine (gRv k).congr fun n => ?_
        exact AffineBounds.eqOn_closed hT (smooth_tderiv hT (hvp k (n + 1)).1).continuousOn
          ((gRv k).smooth n).continuousOn (heatn k n)
      · refine gRu.congr fun n => ?_
        exact AffineBounds.eqOn_closed hT (smooth_tderiv hT (hup (n + 1)).1).continuousOn
          (gRu.smooth n).continuousOn (schn n)
  -- Step 3: conclusion
  exact ⟨fun k m => (gall m).1 k, fun m => (gall m).2,
    fun j m => good_dPhiS hT hX hup (gall m).1 (gall m).2 j,
    fun m => good_rhoS hT hX (gall m).2, sdiv_potS_eq hX hvp,
    fun n z hz => curl_potS_eq hX hstep n hz, heatn, schn⟩

end Magnetic.Iterates
