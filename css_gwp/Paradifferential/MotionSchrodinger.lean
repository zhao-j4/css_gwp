module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Magnetic.CovariantIdentities
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import css_gwp.Magnetic.ParabolicBochner

/-!
# Section 5: the equation for `s 𝐃_a 𝐃_b φ`

Proof of (5.1) (`eq:Ds-schrodinger`) in Proposition 5.3. No equation is assumed: with
`L = i𝐃_t + 𝐃^j𝐃_j`, `V = (lam/2)(1 - |φ|²)` and `CSS = Lφ + Vφ` one has
`L 𝐃_a 𝐃_b φ = 𝐃_a 𝐃_b CSS - 𝐃_a 𝐃_b (Vφ) + [L, 𝐃_a] 𝐃_b φ + 𝐃_a [L, 𝐃_b] φ`,
and the heat-time factor `s` commutes with `L`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → E →L[ℝ] ℝ} {Φ Ψ : E → ℂ} {x : E} {Ω : Set E}

/-- `𝐃_a 𝐃_b (Vφ)` for `V = (lam/2)(1 - |φ|²)`. -/
private theorem covD_covD_potential (lam : ℝ) (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hx : x ∈ Ω) (a b : E) :
    covD A a (covD A b (fun y => ((lam / 2 * (1 - ‖Φ y‖ ^ 2) : ℝ) : ℂ) * Φ y)) x =
      (lam / 2 : ℝ) * (1 - ‖Φ x‖ ^ 2 : ℝ) * covD A a (covD A b Φ) x -
        (lam * (conj (Φ x) * covD A a (covD A b Φ) x).re : ℝ) * Φ x -
        (lam * (conj (covD A a Φ x) * covD A b Φ x).re : ℝ) * Φ x -
        (lam * (conj (Φ x) * covD A a Φ x).re : ℝ) * covD A b Φ x -
        (lam * (conj (Φ x) * covD A b Φ x).re : ℝ) * covD A a Φ x := by
  have dΦ : ∀ y ∈ Ω, DifferentiableAt ℝ Φ y := fun y hy =>
    (hΦ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have sD : ContDiffOn ℝ ∞ (covD A b Φ) Ω := contDiffOn_covD hΩ hA hΦ b
  have dD : ∀ y ∈ Ω, DifferentiableAt ℝ (covD A b Φ) y := fun y hy =>
    (sD.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  set V : E → ℝ := fun y => lam / 2 * (1 - (conj (Φ y) * Φ y).re) with hV
  set g : E → ℝ := fun y => (conj (Φ y) * covD A b Φ y).re with hg
  have hVn : ∀ y, lam / 2 * (1 - ‖Φ y‖ ^ 2) = V y := fun y => by
    simp only [hV, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq : ∀ y ∈ Ω, DifferentiableAt ℝ (fun w => (conj (Φ w) * Φ w).re) y := fun y hy =>
    Complex.reCLM.differentiableAt.comp y
      ((Complex.conjCLE.differentiableAt.comp y (dΦ y hy)).mul (dΦ y hy))
  have dV : ∀ y ∈ Ω, DifferentiableAt ℝ V y := fun y hy =>
    ((differentiableAt_const (1 : ℝ)).sub (hsq y hy)).const_mul (lam / 2)
  have dg : DifferentiableAt ℝ g x :=
    Complex.reCLM.differentiableAt.comp x
      ((Complex.conjCLE.differentiableAt.comp x (dΦ x hx)).mul (dD x hx))
  have DV : ∀ y ∈ Ω, ∀ v, fderiv ℝ V y v = -lam * (conj (Φ y) * covD A v Φ y).re := by
    intro y hy v
    rw [hV, fderiv_const_mul ((differentiableAt_const (1 : ℝ)).fun_sub (hsq y hy)),
      fderiv_const_sub, smul_apply, neg_apply, smul_eq_mul,
      fderiv_re_conj_mul (A := A) (dΦ y hy) (dΦ y hy)]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : covD A b (fun y => ((lam / 2 * (1 - ‖Φ y‖ ^ 2) : ℝ) : ℂ) * Φ y) =ᶠ[𝓝 x]
      fun y => ((-lam * g y : ℝ) : ℂ) * Φ y + (V y : ℂ) * covD A b Φ y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simp only [hVn]
    rw [covD_ofReal_mul (dV y hy) (dΦ y hy), DV y hy]
  have dlg : DifferentiableAt ℝ (fun y => -lam * g y) x := dg.const_mul _
  rw [covD_congr_of_eventuallyEq h1,
    covD_add ((differentiableAt_ofReal dlg).fun_mul (dΦ x hx))
      ((differentiableAt_ofReal (dV x hx)).fun_mul (dD x hx)),
    covD_ofReal_mul dlg (dΦ x hx), covD_ofReal_mul (dV x hx) (dD x hx), DV x hx,
    fderiv_const_mul dg, smul_apply, smul_eq_mul, hg,
    fderiv_re_conj_mul (A := A) (dΦ x hx) (dD x hx), ← hVn x]
  simp only [Complex.add_re]
  push_cast
  ring

/-- The commutator of `𝐃_v` with `L = i𝐃_τ + 𝐃^j𝐃_j`:
`[L, 𝐃_v] Ψ = F_{τv} Ψ + 2i F_{vj} 𝐃_j Ψ + i (∂_j F_{vj}) Ψ`. -/
private theorem schrOp_commutator (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hΨ : ContDiffOn ℝ ∞ Ψ Ω) (hx : x ∈ Ω) (τ : E) (d : Fin 2 → E) (v : E) :
    Complex.I * covD A τ (covD A v Ψ) x + covLap A d (covD A v Ψ) x =
      covD A v (fun y => Complex.I * covD A τ Ψ y + covLap A d Ψ y) x +
        ((curv A τ v x : ℂ) * Ψ x +
          2 * Complex.I * ∑ j, (curv A v (d j) x : ℂ) * covD A (d j) Ψ x +
          Complex.I * ((∑ j, fderiv ℝ (curv A v (d j)) x (d j) : ℝ) : ℂ) * Ψ x) := by
  have hAx : ContDiffAt ℝ ∞ A x := hA.contDiffAt (hΩ.mem_nhds hx)
  have hΨx : ContDiffAt ℝ ∞ Ψ x := hΨ.contDiffAt (hΩ.mem_nhds hx)
  have dτ : DifferentiableAt ℝ (covD A τ Ψ) x :=
    ((contDiffOn_covD hΩ hA hΨ τ).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have dL : DifferentiableAt ℝ (covLap A d Ψ) x :=
    ((contDiffOn_covLap hΩ hA hΨ d).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have c1 := covD_commutator (hAx.differentiableAt (by simp))
    (hΨx.of_le (WithTop.coe_le_coe.2 le_top)) τ v
  have c2 := covLap_commutator (hAx.of_le (WithTop.coe_le_coe.2 le_top))
    (hΨx.of_le (WithTop.coe_le_coe.2 le_top)) d v
  rw [covD_add (dτ.const_mul _) dL, covD_const_mul _ dτ]
  linear_combination Complex.I * c1 - c2 -
    (curv A τ v x : ℂ) * Ψ x * Complex.I_mul_I

/-- `𝐃_a` of the commutator term `[L, 𝐃_b] Φ` of `schrOp_commutator`. -/
private theorem covD_commutatorTerm (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hx : x ∈ Ω) (τ : E) (d : Fin 2 → E) (a b : E) :
    covD A a (fun y => (curv A τ b y : ℂ) * Φ y +
          2 * Complex.I * ∑ j, (curv A b (d j) y : ℂ) * covD A (d j) Φ y +
          Complex.I * ((∑ j, fderiv ℝ (curv A b (d j)) y (d j) : ℝ) : ℂ) * Φ y) x =
      (fderiv ℝ (curv A τ b) x a : ℂ) * Φ x + (curv A τ b x : ℂ) * covD A a Φ x +
        2 * Complex.I * ∑ j, ((fderiv ℝ (curv A b (d j)) x a : ℂ) * covD A (d j) Φ x +
          (curv A b (d j) x : ℂ) * covD A a (covD A (d j) Φ) x) +
        Complex.I * (∑ j, (fderiv ℝ (fun w => fderiv ℝ (curv A b (d j)) w (d j)) x a : ℂ)) * Φ x +
        Complex.I * ((∑ j, fderiv ℝ (curv A b (d j)) x (d j) : ℝ) : ℂ) * covD A a Φ x := by
  have diff : ∀ {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffOn ℝ ∞ f Ω → DifferentiableAt ℝ f x := fun h =>
    (h.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have dΦ : DifferentiableAt ℝ Φ x := diff hΦ
  have dD : ∀ v, DifferentiableAt ℝ (covD A v Φ) x := fun v => diff (contDiffOn_covD hΩ hA hΦ v)
  have dF : ∀ v w, DifferentiableAt ℝ (curv A v w) x := fun v w =>
    diff (contDiffOn_curv hΩ hA v w)
  have ddF : ∀ j, DifferentiableAt ℝ (fun w => fderiv ℝ (curv A b (d j)) w (d j)) x := fun j =>
    diff (contDiffOn_fderiv_apply hΩ (contDiffOn_curv hΩ hA b (d j)) (d j))
  set G : E → ℝ := fun y => ∑ j, fderiv ℝ (curv A b (d j)) y (d j) with hG
  have dG : DifferentiableAt ℝ G x := DifferentiableAt.fun_sum fun j _ => ddF j
  have DG : fderiv ℝ G x a =
      ∑ j, fderiv ℝ (fun w => fderiv ℝ (curv A b (d j)) w (d j)) x a := by
    rw [hG, fderiv_fun_sum fun j _ => ddF j, sum_apply]
  have h1 : DifferentiableAt ℝ (fun y => (curv A τ b y : ℂ) * Φ y) x :=
    (differentiableAt_ofReal (dF τ b)).fun_mul dΦ
  have h2 : ∀ j, DifferentiableAt ℝ (fun y => (curv A b (d j) y : ℂ) * covD A (d j) Φ y) x :=
    fun j => (differentiableAt_ofReal (dF b (d j))).fun_mul (dD (d j))
  have h2s : DifferentiableAt ℝ
      (fun y => ∑ j, (curv A b (d j) y : ℂ) * covD A (d j) Φ y) x :=
    DifferentiableAt.fun_sum fun j _ => h2 j
  have h3 : DifferentiableAt ℝ (fun y => (G y : ℂ) * Φ y) x :=
    (differentiableAt_ofReal dG).fun_mul dΦ
  have e : (fun y => (curv A τ b y : ℂ) * Φ y +
        2 * Complex.I * ∑ j, (curv A b (d j) y : ℂ) * covD A (d j) Φ y +
        Complex.I * (G y : ℂ) * Φ y) =
      fun y => (curv A τ b y : ℂ) * Φ y +
        2 * Complex.I * (∑ j, (curv A b (d j) y : ℂ) * covD A (d j) Φ y) +
        Complex.I * ((G y : ℂ) * Φ y) := by
    funext y; ring
  have hsum : covD A a (fun y => ∑ j, (curv A b (d j) y : ℂ) * covD A (d j) Φ y) x =
      ∑ j, ((fderiv ℝ (curv A b (d j)) x a : ℂ) * covD A (d j) Φ x +
        (curv A b (d j) x : ℂ) * covD A a (covD A (d j) Φ) x) := by
    rw [covD_sum _ (fun j _ => h2 j)]
    exact Finset.sum_congr rfl fun j _ => covD_ofReal_mul (dF b (d j)) (dD (d j)) a
  change covD A a (fun y => (curv A τ b y : ℂ) * Φ y +
      2 * Complex.I * ∑ j, (curv A b (d j) y : ℂ) * covD A (d j) Φ y +
      Complex.I * (G y : ℂ) * Φ y) x = _
  rw [e, covD_add (h1.fun_add (h2s.const_mul _)) (h3.const_mul _), covD_add h1 (h2s.const_mul _),
    covD_const_mul _ h2s, covD_const_mul _ h3, covD_ofReal_mul (dF τ b) dΦ,
    covD_ofReal_mul dG dΦ, hsum, DG]
  simp only [hG, Complex.ofReal_sum]
  ring

end Pieces

section Motion

variable {lam : ℝ} {A : DConn} {φ : DSpace → ℂ} {Ω : Set DSpace}

/-- The heat-time factor `s` commutes with `𝐃_v` for directions `v` tangent to the heat slices. -/
private theorem covD_heatTime_mul {H : DSpace → ℂ} {z : DSpace} (hH : DifferentiableAt ℝ H z)
    {v : DSpace} (hv : v.1 = 0) :
    covD A v (fun w => (w.1 : ℂ) * H w) z = (z.1 : ℂ) * covD A v H z := by
  have hf : DifferentiableAt ℝ (fun w : DSpace => w.1) z := differentiableAt_fst
  rw [covD_ofReal_mul hf hH, fderiv_fst, ContinuousLinearMap.coe_fst', hv]
  simp

/-- The heat-time factor `s` commutes with `i𝐃_t + 𝐃^j𝐃_j`. -/
private theorem schrOp_heatTime_mul (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {H : DSpace → ℂ}
    (hH : ContDiffOn ℝ ∞ H Ω) {z : DSpace} (hz : z ∈ Ω) :
    Complex.I * covD A dt (fun w => (w.1 : ℂ) * H w) z +
        covLap A dx (fun w => (w.1 : ℂ) * H w) z =
      (z.1 : ℂ) * (Complex.I * covD A dt H z + covLap A dx H z) := by
  have diff : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f Ω → ∀ y ∈ Ω, DifferentiableAt ℝ f y :=
    fun h y hy => (h.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have h2 : ∀ j, covD A (dx j) (covD A (dx j) (fun w => (w.1 : ℂ) * H w)) z =
      (z.1 : ℂ) * covD A (dx j) (covD A (dx j) H) z := by
    intro j
    have e : covD A (dx j) (fun w => (w.1 : ℂ) * H w) =ᶠ[𝓝 z]
        fun w => (w.1 : ℂ) * covD A (dx j) H w := by
      filter_upwards [hΩ.mem_nhds hz] with y hy
      exact covD_heatTime_mul (diff hH y hy) rfl
    rw [covD_congr_of_eventuallyEq e,
      covD_heatTime_mul (diff (contDiffOn_covD hΩ hA hH (dx j)) z hz) rfl]
  rw [covD_heatTime_mul (diff hH z hz) rfl]
  simp only [covLap, h2, ← Finset.mul_sum]
  ring

/-- **Proposition 5.3, (5.1)** (`eq:Ds-schrodinger`): the equation for `s 𝐃_a 𝐃_b φ`. It holds for
every smooth configuration. -/
theorem hessian_schrodinger (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (a b : Fin 2) : ∀ z ∈ Ω,
    Complex.I * covD A dt (fun w => (w.1 : ℂ) * covD A (dx a) (covD A (dx b) φ) w) z +
        covLap A dx (fun w => (w.1 : ℂ) * covD A (dx a) (covD A (dx b) φ) w) z =
      (z.1 : ℂ) * (-(lam / 2 : ℝ) * (1 - ‖φ z‖ ^ 2 : ℝ) * covD A (dx a) (covD A (dx b) φ) z +
        (lam * (conj (φ z) * covD A (dx a) (covD A (dx b) φ) z).re : ℝ) * φ z +
        (lam * (conj (covD A (dx a) φ z) * covD A (dx b) φ z).re : ℝ) * φ z +
        (lam * (conj (φ z) * covD A (dx a) φ z).re : ℝ) * covD A (dx b) φ z +
        (lam * (conj (φ z) * covD A (dx b) φ z).re : ℝ) * covD A (dx a) φ z +
        (fderiv ℝ (curv A dt (dx b)) z (dx a) : ℂ) * φ z +
        (curv A dt (dx a) z : ℂ) * covD A (dx b) φ z +
        (curv A dt (dx b) z : ℂ) * covD A (dx a) φ z +
        Complex.I * (∑ j,
          (fderiv ℝ (fun w => fderiv ℝ (curv A (dx b) (dx j)) w (dx j)) z (dx a) : ℂ))
          * φ z +
        Complex.I * ∑ j, ((fderiv ℝ (curv A (dx a) (dx j)) z (dx j) : ℂ) * covD A (dx b) φ z +
          (fderiv ℝ (curv A (dx b) (dx j)) z (dx j) : ℂ) * covD A (dx a) φ z +
          2 * (fderiv ℝ (curv A (dx b) (dx j)) z (dx a) : ℂ) * covD A (dx j) φ z) +
        2 * Complex.I * ∑ j, ((curv A (dx a) (dx j) z : ℂ) * covD A (dx j) (covD A (dx b) φ) z +
          (curv A (dx b) (dx j) z : ℂ) * covD A (dx a) (covD A (dx j) φ) z) +
        covD A (dx a) (covD A (dx b) (schrTension lam A dt dx φ)) z) := by
  intro z hz
  have sb : ContDiffOn ℝ ∞ (covD A (dx b) φ) Ω := contDiffOn_covD hΩ hA hφ _
  have sH : ContDiffOn ℝ ∞ (covD A (dx a) (covD A (dx b) φ)) Ω := contDiffOn_covD hΩ hA sb _
  rw [schrOp_heatTime_mul hΩ hA sH hz]
  congr 1
  -- the potential term and `Lφ = CSS - Vφ`
  set W : DSpace → ℂ := fun y => ((lam / 2 * (1 - ‖φ y‖ ^ 2) : ℝ) : ℂ) * φ y with hW
  set L : DSpace → ℂ := fun y => Complex.I * covD A dt φ y + covLap A dx φ y with hL
  have sL : ContDiffOn ℝ ∞ L Ω :=
    (contDiffOn_const.mul (contDiffOn_covD hΩ hA hφ dt)).add (contDiffOn_covLap hΩ hA hφ dx)
  have sW : ContDiffOn ℝ ∞ W Ω := by
    refine ContDiffOn.mul ?_ hφ
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_const.sub (hφ.norm_sq ℝ)))
  have hCSS : EqOn L (fun y => schrTension lam A dt dx φ y - W y) Ω := fun y _ => by
    simp only [schrTension, hL, hW]
    ring
  have sS : ContDiffOn ℝ ∞ (schrTension lam A dt dx φ) Ω := by
    refine (sL.add sW).congr fun y _ => ?_
    simp only [schrTension, hL, hW]
  have diff : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f Ω → ∀ y ∈ Ω, DifferentiableAt ℝ f y :=
    fun h y hy => (h.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hDL : covD A (dx a) (covD A (dx b) L) z =
      covD A (dx a) (covD A (dx b) (schrTension lam A dt dx φ)) z -
        covD A (dx a) (covD A (dx b) W) z := by
    have e : EqOn (covD A (dx b) L)
        (fun y => covD A (dx b) (schrTension lam A dt dx φ) y - covD A (dx b) W y) Ω := by
      intro y hy
      rw [covD_congr hΩ hCSS (dx b) hy, covD_sub (diff sS y hy) (diff sW y hy)]
    rw [covD_congr hΩ e (dx a) hz, covD_sub (diff (contDiffOn_covD hΩ hA sS _) z hz)
      (diff (contDiffOn_covD hΩ hA sW _) z hz)]
  -- the two commutators
  set C : DSpace → ℂ := fun y => (curv A dt (dx b) y : ℂ) * φ y +
    2 * Complex.I * ∑ j, (curv A (dx b) (dx j) y : ℂ) * covD A (dx j) φ y +
    Complex.I * ((∑ j, fderiv ℝ (curv A (dx b) (dx j)) y (dx j) : ℝ) : ℂ) * φ y with hC
  have eb : EqOn (fun y => Complex.I * covD A dt (covD A (dx b) φ) y +
      covLap A dx (covD A (dx b) φ) y) (fun y => covD A (dx b) L y + C y) Ω := fun y hy =>
    schrOp_commutator hΩ hA hφ hy dt dx (dx b)
  have sbL : ContDiffOn ℝ ∞ (covD A (dx b) L) Ω := contDiffOn_covD hΩ hA sL _
  have sC : ContDiffOn ℝ ∞ C Ω := by
    have s : ContDiffOn ℝ ∞ (fun y => Complex.I * covD A dt (covD A (dx b) φ) y +
        covLap A dx (covD A (dx b) φ) y) Ω :=
      (contDiffOn_const.mul (contDiffOn_covD hΩ hA sb dt)).add (contDiffOn_covLap hΩ hA sb dx)
    refine (s.sub sbL).congr fun y hy => ?_
    have := eb hy
    simp only at this ⊢
    rw [this]
    ring
  rw [schrOp_commutator hΩ hA sb hz dt dx (dx a), covD_congr hΩ eb (dx a) hz,
    covD_add (diff sbL z hz) (diff sC z hz), hDL, hC,
    covD_commutatorTerm hΩ hA hφ hz dt dx (dx a) (dx b), hW,
    covD_covD_potential lam hΩ hA hφ hz (dx a) (dx b)]
  simp only [Fin.sum_univ_two, Complex.ofReal_add]
  ring

end Motion

end Magnetic
