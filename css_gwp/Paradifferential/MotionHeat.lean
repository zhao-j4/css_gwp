module

public import css_gwp.Paradifferential.Defs
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.CovariantIdentities
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equations of motion: the heat equations (Proposition 5.3, (5.2)-(5.4))

For a smooth solution of the dynamic covariant heat equation (dP): the curvatures `F_{μν}`,
`μ, ν ∈ {t, 1, 2}`, solve the heat equation, and the Ampère and Schrödinger tension fields solve
heat equations with quadratic right-hand sides.

The computations are done on a general normed space, with a heat-time direction `s` and two spatial
directions `d j`.

## Main statements

* `curv_heat`
* `ampTension_heat`
* `schrTension_heat`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E → E →L[ℝ] ℝ} {Ω : Set E} {s : E} {d : Fin 2 → E} {z : E}

private lemma diffAt_of (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) (hz : z ∈ Ω) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)

/-! ### The heat operator -/

/-- `∂_s f - ∂^ℓ∂_ℓ f`. -/
private noncomputable def heatOp (s : E) (d : Fin 2 → E) (f : E → F) (z : E) : F :=
  fderiv ℝ f z s - lap d f z

private lemma heatOp_add (hΩ : IsOpen Ω) {f g : E → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (hz : z ∈ Ω) :
    heatOp s d (fun y => f y + g y) z = heatOp s d f z + heatOp s d g z := by
  have h1 : ∀ v, ∀ y ∈ Ω, fderiv ℝ (fun y => f y + g y) y v =
      fderiv ℝ f y v + fderiv ℝ g y v := fun v y hy => by
    rw [fderiv_fun_add (diffAt_of hΩ hf hy) (diffAt_of hΩ hg hy), add_apply]
  have h2 : ∀ v, fderiv ℝ (fun y => fderiv ℝ (fun y => f y + g y) y v) z v =
      fderiv ℝ (fun y => fderiv ℝ f y v) z v + fderiv ℝ (fun y => fderiv ℝ g y v) z v := by
    intro v
    have he : (fun y => fderiv ℝ (fun y => f y + g y) y v) =ᶠ[𝓝 z]
        fun y => fderiv ℝ f y v + fderiv ℝ g y v := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using h1 v y hy
    rw [he.fderiv_eq, fderiv_fun_add (diffAt_of hΩ (contDiffOn_fderiv_apply hΩ hf v) hz)
      (diffAt_of hΩ (contDiffOn_fderiv_apply hΩ hg v) hz), add_apply]
  simp only [heatOp, lap, h1 s z hz, h2, Finset.sum_add_distrib]
  abel

private lemma heatOp_clm (hΩ : IsOpen Ω) (L : F →L[ℝ] G) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (hz : z ∈ Ω) : heatOp s d (fun y => L (f y)) z = L (heatOp s d f z) := by
  have h1 : ∀ {g : E → F}, ContDiffOn ℝ ∞ g Ω → ∀ v, ∀ y ∈ Ω,
      fderiv ℝ (fun y => L (g y)) y v = L (fderiv ℝ g y v) := by
    intro g hg v y hy
    have : HasFDerivAt (fun y => L (g y)) (L.comp (fderiv ℝ g y)) y :=
      L.hasFDerivAt.comp y (diffAt_of hΩ hg hy).hasFDerivAt
    rw [this.fderiv]
    rfl
  have h2 : ∀ v, fderiv ℝ (fun y => fderiv ℝ (fun y => L (f y)) y v) z v =
      L (fderiv ℝ (fun y => fderiv ℝ f y v) z v) := by
    intro v
    have he : (fun y => fderiv ℝ (fun y => L (f y)) y v) =ᶠ[𝓝 z]
        fun y => L (fderiv ℝ f y v) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using h1 hf v y hy
    rw [he.fderiv_eq]
    exact h1 (contDiffOn_fderiv_apply hΩ hf v) v z hz
  simp only [heatOp, lap, h1 hf s z hz, h2, map_sub, map_sum]

/-- The heat operator commutes with directional derivatives. -/
private lemma heatOp_fderiv (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) (hz : z ∈ Ω)
    (v : E) :
    heatOp s d (fun y => fderiv ℝ f y v) z = fderiv ℝ (heatOp s d f) z v := by
  have comm : ∀ {g : E → F}, ContDiffOn ℝ ∞ g Ω → ∀ p q, ∀ y ∈ Ω,
      fderiv ℝ (fun y => fderiv ℝ g y p) y q = fderiv ℝ (fun y => fderiv ℝ g y q) y p :=
    fun hg p q y hy =>
      fderiv_apply_comm ((hg.contDiffAt (hΩ.mem_nhds hy)).of_le (by
        exact WithTop.coe_le_coe.2 le_top)) q p
  have hdf := fun p => contDiffOn_fderiv_apply hΩ hf p
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ (fun y => fderiv ℝ f y v) y (d j)) z (d j) =
      fderiv ℝ (fun y => fderiv ℝ (fun y => fderiv ℝ f y (d j)) y (d j)) z v := by
    intro j
    have he : (fun y => fderiv ℝ (fun y => fderiv ℝ f y v) y (d j)) =ᶠ[𝓝 z]
        fun y => fderiv ℝ (fun y => fderiv ℝ f y (d j)) y v := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using comm hf v (d j) y hy
    rw [he.fderiv_eq]
    exact comm (hdf (d j)) v (d j) z hz
  have hdd := fun j => diffAt_of hΩ (contDiffOn_fderiv_apply hΩ (hdf (d j)) (d j)) hz
  have hsum : DifferentiableAt ℝ (lap d f) z := DifferentiableAt.fun_sum fun j _ => hdd j
  have hr : fderiv ℝ (heatOp s d f) z v =
      fderiv ℝ (fun y => fderiv ℝ f y s) z v - fderiv ℝ (lap d f) z v := by
    change fderiv ℝ (fun y => fderiv ℝ f y s - lap d f y) z v = _
    rw [fderiv_fun_sub (diffAt_of hΩ (hdf s) hz) hsum, sub_apply]
  have hl : fderiv ℝ (lap d f) z v =
      ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun y => fderiv ℝ f y (d j)) y (d j)) z v := by
    change fderiv ℝ (fun y => ∑ j, fderiv ℝ (fun y => fderiv ℝ f y (d j)) y (d j)) z v = _
    rw [fderiv_fun_sum fun j _ => hdd j, sum_apply]
  rw [hr, hl]
  change fderiv ℝ (fun y => fderiv ℝ f y v) z s -
    ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun y => fderiv ℝ f y v) y (d j)) z (d j) = _
  rw [comm hf v s z hz]
  simp only [h2]

/-! ### The curvature -/

/-- If `F_{sμ} = ∂^ℓF_{ℓμ}` on `Ω` for `μ = m, n`, then `(∂_s - Δ) F_{mn} = 0`. -/
private lemma heatOp_curv (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {m n : E}
    (hm : ∀ y ∈ Ω, curv A s m y = ∑ l, fderiv ℝ (curv A (d l) m) y (d l))
    (hn : ∀ y ∈ Ω, curv A s n y = ∑ l, fderiv ℝ (curv A (d l) n) y (d l))
    (hz : z ∈ Ω) : heatOp s d (curv A m n) z = 0 := by
  have hF := fun v w => contDiffOn_curv hΩ hA v w
  have hdF := fun v w p => contDiffOn_fderiv_apply hΩ (hF v w) p
  have hA2 : ∀ y ∈ Ω, ContDiffAt ℝ 2 A y := fun y hy =>
    (hA.contDiffAt (hΩ.mem_nhds hy)).of_le (by exact WithTop.coe_le_coe.2 le_top)
  -- `∂_p F_{sq} = ∂^ℓ ∂_p F_{ℓq}`
  have key : ∀ p q : E, (∀ y ∈ Ω, curv A s q y = ∑ l, fderiv ℝ (curv A (d l) q) y (d l)) →
      fderiv ℝ (curv A s q) z p =
        ∑ l, fderiv ℝ (fun y => fderiv ℝ (curv A (d l) q) y p) z (d l) := by
    intro p q hq
    have he : curv A s q =ᶠ[𝓝 z] fun y => ∑ l, fderiv ℝ (curv A (d l) q) y (d l) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using hq y hy
    rw [he.fderiv_eq, fderiv_fun_sum fun l _ => diffAt_of hΩ (hdF (d l) q (d l)) hz,
      sum_apply]
    exact Finset.sum_congr rfl fun l _ =>
      fderiv_apply_comm ((((hF (d l) q).contDiffAt (hΩ.mem_nhds hz))).of_le
        (by exact WithTop.coe_le_coe.2 le_top)) p (d l)
  have b2 : ∀ l, fderiv ℝ (fun y => fderiv ℝ (curv A m n) y (d l)) z (d l) =
      fderiv ℝ (fun y => fderiv ℝ (curv A (d l) n) y m) z (d l) -
        fderiv ℝ (fun y => fderiv ℝ (curv A (d l) m) y n) z (d l) := by
    intro l
    have he : (fun y => fderiv ℝ (curv A m n) y (d l)) =ᶠ[𝓝 z]
        fun y => fderiv ℝ (curv A (d l) n) y m - fderiv ℝ (curv A (d l) m) y n := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using bianchi (hA2 y hy) (d l) m n
    rw [he.fderiv_eq, fderiv_fun_sub (diffAt_of hΩ (hdF _ _ _) hz)
      (diffAt_of hΩ (hdF _ _ _) hz), sub_apply]
  rw [heatOp, lap, bianchi (hA2 z hz) s m n, key m n hn, key n m hm]
  simp only [b2, Finset.sum_sub_distrib, sub_self]

/-! ### Products and covariant derivatives -/

/-- `(∂_s - Δ)(ū v)` in terms of covariant derivatives. -/
private lemma heatOp_conj_mul (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {u v : E → ℂ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω) (hz : z ∈ Ω) :
    heatOp s d (fun y => conj (u y) * v y) z =
      conj (covD A s u z - covLap A d u z) * v z +
        conj (u z) * (covD A s v z - covLap A d v z) -
        2 * ∑ l, conj (covD A (d l) u z) * covD A (d l) v z := by
  have hconj : ∀ {f : E → ℂ}, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ (fun y => conj (f y)) Ω :=
    fun hf => Complex.conjCLE.contDiff.comp_contDiffOn hf
  have hD := fun {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) w => contDiffOn_covD hΩ hA hf w
  have h1 : ∀ w, ∀ y ∈ Ω, fderiv ℝ (fun y => conj (u y) * v y) y w =
      conj (covD A w u y) * v y + conj (u y) * covD A w v y := fun w y hy =>
    covD_product_rule (diffAt_of hΩ hu hy) (diffAt_of hΩ hv hy) w
  have h2 : ∀ w, fderiv ℝ (fun y => fderiv ℝ (fun y => conj (u y) * v y) y w) z w =
      conj (covD A w (covD A w u) z) * v z + 2 * (conj (covD A w u z) * covD A w v z) +
        conj (u z) * covD A w (covD A w v) z := by
    intro w
    have he : (fun y => fderiv ℝ (fun y => conj (u y) * v y) y w) =ᶠ[𝓝 z]
        fun y => conj (covD A w u y) * v y + conj (u y) * covD A w v y := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using h1 w y hy
    rw [he.fderiv_eq, fderiv_fun_add
        (diffAt_of hΩ ((hconj (hD hu w)).mul hv) hz)
        (diffAt_of hΩ ((hconj hu).mul (hD hv w)) hz), add_apply,
      covD_product_rule (A := A) (diffAt_of hΩ (hD hu w) hz) (diffAt_of hΩ hv hz),
      covD_product_rule (A := A) (diffAt_of hΩ hu hz) (diffAt_of hΩ (hD hv w) hz)]
    ring
  rw [heatOp, lap, h1 s z hz]
  simp only [h2, covLap, Fin.sum_univ_two, map_sub, map_add]
  ring

/-- `[𝐃_s - 𝐃^ℓ𝐃_ℓ, 𝐃_v] = -2i F_v^ℓ 𝐃_ℓ` when `F_{sv} = ∂^ℓF_{ℓv}`. -/
private lemma covHeat_covD (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {U : E → ℂ}
    (hU : ContDiffOn ℝ ∞ U Ω) {v : E}
    (hv : curv A s v z = ∑ l, fderiv ℝ (curv A (d l) v) z (d l)) (hz : z ∈ Ω) :
    covD A s (covD A v U) z - covLap A d (covD A v U) z =
      covD A v (fun y => covD A s U y - covLap A d U y) z -
        2 * Complex.I * ∑ l, (curv A v (d l) z : ℂ) * covD A (d l) U z := by
  have hAz := hA.contDiffAt (hΩ.mem_nhds hz)
  have hUz := hU.contDiffAt (hΩ.mem_nhds hz)
  have hA1 : DifferentiableAt ℝ A z := hAz.differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (covD A s U) z :=
    differentiableAt_covD hA1 (hUz.of_le (by exact WithTop.coe_le_coe.2 le_top)) s
  have hA2 : ContDiffAt ℝ (1 + 1) A z := hAz.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hU3 : ContDiffAt ℝ 3 U z := hUz.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hl : DifferentiableAt ℝ (covLap A d U) z :=
    (contDiffAt_covLap (n := 1) hA2 hU3 (by norm_num) d).differentiableAt (by norm_num)
  have c1 := covD_commutator hA1 (hUz.of_le (by exact WithTop.coe_le_coe.2 le_top)) s v
  have c2 := covLap_commutator (hAz.of_le (by exact WithTop.coe_le_coe.2 le_top))
    (hUz.of_le (by exact WithTop.coe_le_coe.2 le_top)) d v
  have anti : ∀ l, fderiv ℝ (curv A (d l) v) z (d l) =
      -fderiv ℝ (curv A v (d l)) z (d l) := by
    intro l
    have : curv A (d l) v = fun y => -curv A v (d l) y := by
      funext y
      rw [curv_apply, curv_apply]
      ring
    rw [this, fderiv_fun_neg, neg_apply]
  have hv' : curv A s v z = -∑ l, fderiv ℝ (curv A v (d l)) z (d l) := by
    rw [hv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => anti l
  rw [hv'] at c1
  rw [covD_sub hs hl]
  push_cast at c1 c2
  linear_combination c1 + c2

/-- `(∂_s - Δ) Im(φ̄ 𝐃_v φ)` for a solution of (dP). -/
private lemma heatOp_current (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) {φ : E → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ Ω) (h : ∀ y ∈ Ω, covD A s φ y - covLap A d φ y = 0) {v : E}
    (hv : curv A s v z = ∑ l, fderiv ℝ (curv A (d l) v) z (d l)) (hz : z ∈ Ω) :
    heatOp s d (current A φ v) z =
      -2 * ∑ l, ((conj (covD A (d l) φ z) * covD A (d l) (covD A v φ) z).im +
        curv A v (d l) z * (conj (φ z) * covD A (d l) φ z).re) := by
  have hDv := contDiffOn_covD hΩ hA hφ v
  have hq : ContDiffOn ℝ ∞ (fun y => conj (φ y) * covD A v φ y) Ω :=
    (Complex.conjCLE.contDiff.comp_contDiffOn hφ).mul hDv
  have hP : covD A s (covD A v φ) z - covLap A d (covD A v φ) z =
      -(2 * Complex.I * ∑ l, (curv A v (d l) z : ℂ) * covD A (d l) φ z) := by
    have he : (fun y => covD A s φ y - covLap A d φ y) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using h y hy
    rw [covHeat_covD hΩ hA hφ hv hz, covD_congr_of_eventuallyEq he]
    simp [covD_apply]
  have hc : heatOp s d (current A φ v) z =
      (heatOp s d (fun y => conj (φ y) * covD A v φ y) z).im :=
    heatOp_clm hΩ Complex.imCLM hq hz
  rw [hc, heatOp_conj_mul hΩ hA hφ hDv hz, h z hz, hP]
  simp [Fin.sum_univ_two, Complex.mul_im, Complex.mul_re]
  ring

end General

/-! ### The statements of Proposition 5.3 -/

section Motion

variable {lam : ℝ} {A : DConn} {φ : DSpace → ℂ} {Ω : Set DSpace}

/-- **Proposition 5.3, (5.2)** (`eq:Fmunu-heat`): `(∂_s - Δ) F_{μν} = 0` for `μ, ν ∈ {t, 1, 2}`. -/
theorem curv_heat (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (h : ∀ z ∈ Ω, SolvesDP A φ z)
    (μ ν : Option (Fin 2)) : ∀ z ∈ Ω,
    fderiv ℝ (curv A (dtx μ) (dtx ν)) z ds - lap dx (curv A (dtx μ) (dtx ν)) z = 0 :=
  fun _ hz =>
    heatOp_curv hΩ hA (fun y hy => (h y hy).gauge μ) (fun y hy => (h y hy).gauge ν) hz

/-- **Proposition 5.3, (5.3)** (`eq:Amp-heat`): the heat equation for the Ampère tension field. -/
theorem ampTension_heat (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (h : ∀ z ∈ Ω, SolvesDP A φ z) (j : Fin 2) : ∀ z ∈ Ω,
    fderiv ℝ (ampTension A dt dx φ j) z ds - lap dx (ampTension A dt dx φ j) z =
      -2 * ∑ k, eps j k * ∑ l,
        ((conj (covD A (dx l) φ z) * covD A (dx l) (covD A (dx k) φ) z).im +
          curv A (dx k) (dx l) z * (conj (φ z) * covD A (dx l) φ z).re) := by
  intro z hz
  change heatOp ds dx (ampTension A dt dx φ j) z = _
  have hF := fun v w => contDiffOn_curv hΩ hA v w
  have hdF := fun v w p => contDiffOn_fderiv_apply hΩ (hF v w) p
  have hJ : ∀ k, ContDiffOn ℝ ∞ (current A φ (dx k)) Ω := fun k =>
    Complex.imCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.contDiff.comp_contDiffOn hφ).mul (contDiffOn_covD hΩ hA hφ _))
  have hS : ∀ k, ContDiffOn ℝ ∞ (fun y => ∑ l, fderiv ℝ (curv A (dx l) (dx k)) y (dx l)) Ω :=
    fun k => ContDiffOn.sum fun l _ => hdF _ _ _
  have hT : ∀ k, ContDiffOn ℝ ∞ (fun y => eps j k *
      (current A φ (dx k) y + ∑ l, fderiv ℝ (curv A (dx l) (dx k)) y (dx l))) Ω :=
    fun k => contDiffOn_const.mul ((hJ k).add (hS k))
  have h0 : ∀ μ ν : Option (Fin 2), ∀ y ∈ Ω, heatOp ds dx (curv A (dtx μ) (dtx ν)) y = 0 :=
    fun μ ν => curv_heat hΩ hA h μ ν
  -- the curvature terms solve the heat equation
  have hdiv : ∀ k l, heatOp ds dx (fun y => fderiv ℝ (curv A (dx l) (dx k)) y (dx l)) z = 0 := by
    intro k l
    have he : heatOp ds dx (curv A (dx l) (dx k)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using h0 (some l) (some k) y hy
    rw [heatOp_fderiv hΩ (hF _ _) hz, he.fderiv_eq]
    simp
  have hk : ∀ k, heatOp ds dx (fun y => eps j k *
        (current A φ (dx k) y + ∑ l, fderiv ℝ (curv A (dx l) (dx k)) y (dx l))) z =
      eps j k * heatOp ds dx (current A φ (dx k)) z := by
    intro k
    have e1 := heatOp_clm (s := ds) (d := dx) hΩ (ContinuousLinearMap.mul ℝ ℝ (eps j k))
      ((hJ k).add (hS k)) hz
    simp only [ContinuousLinearMap.mul_apply'] at e1
    rw [e1, heatOp_add hΩ (hJ k) (hS k) hz]
    simp only [Fin.sum_univ_two]
    rw [heatOp_add hΩ (hdF _ _ _) (hdF _ _ _) hz, hdiv, hdiv, add_zero, add_zero]
  have hsplit : ampTension A dt dx φ j = fun y => curv A dt (dx j) y +
      (eps j 0 * (current A φ (dx 0) y + ∑ l, fderiv ℝ (curv A (dx l) (dx 0)) y (dx l)) +
        eps j 1 * (current A φ (dx 1) y + ∑ l, fderiv ℝ (curv A (dx l) (dx 1)) y (dx l))) := by
    funext y
    rw [ampTension, Fin.sum_univ_two (f := fun k => eps j k *
      (current A φ (dx k) y + ∑ l, fderiv ℝ (curv A (dx l) (dx k)) y (dx l)))]
  have h00 : heatOp ds dx (curv A dt (dx j)) z = 0 := h0 none (some j) z hz
  have hc := fun k => heatOp_current (s := ds) (d := dx) (v := dx k) hΩ hA hφ
    (fun y hy => (h y hy).scalar) ((h z hz).gauge (some k)) hz
  rw [hsplit, heatOp_add hΩ (hF _ _) ((hT 0).add (hT 1)) hz, heatOp_add hΩ (hT 0) (hT 1) hz, h00,
    hk, hk, hc, hc]
  simp only [Fin.sum_univ_two]
  ring

/-- **Proposition 5.3, (5.4)** (`eq:CSS-heat`): the covariant heat equation for the Schrödinger
tension field. -/
theorem schrTension_heat (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (h : ∀ z ∈ Ω, SolvesDP A φ z) : ∀ z ∈ Ω,
    covD A ds (schrTension lam A dt dx φ) z - covLap A dx (schrTension lam A dt dx φ) z =
      2 * ∑ l, (curv A dt (dx l) z : ℂ) * covD A (dx l) φ z -
        2 * Complex.I * ∑ j,
          (∑ l, (fderiv ℝ (curv A (dx l) (dx j)) z (dx l) : ℂ)) * covD A (dx j) φ z +
        (lam : ℂ) * ((∑ l, ‖covD A (dx l) φ z‖ ^ 2 : ℝ) * φ z +
          2 * ∑ l, ((conj (φ z) * covD A (dx l) φ z).re : ℂ) * covD A (dx l) φ z) := by
  intro z hz
  have hD := fun {f : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) w => contDiffOn_covD hΩ hA hf w
  have hDD : ∀ j, ContDiffOn ℝ ∞ (covD A (dx j) (covD A (dx j) φ)) Ω := fun j =>
    hD (hD hφ _) _
  have d := fun {f : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) => diffAt_of hΩ hf hz
  -- the three terms of the tension field
  set q : DSpace → ℝ := fun y => lam / 2 * (1 - ‖φ y‖ ^ 2) with hqdef
  set U : DSpace → ℂ := fun y => Complex.I * covD A dt φ y with hUdef
  set V : DSpace → ℂ := fun y => ∑ j, covD A (dx j) (covD A (dx j) φ) y with hVdef
  set W : DSpace → ℂ := fun y => (q y : ℂ) * φ y with hWdef
  have hq : ContDiffOn ℝ ∞ q Ω := contDiffOn_const.mul (contDiffOn_const.sub (hφ.norm_sq ℝ))
  have hU : ContDiffOn ℝ ∞ U Ω := contDiffOn_const.mul (hD hφ _)
  have hV : ContDiffOn ℝ ∞ V Ω := ContDiffOn.sum fun j _ => hDD j
  have hqc : ContDiffOn ℝ ∞ (fun y => (q y : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hq
  have hW : ContDiffOn ℝ ∞ W Ω := hqc.mul hφ
  -- the operator `𝐃_s - 𝐃^ℓ𝐃_ℓ` is additive
  set P : (DSpace → ℂ) → ℂ := fun f => covD A ds f z - covLap A dx f z with hPdef
  have Padd : ∀ {f g : DSpace → ℂ}, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
      P (fun y => f y + g y) = P f + P g := by
    intro f g hf hg
    have h2 : ∀ j, covD A (dx j) (covD A (dx j) fun y => f y + g y) z =
        covD A (dx j) (covD A (dx j) f) z + covD A (dx j) (covD A (dx j) g) z := by
      intro j
      have he : covD A (dx j) (fun y => f y + g y) =ᶠ[𝓝 z]
          fun y => covD A (dx j) f y + covD A (dx j) g y := by
        filter_upwards [hΩ.mem_nhds hz] with y hy
        exact covD_add (diffAt_of hΩ hf hy) (diffAt_of hΩ hg hy) _
      rw [covD_congr_of_eventuallyEq he, covD_add (d (hD hf _)) (d (hD hg _))]
    simp only [hPdef, covLap, h2, covD_add (d hf) (d hg), Finset.sum_add_distrib]
    ring
  have hPφ : ∀ y ∈ Ω, covD A ds φ y - covLap A dx φ y = 0 := fun y hy => (h y hy).scalar
  have hgauge : ∀ μ, curv A ds (dtx μ) z = ∑ l, fderiv ℝ (curv A (dx l) (dtx μ)) z (dx l) :=
    (h z hz).gauge
  have hPD : ∀ v, curv A ds v z = ∑ l, fderiv ℝ (curv A (dx l) v) z (dx l) →
      P (covD A v φ) = -(2 * Complex.I * ∑ l, (curv A v (dx l) z : ℂ) * covD A (dx l) φ z) := by
    intro v hv
    have he : (fun y => covD A ds φ y - covLap A dx φ y) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using hPφ y hy
    change covD A ds (covD A v φ) z - covLap A dx (covD A v φ) z = _
    rw [covHeat_covD hΩ hA hφ hv hz, covD_congr_of_eventuallyEq he]
    simp [covD_apply]
  -- the term `i𝐃_t φ`
  have PU : P U = 2 * ∑ l, (curv A dt (dx l) z : ℂ) * covD A (dx l) φ z := by
    have h2 : ∀ j, covD A (dx j) (covD A (dx j) U) z =
        Complex.I * covD A (dx j) (covD A (dx j) (covD A dt φ)) z := by
      intro j
      have he : covD A (dx j) U =ᶠ[𝓝 z]
          fun y => Complex.I * covD A (dx j) (covD A dt φ) y := by
        filter_upwards [hΩ.mem_nhds hz] with y hy
        exact covD_const_mul _ (diffAt_of hΩ (hD hφ _) hy) _
      rw [covD_congr_of_eventuallyEq he, covD_const_mul _ (d (hD (hD hφ _) _))]
    have h3 : P U = Complex.I * P (covD A dt φ) := by
      simp only [hPdef, covLap, h2]
      rw [hUdef, covD_const_mul _ (d (hD hφ _)), ← Finset.mul_sum, mul_sub]
    rw [h3, hPD dt (hgauge none)]
    linear_combination (-2 * ∑ l, (curv A dt (dx l) z : ℂ) * covD A (dx l) φ z) * Complex.I_sq
  -- the term `𝐃^j𝐃_j φ`
  have PV : P V = -(2 * Complex.I * ∑ j,
      (∑ l, (fderiv ℝ (curv A (dx l) (dx j)) z (dx l) : ℂ)) * covD A (dx j) φ z) := by
    have hsum : P V = ∑ j, P (covD A (dx j) (covD A (dx j) φ)) := by
      rw [hVdef]
      simp only [Fin.sum_univ_two]
      exact Padd (hDD 0) (hDD 1)
    have hj : ∀ j, P (covD A (dx j) (covD A (dx j) φ)) =
        -(2 * Complex.I * ∑ l,
          (((fderiv ℝ (curv A (dx j) (dx l)) z (dx j) : ℝ) : ℂ) * covD A (dx l) φ z +
            (curv A (dx j) (dx l) z : ℂ) * covD A (dx j) (covD A (dx l) φ) z +
            (curv A (dx j) (dx l) z : ℂ) * covD A (dx l) (covD A (dx j) φ) z)) := by
      intro j
      have hF : ∀ l, DifferentiableAt ℝ (curv A (dx j) (dx l)) z := fun l =>
        diffAt_of hΩ (contDiffOn_curv hΩ hA _ _) hz
      have hterm : ∀ l, DifferentiableAt ℝ
          (fun y => (curv A (dx j) (dx l) y : ℂ) * covD A (dx l) φ y) z := fun l =>
        (differentiableAt_ofReal (hF l)).fun_mul (d (hD hφ _))
      have he : (fun y => covD A ds (covD A (dx j) φ) y - covLap A dx (covD A (dx j) φ) y)
          =ᶠ[𝓝 z] fun y => -(2 * Complex.I) *
            ∑ l, (curv A (dx j) (dx l) y : ℂ) * covD A (dx l) φ y := by
        filter_upwards [hΩ.mem_nhds hz] with y hy
        have he0 : (fun y => covD A ds φ y - covLap A dx φ y) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
          filter_upwards [hΩ.mem_nhds hy] with w hw using hPφ w hw
        rw [covHeat_covD hΩ hA hφ (v := dx j) ((h y hy).gauge (some j)) hy,
          covD_congr_of_eventuallyEq he0]
        simp [covD_apply]
      have h0 : covD A (dx j)
            (fun y => covD A ds (covD A (dx j) φ) y - covLap A dx (covD A (dx j) φ) y) z =
          -(2 * Complex.I) * ∑ l,
            (((fderiv ℝ (curv A (dx j) (dx l)) z (dx j) : ℝ) : ℂ) * covD A (dx l) φ z +
              (curv A (dx j) (dx l) z : ℂ) * covD A (dx j) (covD A (dx l) φ) z) := by
        rw [covD_congr_of_eventuallyEq he,
          covD_const_mul _ (DifferentiableAt.fun_sum fun l _ => hterm l),
          covD_sum _ (fun l _ => hterm l)]
        congr 1
        exact Finset.sum_congr rfl fun l _ => covD_ofReal_mul (hF l) (d (hD hφ _)) _
      change covD A ds (covD A (dx j) (covD A (dx j) φ)) z -
        covLap A dx (covD A (dx j) (covD A (dx j) φ)) z = _
      rw [covHeat_covD hΩ hA (hD hφ _) (v := dx j) (hgauge (some j)) hz, h0]
      simp only [Fin.sum_univ_two]
      ring
    have c01 : curv A (dx 1) (dx 0) = fun y => -curv A (dx 0) (dx 1) y := by
      funext y
      rw [curv_apply, curv_apply]
      ring
    have c00 : ∀ j, curv A (dx j) (dx j) = fun _ => (0 : ℝ) := by
      intro j
      funext y
      rw [curv_apply, sub_self]
    rw [hsum]
    simp only [Fin.sum_univ_two, hj, c01, c00, fderiv_fun_neg, fderiv_fun_const, neg_apply,
      Pi.zero_apply, zero_apply, Complex.ofReal_neg, Complex.ofReal_zero]
    ring
  -- the term `(lam/2)(1 - |φ|²) φ`
  have PW : P W = (lam : ℂ) * ((∑ l, ‖covD A (dx l) φ z‖ ^ 2 : ℝ) * φ z +
      2 * ∑ l, ((conj (φ z) * covD A (dx l) φ z).re : ℂ) * covD A (dx l) φ z) := by
    have dq := fun {y} (hy : y ∈ Ω) => diffAt_of hΩ hq hy
    have dqc : ∀ {y}, y ∈ Ω → DifferentiableAt ℝ (fun y => (q y : ℂ)) y := fun hy =>
      differentiableAt_ofReal (dq hy)
    have hdq : ∀ w, ContDiffOn ℝ ∞ (fun y => fderiv ℝ q y w) Ω := fun w =>
      contDiffOn_fderiv_apply hΩ hq w
    have hdqc : ∀ w, ContDiffOn ℝ ∞ (fun y => (fderiv ℝ q y w : ℂ)) Ω := fun w =>
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hdq w)
    have h1 : ∀ w, ∀ y ∈ Ω, covD A w W y =
        (fderiv ℝ q y w : ℂ) * φ y + (q y : ℂ) * covD A w φ y := fun w y hy =>
      covD_ofReal_mul (dq hy) (diffAt_of hΩ hφ hy) w
    have h2 : ∀ w, covD A w (covD A w W) z =
        (fderiv ℝ (fun y => fderiv ℝ q y w) z w : ℂ) * φ z +
          2 * ((fderiv ℝ q z w : ℂ) * covD A w φ z) +
          (q z : ℂ) * covD A w (covD A w φ) z := by
      intro w
      have he : covD A w W =ᶠ[𝓝 z]
          fun y => (fderiv ℝ q y w : ℂ) * φ y + (q y : ℂ) * covD A w φ y := by
        filter_upwards [hΩ.mem_nhds hz] with y hy using h1 w y hy
      have e1 : DifferentiableAt ℝ (fun y => (fderiv ℝ q y w : ℂ) * φ y) z :=
        d ((hdqc w).mul hφ)
      have e2 : DifferentiableAt ℝ (fun y => (q y : ℂ) * covD A w φ y) z :=
        d (hqc.mul (hD hφ w))
      rw [covD_congr_of_eventuallyEq he, covD_add e1 e2,
        covD_ofReal_mul (diffAt_of hΩ (hdq w) hz) (d hφ),
        covD_ofReal_mul (dq hz) (d (hD hφ w))]
      ring
    -- the derivatives of `q`
    have hq' : q = fun y => lam / 2 - lam / 2 * (conj (φ y) * φ y).re := by
      funext y
      rw [hqdef, mul_comm (conj (φ y)), Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
      ring
    have hφφ : ContDiffOn ℝ ∞ (fun y => conj (φ y) * φ y) Ω :=
      (Complex.conjCLE.contDiff.comp_contDiffOn hφ).mul hφ
    have hqP : heatOp ds dx q z = lam * ∑ l, ‖covD A (dx l) φ z‖ ^ 2 := by
      have e0 : q = fun y => lam / 2 +
          (-(lam / 2) • Complex.reCLM) (conj (φ y) * φ y) := by
        rw [hq']
        funext y
        simp
        ring
      have ec : heatOp ds dx (fun _ : DSpace => lam / 2) z = 0 := by
        simp [heatOp, lap]
      have hL : ContDiffOn ℝ ∞
          (fun y => (-(lam / 2) • Complex.reCLM) (conj (φ y) * φ y)) Ω :=
        (-(lam / 2) • Complex.reCLM).contDiff.comp_contDiffOn hφφ
      rw [e0, heatOp_add hΩ contDiffOn_const hL hz, ec, heatOp_clm hΩ _ hφφ hz,
        heatOp_conj_mul hΩ hA hφ hφ hz, hPφ z hz]
      have hn : ∀ l, conj (covD A (dx l) φ z) * covD A (dx l) φ z =
          ((‖covD A (dx l) φ z‖ ^ 2 : ℝ) : ℂ) := fun l => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hn, Fin.sum_univ_two, map_zero, zero_mul, mul_zero, add_zero, zero_sub,
        smul_apply, Complex.reCLM_apply, Complex.neg_re, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        smul_eq_mul, zero_add]
      ring
    have hq1 : ∀ w, fderiv ℝ q z w = -(lam * (conj (φ z) * covD A w φ z).re) := by
      intro w
      have hr : HasFDerivAt (fun y => (conj (φ y) * φ y).re)
          (Complex.reCLM.comp (fderiv ℝ (fun y => conj (φ y) * φ y) z)) z :=
        Complex.reCLM.hasFDerivAt.comp z (diffAt_of hΩ hφφ hz).hasFDerivAt
      rw [hq', fderiv_const_sub, neg_apply, fderiv_const_mul hr.differentiableAt,
        smul_apply, hr.fderiv, ContinuousLinearMap.comp_apply,
        covD_product_rule (A := A) (d hφ) (d hφ)]
      have : (conj (covD A w φ z) * φ z).re = (conj (φ z) * covD A w φ z).re := by
        rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
      rw [Complex.reCLM_apply, Complex.add_re, this, smul_eq_mul]
      ring
    have hPW : P W = ((heatOp ds dx q z : ℝ) : ℂ) * φ z
        - 2 * ∑ l, (fderiv ℝ q z (dx l) : ℂ) * covD A (dx l) φ z
        + (q z : ℂ) * (covD A ds φ z - covLap A dx φ z) := by
      simp only [hPdef, covLap, h2, h1 ds z hz, heatOp, lap, Fin.sum_univ_two,
        Complex.ofReal_sub, Complex.ofReal_add]
      ring
    rw [hPW, hPφ z hz, hqP]
    simp only [hq1, Fin.sum_univ_two, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  have hsplit : schrTension lam A dt dx φ = fun y => U y + V y + W y := rfl
  change P (schrTension lam A dt dx φ) = _
  have hUV : ContDiffOn ℝ ∞ (fun y => U y + V y) Ω := hU.add hV
  rw [hsplit, Padd hUV hW, Padd hU hV, PU, PV, PW]
  ring

end Motion

end Magnetic
