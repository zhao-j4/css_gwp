module

public import css_gwp.Picard.LinearEvolution.Words
public import css_gwp.Magnetic.MagneticInterpolation
public import css_gwp.Magnetic.Analysis.CovJet
public import Mathlib.MeasureTheory.Function.L2Space
import css_gwp.Magnetic.Covariant.IterD
import css_gwp.Magnetic.Covariant.IterD

/-!
# The energy estimate for `L v = κ Δ v + 2 b · ∇ v + c v` (auxiliary file for `LinearEvolution`)

Integration by parts in `H^∞(ℝ²)`, the bound of `‖∂_J L v‖`, the estimate
`Re ⟨∂_J v, ∂_J L v⟩ ≤ C (∑_{|K| ≤ |J|} ‖∂_K v‖)²`, the interpolation
`‖∂_J d‖² ≤ ‖d‖ ‖∂_{J^t J} d‖` and the Agmon inequality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LinEvo

/-! ### The real `L²` inner product -/

/-- `Re ∫ f̄ g`. -/
@[expose] noncomputable def ip (f g : Plane → ℂ) : ℝ := (∫ x, conj (f x) * g x).re

/-- `f̄ g` is integrable for `f, g ∈ L²`. -/
lemma integrable_conj_mul {f g : Plane → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => conj (f x) * g x) :=
  MemLp.integrable_mul (p := 2) (q := 2) hf.star hg

/-- The `L²` inner product of two functions. -/
lemma inner_toLp_eq {f g : Plane → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- The norm in `L²` is `nrm`. -/
lemma norm_toLp_eq {f : Plane → ℂ} (hf : MemLp f 2 volume) : ‖hf.toLp f‖ = nrm f :=
  Lp.norm_toLp f hf

/-- `ip` is the real part of the inner product. -/
lemma ip_eq_re_inner {f g : Plane → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ip f g = (inner ℂ (hf.toLp f) (hg.toLp g)).re := by
  rw [inner_toLp_eq]; rfl

/-- Cauchy–Schwarz for `ip`. -/
lemma abs_ip_le {f g : Plane → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |ip f g| ≤ nrm f * nrm g := by
  rw [ip_eq_re_inner hf hg, ← norm_toLp_eq hf, ← norm_toLp_eq hg]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- Cauchy–Schwarz for `∫ f̄ g`. -/
lemma norm_integral_conj_mul_le {f g : Plane → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : ‖∫ x, conj (f x) * g x‖ ≤ nrm f * nrm g := by
  rw [← inner_toLp_eq hf hg, ← norm_toLp_eq hf, ← norm_toLp_eq hg]
  exact norm_inner_le_norm _ _

/-- `∫ f̄ f = ‖f‖₂²`. -/
lemma integral_conj_mul_self {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    ∫ x, conj (f x) * f x = ((nrm f ^ 2 : ℝ) : ℂ) := by
  rw [← inner_toLp_eq hf hf, ← norm_toLp_eq hf, inner_self_eq_norm_sq_to_K]
  simp

/-! ### Integration by parts -/

/-- Derivative of the conjugate. -/
lemma pd_conj {f : Plane → ℂ} (hf : Differentiable ℝ f) (j : Fin 2) (x : Plane) :
    pd j (fun y => conj (f y)) x = conj (pd j f x) := by
  have h : HasFDerivAt (fun y => conj (f y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hf x).hasFDerivAt
  simp only [pd]
  rw [h.fderiv]
  rfl

/-- Integration by parts in `L²`. -/
lemma integral_conj_mul_pd {f g : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin 2) (h1 : MemLp f 2 volume) (h2 : MemLp (pd j f) 2 volume) (h3 : MemLp g 2 volume)
    (h4 : MemLp (pd j g) 2 volume) :
    ∫ x, conj (f x) * pd j g x = -∫ x, conj (pd j f x) * g x := by
  have hfd := differentiable_of_smooth hf
  have hcd : Differentiable ℝ fun y => conj (f y) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable.comp hfd
  have e : ∀ x, fderiv ℝ (fun y => conj (f y)) x (e j) = conj (pd j f x) := pd_conj hfd j
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := fun y => conj (f y)) (g := g) (v := Magnetic.e j)
    (by simp only [e]; exact integrable_conj_mul h2 h3)
    (integrable_conj_mul h1 h4) (integrable_conj_mul h1 h3)
    (fun x _ => hcd x) (fun x _ => differentiable_of_smooth hg x)
  simp only [e] at h
  exact h

/-! ### The operator -/

/-- `L v = κ Δ v + 2 b · ∇ v + c v`. -/
@[expose] noncomputable def Lop (κ : ℂ) (b : Fin 2 → Plane → ℝ) (c : Plane → ℂ) (v : Plane → ℂ) :
    Plane → ℂ := fun x =>
  κ * (pd 0 (pd 0 v) x + pd 1 (pd 1 v) x) +
    (2 * ((b 0 x : ℂ) * pd 0 v x) + 2 * ((b 1 x : ℂ) * pd 1 v x)) + c x * v x

/-- The coefficients are smooth and bounded with derivatives up to order `n` by `M`. -/
structure OpBound (n : ℕ) (M : ℝ) (b : Fin 2 → Plane → ℝ) (c : Plane → ℂ) : Prop where
  b : ∀ k, CoefBound n M fun x => (b k x : ℂ)
  c : CoefBound n M c

variable {κ : ℂ} {b : Fin 2 → Plane → ℝ} {c v : Plane → ℂ} {M : ℝ}

/-- Monotonicity in the order of the derivatives. -/
lemma OpBound.mono {n m : ℕ} (h : OpBound n M b c) (hm : m ≤ n) : OpBound m M b c :=
  ⟨fun k => (h.b k).mono hm, h.c.mono hm⟩

/-- `L` maps `H^∞` to `H^∞`. -/
lemma Lop_hinf (h : ∀ n, ∃ M, OpBound n M b c) (hv : Hinf v) : Hinf (Lop κ b c v) := by
  have hb : ∀ k n, ∃ M, CoefBound n M fun x => (b k x : ℂ) := fun k n => by
    obtain ⟨M, hM⟩ := h n; exact ⟨M, hM.b k⟩
  have hc : ∀ n, ∃ M, CoefBound n M c := fun n => by
    obtain ⟨M, hM⟩ := h n; exact ⟨M, hM.c⟩
  have t : ∀ k, Hinf fun x => 2 * ((b k x : ℂ) * pd k v x) := fun k =>
    hinf_const_mul (hinf_coef_mul (hb k) (hinf_pd hv k)) 2
  exact hinf_add (hinf_add (hinf_const_mul
    (hinf_add (hinf_pd (hinf_pd hv 0) 0) (hinf_pd (hinf_pd hv 1) 1)) κ)
    (hinf_add (t 0) (t 1))) (hinf_coef_mul hc hv)

/-- `L` is additive on smooth functions. -/
lemma Lop_sub {w : Plane → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    Lop κ b c (fun x => v x - w x) = fun x => Lop κ b c v x - Lop κ b c w x := by
  funext x
  simp only [Lop, pd_sub hv hw, pd_sub (contDiff_pd hv _) (contDiff_pd hw _)]
  ring

/-- `∂_J L v`, expanded. -/
lemma iterD_Lop (h : ∀ n, ∃ M, OpBound n M b c) (hv : Hinf v) (J : List (Fin 2)) :
    iterD e J (Lop κ b c v) = fun x =>
      κ * (pd 0 (pd 0 (iterD e J v)) x + pd 1 (pd 1 (iterD e J v)) x) +
      (2 * iterD e J (fun x => (b 0 x : ℂ) * pd 0 v x) x +
        2 * iterD e J (fun x => (b 1 x : ℂ) * pd 1 v x) x) +
      iterD e J (fun x => c x * v x) x := by
  have hb : ∀ k n, ∃ M, CoefBound n M fun x => (b k x : ℂ) := fun k n => by
    obtain ⟨M, hM⟩ := h n; exact ⟨M, hM.b k⟩
  have hc : ∀ n, ∃ M, CoefBound n M c := fun n => by
    obtain ⟨M, hM⟩ := h n; exact ⟨M, hM.c⟩
  have hp : ∀ k, Hinf fun x => (b k x : ℂ) * pd k v x := fun k =>
    hinf_coef_mul (hb k) (hinf_pd hv k)
  have t : ∀ k, Hinf fun x => 2 * ((b k x : ℂ) * pd k v x) := fun k =>
    hinf_const_mul (hp k) 2
  have d : ∀ j, Hinf (pd j (pd j v)) := fun j => hinf_pd (hinf_pd hv j) j
  have hl := hinf_add (d 0) (d 1)
  have ht := hinf_add (t 0) (t 1)
  have hcv := hinf_coef_mul hc hv
  have hcomm : ∀ j, iterD e J (pd j (pd j v)) = pd j (pd j (iterD e J v)) := fun j => by
    rw [iterD_pd (hinf_pd hv j).1, iterD_pd hv.1]
  unfold Lop
  rw [iterD_fun_add (hinf_add (hinf_const_mul hl κ) ht).1 hcv.1,
    iterD_fun_add (hinf_const_mul hl κ).1 ht.1, iterD_fun_const_mul,
    iterD_fun_add (d 0).1 (d 1).1, iterD_fun_add (t 0).1 (t 1).1, iterD_fun_const_mul,
    iterD_fun_const_mul, hcomm, hcomm]

/-- `‖∂_J L v‖ ≤ (2|κ| + 5 · 2^n M) ∑_{|K| ≤ n+2} ‖∂_K v‖` for `|J| ≤ n`. -/
lemma nrm_iterD_Lop_le (h : ∀ n, ∃ M, OpBound n M b c) (hv : Hinf v) {n : ℕ}
    (hM : OpBound n M b c) {J : List (Fin 2)} (hJ : J.length ≤ n) :
    nrm (iterD e J (Lop κ b c v)) ≤ (2 * ‖κ‖ + 5 * 2 ^ n * M) * wsum (n + 2) v := by
  have hM0 : 0 ≤ M := hM.c.nonneg
  have hb : ∀ k m, ∃ M, CoefBound m M fun x => (b k x : ℂ) := fun k m => by
    obtain ⟨M, hM⟩ := h m; exact ⟨M, hM.b k⟩
  have hc : ∀ m, ∃ M, CoefBound m M c := fun m => by
    obtain ⟨M, hM⟩ := h m; exact ⟨M, hM.c⟩
  have hpow : (2 : ℝ) ^ J.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hJ
  have hw := hinf_iterD hv J
  have d : ∀ j, MemLp (pd j (pd j (iterD e J v))) 2 volume := fun j =>
    hinf_memLp (hinf_pd (hinf_pd hw j) j)
  have dn : ∀ j, nrm (pd j (pd j (iterD e J v))) ≤ wsum (n + 2) v := fun j => by
    have : pd j (pd j (iterD e J v)) = iterD e (j :: j :: J) v := rfl
    rw [this]
    exact nrm_iterD_le_wsum (by simpa using hJ) v
  have P : ∀ k, MemLp (iterD e J fun x => (b k x : ℂ) * pd k v x) 2 volume ∧
      nrm (iterD e J fun x => (b k x : ℂ) * pd k v x) ≤ 2 ^ n * M * wsum (n + 2) v := fun k => by
    have := nrm_iterD_mul_le J ((hM.b k).mono hJ) (hinf_pd hv k)
    refine ⟨this.1, this.2.trans ?_⟩
    refine mul_le_mul (mul_le_mul_of_nonneg_right hpow hM0) ?_ (wsum_nonneg _ _)
      (by positivity)
    exact (wsum_pd_le _ _ _).trans (wsum_mono (by omega) v)
  have C : MemLp (iterD e J fun x => c x * v x) 2 volume ∧
      nrm (iterD e J fun x => c x * v x) ≤ 2 ^ n * M * wsum (n + 2) v := by
    have := nrm_iterD_mul_le J (hM.c.mono hJ) hv
    refine ⟨this.1, this.2.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpow hM0) (wsum_mono (by omega) v)
      (wsum_nonneg _ _) (by positivity)
  have A : MemLp (fun x => κ * (pd 0 (pd 0 (iterD e J v)) x + pd 1 (pd 1 (iterD e J v)) x))
      2 volume := ((d 0).add (d 1)).const_mul κ
  have B : ∀ k, MemLp (fun x => 2 * iterD e J (fun x => (b k x : ℂ) * pd k v x) x) 2 volume :=
    fun k => (P k).1.const_mul 2
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have e1 : nrm (fun x => κ * (pd 0 (pd 0 (iterD e J v)) x + pd 1 (pd 1 (iterD e J v)) x))
      ≤ ‖κ‖ * (wsum (n + 2) v + wsum (n + 2) v) := by
    rw [nrm_const_mul]
    exact mul_le_mul_of_nonneg_left ((nrm_add_le (d 0) (d 1)).trans (add_le_add (dn 0) (dn 1)))
      (norm_nonneg _)
  have e2 : ∀ k, nrm (fun x => 2 * iterD e J (fun x => (b k x : ℂ) * pd k v x) x)
      ≤ 2 * (2 ^ n * M * wsum (n + 2) v) := fun k => by
    rw [nrm_const_mul, h2]
    exact mul_le_mul_of_nonneg_left (P k).2 (by norm_num)
  have hB : MemLp (fun x => 2 * iterD e J (fun x => (b 0 x : ℂ) * pd 0 v x) x +
      2 * iterD e J (fun x => (b 1 x : ℂ) * pd 1 v x) x) 2 volume := (B 0).add (B 1)
  rw [iterD_Lop h hv]
  calc _ ≤ ‖κ‖ * (wsum (n + 2) v + wsum (n + 2) v)
        + (2 * (2 ^ n * M * wsum (n + 2) v) + 2 * (2 ^ n * M * wsum (n + 2) v))
        + 2 ^ n * M * wsum (n + 2) v := by
        refine (nrm_add_le (by exact A.add hB) C.1).trans (add_le_add ?_ C.2)
        exact (nrm_add_le A hB).trans
          (add_le_add e1 ((nrm_add_le (B 0) (B 1)).trans (add_le_add (e2 0) (e2 1))))
    _ = _ := by ring

/-- `Re ⟨w, Δw⟩ ≤ 0`, also after multiplication by `κ` with `Re κ ≥ 0`. -/
lemma ip_kappa_lap_nonpos (hκ : 0 ≤ κ.re) {w : Plane → ℂ} (hw : Hinf w) :
    ip w (fun x => κ * (pd 0 (pd 0 w) x + pd 1 (pd 1 w) x)) ≤ 0 := by
  have h : ∀ j, ∫ x, conj (w x) * pd j (pd j w) x = -((nrm (pd j w) ^ 2 : ℝ) : ℂ) := fun j => by
    rw [integral_conj_mul_pd hw.1 (contDiff_pd hw.1 j) j (hinf_memLp hw)
      (hinf_memLp (hinf_pd hw j)) (hinf_memLp (hinf_pd hw j))
      (hinf_memLp (hinf_pd (hinf_pd hw j) j)), integral_conj_mul_self (hinf_memLp (hinf_pd hw j))]
  have hi : ∀ j, Integrable fun x => conj (w x) * pd j (pd j w) x := fun j =>
    integrable_conj_mul (hinf_memLp hw) (hinf_memLp (hinf_pd (hinf_pd hw j) j))
  have e1 : (fun x => conj (w x) * (κ * (pd 0 (pd 0 w) x + pd 1 (pd 1 w) x)))
      = fun x => κ * (conj (w x) * pd 0 (pd 0 w) x + conj (w x) * pd 1 (pd 1 w) x) := by
    funext x; ring
  unfold ip
  rw [e1, integral_const_mul, integral_add (hi 0) (hi 1), h, h]
  have : κ * (-((nrm (pd 0 w) ^ 2 : ℝ) : ℂ) + -((nrm (pd 1 w) ^ 2 : ℝ) : ℂ))
      = κ * ((-(nrm (pd 0 w) ^ 2 + nrm (pd 1 w) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.re_mul_ofReal]
  exact mul_nonpos_of_nonneg_of_nonpos hκ (neg_nonpos.2 (by positivity))

/-- `Re ⟨w, 2 β ∂_k w⟩ = -∫ (∂_k β) |w|²` for a real bounded coefficient `β`. -/
lemma ip_transport_le {β : Plane → ℝ} (hβ : CoefBound 1 M fun x => (β x : ℂ)) {w : Plane → ℂ}
    (hw : Hinf w) (k : Fin 2) :
    ip w (fun x => 2 * ((β x : ℂ) * pd k w x)) ≤ M * nrm w ^ 2 := by
  set B : Plane → ℂ := fun x => (β x : ℂ) with hB
  have hbw : ContDiff ℝ ∞ fun x => B x * w x := hβ.smooth.mul hw.1
  have hβ0 : ∀ x, ‖B x‖ ≤ M := hβ.bound [] (Nat.zero_le _)
  have hβ1 : ∀ x, ‖pd k B x‖ ≤ M := hβ.bound [k] le_rfl
  have m1 := nrm_mul_le hβ.smooth.continuous hβ0 (hinf_memLp hw)
  have m2 := nrm_mul_le hβ.smooth.continuous hβ0 (hinf_memLp (hinf_pd hw k))
  have m3 := nrm_mul_le (contDiff_pd hβ.smooth k).continuous hβ1 (hinf_memLp hw)
  have hd : pd k (fun x => B x * w x) = fun x => pd k B x * w x + B x * pd k w x :=
    pd_mul hβ.smooth hw.1 k
  have m4 : MemLp (pd k fun x => B x * w x) 2 volume := by
    rw [hd]; exact m3.1.add m2.1
  have h := integral_conj_mul_pd hbw hw.1 k m1.1 m4 (hinf_memLp hw) (hinf_memLp (hinf_pd hw k))
  have hconjB : ∀ x, conj (B x) = B x := fun x => Complex.conj_ofReal _
  have hconjB' : ∀ x, conj (pd k B x) = pd k B x := fun x => by
    have := pd_conj (differentiable_of_smooth hβ.smooth) k x
    rw [show (fun y => conj (B y)) = B from funext hconjB] at this
    exact this.symm
  have i1 : Integrable fun x => conj (w x) * (B x * pd k w x) :=
    integrable_conj_mul (hinf_memLp hw) m2.1
  have i2 : Integrable fun x => conj (w x) * (pd k B x * w x) :=
    integrable_conj_mul (hinf_memLp hw) m3.1
  set I := ∫ x, conj (w x) * (B x * pd k w x) with hI
  set K := ∫ x, conj (w x) * (pd k B x * w x) with hK
  have hl : ∫ x, conj (B x * w x) * pd k w x = I := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, hconjB]
    ring
  have hr : ∫ x, conj (pd k (fun x => B x * w x) x) * w x = K + conj I := by
    have i3 : Integrable fun x => conj (conj (w x) * (B x * pd k w x)) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp i1
    rw [hI, ← integral_conj, hK, ← integral_add i2 i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hd, map_add, map_mul, hconjB, hconjB', Complex.conj_conj]
    ring
  rw [hl, hr] at h
  have h2 : 2 * I.re = -K.re := by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.add_re, Complex.conj_re] at this
    linarith
  have e1 : ip w (fun x => 2 * ((β x : ℂ) * pd k w x)) = 2 * I.re := by
    unfold ip
    have : (fun x => conj (w x) * (2 * ((β x : ℂ) * pd k w x)))
        = fun x => 2 * (conj (w x) * (B x * pd k w x)) := by
      funext x; simp only [hB]; ring
    rw [this, integral_const_mul]
    simp [hI]
  rw [e1, h2]
  have h3 := norm_integral_conj_mul_le (hinf_memLp hw) m3.1
  rw [← hK] at h3
  calc -K.re ≤ ‖K‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ nrm w * (M * nrm w) := h3.trans (mul_le_mul_of_nonneg_left m3.2 (nrm_nonneg _))
    _ = M * nrm w ^ 2 := by ring

/-- `ip` is additive in the second argument. -/
lemma ip_add_right {f g h : Plane → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) : ip f (fun x => g x + h x) = ip f g + ip f h := by
  unfold ip
  rw [← Complex.add_re, ← integral_add (integrable_conj_mul hf hg) (integrable_conj_mul hf hh)]
  congr 2
  funext x
  ring

/-- The commutator of `∂_J` with a coefficient, `|J| ≤ n`. -/
lemma nrm_commutator_pd_le {n : ℕ} {a : Plane → ℂ} (ha : CoefBound n M a) (hv : Hinf v)
    {J : List (Fin 2)} (hJ : J.length ≤ n) (k : Fin 2) :
    MemLp (fun x => iterD e J (fun x => a x * pd k v x) x - a x * iterD e J (pd k v) x)
        2 volume ∧
      nrm (fun x => iterD e J (fun x => a x * pd k v x) x - a x * iterD e J (pd k v) x)
        ≤ 2 ^ n * M * wsum n v := by
  have hM0 := ha.nonneg
  refine ⟨(nrm_iterD_mul_le J (ha.mono hJ) (hinf_pd hv k)).1.sub
    (nrm_mul_le (M := M) ha.smooth.continuous (ha.bound [] (Nat.zero_le _))
      (hinf_memLp (hinf_iterD (hinf_pd hv k) J))).1, ?_⟩
  cases n with
  | zero =>
    have hJ0 : J = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hJ)
    subst hJ0
    have h0 : (fun x => iterD e [] (fun x => a x * pd k v x) x - a x * iterD e [] (pd k v) x)
        = 0 := by
      funext x; simp [iterD]
    rw [h0]
    simp only [nrm, eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hM0) (wsum_nonneg _ _)
  | succ m =>
    refine (nrm_commutator_le J (m := m) hJ ha (hinf_pd hv k)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hJ) hM0)
      (wsum_pd_le _ _ _) (wsum_nonneg _ _) (by positivity)

/-- **The energy estimate** `Re ⟨∂_J v, ∂_J L v⟩ ≤ 7 · 2^n M (∑_{|K| ≤ n} ‖∂_K v‖)²` for
`|J| ≤ n`, if `Re κ ≥ 0`. -/
lemma ip_iterD_Lop_le (hκ : 0 ≤ κ.re) (h : ∀ n, ∃ M, OpBound n M b c) (hv : Hinf v) {n : ℕ}
    (hM : OpBound (n + 1) M b c) {J : List (Fin 2)} (hJ : J.length ≤ n) :
    ip (iterD e J v) (iterD e J (Lop κ b c v)) ≤ 7 * 2 ^ n * M * wsum n v ^ 2 := by
  have hM0 : 0 ≤ M := hM.c.nonneg
  set w := iterD e J v with hwd
  have hw : Hinf w := hinf_iterD hv J
  have hwm := hinf_memLp hw
  have hwn : nrm w ≤ wsum n v := nrm_iterD_le_wsum hJ v
  have hpow : (2 : ℝ) ^ J.length ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hJ
  have hb1 : ∀ k, CoefBound 1 M fun x => (b k x : ℂ) := fun k => (hM.b k).mono (by omega)
  -- the principal part and the remainder
  set A : Plane → ℂ := fun x => κ * (pd 0 (pd 0 w) x + pd 1 (pd 1 w) x) with hA
  set T : Fin 2 → Plane → ℂ := fun k x => 2 * ((b k x : ℂ) * pd k w x) with hT
  set E : Fin 2 → Plane → ℂ := fun k x =>
    iterD e J (fun x => (b k x : ℂ) * pd k v x) x - (b k x : ℂ) * iterD e J (pd k v) x with hE
  set F : Plane → ℂ := iterD e J (fun x => c x * v x) with hF
  have heq : iterD e J (Lop κ b c v)
      = fun x => A x + (T 0 x + T 1 x) + ((2 * E 0 x + 2 * E 1 x) + F x) := by
    rw [iterD_Lop h hv]
    funext x
    simp only [hA, hT, hE, hF, ← hwd]
    rw [iterD_pd hv.1, iterD_pd hv.1, ← hwd]
    ring
  have mA : MemLp A 2 volume :=
    ((hinf_memLp (hinf_pd (hinf_pd hw 0) 0)).add
      (hinf_memLp (hinf_pd (hinf_pd hw 1) 1))).const_mul κ
  have mT : ∀ k, MemLp (T k) 2 volume := fun k =>
    (nrm_mul_le (M := M) (hb1 k).smooth.continuous ((hb1 k).bound [] (Nat.zero_le _))
      (hinf_memLp (hinf_pd hw k))).1.const_mul 2
  have CE := fun k => nrm_commutator_pd_le ((hM.b k).mono (Nat.le_succ n)) hv hJ k
  have mE : ∀ k, MemLp (fun x => 2 * E k x) 2 volume := fun k => (CE k).1.const_mul 2
  have CF : MemLp F 2 volume ∧ nrm F ≤ 2 ^ n * M * wsum n v := by
    have := nrm_iterD_mul_le J (hM.c.mono (by omega : J.length ≤ n + 1)) hv
    refine ⟨this.1, this.2.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpow hM0) (wsum_mono hJ v)
      (wsum_nonneg _ _) (by positivity)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have eE : ∀ k, nrm (fun x => 2 * E k x) ≤ 2 * (2 ^ n * M * wsum n v) := fun k => by
    rw [nrm_const_mul, h2]
    exact mul_le_mul_of_nonneg_left (CE k).2 (by norm_num)
  have mEE : MemLp (fun x => 2 * E 0 x + 2 * E 1 x) 2 volume := (mE 0).add (mE 1)
  have mR : MemLp (fun x => (2 * E 0 x + 2 * E 1 x) + F x) 2 volume := mEE.add CF.1
  have nR : nrm (fun x => (2 * E 0 x + 2 * E 1 x) + F x) ≤ 5 * 2 ^ n * M * wsum n v := by
    calc _ ≤ 2 * (2 ^ n * M * wsum n v) + 2 * (2 ^ n * M * wsum n v) + 2 ^ n * M * wsum n v :=
          (nrm_add_le mEE CF.1).trans
            (add_le_add ((nrm_add_le (mE 0) (mE 1)).trans (add_le_add (eE 0) (eE 1))) CF.2)
      _ = _ := by ring
  have mTT : MemLp (fun x => T 0 x + T 1 x) 2 volume := (mT 0).add (mT 1)
  have mAT : MemLp (fun x => A x + (T 0 x + T 1 x)) 2 volume := mA.add mTT
  rw [heq, ip_add_right hwm mAT mR, ip_add_right hwm mA mTT, ip_add_right hwm (mT 0) (mT 1)]
  have i1 : ip w A ≤ 0 := ip_kappa_lap_nonpos hκ hw
  have i2 : ∀ k, ip w (T k) ≤ M * wsum n v ^ 2 := fun k =>
    (ip_transport_le (hb1 k) hw k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _) hwn 2) hM0)
  have i3 : ip w (fun x => (2 * E 0 x + 2 * E 1 x) + F x)
      ≤ wsum n v * (5 * 2 ^ n * M * wsum n v) :=
    (le_abs_self _).trans ((abs_ip_le hwm mR).trans
      (mul_le_mul hwn nR (nrm_nonneg _) (wsum_nonneg _ _)))
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h4 : M * wsum n v ^ 2 ≤ 2 ^ n * (M * wsum n v ^ 2) :=
    le_mul_of_one_le_left (mul_nonneg hM0 (sq_nonneg _)) h1
  nlinarith [i1, i2 0, i2 1, i3, h4]

/-! ### Interpolation and Agmon -/

/-- Repeated integration by parts. -/
lemma integral_conj_iterD (J : List (Fin 2)) {f g : Plane → ℂ} (hf : Hinf f) (hg : Hinf g) :
    ∫ x, conj (iterD e J f x) * g x
      = (-1) ^ J.length * ∫ x, conj (f x) * iterD e J.reverse g x := by
  induction J generalizing g with
  | nil => simp [iterD]
  | cons j J ih =>
    have h1 := hinf_iterD hf J
    have h2 := integral_conj_mul_pd h1.1 hg.1 j (hinf_memLp h1) (hinf_memLp (hinf_pd h1 j))
      (hinf_memLp hg) (hinf_memLp (hinf_pd hg j))
    have h3 : ∫ x, conj (iterD e (j :: J) f x) * g x
        = -∫ x, conj (iterD e J f x) * pd j g x := by
      rw [h2, neg_neg]; rfl
    rw [h3, ih (hinf_pd hg j), List.reverse_cons, iterD_snoc, List.length_cons, pow_succ]
    ring

/-- `‖∂_J d‖² ≤ ‖d‖ ‖∂_{J^t} ∂_J d‖`. -/
lemma nrm_iterD_sq_le (J : List (Fin 2)) {d : Plane → ℂ} (hd : Hinf d) :
    nrm (iterD e J d) ^ 2 ≤ nrm d * nrm (iterD e (J.reverse ++ J) d) := by
  have h1 := hinf_iterD hd J
  have h := integral_conj_iterD J hd h1
  rw [integral_conj_mul_self (hinf_memLp h1), ← iterD_append] at h
  have h2 := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul] at h2
  rw [h2]
  exact norm_integral_conj_mul_le (hinf_memLp hd) (hinf_memLp (hinf_iterD hd _))

/-- **Agmon**: `‖w‖_∞ ≤ C ∑_{|K| ≤ 2} ‖∂_K w‖` in `H^∞(ℝ²)`. -/
lemma exists_norm_le_wsum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Plane → ℂ, Hinf w → ∀ x, ‖w x‖ ≤ C * wsum 2 w := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  refine ⟨C * 4, by positivity, fun w hw x => ?_⟩
  have hU : (fun J => iterCovD (0 : Plane → Plane →L[ℝ] ℝ) e J w) = fun J => iterD e J w :=
    funext fun J => iterCovD_zero e J w
  have hcj : IsCovJet (0 : Plane → Plane →L[ℝ] ℝ) 2 w (fun J => iterD e J w) := by
    rw [← hU]
    exact isCovJet_of_contDiff contDiff_const hw.1 2
  have hfin : ∀ n, jetNorm (fun J => iterD e J w) n 2 < ⊤ := fun n =>
    ENNReal.sum_lt_top.2 fun J _ => (hw.2 _).eLpNorm_lt_top
  have h := hC 0 w (fun J => iterD e J w) (fun _ _ => MemLp.zero) ⟨hcj,
    fun n _ => hfin n⟩
  have hj : (jetNorm (fun J => iterD e J w) 2 2).toReal ≤ 4 * wsum 2 w := by
    unfold jetNorm
    rw [ENNReal.toReal_sum fun J _ => (hw.2 _).eLpNorm_ne_top]
    calc _ ≤ ∑ _J : Fin 2 → Fin 2, wsum 2 w :=
          Finset.sum_le_sum fun J _ => nrm_iterD_le_wsum (by simp) w
      _ = 4 * wsum 2 w := by simp
  have hw2 := (hinf_memLp hw).eLpNorm_ne_top
  have hr : (C : ℝ≥0∞) * eLpNorm w 2 volume ^ (1 / 2 : ℝ) *
      jetNorm (fun J => iterD e J w) 2 2 ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hw2))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hfin 2).ne)
  have hae : ∀ᵐ y ∂(volume : Measure Plane), ‖w y‖ ≤
      (eLpNorm w ⊤ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume)] with y hy
    rw [← toReal_eNorm]
    refine ENNReal.toReal_mono (h.trans_lt hr.lt_top).ne ?_
    rwa [eLpNorm_exponent_top hw.1.continuous.aestronglyMeasurable]
  have hall : ‖w x‖ ≤ (eLpNorm w ⊤ volume).toReal := by
    have hcl : IsClosed {y | ‖w y‖ ≤ (eLpNorm w ⊤ volume).toReal} :=
      isClosed_le hw.1.continuous.norm continuous_const
    have hd := Measure.dense_of_ae hae
    exact (hcl.closure_eq ▸ hd x : _)
  have h' := ENNReal.toReal_mono hr h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.coe_toReal] at h'
  refine hall.trans (h'.trans ?_)
  have a1 : (eLpNorm w 2 volume).toReal ≤ 4 * wsum 2 w :=
    (nrm_le_wsum 2 w).trans (le_mul_of_one_le_left (wsum_nonneg _ _) (by norm_num))
  have a0 : 0 ≤ 4 * wsum 2 w := mul_nonneg (by norm_num) (wsum_nonneg _ _)
  calc (C : ℝ) * (eLpNorm w 2 volume).toReal ^ (1 / 2 : ℝ)
        * (jetNorm (fun J => iterD e J w) 2 2).toReal ^ (1 / 2 : ℝ)
      ≤ C * (4 * wsum 2 w) ^ (1 / 2 : ℝ) * (4 * wsum 2 w) ^ (1 / 2 : ℝ) := by gcongr
    _ = C * 4 * wsum 2 w := by
        rw [mul_assoc, ← Real.rpow_add' a0 (by norm_num)]
        norm_num
        ring

end Magnetic.LinEvo
