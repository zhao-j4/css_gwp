module

public import css_gwp.Caloric.LinearSolution.Tools
public import css_gwp.Caloric.ExtDefs
public import css_gwp.Magnetic.Heat.HeatOp
public import css_gwp.Magnetic.Parabolic.Words
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The series solving the linear covariant heat equation

Let `U n` be smooth on `s > 0`, with `U 0` solving the heat equation and `U (n+1)` solving it with
source `picardSource (heatConn a) (U n)`, and let the norms `picardNorm S 0 k p (U n)` decay
geometrically. Then `∑ n, U n` is smooth, solves the covariant heat equation and has finite norms.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public noncomputable section

namespace Magnetic

namespace LinearSeries

/-- The half space `s > 0` of heat-time × space. -/
@[expose] def halfSpace : Set HPlane := Ioi 0 ×ˢ univ

theorem isOpen_halfSpace : IsOpen halfSpace := isOpen_Ioi.prod isOpen_univ

theorem mem_halfSpace {z : HPlane} : z ∈ halfSpace ↔ 0 < z.1 := by simp [halfSpace]

/-! ### Formal linear combinations of derivatives with smooth coefficients -/

/-- A formal sum `∑ c(z) ∂_K u(z)`. -/
abbrev Expr := List ((HPlane → ℂ) × List (Fin 2))

/-- The value of a formal sum on a family `V K`. -/
@[expose] def evalE (V : List (Fin 2) → HPlane → ℂ) (E : Expr) (z : HPlane) : ℂ :=
  (E.map fun t => t.1 z * V t.2 z).sum

theorem evalE_nil (V : List (Fin 2) → HPlane → ℂ) (z : HPlane) : evalE V [] z = 0 := rfl

theorem evalE_cons (V : List (Fin 2) → HPlane → ℂ) (t) (E : Expr) (z : HPlane) :
    evalE V (t :: E) z = t.1 z * V t.2 z + evalE V E z := by
  simp [evalE]

/-- All coefficients are smooth on `s > 0`. -/
@[expose] def SmoothE (E : Expr) : Prop := ∀ t ∈ E, ContDiffOn ℝ ∞ t.1 halfSpace

theorem smoothE_cons {t} {E : Expr} :
    SmoothE (t :: E) ↔ ContDiffOn ℝ ∞ t.1 halfSpace ∧ SmoothE E := by
  simp [SmoothE]

/-- The formal derivative in the direction `x_j`. -/
@[expose] def dE (j : Fin 2) : Expr → Expr
  | [] => []
  | t :: E => (fun z => fderiv ℝ t.1 z (ex j), t.2) :: (t.1, j :: t.2) :: dE j E

/-- The formal derivative along a word. -/
@[expose] def dW : List (Fin 2) → Expr → Expr
  | [], E => E
  | j :: J, E => dE j (dW J E)

theorem smoothE_dE (j : Fin 2) {E : Expr} (hE : SmoothE E) : SmoothE (dE j E) := by
  induction E with
  | nil => exact hE
  | cons t E ih =>
    rw [smoothE_cons] at hE
    rw [dE, smoothE_cons, smoothE_cons]
    exact ⟨contDiffOn_fderiv_apply isOpen_halfSpace hE.1 _, hE.1, ih hE.2⟩

theorem smoothE_dW (J : List (Fin 2)) {E : Expr} (hE : SmoothE E) : SmoothE (dW J E) := by
  induction J with
  | nil => exact hE
  | cons j J ih => exact smoothE_dE j ih

section

variable {u : HPlane → ℂ}

theorem contDiffOn_dword (hu : ContDiffOn ℝ ∞ u halfSpace) (K : List (Fin 2)) :
    ContDiffOn ℝ ∞ (iterD ex K u) halfSpace :=
  contDiffOn_iterD isOpen_halfSpace hu ex K

theorem differentiableAt_of_halfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f halfSpace) {z : HPlane} (hz : z ∈ halfSpace) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_halfSpace.mem_nhds hz)).differentiableAt (by simp)

theorem contDiffOn_evalE (hu : ContDiffOn ℝ ∞ u halfSpace) {E : Expr} (hE : SmoothE E) :
    ContDiffOn ℝ ∞ (evalE (fun K => iterD ex K u) E) halfSpace := by
  induction E with
  | nil => exact (contDiffOn_const (c := (0 : ℂ))).congr fun _ _ => rfl
  | cons t E ih =>
    rw [smoothE_cons] at hE
    exact ((hE.1.mul (contDiffOn_dword hu t.2)).add (ih hE.2)).congr fun z _ =>
      evalE_cons _ _ _ _

theorem fderiv_evalE (hu : ContDiffOn ℝ ∞ u halfSpace) {E : Expr} (hE : SmoothE E) (j : Fin 2)
    {z : HPlane} (hz : z ∈ halfSpace) :
    fderiv ℝ (evalE (fun K => iterD ex K u) E) z (ex j) =
      evalE (fun K => iterD ex K u) (dE j E) z := by
  induction E with
  | nil =>
    have h : evalE (fun K => iterD ex K u) [] = fun _ => (0 : ℂ) := rfl
    rw [h, fderiv_fun_const]
    rfl
  | cons t E ih =>
    rw [smoothE_cons] at hE
    have h : evalE (fun K => iterD ex K u) (t :: E) =
        fun y => t.1 y * iterD ex t.2 u y + evalE (fun K => iterD ex K u) E y :=
      funext fun y => evalE_cons _ _ _ _
    have h1 := differentiableAt_of_halfSpace hE.1 hz
    have h2 := differentiableAt_of_halfSpace (contDiffOn_dword hu t.2) hz
    rw [h, fderiv_fun_add (h1.fun_mul h2) (differentiableAt_of_halfSpace (contDiffOn_evalE hu hE.2) hz),
      fderiv_fun_mul h1 h2, dE, evalE_cons, evalE_cons]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ih hE.2, iterD_cons]
    ring

/-- Derivatives of a formal sum. -/
theorem iterD_evalE (hu : ContDiffOn ℝ ∞ u halfSpace) {E : Expr} (hE : SmoothE E)
    (J : List (Fin 2)) :
    EqOn (iterD ex J (evalE (fun K => iterD ex K u) E)) (evalE (fun K => iterD ex K u) (dW J E))
      halfSpace := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    change fderiv ℝ (iterD ex J (evalE (fun K => iterD ex K u) E)) z (ex j) = _
    rw [(ih.eventuallyEq_of_mem (isOpen_halfSpace.mem_nhds hz)).fderiv_eq]
    exact fderiv_evalE hu (smoothE_dW J hE) j hz

theorem iterD_add_on {f g : HPlane → ℂ} (hf : ContDiffOn ℝ ∞ f halfSpace)
    (hg : ContDiffOn ℝ ∞ g halfSpace) (J : List (Fin 2)) :
    EqOn (iterD ex J (fun z => f z + g z)) (fun z => iterD ex J f z + iterD ex J g z)
      halfSpace := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    simp only [iterD_cons]
    rw [(ih.eventuallyEq_of_mem (isOpen_halfSpace.mem_nhds hz)).fderiv_eq,
      fderiv_fun_add (differentiableAt_of_halfSpace (contDiffOn_dword hf J) hz)
        (differentiableAt_of_halfSpace (contDiffOn_dword hg J) hz)]
    rfl

/-- Spatial derivatives commute with `∂_s`. -/
theorem iterD_fderiv_es (hu : ContDiffOn ℝ ∞ u halfSpace) (J : List (Fin 2)) :
    EqOn (iterD ex J (fun z => fderiv ℝ u z es)) (fun z => fderiv ℝ (iterD ex J u) z es)
      halfSpace := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    change fderiv ℝ (iterD ex J fun z => fderiv ℝ u z es) z (ex j) = _
    rw [(ih.eventuallyEq_of_mem (isOpen_halfSpace.mem_nhds hz)).fderiv_eq]
    have h2 : ContDiffAt ℝ 2 (iterD ex J u) z :=
      ((contDiffOn_dword hu J).contDiffAt (isOpen_halfSpace.mem_nhds hz)).of_le
        (WithTop.coe_le_coe.2 le_top)
    exact (fderiv_apply_comm h2 es (ex j)).symm

end

/-! ### The connection -/

/-- The component `B_j` of `heatConn a`, as a complex number. -/
@[expose] def bC (a : Fin 2 → Plane → ℝ) (j : Fin 2) (z : HPlane) : ℂ :=
  ((heat z.1 (a j) z.2 : ℝ) : ℂ)

theorem heatConn_ex (a : Fin 2 → Plane → ℝ) (z : HPlane) (j : Fin 2) :
    heatConn a z (ex j) = heat z.1 (a j) z.2 := by
  fin_cases j <;> simp [heatConn, ex, e, Fin.sum_univ_two]

theorem heatConn_es (a : Fin 2 → Plane → ℝ) (z : HPlane) : heatConn a z es = 0 := by
  simp [heatConn, es, Fin.sum_univ_two]

theorem contDiffOn_heatConn_comp {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLp (a k) 4 volume)
    (j : Fin 2) : ContDiffOn ℝ ∞ (fun z : HPlane => heat z.1 (a j) z.2) halfSpace :=
  Heat.contDiffOn_heat (Heat.heatAdm_of_memLp (by norm_num) (ha j))

theorem contDiffOn_bC {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLp (a k) 4 volume) (j : Fin 2) :
    ContDiffOn ℝ ∞ (bC a j) halfSpace :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_heatConn_comp ha j)

/-- The formal sum for `∂_1² + ∂_2²`. -/
@[expose] def lapE : Expr := [(fun _ => 1, [0, 0]), (fun _ => 1, [1, 1])]

/-- The formal sum for `picardSource (heatConn a)`. -/
@[expose] def srcE (a : Fin 2 → Plane → ℝ) : Expr :=
  [(fun z => -(2 * Complex.I * bC a 0 z), [0]), (fun z => -(bC a 0 z ^ 2), []),
    (fun z => -(2 * Complex.I * bC a 1 z), [1]), (fun z => -(bC a 1 z ^ 2), [])]

theorem smoothE_lapE : SmoothE lapE := by
  simp [lapE, SmoothE, contDiffOn_const]

theorem smoothE_srcE {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLp (a k) 4 volume) :
    SmoothE (srcE a) := by
  have h1 : ∀ j, ContDiffOn ℝ ∞ (fun z => -(2 * Complex.I * bC a j z)) halfSpace := fun j =>
    (contDiffOn_const.mul (contDiffOn_bC ha j)).neg
  have h2 : ∀ j, ContDiffOn ℝ ∞ (fun z => -(bC a j z ^ 2)) halfSpace := fun j =>
    ((contDiffOn_bC ha j).pow 2).neg
  intro t ht
  simp only [srcE, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  exacts [h1 0, h2 0, h1 1, h2 1]

theorem lap_eq_evalE (u : HPlane → ℂ) (z : HPlane) :
    lap ex u z = evalE (fun K => iterD ex K u) lapE z := by
  simp only [lapE, evalE_cons, evalE_nil, one_mul, add_zero, lap, Fin.sum_univ_two]
  rfl

theorem picardSource_eq_evalE (a : Fin 2 → Plane → ℝ) {V : List (Fin 2) → HPlane → ℂ}
    {u : HPlane → ℂ} {z : HPlane} (h0 : V [] z = u z)
    (h1 : ∀ j, V [j] z = fderiv ℝ u z (ex j)) :
    picardSource (heatConn a) u z = evalE V (srcE a) z := by
  simp only [srcE, evalE_cons, evalE_nil, picardSource, Fin.sum_univ_two, heatConn_ex, h0, h1, bC]
  push_cast
  ring

/-- The covariant heat operator of `heatConn a`, for divergence free `a`. -/
theorem parOp_heatConn {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLp (a k) 4 volume)
    (hdiv : HasWeakDiv a 0) {u : HPlane → ℂ} (hu : ContDiffOn ℝ ∞ u halfSpace) {z : HPlane}
    (hz : z ∈ halfSpace) :
    parOp (heatConn a) u z =
      fderiv ℝ u z es - lap ex u z - picardSource (heatConn a) u z := by
  have hz0 : 0 < z.1 := mem_halfSpace.1 hz
  have hb : ∀ j, DifferentiableAt ℝ (bC a j) z := fun j =>
    differentiableAt_of_halfSpace (contDiffOn_bC ha j) hz
  have hdb : ∑ j, fderiv ℝ (bC a j) z (ex j) = 0 := by
    have h : ∀ j : Fin 2, fderiv ℝ (bC a j) z (ex j) =
        ((fderiv ℝ (heat z.1 (a j)) z.2 (e j) : ℝ) : ℂ) := by
      intro j
      have hd := differentiableAt_of_halfSpace (contDiffOn_heatConn_comp ha j) hz
      have h1 := fderiv_ofReal hd (ex j)
      have h2 := fderiv_slice (f := fun z : HPlane => heat z.1 (a j) z.2) (s := z.1) (x := z.2)
        hd (e j)
      exact h1.trans (congrArg _ h2.symm)
    simp only [h, ← Complex.ofReal_sum]
    rw [sum_fderiv_heat_eq_zero (q := 4) (by norm_num) ha hdiv hz0, Complex.ofReal_zero]
  have hcov : ∀ j, covD (heatConn a) (ex j) u =
      fun y => fderiv ℝ u y (ex j) - Complex.I * bC a j y * u y := fun j => by
    funext y
    rw [covD_apply, heatConn_ex]
    rfl
  have hdu : DifferentiableAt ℝ u z := differentiableAt_of_halfSpace hu hz
  have h2 : ∀ j, DifferentiableAt ℝ (fun y => fderiv ℝ u y (ex j)) z := fun j =>
    differentiableAt_of_halfSpace (contDiffOn_fderiv_apply isOpen_halfSpace hu (ex j)) hz
  have hj : ∀ j, covD (heatConn a) (ex j) (covD (heatConn a) (ex j) u) z =
      fderiv ℝ (fun y => fderiv ℝ u y (ex j)) z (ex j)
        - Complex.I * (fderiv ℝ (bC a j) z (ex j) * u z)
        - 2 * Complex.I * bC a j z * fderiv ℝ u z (ex j) - bC a j z ^ 2 * u z := by
    intro j
    have h3 : DifferentiableAt ℝ (fun y => Complex.I * bC a j y) z := (hb j).const_mul _
    rw [covD_apply, heatConn_ex, hcov j,
      fderiv_fun_sub (h2 j) (h3.fun_mul hdu), fderiv_fun_mul h3 hdu, fderiv_const_mul (hb j)]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    simp only [bC]
    linear_combination (((heat z.1 (a j) z.2 : ℝ) : ℂ) ^ 2 * u z) * Complex.I_sq
  rw [Fin.sum_univ_two] at hdb
  simp only [parOp_apply, covLap, covD_apply (heatConn a) es, heatConn_es, hj, lap, picardSource,
    Fin.sum_univ_two, heatConn_ex, bC, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    at hdb ⊢
  push_cast
  linear_combination Complex.I * u z * hdb

/-! ### Bounds -/

/-- Derivatives of one slice are bounded in `L^p` by the iteration norm. -/
theorem eLpNorm_dword_slice_le {u : HPlane → ℂ} {S s : ℝ} {k : ℕ} {p : ℝ≥0∞} (hs : s ∈ Ioo 0 S)
    (M : List (Fin 2)) (hM : M.length ≤ k) :
    eLpNorm (fun x : Plane => iterD ex M u (s, x)) p volume ≤
      ENNReal.ofReal (s ^ (-(M.length : ℝ) / 2)) * picardNorm S 0 k p u := by
  have h1 : parNorm 0 0 M.length p u s ≤ picardNorm S 0 k p u := by
    refine le_trans ?_ (le_supNorm hs)
    simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact Finset.single_le_sum (f := fun m => parNorm 0 0 m p u s) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hM))
  have h2 : ENNReal.ofReal (s ^ ((M.length : ℝ) / 2)) *
      eLpNorm (fun x : Plane => iterD ex M u (s, x)) p volume ≤ parNorm 0 0 M.length p u s := by
    unfold parNorm
    rw [zero_add]
    refine mul_le_mul' le_rfl ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ M.get))
    rw [List.ofFn_get, iterCovD_zero]
  have h3 : ENNReal.ofReal (s ^ (-(M.length : ℝ) / 2)) *
      ENNReal.ofReal (s ^ ((M.length : ℝ) / 2)) = 1 := by
    have h0 : 0 < s := hs.1
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h0]
    rw [neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc eLpNorm (fun x : Plane => iterD ex M u (s, x)) p volume
      = ENNReal.ofReal (s ^ (-(M.length : ℝ) / 2)) * (ENNReal.ofReal (s ^ ((M.length : ℝ) / 2)) *
          eLpNorm (fun x : Plane => iterD ex M u (s, x)) p volume) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl (h2.trans h1)

theorem halfSpace_slab (S : ℝ) : slab S ⊆ halfSpace := fun _ hz => ⟨hz.1.1, hz.2⟩

theorem contDiff_slice_halfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f halfSpace) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (fun y : Plane => f (s, y)) :=
  contDiff_slice (S := s + 1) (hf.mono (halfSpace_slab _)) ⟨hs, lt_add_one s⟩

/-- Uniform bounds for derivatives away from `s = 0`, from the iteration norm. -/
theorem exists_bound_dword {p : ℝ≥0∞} (hp : 1 ≤ p) {U : ℕ → HPlane → ℂ}
    (hsm : ∀ n, ContDiffOn ℝ ∞ (U n) halfSpace)
    (hgeo : ∀ S, 0 < S → ∀ k, ∃ A : ℝ≥0, ∀ n, picardNorm S 0 k p (U n) ≤ A * 2⁻¹ ^ n)
    {s₁ S : ℝ} (hs₁ : 0 < s₁) (hS : 0 < S) (K : List (Fin 2)) :
    ∃ B : ℝ, ∀ n, ∀ z : HPlane, z.1 ∈ Ioo s₁ S → ‖iterD ex K (U n) z‖ ≤ B * 2⁻¹ ^ n := by
  obtain ⟨A, hA⟩ := hgeo S hS (K.length + 2)
  set w : List (Fin 2) → ℝ := fun L => s₁ ^ (-((L ++ K).length : ℝ) / 2) with hw
  set c : ℝ≥0∞ := (ENNReal.ofReal (w []) + ENNReal.ofReal (w [1]) + ENNReal.ofReal (w [0]) +
    ENNReal.ofReal (w [1, 0])) * A with hc
  have hct : c ≠ ⊤ := by rw [hc]; finiteness
  refine ⟨c.toReal, fun n z hz => ?_⟩
  obtain ⟨s, x⟩ := z
  have hs0 : 0 < s := hs₁.trans hz.1
  have hsS : s ∈ Ioo 0 S := ⟨hs0, hz.2⟩
  set f : Plane → ℂ := fun y => iterD ex K (U n) (s, y) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_slice_halfSpace (contDiffOn_dword (hsm n) K) hs0
  have hterm : ∀ L : List (Fin 2), L.length ≤ 2 →
      eLpNorm (iterD e L f) p volume ≤ ENNReal.ofReal (w L) * (A * 2⁻¹ ^ n) := by
    intro L hL
    have he : iterD e L f = fun y => iterD ex (L ++ K) (U n) (s, y) := by
      funext y
      rw [iterD_append]
      exact (iterD_slice (S := S) ((contDiffOn_dword (hsm n) K).mono (halfSpace_slab S)) hsS
        L y).symm
    have hlen : (L ++ K).length ≤ K.length + 2 := by
      rw [List.length_append]; omega
    rw [he]
    refine (eLpNorm_dword_slice_le hsS _ hlen).trans (mul_le_mul' ?_ (hA n))
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hs₁ hz.1.le ?_)
    have := (L ++ K).length.cast_nonneg (α := ℝ)
    linarith
  have h := (enorm_le_sum_eLpNorm_iterD hp hfs x).trans
    (add_le_add (add_le_add (add_le_add (hterm [] (by simp)) (hterm [1] (by simp)))
      (hterm [0] (by simp))) (hterm [1, 0] (by simp)))
  rw [← add_mul, ← add_mul, ← add_mul, ← mul_assoc, ← hc] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [toReal_eNorm, ENNReal.toReal_mul] at h'
  simpa [hf] using h'

theorem exists_bound_evalE {V : ℕ → List (Fin 2) → HPlane → ℂ} {N : Set HPlane}
    {Q : Set HPlane} (hQ : IsCompact Q) (hNQ : N ⊆ Q) (hQh : Q ⊆ halfSpace)
    (hV : ∀ K, ∃ B : ℝ, ∀ n, ∀ z ∈ N, ‖V n K z‖ ≤ B * 2⁻¹ ^ n) {E : Expr} (hE : SmoothE E) :
    ∃ B : ℝ, ∀ n, ∀ z ∈ N, ‖evalE (V n) E z‖ ≤ B * 2⁻¹ ^ n := by
  induction E with
  | nil => exact ⟨0, fun n z _ => by simp [evalE_nil]⟩
  | cons t E ih =>
    rw [smoothE_cons] at hE
    obtain ⟨B, hB⟩ := ih hE.2
    obtain ⟨B', hB'⟩ := hV t.2
    obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hE.1.continuousOn.mono hQh)
    refine ⟨max M 0 * B' + B, fun n z hz => ?_⟩
    rw [evalE_cons, add_mul, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB n z hz))
    rw [norm_mul]
    exact mul_le_mul ((hM z (hNQ hz)).trans (le_max_left _ _)) (hB' n z hz) (norm_nonneg _)
      (le_max_right _ _)

theorem summable_of_le_geometric {f : ℕ → ℂ} {B : ℝ} (h : ∀ n, ‖f n‖ ≤ B * 2⁻¹ ^ n) :
    Summable f :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B) h

theorem summable_evalE {V : ℕ → List (Fin 2) → HPlane → ℂ} {z : HPlane}
    (hV : ∀ K, Summable fun n => V n K z) (E : Expr) : Summable fun n => evalE (V n) E z := by
  induction E with
  | nil => exact summable_zero
  | cons t E ih =>
    simp only [evalE_cons]
    exact ((hV t.2).mul_left _).add ih

theorem tsum_evalE {V : ℕ → List (Fin 2) → HPlane → ℂ} {z : HPlane}
    (hV : ∀ K, Summable fun n => V n K z) (E : Expr) :
    ∑' n, evalE (V n) E z = evalE (fun K z => ∑' n, V n K z) E z := by
  induction E with
  | nil => exact tsum_zero
  | cons t E ih =>
    simp only [evalE_cons]
    rw [((hV t.2).mul_left _).tsum_add (summable_evalE hV E), tsum_mul_left, ih]

/-! ### The series -/

/-- The sum of the iteration is smooth, solves the covariant heat equation, and has finite
iteration norms. -/
theorem series_solution {a : Fin 2 → Plane → ℝ} (ha : ∀ k, MemLp (a k) 4 volume)
    (hdiv : HasWeakDiv a 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {U : ℕ → HPlane → ℂ}
    (hsm : ∀ n, ContDiffOn ℝ ∞ (U n) halfSpace)
    (h0 : ∀ z ∈ halfSpace, fderiv ℝ (U 0) z es = lap ex (U 0) z)
    (hstep : ∀ n, ∀ z ∈ halfSpace, fderiv ℝ (U (n + 1)) z es =
      lap ex (U (n + 1)) z + picardSource (heatConn a) (U n) z)
    (hgeo : ∀ S, 0 < S → ∀ k, ∃ A : ℝ≥0, ∀ n, picardNorm S 0 k p (U n) ≤ A * 2⁻¹ ^ n) :
    ContDiffOn ℝ ∞ (fun z => ∑' n, U n z) halfSpace ∧
      (∀ z ∈ halfSpace, parOp (heatConn a) (fun z => ∑' n, U n z) z = 0) ∧
      (∀ S, 0 < S → ∀ k, picardNorm S 0 k p (fun z => ∑' n, U n z) < ⊤) ∧
      ∀ z ∈ halfSpace, Summable fun n => U n z := by
  set V : ℕ → List (Fin 2) → HPlane → ℂ := fun n K => iterD ex K (U n) with hV
  set W : List (Fin 2) → HPlane → ℂ := fun K z => ∑' n, V n K z with hW
  have hVs : ∀ n K, ContDiffOn ℝ ∞ (V n K) halfSpace := fun n K => contDiffOn_dword (hsm n) K
  -- equations for the terms
  have heq0 : EqOn (fun z => fderiv ℝ (U 0) z es) (evalE (V 0) lapE) halfSpace := fun z hz =>
    (h0 z hz).trans (lap_eq_evalE _ _)
  have heqs : ∀ n, EqOn (fun z => fderiv ℝ (U (n + 1)) z es)
      (fun z => evalE (V (n + 1)) lapE z + evalE (V n) (srcE a) z) halfSpace := by
    intro n z hz
    refine (hstep n z hz).trans ?_
    rw [lap_eq_evalE, picardSource_eq_evalE a (V := V n) (u := U n) rfl (fun j => rfl)]
  set g : List (Fin 2) → ℕ → HPlane → ℂ := fun K n z =>
    evalE (V n) (dW K lapE) z + Nat.casesOn n 0 (fun m => evalE (V m) (dW K (srcE a)) z) with hg
  have hdt : ∀ K n, ∀ z ∈ halfSpace, fderiv ℝ (V n K) z es = g K n z := by
    intro K n z hz
    have h1 := iterD_fderiv_es (hsm n) K hz
    rw [show fderiv ℝ (V n K) z es = iterD ex K (fun y => fderiv ℝ (U n) y es) z from h1.symm]
    cases n with
    | zero =>
      rw [iterD_congr isOpen_halfSpace heq0 K hz, iterD_evalE (hsm 0) smoothE_lapE K hz]
      exact (add_zero _).symm
    | succ m =>
      rw [iterD_congr isOpen_halfSpace (heqs m) K hz,
        iterD_add_on (contDiffOn_evalE (hsm _) smoothE_lapE)
          (contDiffOn_evalE (hsm _) (smoothE_srcE ha)) K hz]
      exact congrArg₂ (· + ·) (iterD_evalE (hsm _) smoothE_lapE K hz)
        (iterD_evalE (hsm m) (smoothE_srcE ha) K hz)
  -- local summability and differentiation of the series
  have key : ∀ z₀ ∈ halfSpace, ∀ K : List (Fin 2), (Summable fun n => V n K z₀) ∧
      HasFDerivAt (W K) (∑' n, fderiv ℝ (V n K) z₀) z₀ ∧
      Summable fun n => fderiv ℝ (V n K) z₀ := by
    intro z₀ hz₀ K
    have ht : 0 < z₀.1 := mem_halfSpace.1 hz₀
    set N : Set HPlane := Metric.ball z₀ (z₀.1 / 2) with hN
    set Q : Set HPlane := Metric.closedBall z₀ (z₀.1 / 2) with hQ
    have hQ1 : ∀ z ∈ Q, z.1 ∈ Icc (z₀.1 / 2) (z₀.1 + z₀.1 / 2) := by
      intro z hz
      have h1 : dist z.1 z₀.1 ≤ z₀.1 / 2 :=
        (le_max_left _ _).trans (Metric.mem_closedBall.1 hz)
      rw [Real.dist_eq, abs_le] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hQh : Q ⊆ halfSpace := fun z hz =>
      mem_halfSpace.2 (lt_of_lt_of_le (half_pos ht) (hQ1 z hz).1)
    have hNQ : N ⊆ Q := Metric.ball_subset_closedBall
    have hNh : N ⊆ halfSpace := hNQ.trans hQh
    have hN1 : ∀ z ∈ N, z.1 ∈ Ioo (z₀.1 / 4) (2 * z₀.1) := by
      intro z hz
      have h := hQ1 z (hNQ hz)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hbV : ∀ K, ∃ B : ℝ, ∀ n, ∀ z ∈ N, ‖V n K z‖ ≤ B * 2⁻¹ ^ n := by
      intro K
      obtain ⟨B, hB⟩ := exists_bound_dword hp hsm hgeo (s₁ := z₀.1 / 4) (S := 2 * z₀.1)
        (by positivity) (by positivity) K
      exact ⟨B, fun n z hz => hB n z (hN1 z hz)⟩
    have hbE : ∀ E, SmoothE E → ∃ B : ℝ, ∀ n, ∀ z ∈ N, ‖evalE (V n) E z‖ ≤ B * 2⁻¹ ^ n :=
      fun E hE => exists_bound_evalE (isCompact_closedBall _ _) hNQ hQh hbV hE
    obtain ⟨B1, hB1⟩ := hbE _ (smoothE_dW K smoothE_lapE)
    obtain ⟨B2, hB2⟩ := hbE _ (smoothE_dW K (smoothE_srcE ha))
    obtain ⟨Bx0, hBx0⟩ := hbV (0 :: K)
    obtain ⟨Bx1, hBx1⟩ := hbV (1 :: K)
    have hz₀N : z₀ ∈ N := Metric.mem_ball_self (half_pos ht)
    set u : ℕ → ℝ := fun n => (B1 + 2 * |B2| + Bx0 + Bx1) * 2⁻¹ ^ n with hu
    have hus : Summable u := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hf' : ∀ n, ∀ z ∈ N, ‖fderiv ℝ (V n K) z‖ ≤ u n := by
      intro n z hz
      have hgb : ‖g K n z‖ ≤ (B1 + 2 * |B2|) * 2⁻¹ ^ n := by
        rw [add_mul]
        refine (norm_add_le _ _).trans (add_le_add (hB1 n z hz) ?_)
        cases n with
        | zero => simp
        | succ m =>
          refine (hB2 m z hz).trans ?_
          have h2 : (2 : ℝ) * |B2| * 2⁻¹ ^ (m + 1) = |B2| * 2⁻¹ ^ m := by
            rw [pow_succ]; ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h0' : 0 ≤ u n := by
        have h3 := (norm_nonneg _).trans hgb
        have h4 := (norm_nonneg _).trans (hBx0 n z hz)
        have h5 := (norm_nonneg _).trans (hBx1 n z hz)
        simp only [hu, add_mul] at h3 ⊢
        linarith
      refine ContinuousLinearMap.opNorm_le_bound _ h0' fun v => ?_
      have hv : v = v.1 • es + v.2 0 • ex 0 + v.2 1 • ex 1 := by
        refine Prod.ext ?_ ?_
        · simp [es, ex]
        · ext i
          fin_cases i <;> simp [es, ex, e]
      have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
      have hv2 : ∀ i, ‖v.2 i‖ ≤ ‖v‖ := fun i =>
        (PiLp.norm_apply_le v.2 i).trans (le_max_right _ _)
      have hdx : ∀ j, fderiv ℝ (V n K) z (ex j) = V n (j :: K) z := fun j => rfl
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hdt K n z (hNh hz), hdx, hdx]
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, norm_smul]
      have h6 := mul_le_mul hv1 hgb (norm_nonneg _) (norm_nonneg v)
      have h7 := mul_le_mul (hv2 0) (hBx0 n z hz) (norm_nonneg _) (norm_nonneg v)
      have h8 := mul_le_mul (hv2 1) (hBx1 n z hz) (norm_nonneg _) (norm_nonneg v)
      refine (add_le_add (add_le_add h6 h7) h8).trans_eq ?_
      simp only [hu]
      ring
    have hsum : Summable fun n => V n K z₀ := by
      obtain ⟨B, hB⟩ := hbV K
      exact summable_of_le_geometric fun n => hB n z₀ hz₀N
    refine ⟨hsum, ?_, ?_⟩
    · exact hasFDerivAt_tsum_of_isPreconnected hus Metric.isOpen_ball
        (convex_ball _ _).isPreconnected
        (fun n z hz => (differentiableAt_of_halfSpace (hVs n K) (hNh hz)).hasFDerivAt)
        hf' hz₀N hsum hz₀N
    · exact Summable.of_norm_bounded hus fun n => hf' n z₀ hz₀N
  -- the derivatives of the sum
  have hWx : ∀ K j, ∀ z ∈ halfSpace, fderiv ℝ (W K) z (ex j) = W (j :: K) z := by
    intro K j z hz
    obtain ⟨_, h2, h3⟩ := key z hz K
    rw [h2.fderiv]
    exact (ContinuousLinearMap.apply ℝ ℂ (ex j)).map_tsum h3
  have hWs : ∀ K, ∀ z ∈ halfSpace,
      fderiv ℝ (W K) z es = evalE W (dW K lapE) z + evalE W (dW K (srcE a)) z := by
    intro K z hz
    obtain ⟨_, h2, h3⟩ := key z hz K
    have hs : ∀ L, Summable fun n => V n L z := fun L => (key z hz L).1
    rw [h2.fderiv, show (∑' n, fderiv ℝ (V n K) z) es = ∑' n, fderiv ℝ (V n K) z es from
      (ContinuousLinearMap.apply ℝ ℂ es).map_tsum h3]
    simp only [hdt K _ z hz]
    set r : ℕ → ℂ := fun n => Nat.casesOn n 0 (fun m => evalE (V m) (dW K (srcE a)) z) with hr
    have hr1 : Summable fun n => r (n + 1) := summable_evalE hs (dW K (srcE a))
    have hrs : Summable r := (summable_nat_add_iff 1).1 hr1
    change ∑' n, (evalE (V n) (dW K lapE) z + r n) = _
    rw [(summable_evalE hs _).tsum_add hrs, tsum_evalE hs, hrs.tsum_eq_zero_add]
    have h4 : ∑' n, r (n + 1) = evalE W (dW K (srcE a)) z := tsum_evalE hs _
    rw [h4]
    change _ + (0 + _) = _
    rw [zero_add]
  -- smoothness
  have hsmooth : ∀ m : ℕ, ∀ K, ContDiffOn ℝ m (W K) halfSpace := by
    intro m
    induction m with
    | zero =>
      intro K
      exact contDiffOn_zero.2 fun z hz => (key z hz K).2.1.continuousAt.continuousWithinAt
    | succ m ih =>
      intro K
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_halfSpace]
      refine ⟨fun z hz => (key z hz K).2.1.differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have hE : ∀ E : Expr, SmoothE E → ContDiffOn ℝ m (evalE W E) halfSpace := by
        intro E
        induction E with
        | nil => exact fun _ => (contDiffOn_const (c := (0 : ℂ))).congr fun _ _ => rfl
        | cons t E ihE =>
          intro hE
          rw [smoothE_cons] at hE
          exact (((hE.1.of_le (by exact_mod_cast le_top)).mul (ih t.2)).add (ihE hE.2)).congr
            fun z _ => evalE_cons _ _ _ _
      set lt : HPlane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Plane with hlt
      set lx : Fin 2 → HPlane →L[ℝ] ℝ := fun j =>
        (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane) with hlx
      have hd : EqOn (fderiv ℝ (W K)) (fun z =>
          lt.smulRight (evalE W (dW K lapE) z + evalE W (dW K (srcE a)) z) +
          ((lx 0).smulRight (W (0 :: K) z) + (lx 1).smulRight (W (1 :: K) z))) halfSpace := by
        intro z hz
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : v = v.1 • es + v.2 0 • ex 0 + v.2 1 • ex 1 := by
          refine Prod.ext ?_ ?_
          · simp [es, ex]
          · ext i
            fin_cases i <;> simp [es, ex, e]
        conv_lhs => rw [hv]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hWs K z hz, hWx K 0 z hz,
          hWx K 1 z hz, add_assoc]
        rfl
      refine ContDiffOn.congr ?_ hd
      have hc : ∀ (l : HPlane →L[ℝ] ℝ) (f : HPlane → ℂ), ContDiffOn ℝ m f halfSpace →
          ContDiffOn ℝ m (fun z => l.smulRight (f z)) halfSpace := fun l f hf => by
        have h : (fun z => l.smulRight (f z)) =
            fun z => (f z).re • l.smulRight (1 : ℂ) + (f z).im • l.smulRight Complex.I := by
          funext z
          refine ContinuousLinearMap.ext fun v => ?_
          refine Complex.ext ?_ ?_ <;> simp [mul_comm]
        rw [h]
        exact ((Complex.reCLM.contDiff.comp_contDiffOn hf).smul contDiffOn_const).add
          ((Complex.imCLM.contDiff.comp_contDiffOn hf).smul contDiffOn_const)
      exact (hc _ _ ((hE _ (smoothE_dW K smoothE_lapE)).add
        (hE _ (smoothE_dW K (smoothE_srcE ha))))).add
        ((hc _ _ (ih _)).add (hc _ _ (ih _)))
  have hW0 : W [] = fun z => ∑' n, U n z := rfl
  have hsmW : ContDiffOn ℝ ∞ (W []) halfSpace := contDiffOn_infty.2 fun m => hsmooth m []
  have hWd : ∀ K, EqOn (iterD ex K (W [])) (W K) halfSpace := by
    intro K
    induction K with
    | nil => exact fun _ _ => rfl
    | cons j K ih =>
      intro z hz
      change fderiv ℝ (iterD ex K (W [])) z (ex j) = _
      rw [(ih.eventuallyEq_of_mem (isOpen_halfSpace.mem_nhds hz)).fderiv_eq]
      exact hWx K j z hz
  rw [← hW0]
  refine ⟨hsmW, fun z hz => ?_, fun S hS k => ?_, fun z hz => (key z hz []).1⟩
  · rw [parOp_heatConn ha hdiv hsmW hz, lap_eq_evalE,
      picardSource_eq_evalE a (V := W) (u := W []) rfl (fun j => (hWx [] j z hz).symm)]
    have h1 : evalE (fun K => iterD ex K (W [])) lapE z = evalE W lapE z := by
      simp only [lapE, evalE_cons, evalE_nil, hWd _ hz]
    rw [h1, hWs [] z hz]
    exact sub_eq_zero.2 (add_sub_cancel_left _ _)
  · obtain ⟨A, hA⟩ := hgeo S hS k
    have hfin : ∑' n : ℕ, (A : ℝ≥0∞) * 2⁻¹ ^ n < ⊤ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      finiteness
    refine lt_of_le_of_lt (supNorm_le fun s hs => ?_) hfin
    simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    have hs0 : 0 < s := hs.1
    have hsl : ∀ K x, iterD ex K (W []) (s, x) = ∑' n, V n K (s, x) := fun K x =>
      hWd K (mem_halfSpace.2 hs0)
    have h1 : ∀ m, parNorm 0 0 m p (W []) s ≤ ∑' n, parNorm 0 0 m p (U n) s := by
      intro m
      unfold parNorm
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul' le_rfl ?_
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      refine Finset.sum_le_sum fun J _ => ?_
      simp only [iterCovD_zero]
      simp only [hsl]
      exact eLpNorm_tsum_le_tsum hp
        (fun n => (contDiff_slice_halfSpace (hVs n _) hs0).continuous.aestronglyMeasurable)
        (fun x => (key (s, x) (mem_halfSpace.2 hs0) _).1)
    refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun n => le_trans ?_ (hA n)
    refine le_trans ?_ (le_supNorm hs)
    simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, le_refl]

end LinearSeries

end Magnetic
