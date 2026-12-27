module

public import css_gwp.Picard.SmoothSolution.Limit
public import css_gwp.Picard.Iterates.Difference
import css_gwp.Picard.Path.Slices

/-!
# The quantities in the equations of the Picard iterates (Appendix C)

Shifts of good sequences, covariant derivatives computed on time slices, and the right sides of the
equations of the iterates.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Iterates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-! ### Shifts, differences and lower semicontinuity -/

omit [NormedSpace ℝ F] in
/-- Dropping the first term preserves uniform convergence. -/
theorem uc_shift {f : ℕ → HPlane → F} (h : UC T f) : UC T fun n => f (n + 1) := by
  obtain ⟨M, hM⟩ := h.bdd
  refine ⟨⟨M, fun n => hM (n + 1)⟩, fun u hu => ?_⟩
  have h1 := h.cauchy u hu
  have h2 : Tendsto (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) (atTop ×ˢ atTop) (atTop ×ˢ atTop) :=
    (tendsto_add_atTop_nat 1).prodMap (tendsto_add_atTop_nat 1)
  exact h2.eventually h1

/-- Dropping the first term preserves the class. -/
theorem good_shift [FiniteDimensional ℝ F] {m : ℕ} {f : ℕ → HPlane → F} (h : Good T m f) :
    Good T m fun n => f (n + 1) := by
  have h0 : ∀ f : ℕ → HPlane → F, Good T 0 f → Good T 0 fun n => f (n + 1) := by
    intro f h
    refine ⟨⟨fun n => h.smooth (n + 1), fun J => uc_shift (h.conv.conv0.uc J)⟩, fun J => ?_⟩
    obtain ⟨M, hM⟩ := h.l2.l2b0 J
    exact ⟨M, fun n => hM (n + 1)⟩
  induction m generalizing f with
  | zero => exact h0 f h
  | succ m ih => exact Good.succ (h0 f ⟨h.conv.conv0, h.l2.l2b0⟩) (ih h.dt)

/-- Good sequences are closed under differences. -/
theorem Good.sub (hT : 0 < T) {m : ℕ} {f g : ℕ → HPlane → F} (hf : Good T m f)
    (hg : Good T m g) : Good T m fun n z => f n z - g n z :=
  (Good.add hT hf (Good.clm hT hg (-ContinuousLinearMap.id ℝ F))).congr
    fun _ _ _ => sub_eq_add_neg _ _

/-- A good sequence converges to `slim` at every point of the closed slab. -/
theorem Good.tendsto [CompleteSpace F] {m : ℕ} {f : ℕ → HPlane → F} (h : Good T m f)
    {z : HPlane} (hz : z ∈ cslab T) : Tendsto (fun n => f n z) atTop (𝓝 (slim f z)) :=
  (h.conv.conv0.uc []).tendsto hz

/-- A function of `x` alone has vanishing time derivative. -/
theorem fderiv_comp_snd_es_complex {f : Plane → ℂ} {z : HPlane}
    (hf : DifferentiableAt ℝ f z.2) : fderiv ℝ (fun w : HPlane => f w.2) z es = 0 := by
  have h := hf.hasFDerivAt.comp z hasFDerivAt_snd
  rw [show (fun w : HPlane => f w.2) = f ∘ Prod.snd from rfl, h.fderiv]
  simp [es]

/-! ### Covariant derivatives of a path -/

/-- The iterated covariant derivative `𝐃_J φ`, computed on time slices. -/
@[expose] noncomputable def covW (a : Pot) (φ : HPlane → ℂ) : List (Fin 2) → HPlane → ℂ
  | [] => φ
  | j :: J => fun z => sderiv j (covW a φ J) z - Complex.I * (a j z : ℂ) * covW a φ J z

/-- Covariant derivatives on a time slice are given by `covW`. -/
theorem iterCovD_slice_eq_covW (a : Pot) (φ : HPlane → ℂ) (t : ℝ) (J : List (Fin 2)) :
    iterCovD (conn (a.at t)) e J (sl φ t) = fun x => covW a φ J (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have h : conn (a.at t) x (e j) = a j (t, x) := by
      fin_cases j <;> simp [conn, Pot.at, e, Fin.sum_univ_two]
    change covD (conn (a.at t)) (e j) (iterCovD (conn (a.at t)) e J (sl φ t)) x = _
    rw [ih, covD, h]
    rfl

/-! ### The quantities of the equations of the iterates -/

variable (X₀ : FEConfig)

/-- `a_{n+1} - Å`. -/
@[expose] def vS (adf acf : ℕ → Pot) (k : Fin 2) (n : ℕ) (z : HPlane) : ℝ :=
  hat (adf (n + 1)) (acf (n + 1)) k z - X₀.a k z.2

/-- `φ_{n+1} - φ̊`. -/
@[expose] def uS (φ : ℕ → HPlane → ℂ) (n : ℕ) (z : HPlane) : ℂ := φ (n + 1) z - X₀.φ z.2

/-- `Å + v_n`. -/
@[expose] def potS (v : Fin 2 → ℕ → HPlane → ℝ) (k : Fin 2) (n : ℕ) (z : HPlane) : ℝ :=
  X₀.a k z.2 + v k n z

/-- `φ̊ + u_n`. -/
@[expose] def phiS (u : ℕ → HPlane → ℂ) (n : ℕ) (z : HPlane) : ℂ := X₀.φ z.2 + u n z

/-- `𝐃_j φ_n`, computed on time slices. -/
@[expose] noncomputable def dPhiS (v : Fin 2 → ℕ → HPlane → ℝ) (u : ℕ → HPlane → ℂ)
    (j : Fin 2) (n : ℕ) (z : HPlane) : ℂ :=
  covW (fun k => potS X₀ v k n) (phiS X₀ u n) [j] z

/-- `½(1 - |φ_n|²)`. -/
@[expose] noncomputable def rhoS (u : ℕ → HPlane → ℂ) (n : ℕ) (z : HPlane) : ℝ :=
  chargeField (phiS X₀ u n) z

/-- `div v_n`. -/
@[expose] noncomputable def divS (v : Fin 2 → ℕ → HPlane → ℝ) (n : ℕ) (z : HPlane) : ℝ :=
  sderiv 0 (v 0 n) z + sderiv 1 (v 1 n) z

/-- The right side of the heat equation of `(C.5)` in terms of `(a_n, φ_n)`. -/
@[expose] noncomputable def srcS (v : Fin 2 → ℕ → HPlane → ℝ) (u : ℕ → HPlane → ℂ)
    (g : HPlane → ℝ) (j : Fin 2) (n : ℕ) (z : HPlane) : ℝ :=
  -(eps j 0 * (conj (phiS X₀ u n z) * dPhiS X₀ v u 0 n z).im +
      eps j 1 * (conj (phiS X₀ u n z) * dPhiS X₀ v u 1 n z).im) +
    (conj (phiS X₀ u n z) * dPhiS X₀ v u j n z).re + sderiv j g z +
    (eps 0 j * ((conj (phiS X₀ u n z) * dPhiS X₀ v u 0 n z).re + sderiv 0 g z) +
      eps 1 j * ((conj (phiS X₀ u n z) * dPhiS X₀ v u 1 n z).re + sderiv 1 g z))

/-- `∂_t v_{n+1}` according to the heat equation. -/
@[expose] noncomputable def rhsA (v : Fin 2 → ℕ → HPlane → ℝ) (u : ℕ → HPlane → ℂ)
    (g : HPlane → ℝ) (j : Fin 2) (n : ℕ) (z : HPlane) : ℝ :=
  sderiv 0 (sderiv 0 (v j (n + 1))) z + sderiv 1 (sderiv 1 (v j (n + 1))) z +
    lap e (X₀.a j) z.2 + srcS X₀ v u g j n z

/-- `∂_t u_{n+1}` according to the Schrödinger equation. -/
@[expose] noncomputable def rhsPhi (lam : ℝ) (v : Fin 2 → ℕ → HPlane → ℝ) (u : ℕ → HPlane → ℂ)
    (n : ℕ) (z : HPlane) : ℂ :=
  Complex.I * ((sderiv 0 (dPhiS X₀ v u 0 (n + 1)) z -
        Complex.I * ((potS X₀ v 0 (n + 1) z : ℂ) * dPhiS X₀ v u 0 (n + 1) z)) +
      (sderiv 1 (dPhiS X₀ v u 1 (n + 1)) z -
        Complex.I * ((potS X₀ v 1 (n + 1) z : ℂ) * dPhiS X₀ v u 1 (n + 1) z)) +
    ((divS v (n + 1) z : ℂ) * phiS X₀ u (n + 1) z +
      ((lam * rhoS X₀ u n z : ℝ) : ℂ) * phiS X₀ u (n + 1) z))

end Magnetic.Iterates
