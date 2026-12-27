module

public import css_gwp.Picard.FiniteOrder.Uniform
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limits of solutions of (CSS-DT)

Auxiliary file for Appendix C (`FiniteOrder`). Smooth solutions of (CSS-DT) whose spatial
derivatives of order at most `4` converge uniformly on the slab converge to a `C²` solution: by the
equations the derivatives `∂_t^i ∇^k` with `2i + k ≤ 4` converge uniformly.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

variable {T : ℝ}

/-! ### Classes of sequences which are stable under the operations of the equations -/

/-- `C m` behaves like "`m` spatial derivatives converge uniformly". -/
structure IsCalc (T : ℝ) (C : ℕ → (ℕ → HPlane → ℂ) → Prop) : Prop where
  add : ∀ {m F G}, C m F → C m G → C m fun n z => F n z + G n z
  mul : ∀ {m F G}, C m F → C m G → C m fun n z => F n z * G n z
  clm : ∀ {m F}, C m F → ∀ L : ℂ →L[ℝ] ℂ, C m fun n z => L (F n z)
  const : ∀ (m : ℕ) (c : ℂ), C m fun _ _ => c
  mono : ∀ {m F}, C (m + 1) F → C m F
  dx : ∀ {m F}, C (m + 1) F → ∀ j, C m (Dx j F)
  congr : ∀ {m F G}, C m F → (∀ n, EqOn (F n) (G n) (slab T)) → C m G

theorem isCalc_SC (T : ℝ) : IsCalc T fun m => SC T (m + 2) :=
  ⟨SC.add, SC.mul, SC.clm, fun _ => SC.const _, SC.mono, fun h j => h.dx j, SC.congr⟩

/-- `m + 2` spatial derivatives, and `m` spatial derivatives of the time derivative. -/
@[expose] def QC (T : ℝ) (m : ℕ) (F : ℕ → HPlane → ℂ) : Prop :=
  SC T (m + 2) F ∧ SC T m (Dt F)

/-- Time and space derivatives commute on the slab. -/
theorem dt_dx_eqOn {F : ℕ → HPlane → ℂ} (hF : ∀ n, ContDiffOn ℝ ∞ (F n) (slab T)) (j : Fin 2)
    (n : ℕ) : EqOn (Dx j (Dt F) n) (Dt (Dx j F) n) (slab T) := fun _ hz =>
  fderiv_comm_of_isOpen (isOpen_slab_picard T) (hF n) hz (ex j) es

theorem isCalc_QC (T : ℝ) : IsCalc T (QC T) := by
  have hd : ∀ {m : ℕ} {F : ℕ → HPlane → ℂ}, QC T m F → ∀ {z}, z ∈ slab T → ∀ n,
      DifferentiableAt ℝ (F n) z := fun h _ hz n => differentiableAt_slab (h.1.uc.smooth n) hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m F G hF hG
    refine ⟨hF.1.add hG.1, (hF.2.add hG.2).congr fun n z hz => ?_⟩
    change fderiv ℝ (F n) z es + fderiv ℝ (G n) z es = fderiv ℝ (fun y => F n y + G n y) z es
    rw [fderiv_fun_add (hd hF hz n) (hd hG hz n), add_apply]
  · intro m F G hF hG
    have hF' : SC T m F := hF.1.mono.mono
    have hG' : SC T m G := hG.1.mono.mono
    refine ⟨hF.1.mul hG.1, ((hF.2.mul hG').add (hF'.mul hG.2)).congr fun n z hz => ?_⟩
    change fderiv ℝ (F n) z es * G n z + F n z * fderiv ℝ (G n) z es =
      fderiv ℝ (fun y => F n y * G n y) z es
    rw [fderiv_fun_mul (hd hF hz n) (hd hG hz n), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  · intro m F hF L
    refine ⟨hF.1.clm L, (hF.2.clm L).congr fun n z hz => ?_⟩
    change L (fderiv ℝ (F n) z es) = fderiv ℝ (L ∘ F n) z es
    rw [(L.hasFDerivAt.comp z (hd hF hz n).hasFDerivAt).fderiv]
    rfl
  · intro m c
    refine ⟨SC.const _ c, (SC.const m (0 : ℂ)).congr fun n z _ => ?_⟩
    simp [Dt]
  · intro m F hF
    exact ⟨hF.1.mono, hF.2.mono⟩
  · intro m F hF j
    exact ⟨hF.1.dx j, (hF.2.dx j).congr fun n => dt_dx_eqOn (fun n => hF.1.uc.smooth n) j n⟩
  · intro m F G hF he
    exact ⟨hF.1.congr he, hF.2.congr fun n => fderiv_eqOn_slab (he n) es⟩

/-! ### The right hand sides of (CSS-DT) -/

section Rhs

variable (lam : ℝ) (A : Fin 2 → ℕ → HPlane → ℂ) (P : ℕ → HPlane → ℂ)

/-- `𝐃_j P`. -/
noncomputable def covS (j : Fin 2) : ℕ → HPlane → ℂ :=
  fun n z => Dx j P n z - Complex.I * A j n z * P n z

/-- `Re(P̄ 𝐃_j P)`. -/
noncomputable def momS (j : Fin 2) : ℕ → HPlane → ℂ :=
  fun n z => ((conj (P n z) * covS A P j n z).re : ℂ)

/-- `Im(P̄ 𝐃_j P)`. -/
noncomputable def curS (j : Fin 2) : ℕ → HPlane → ℂ :=
  fun n z => ((conj (P n z) * covS A P j n z).im : ℂ)

/-- The Gauss tension field. -/
noncomputable def gauS : ℕ → HPlane → ℂ :=
  fun n z => (1 / 2 : ℂ) * (1 + (-1) * (P n z * conj (P n z))) +
    (-1) * (Dx 0 (A 1) n z + (-1) * Dx 1 (A 0) n z)

/-- The right hand side of the equation for `∂_t a_j`. -/
noncomputable def rhsA (j : Fin 2) : ℕ → HPlane → ℂ :=
  fun n z => (Dx 0 (Dx 0 (A j)) n z + Dx 1 (Dx 1 (A j)) n z) +
    (((-1) * ((eps j 0 : ℂ) * curS A P 0 n z + (eps j 1 : ℂ) * curS A P 1 n z) +
        momS A P j n z) + Dx j (gauS A P) n z +
      ((eps 0 j : ℂ) * (momS A P 0 n z + Dx 0 (gauS A P) n z) +
        (eps 1 j : ℂ) * (momS A P 1 n z + Dx 1 (gauS A P) n z)))

/-- The right hand side of the equation for `∂_t φ`. -/
noncomputable def rhsP : ℕ → HPlane → ℂ :=
  fun n z => Complex.I *
    (((Dx 0 (covS A P 0) n z + (-1) * (Complex.I * (A 0 n z * covS A P 0 n z))) +
        (Dx 1 (covS A P 1) n z + (-1) * (Complex.I * (A 1 n z * covS A P 1 n z)))) +
      ((Dx 0 (A 0) n z + Dx 1 (A 1) n z) +
        (lam / 2 : ℂ) * (1 + (-1) * (P n z * conj (P n z)))) * P n z)

variable {lam A P} {C : ℕ → (ℕ → HPlane → ℂ) → Prop}

/-- With two derivatives of `A`, `P`, the right hand sides are in `C 0`. -/
theorem calc_rhs (h : IsCalc T C) (hA : ∀ j, C 2 (A j)) (hP : C 2 P) :
    (∀ j, C 0 (rhsA A P j)) ∧ C 0 (rhsP lam A P) := by
  have cj : ∀ {m F}, C m F → C m fun n z => conj (F n z) := fun hF =>
    h.clm hF Complex.conjCLE.toContinuousLinearMap
  have sm : ∀ {m F}, C m F → ∀ c : ℂ, C m fun n z => c * F n z := fun hF c =>
    h.mul (h.const _ c) hF
  have hA1 : ∀ j, C 1 (A j) := fun j => h.mono (hA j)
  have hP1 : C 1 P := h.mono hP
  have hcov : ∀ j, C 1 (covS A P j) := fun j => by
    have h1 := h.add (h.dx hP j) (sm (h.mul (sm (hA1 j) Complex.I) hP1) (-1))
    refine h.congr h1 fun n z _ => ?_
    simp only [covS]; ring
  have hpr : ∀ j, C 1 fun n z => conj (P n z) * covS A P j n z := fun j =>
    h.mul (cj hP1) (hcov j)
  have hmom : ∀ j, C 1 (momS A P j) := fun j =>
    h.clm (hpr j) (Complex.ofRealCLM.comp Complex.reCLM)
  have hcur : ∀ j, C 1 (curS A P j) := fun j =>
    h.clm (hpr j) (Complex.ofRealCLM.comp Complex.imCLM)
  have hsq : C 1 fun n z => (1 : ℂ) + (-1) * (P n z * conj (P n z)) :=
    h.add (h.const _ 1) (sm (h.mul hP1 (cj hP1)) (-1))
  have hgau : C 1 (gauS A P) :=
    h.add (sm hsq _) (sm (h.add (h.dx (hA 1) 0) (sm (h.dx (hA 0) 1) (-1))) (-1))
  have hdg : ∀ j, C 0 (Dx j (gauS A P)) := h.dx hgau
  have hmom0 : ∀ j, C 0 (momS A P j) := fun j => h.mono (hmom j)
  have hcur0 : ∀ j, C 0 (curS A P j) := fun j => h.mono (hcur j)
  refine ⟨fun j => ?_, ?_⟩
  · refine h.add (h.add (h.dx (h.dx (hA j) 0) 0) (h.dx (h.dx (hA j) 1) 1)) (h.add (h.add
      (h.add (sm (h.add (sm (hcur0 0) _) (sm (hcur0 1) _)) _) (hmom0 j)) (hdg j))
      (h.add (sm (h.add (hmom0 0) (hdg 0)) _) (sm (h.add (hmom0 1) (hdg 1)) _)))
  · have hA0 : ∀ j, C 0 (A j) := fun j => h.mono (hA1 j)
    have hcov0 : ∀ j, C 0 (covS A P j) := fun j => h.mono (hcov j)
    have hlap : ∀ j, C 0 fun n z => Dx j (covS A P j) n z +
        (-1) * (Complex.I * (A j n z * covS A P j n z)) := fun j =>
      h.add (h.dx (hcov j) j) (sm (sm (h.mul (hA0 j) (hcov0 j)) Complex.I) (-1))
    refine sm (h.add (h.add (hlap 0) (hlap 1)) (h.mul (h.add
      (h.add (h.mono (h.dx (hA 0) 0)) (h.mono (h.dx (hA 1) 1))) (sm (h.mono hsq) _))
      (h.mono (h.mono hP)))) Complex.I

end Rhs

/-! ### The equations as identities for the sequences -/

/-- The derivative of the complexification of a real function. -/
theorem fderiv_ofReal {f : HPlane → ℝ} {z : HPlane} (hf : DifferentiableAt ℝ f z) (v : HPlane) :
    fderiv ℝ (fun y => (f y : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h : HasFDerivAt (fun y => (f y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The Gauss tension field of `spConn a`. -/
theorem gaussField_spConn (a : Pot) (φ : HPlane → ℂ) :
    gaussField (spConn a) φ = fun y => (1 - ‖φ y‖ ^ 2) / 2 -
      (fderiv ℝ (a 1) y (ex 0) - fderiv ℝ (a 0) y (ex 1)) := by
  funext y
  change (1 - ‖φ y‖ ^ 2) / 2 - curv (spConn a) (ex 0) (ex 1) y = _
  rw [curv_spConn_ex]

private theorem smooth_real_dir {f : HPlane → ℝ} (hf : ContDiffOn ℝ ∞ f (slab T)) (v : HPlane) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) (slab T) :=
  (hf.fderiv_of_isOpen (isOpen_slab_picard T) (m := ∞) (by simp)).clm_apply contDiffOn_const

/-- A smooth solution of (CSS-DT) on the slab, written as `∂_t (a, φ) = rhs`. -/
theorem dt_eq_rhs {lam : ℝ} {a : ℕ → Pot} {φ : ℕ → HPlane → ℂ}
    (ha : ∀ n k, ContDiffOn ℝ ∞ (a n k) (slab T)) (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) (slab T))
    (heq : ∀ n, ∀ z ∈ slab T, SolvesCSSDT lam (a n) (φ n) z) (n : ℕ) {z : HPlane}
    (hz : z ∈ slab T) :
    (∀ j, rhsA (fun k n z => (a n k z : ℂ)) φ j n z = Dt (fun n z => (a n j z : ℂ)) n z) ∧
      rhsP lam (fun k n z => (a n k z : ℂ)) φ n z = Dt φ n z := by
  set A : Fin 2 → ℕ → HPlane → ℂ := fun k n z => (a n k z : ℂ) with hA
  have hopen := isOpen_slab_picard T
  have hd : ∀ {f : HPlane → ℝ}, ContDiffOn ℝ ∞ f (slab T) → ∀ y ∈ slab T,
      DifferentiableAt ℝ f y := fun hf y hy =>
    (hf.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  have hd1 : ∀ (k l : Fin 2), ∀ y ∈ slab T,
      Dx l (A k) n y = (fderiv ℝ (a n k) y (ex l) : ℂ) := fun k l y hy =>
    fderiv_ofReal (hd (ha n k) y hy) (ex l)
  have hd2 : ∀ (k l i : Fin 2), Dx i (Dx l (A k)) n z =
      (fderiv ℝ (fun y => fderiv ℝ (a n k) y (ex l)) z (ex i) : ℂ) := by
    intro k l i
    have he : EqOn (Dx l (A k) n) (fun y => (fderiv ℝ (a n k) y (ex l) : ℂ)) (slab T) :=
      fun y hy => hd1 k l y hy
    refine (fderiv_eqOn_slab he (ex i) hz).trans ?_
    exact fderiv_ofReal (hd (smooth_real_dir (ha n k) (ex l)) z hz) (ex i)
  have hcov : ∀ j, covS A φ j n = covD (spConn (a n)) (ex j) (φ n) := by
    intro j
    funext y
    simp only [covS, covD, spConn_ex, Dx, hA]
  have hmom : ∀ j, ∀ y, momS A φ j n y = (moment (a n) (φ n) j y : ℂ) := by
    intro j y
    simp only [momS, moment, hcov]
  have hcur : ∀ j, ∀ y, curS A φ j n y = (current (spConn (a n)) (φ n) (ex j) y : ℂ) := by
    intro j y
    simp only [curS, current, hcov]
  have hg : EqOn (gauS A φ n) (fun y => (gaussField (spConn (a n)) (φ n) y : ℂ)) (slab T) := by
    intro y hy
    simp only [gauS, gaussField_spConn, hd1 _ _ y hy, Complex.mul_conj']
    push_cast
    ring
  have hgs : ContDiffOn ℝ ∞ (gaussField (spConn (a n)) (φ n)) (slab T) := by
    rw [gaussField_spConn]
    exact ((contDiffOn_const.sub ((hφ n).norm_sq ℝ)).div_const 2).sub
      ((smooth_real_dir (ha n 1) (ex 0)).sub (smooth_real_dir (ha n 0) (ex 1)))
  have hdg : ∀ j, Dx j (gauS A φ) n z =
      (fderiv ℝ (gaussField (spConn (a n)) (φ n)) z (ex j) : ℂ) := fun j =>
    (fderiv_eqOn_slab hg (ex j) hz).trans (fderiv_ofReal (hd hgs z hz) (ex j))
  refine ⟨fun j => ?_, ?_⟩
  · have h := (heq n z hz).heat j
    have ht : Dt (fun n z => (a n j z : ℂ)) n z = (fderiv ℝ (a n j) z es : ℂ) :=
      fderiv_ofReal (hd (ha n j) z hz) es
    have h' : fderiv ℝ (a n j) z es = lap ex (a n j) z +
        dtSource (a n) (φ n) (gaussField (spConn (a n)) (φ n)) j z := by
      rw [← h]; ring
    rw [ht, h']
    simp only [rhsA, hd2, hcur, hmom, hdg, lap, dtSource, fluxK, Fin.sum_univ_two]
    push_cast
    ring
  · have h := (heq n z hz).schrodinger
    have hs : sdiv (a n) z = fderiv ℝ (a n 0) z (ex 0) + fderiv ℝ (a n 1) z (ex 1) := by
      rw [sdiv_eq_sum_fderiv (fun j => hd (ha n j) z hz), Fin.sum_univ_two]
    have hcl : covLap (spConn (a n)) ex (φ n) z =
        (Dx 0 (covS A φ 0) n z + (-1) * (Complex.I * (A 0 n z * covS A φ 0 n z))) +
          (Dx 1 (covS A φ 1) n z + (-1) * (Complex.I * (A 1 n z * covS A φ 1 n z))) := by
      have h1 : ∀ j, covD (spConn (a n)) (ex j) (covD (spConn (a n)) (ex j) (φ n)) z =
          Dx j (covS A φ j) n z + (-1) * (Complex.I * (A j n z * covS A φ j n z)) := by
        intro j
        rw [← hcov]
        change fderiv ℝ (covS A φ j n) z (ex j) -
          Complex.I * (spConn (a n) z (ex j) : ℂ) * covS A φ j n z = _
        rw [spConn_ex]
        simp only [Dx, hA]
        ring
      simp only [covLap, Fin.sum_univ_two, h1]
    have hV : (lam / 2 : ℂ) * (1 + (-1) * (φ n z * conj (φ n z))) =
        (higgsV lam (φ n) z : ℂ) := by
      rw [Complex.mul_conj', higgsV]
      push_cast
      ring
    unfold rhsP
    rw [hd1 0 0 z hz, hd1 1 1 z hz, hV, ← hcl]
    unfold schrOp at h
    rw [hs] at h
    push_cast at h
    change _ = fderiv ℝ (φ n) z es
    linear_combination Complex.I * h - (fderiv ℝ (φ n) z es) * Complex.I_mul_I

/-! ### The `C²` limit -/

/-- The linear map with time derivative `v` and space derivatives `w`. -/
private noncomputable def lin : ℂ × ℂ × ℂ →L[ℝ] (HPlane →L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight p.1 +
        ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight p.2.1 +
        ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight p.2.2
      map_add' := fun p q => by
        refine ContinuousLinearMap.ext fun y => ?_
        simp only [Prod.fst_add, Prod.snd_add, add_apply,
          ContinuousLinearMap.smulRight_apply, smul_add]
        abel
      map_smul' := fun c p => by
        refine ContinuousLinearMap.ext fun y => ?_
        simp only [Prod.smul_fst, Prod.smul_snd, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, RingHom.id_apply, smul_add, smul_comm c] }

private theorem lin_apply (p : ℂ × ℂ × ℂ) (y : HPlane) :
    lin p y = y.1 • p.1 + y.2 0 • p.2.1 + y.2 1 • p.2.2 := rfl

private theorem lin_fderiv (f : HPlane → ℂ) (z : HPlane) :
    fderiv ℝ f z = lin (fderiv ℝ f z es, fderiv ℝ f z (ex 0), fderiv ℝ f z (ex 1)) := by
  refine ContinuousLinearMap.ext fun y => ?_
  have hy : y = y.1 • es + y.2 0 • ex 0 + y.2 1 • ex 1 := by
    refine Prod.ext (by simp [es, ex]) ?_
    ext i
    fin_cases i <;> simp [es, ex, e]
  conv_lhs => rw [hy]
  simp only [map_add, map_smul, lin_apply]

/-- The pointwise limit of a sequence. -/
noncomputable def limS (F : ℕ → HPlane → ℂ) (z : HPlane) : ℂ := limUnder atTop fun n => F n z

theorem UC.tendsto {F : ℕ → HPlane → ℂ} (h : UC T F) {z : HPlane} (hz : z ∈ slab T) :
    Tendsto (fun n => F n z) atTop (𝓝 (limS F z)) :=
  (h.cauchy.cauchySeq hz).tendsto_limUnder

theorem UC.tendstoUniformlyOn {F : ℕ → HPlane → ℂ} (h : UC T F) :
    TendstoUniformlyOn F (limS F) atTop (slab T) :=
  h.cauchy.tendstoUniformlyOn_of_tendsto fun _ hz => h.tendsto hz

theorem UC.continuousOn {F : ℕ → HPlane → ℂ} (h : UC T F) : ContinuousOn (limS F) (slab T) :=
  h.tendstoUniformlyOn.continuousOn
    (Eventually.of_forall fun n => (h.smooth n).continuousOn).frequently

/-- The `C¹` limit. -/
private theorem hasFDerivAt_limS {F : ℕ → HPlane → ℂ} (h : UC T F) (ht : UC T (Dt F))
    (hx : ∀ j, UC T (Dx j F)) {z : HPlane} (hz : z ∈ slab T) :
    HasFDerivAt (limS F) (lin (limS (Dt F) z, limS (Dx 0 F) z, limS (Dx 1 F) z)) z := by
  have hu : TendstoUniformlyOn (fun n y => (Dt F n y, Dx 0 F n y, Dx 1 F n y))
      (fun y => (limS (Dt F) y, limS (Dx 0 F) y, limS (Dx 1 F) y)) atTop (slab T) := by
    have h0 := (hx 0).tendstoUniformlyOn
    have h1 := (hx 1).tendstoUniformlyOn
    have h2 := ht.tendstoUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff] at h0 h1 h2 ⊢
    intro ε hε
    filter_upwards [h0 ε hε, h1 ε hε, h2 ε hε] with n a b c y hy
    simp only [Prod.dist_eq, max_lt_iff]
    exact ⟨c y hy, a y hy, b y hy⟩
  refine hasFDerivAt_of_tendstoUniformlyOn (isOpen_slab_picard T)
    (lin.uniformContinuous.comp_tendstoUniformlyOn hu) (fun n y hy => ?_)
    (fun y hy => h.tendsto hy) hz
  have := (differentiableAt_slab (h.smooth n) hy).hasFDerivAt
  rwa [lin_fderiv] at this

private theorem contDiffOn_one_limS {F : ℕ → HPlane → ℂ} (h : UC T F) (ht : UC T (Dt F))
    (hx : ∀ j, UC T (Dx j F)) : ContDiffOn ℝ 1 (limS F) (slab T) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_slab_picard T)]
  refine ⟨fun z hz => (hasFDerivAt_limS h ht hx hz).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.2 ?_⟩
  refine (lin.continuous.comp_continuousOn (ht.continuousOn.prodMk
    ((hx 0).continuousOn.prodMk (hx 1).continuousOn))).congr fun z hz => ?_
  exact (hasFDerivAt_limS h ht hx hz).fderiv

/-- The `C²` limit of a sequence whose derivatives `∂_t^i ∇^k`, `i + k ≤ 2`, converge
uniformly. -/
theorem c2_limit {F : ℕ → HPlane → ℂ} (h : SC T 2 F) (ht : SC T 1 (Dt F))
    (htt : SC T 0 (Dt (Dt F))) :
    ContDiffOn ℝ 2 (limS F) (slab T) ∧ ∀ z ∈ slab T, ∀ v : HPlane,
      Tendsto (fun n => fderiv ℝ (F n) z v) atTop (𝓝 (fderiv ℝ (limS F) z v)) ∧
        ∀ j, Tendsto (fun n => fderiv ℝ (fun y => fderiv ℝ (F n) y (ex j)) z v) atTop
          (𝓝 (fderiv ℝ (fun y => fderiv ℝ (limS F) y (ex j)) z v)) := by
  have u0 : UC T F := h.uc
  have ut : UC T (Dt F) := ht.uc
  have ux : ∀ j, UC T (Dx j F) := fun j => (h.dx j).uc
  have utt : UC T (Dt (Dt F)) := htt
  have utx : ∀ j, UC T (Dx j (Dt F)) := fun j => ht.dx j
  have uxt : ∀ j, UC T (Dt (Dx j F)) := fun j =>
    (utx j).congr fun n => dt_dx_eqOn u0.smooth j n
  have uxx : ∀ i j, UC T (Dx i (Dx j F)) := fun i j => (h.dx j).dx i
  have d0 := fun z (hz : z ∈ slab T) => hasFDerivAt_limS u0 ut ux hz
  have dX : ∀ j, ∀ z ∈ slab T, fderiv ℝ (limS F) z (ex j) = limS (Dx j F) z := by
    intro j z hz
    rw [(d0 z hz).fderiv, lin_apply]
    fin_cases j <;> simp [ex, e]
  have dT : ∀ z ∈ slab T, fderiv ℝ (limS F) z es = limS (Dt F) z := by
    intro z hz
    rw [(d0 z hz).fderiv, lin_apply]
    simp [es]
  refine ⟨?_, fun z hz v => ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_slab_picard T)]
    refine ⟨fun z hz => (d0 z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have c1 := contDiffOn_one_limS ut utt utx
    have c2 := fun j => contDiffOn_one_limS (ux j) (uxt j) (fun i => uxx i j)
    refine (lin.contDiff.comp_contDiffOn (c1.prodMk ((c2 0).prodMk (c2 1)))).congr fun z hz => ?_
    exact (d0 z hz).fderiv
  have key : ∀ {G : ℕ → HPlane → ℂ}, UC T G → UC T (Dt G) → (∀ j, UC T (Dx j G)) →
      Tendsto (fun n => fderiv ℝ (G n) z v) atTop (𝓝 (fderiv ℝ (limS G) z v)) := by
    intro G g0 gt gx
    rw [(hasFDerivAt_limS g0 gt gx hz).fderiv]
    have h1 := (gt.tendsto hz).prodMk_nhds
      (((gx 0).tendsto hz).prodMk_nhds ((gx 1).tendsto hz))
    have h2 := ((ContinuousLinearMap.apply ℝ ℂ v).comp lin).continuous.tendsto
      (limS (Dt G) z, limS (Dx 0 G) z, limS (Dx 1 G) z)
    refine (h2.comp h1).congr fun n => ?_
    change lin (Dt G n z, Dx 0 G n z, Dx 1 G n z) v = fderiv ℝ (G n) z v
    exact congrFun (congrArg DFunLike.coe (lin_fderiv (G n) z).symm) v
  refine ⟨key u0 ut ux, fun j => ?_⟩
  have he : EqOn (fun y => fderiv ℝ (limS F) y (ex j)) (limS (Dx j F)) (slab T) := dX j
  rw [show fderiv ℝ (fun y => fderiv ℝ (limS F) y (ex j)) z v = fderiv ℝ (limS (Dx j F)) z v from
    fderiv_eqOn_slab he v hz]
  exact key (ux j) (uxt j) fun i => uxx i j

end Magnetic.FiniteOrder
