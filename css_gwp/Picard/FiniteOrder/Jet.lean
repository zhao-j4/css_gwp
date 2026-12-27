module

public import css_gwp.Picard.FiniteOrder.Limit

/-!
# (CSS-DT) passes to limits of second order jets

Auxiliary file for Appendix C (`FiniteOrder`): smooth solutions of (CSS-DT) whose spatial
derivatives of order at most `4` converge uniformly on the slab converge to a `C²` solution.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-! ### The equations depend continuously on the second order jet -/

/-- `𝐃_j 𝐃_j φ` in terms of the derivatives of `a` and `φ`. -/
private theorem covD_covD {a : Pot} {φ : HPlane → ℂ} {z : HPlane} (j : Fin 2)
    (ha : DifferentiableAt ℝ (a j) z) (hφ : DifferentiableAt ℝ φ z)
    (hdφ : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (ex j)) z) :
    covD (spConn a) (ex j) (covD (spConn a) (ex j) φ) z =
      fderiv ℝ (fun y => fderiv ℝ φ y (ex j)) z (ex j) -
        Complex.I * ((fderiv ℝ (a j) z (ex j) : ℂ) * φ z + (a j z : ℂ) * fderiv ℝ φ z (ex j)) -
          Complex.I * (a j z : ℂ) * (fderiv ℝ φ z (ex j) - Complex.I * (a j z : ℂ) * φ z) := by
  have h : covD (spConn a) (ex j) φ =
      fun y => fderiv ℝ φ y (ex j) - Complex.I * ((a j y : ℂ) * φ y) := by
    funext y
    rw [covD, spConn_ex, mul_assoc]
  have h1 : HasFDerivAt (fun y => (a j y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (a j) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ha.hasFDerivAt
  have h2 := hdφ.hasFDerivAt.sub ((h1.mul hφ.hasFDerivAt).const_mul Complex.I)
  have h3 : fderiv ℝ (covD (spConn a) (ex j) φ) z (ex j) =
      fderiv ℝ (fun y => fderiv ℝ φ y (ex j)) z (ex j) -
        Complex.I * ((a j z : ℂ) * fderiv ℝ φ z (ex j) +
          φ z * (fderiv ℝ (a j) z (ex j) : ℂ)) := by
    rw [h]
    exact DFunLike.congr_fun h2.fderiv (ex j)
  change fderiv ℝ (covD (spConn a) (ex j) φ) z (ex j) -
    Complex.I * (spConn a z (ex j) : ℂ) * covD (spConn a) (ex j) φ z = _
  rw [h3, spConn_ex, h]
  ring

/-- The derivative of the Gauss tension field. -/
private theorem fderiv_gauss {a : Pot} {φ : HPlane → ℂ} {z : HPlane}
    (hφ : DifferentiableAt ℝ φ z)
    (h1 : DifferentiableAt ℝ (fun y => fderiv ℝ (a 1) y (ex 0)) z)
    (h0 : DifferentiableAt ℝ (fun y => fderiv ℝ (a 0) y (ex 1)) z) (v : HPlane) :
    fderiv ℝ (gaussField (spConn a) φ) z v =
      -((φ z).re * (fderiv ℝ φ z v).re + (φ z).im * (fderiv ℝ φ z v).im) -
        (fderiv ℝ (fun y => fderiv ℝ (a 1) y (ex 0)) z v -
          fderiv ℝ (fun y => fderiv ℝ (a 0) y (ex 1)) z v) := by
  have hre : HasFDerivAt (fun y => (φ y).re) (Complex.reCLM.comp (fderiv ℝ φ z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have him : HasFDerivAt (fun y => (φ y).im) (Complex.imCLM.comp (fderiv ℝ φ z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have h := ((((hasFDerivAt_const (1 : ℝ) z).sub ((hre.mul hre).add (him.mul him))).const_mul
    (1 / 2 : ℝ)).sub (h1.hasFDerivAt.sub h0.hasFDerivAt))
  have he : gaussField (spConn a) φ = fun y =>
      (1 / 2 : ℝ) * (1 - ((φ y).re * (φ y).re + (φ y).im * (φ y).im)) -
        (fderiv ℝ (a 1) y (ex 0) - fderiv ℝ (a 0) y (ex 1)) := by
    rw [gaussField_spConn]
    funext y
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [he]
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, zero_apply, smul_eq_mul]
  ring

/-- The values of `(a, φ)` and of their derivatives of order at most `2` at a point. -/
private structure Jet where
  a : Fin 2 → ℝ
  da : Fin 2 → ℝ
  dax : Fin 2 → Fin 2 → ℝ
  dda : Fin 2 → Fin 2 → Fin 2 → ℝ
  p : ℂ
  pt : ℂ
  dp : Fin 2 → ℂ
  ddp : Fin 2 → ℂ

/-- `schrOp` in terms of the jet. -/
private noncomputable def eqS (lam : ℝ) (J : Jet) : ℂ :=
  Complex.I * J.pt +
    ∑ j, (J.ddp j - Complex.I * ((J.dax j j : ℂ) * J.p + (J.a j : ℂ) * J.dp j) -
      Complex.I * (J.a j : ℂ) * (J.dp j - Complex.I * (J.a j : ℂ) * J.p)) +
    ((∑ j, J.dax j j) + lam / 2 * (1 - (J.p.re * J.p.re + J.p.im * J.p.im)) : ℝ) * J.p

/-- `current` in terms of the jet. -/
private noncomputable def curE (J : Jet) (k : Fin 2) : ℝ :=
  (conj J.p * (J.dp k - Complex.I * (J.a k : ℂ) * J.p)).im

/-- `moment` in terms of the jet. -/
private noncomputable def momE (J : Jet) (k : Fin 2) : ℝ :=
  (conj J.p * (J.dp k - Complex.I * (J.a k : ℂ) * J.p)).re

/-- `∂_l G` in terms of the jet. -/
private noncomputable def dgE (J : Jet) (l : Fin 2) : ℝ :=
  -(J.p.re * (J.dp l).re + J.p.im * (J.dp l).im) - (J.dda 1 0 l - J.dda 0 1 l)

/-- The difference of the two sides of the heat equation in terms of the jet. -/
private noncomputable def eqH (J : Jet) (j : Fin 2) : ℝ :=
  J.da j - ∑ l, J.dda j l l -
    ((-∑ k, eps j k * curE J k + momE J j) + dgE J j + ∑ l, eps l j * (momE J l + dgE J l))

private noncomputable def jet (a : Pot) (φ : HPlane → ℂ) (z : HPlane) : Jet where
  a j := a j z
  da j := fderiv ℝ (a j) z es
  dax j k := fderiv ℝ (a j) z (ex k)
  dda j i l := fderiv ℝ (fun y => fderiv ℝ (a j) y (ex i)) z (ex l)
  p := φ z
  pt := fderiv ℝ φ z es
  dp j := fderiv ℝ φ z (ex j)
  ddp j := fderiv ℝ (fun y => fderiv ℝ φ y (ex j)) z (ex j)

/-- For `C²` fields (CSS-DT) is an equation for the second order jet. -/
private theorem solves_iff {T lam : ℝ} {a : Pot} {φ : HPlane → ℂ}
    (ha : ∀ k, ContDiffOn ℝ 2 (a k) (slab T)) (hφ : ContDiffOn ℝ 2 φ (slab T)) {z : HPlane}
    (hz : z ∈ slab T) :
    SolvesCSSDT lam a φ z ↔ eqS lam (jet a φ z) = 0 ∧ ∀ j, eqH (jet a φ z) j = 0 := by
  have hn : slab T ∈ 𝓝 z := (isOpen_slab_picard T).mem_nhds hz
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F},
      ContDiffOn ℝ 2 f (slab T) → DifferentiableAt ℝ f z := fun hf =>
    (hf.contDiffAt hn).differentiableAt two_ne_zero
  have hdd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F},
      ContDiffOn ℝ 2 f (slab T) → ∀ v : HPlane,
        DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := fun hf v =>
    (((hf.contDiffAt hn).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hS : schrOp a (higgsV lam φ) φ z = eqS lam (jet a φ z) := by
    have h1 : ∀ j, covD (spConn a) (ex j) (covD (spConn a) (ex j) φ) z = _ := fun j =>
      covD_covD j (hd (ha j)) (hd hφ) (hdd hφ (ex j))
    have h2 : higgsV lam φ z =
        lam / 2 * (1 - ((φ z).re * (φ z).re + (φ z).im * (φ z).im)) := by
      rw [higgsV, Complex.sq_norm, Complex.normSq_apply]
    rw [schrOp, covLap, sdiv_eq_sum_fderiv (fun k => hd (ha k)), h2]
    simp only [h1]
    rfl
  have hH : ∀ j, fderiv ℝ (a j) z es - lap ex (a j) z -
      dtSource a φ (gaussField (spConn a) φ) j z = eqH (jet a φ z) j := by
    intro j
    have hg : ∀ l, fderiv ℝ (gaussField (spConn a) φ) z (ex l) = dgE (jet a φ z) l := fun l =>
      fderiv_gauss (hd hφ) (hdd (ha 1) (ex 0)) (hdd (ha 0) (ex 1)) (ex l)
    have hcur : ∀ k, current (spConn a) φ (ex k) z = curE (jet a φ z) k := fun k => by
      simp only [current, covD, spConn_ex, curE, jet]
    have hmom : ∀ k, moment a φ k z = momE (jet a φ z) k := fun k => by
      simp only [moment, covD, spConn_ex, momE, jet]
    simp only [dtSource, fluxK, hg, hcur, hmom]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hS ▸ h1, fun j => ?_⟩
    rw [← hH, h2 j, sub_self]
  · rintro ⟨h1, h2⟩
    refine ⟨hS.trans h1, fun j => ?_⟩
    have h := h2 j
    rw [← hH, sub_eq_zero] at h
    exact h

/-- Solutions of (CSS-DT) pass to limits of their second order jets. -/
theorem exists_limit_solution {T lam : ℝ} {a : ℕ → Pot} {φ : ℕ → HPlane → ℂ}
    (ha : ∀ n k, ContDiffOn ℝ ∞ (a n k) (slab T)) (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) (slab T))
    (heq : ∀ n, ∀ z ∈ slab T, SolvesCSSDT lam (a n) (φ n) z)
    (hA : ∀ k, SC T 4 fun n z => (a n k z : ℂ)) (hP : SC T 4 φ) :
    ∃ (b : Pot) (ψ : HPlane → ℂ), (∀ k, ContDiffOn ℝ 2 (b k) (slab T)) ∧
      ContDiffOn ℝ 2 ψ (slab T) ∧ (∀ z ∈ slab T, SolvesCSSDT lam b ψ z) ∧
      ∀ z ∈ slab T, (∀ k, Tendsto (fun n => (a n k z : ℂ)) atTop (𝓝 (b k z : ℂ))) ∧
        Tendsto (fun n => φ n z) atTop (𝓝 (ψ z)) := by
  set A : Fin 2 → ℕ → HPlane → ℂ := fun k n z => (a n k z : ℂ) with hAd
  -- the time derivatives
  have h1 := calc_rhs (lam := lam) (isCalc_SC T) hA hP
  have hAt : ∀ j, SC T 2 (Dt (A j)) := fun j =>
    (h1.1 j).congr fun n z hz => (dt_eq_rhs ha hφ heq n hz).1 j
  have hPt : SC T 2 (Dt φ) := h1.2.congr fun n z hz => (dt_eq_rhs ha hφ heq n hz).2
  have h2 := calc_rhs (lam := lam) (isCalc_QC T) (fun j => ⟨hA j, hAt j⟩) ⟨hP, hPt⟩
  have hAtt : ∀ j, SC T 0 (Dt (Dt (A j))) := fun j =>
    (h2.1 j).2.congr fun n =>
      fderiv_eqOn_slab (fun z hz => (dt_eq_rhs ha hφ heq n hz).1 j) es
  have hPtt : SC T 0 (Dt (Dt φ)) := h2.2.2.congr fun n =>
    fderiv_eqOn_slab (fun z hz => (dt_eq_rhs ha hφ heq n hz).2) es
  have cA := fun k => c2_limit (hA k).mono.mono (hAt k).mono (hAtt k)
  have cP := c2_limit hP.mono.mono hPt.mono hPtt
  set b : Pot := fun k z => (limS (A k) z).re with hb
  set ψ : HPlane → ℂ := limS φ with hψ
  have hbs : ∀ k, ContDiffOn ℝ 2 (b k) (slab T) := fun k =>
    Complex.reCLM.contDiff.comp_contDiffOn (cA k).1
  -- convergence of the jets
  have hjet : ∀ z ∈ slab T, ∀ k,
      Tendsto (fun n => a n k z) atTop (𝓝 (b k z)) ∧
      (∀ v, Tendsto (fun n => fderiv ℝ (a n k) z v) atTop (𝓝 (fderiv ℝ (b k) z v))) ∧
      ∀ i v, Tendsto (fun n => fderiv ℝ (fun y => fderiv ℝ (a n k) y (ex i)) z v) atTop
        (𝓝 (fderiv ℝ (fun y => fderiv ℝ (b k) y (ex i)) z v)) := by
    intro z hz k
    have hre : ∀ {g : HPlane → ℂ} {y : HPlane} (v : HPlane), DifferentiableAt ℝ g y →
        fderiv ℝ (fun w => (g w).re) y v = (fderiv ℝ g y v).re := by
      intro g y v hg
      have h : HasFDerivAt (fun w => (g w).re) (Complex.reCLM.comp (fderiv ℝ g y)) y :=
        Complex.reCLM.hasFDerivAt.comp y hg.hasFDerivAt
      exact DFunLike.congr_fun h.fderiv v
    have hLd : ∀ y ∈ slab T, DifferentiableAt ℝ (limS (A k)) y := fun y hy =>
      ((cA k).1.contDiffAt ((isOpen_slab_picard T).mem_nhds hy)).differentiableAt two_ne_zero
    have hLdd : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ (limS (A k)) y (ex i)) z := fun i =>
      ((((cA k).1.contDiffAt ((isOpen_slab_picard T).mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hAsm : ∀ n, ContDiffOn ℝ ∞ (A k n) (slab T) := fun n => (hA k).uc.smooth n
    have han : ∀ n, a n k = fun w => (A k n w).re := fun n => by
      funext w; simp only [hAd, Complex.ofReal_re]
    have d1 : ∀ n, ∀ y ∈ slab T, ∀ v, fderiv ℝ (a n k) y v = (fderiv ℝ (A k n) y v).re :=
      fun n y hy v => by
        rw [han n]; exact hre v (differentiableAt_slab (hAsm n) hy)
    have d2 : ∀ y ∈ slab T, ∀ v, fderiv ℝ (b k) y v = (fderiv ℝ (limS (A k)) y v).re :=
      fun y hy v => hre v (hLd y hy)
    have hcont := Complex.continuous_re
    refine ⟨?_, fun v => ?_, fun i v => ?_⟩
    · have h := (hcont.tendsto _).comp ((hA k).uc.tendsto hz)
      exact h.congr fun n => by rw [han n]; rfl
    · rw [d2 z hz]
      exact ((hcont.tendsto _).comp ((cA k).2 z hz v).1).congr fun n => (d1 n z hz v).symm
    · have e1 : ∀ n, fderiv ℝ (fun y => fderiv ℝ (a n k) y (ex i)) z v =
          (fderiv ℝ (fun y => fderiv ℝ (A k n) y (ex i)) z v).re := fun n => by
        have h : (fun y => fderiv ℝ (a n k) y (ex i)) =ᶠ[𝓝 z]
            fun y => (fderiv ℝ (A k n) y (ex i)).re := by
          filter_upwards [(isOpen_slab_picard T).mem_nhds hz] with y hy
          exact d1 n y hy (ex i)
        rw [h.fderiv_eq]
        exact hre v (differentiableAt_slab (contDiffOn_dir (hAsm n) (ex i)) hz)
      have e2 : fderiv ℝ (fun y => fderiv ℝ (b k) y (ex i)) z v =
          (fderiv ℝ (fun y => fderiv ℝ (limS (A k)) y (ex i)) z v).re := by
        have h : (fun y => fderiv ℝ (b k) y (ex i)) =ᶠ[𝓝 z]
            fun y => (fderiv ℝ (limS (A k)) y (ex i)).re := by
          filter_upwards [(isOpen_slab_picard T).mem_nhds hz] with y hy
          exact d2 y hy (ex i)
        rw [h.fderiv_eq]
        exact hre v (hLdd i)
      rw [e2]
      exact ((hcont.tendsto _).comp (((cA k).2 z hz v).2 i)).congr fun n => (e1 n).symm
  refine ⟨b, ψ, hbs, cP.1, fun z hz => ?_, fun z hz => ⟨fun k => ?_, hP.uc.tendsto hz⟩⟩
  swap
  · exact (Complex.continuous_ofReal.tendsto _).comp (hjet z hz k).1
  have han2 : ∀ n k, ContDiffOn ℝ 2 (a n k) (slab T) := fun n k =>
    (ha n k).of_le (by norm_cast)
  have hφ2 : ∀ n, ContDiffOn ℝ 2 (φ n) (slab T) := fun n => (hφ n).of_le (by norm_cast)
  have hn := fun n => (solves_iff (han2 n) (hφ2 n) hz).1 (heq n z hz)
  refine (solves_iff hbs cP.1 hz).2 ?_
  have t0 : ∀ k, Tendsto (fun n => ((jet (a n) (φ n) z).a k)) atTop (𝓝 ((jet b ψ z).a k)) :=
    fun k => (hjet z hz k).1
  have t1 : ∀ k, Tendsto (fun n => ((jet (a n) (φ n) z).da k)) atTop (𝓝 ((jet b ψ z).da k)) :=
    fun k => (hjet z hz k).2.1 es
  have t2 : ∀ k i, Tendsto (fun n => ((jet (a n) (φ n) z).dax k i)) atTop
      (𝓝 ((jet b ψ z).dax k i)) := fun k i => (hjet z hz k).2.1 (ex i)
  have t3 : ∀ k i l, Tendsto (fun n => ((jet (a n) (φ n) z).dda k i l)) atTop
      (𝓝 ((jet b ψ z).dda k i l)) := fun k i l => (hjet z hz k).2.2 i (ex l)
  have s0 : Tendsto (fun n => (jet (a n) (φ n) z).p) atTop (𝓝 (jet b ψ z).p) :=
    hP.uc.tendsto hz
  have s1 : Tendsto (fun n => (jet (a n) (φ n) z).pt) atTop (𝓝 (jet b ψ z).pt) :=
    (cP.2 z hz es).1
  have s2 : ∀ k, Tendsto (fun n => (jet (a n) (φ n) z).dp k) atTop (𝓝 ((jet b ψ z).dp k)) :=
    fun k => (cP.2 z hz (ex k)).1
  have s3 : ∀ k, Tendsto (fun n => (jet (a n) (φ n) z).ddp k) atTop (𝓝 ((jet b ψ z).ddp k)) :=
    fun k => (cP.2 z hz (ex k)).2 k
  have c0 : ∀ k, Tendsto (fun n => (((jet (a n) (φ n) z).a k : ℝ) : ℂ)) atTop
      (𝓝 (((jet b ψ z).a k : ℝ) : ℂ)) := fun k =>
    (Complex.continuous_ofReal.tendsto _).comp (t0 k)
  have c2 : ∀ k i, Tendsto (fun n => (((jet (a n) (φ n) z).dax k i : ℝ) : ℂ)) atTop
      (𝓝 (((jet b ψ z).dax k i : ℝ) : ℂ)) := fun k i =>
    (Complex.continuous_ofReal.tendsto _).comp (t2 k i)
  have re0 := (Complex.continuous_re.tendsto _).comp s0
  have im0 := (Complex.continuous_im.tendsto _).comp s0
  have hS : Tendsto (fun n => eqS lam (jet (a n) (φ n) z)) atTop (𝓝 (eqS lam (jet b ψ z))) := by
    unfold eqS
    refine ((s1.const_mul _).add (tendsto_finsetSum _ fun j _ => ?_)).add
      (((Complex.continuous_ofReal.tendsto _).comp ((tendsto_finsetSum _ fun j _ => t2 j j).add
        ((((re0.mul re0).add (im0.mul im0)).const_sub 1).const_mul (lam / 2)))).mul s0)
    exact ((s3 j).sub ((((c2 j j).mul s0).add ((c0 j).mul (s2 j))).const_mul _)).sub
      (((c0 j).const_mul _).mul ((s2 j).sub (((c0 j).const_mul _).mul s0)))
  have hpr : ∀ k, Tendsto (fun n => conj (jet (a n) (φ n) z).p * ((jet (a n) (φ n) z).dp k -
      Complex.I * ((jet (a n) (φ n) z).a k : ℂ) * (jet (a n) (φ n) z).p)) atTop
      (𝓝 (conj (jet b ψ z).p * ((jet b ψ z).dp k -
        Complex.I * ((jet b ψ z).a k : ℂ) * (jet b ψ z).p))) := fun k =>
    ((Complex.continuous_conj.tendsto _).comp s0).mul
      ((s2 k).sub (((c0 k).const_mul _).mul s0))
  have hcur : ∀ k, Tendsto (fun n => curE (jet (a n) (φ n) z) k) atTop
      (𝓝 (curE (jet b ψ z) k)) := fun k => (Complex.continuous_im.tendsto _).comp (hpr k)
  have hmom : ∀ k, Tendsto (fun n => momE (jet (a n) (φ n) z) k) atTop
      (𝓝 (momE (jet b ψ z) k)) := fun k => (Complex.continuous_re.tendsto _).comp (hpr k)
  have hdg : ∀ l, Tendsto (fun n => dgE (jet (a n) (φ n) z) l) atTop
      (𝓝 (dgE (jet b ψ z) l)) := fun l =>
    ((re0.mul ((Complex.continuous_re.tendsto _).comp (s2 l))).add
      (im0.mul ((Complex.continuous_im.tendsto _).comp (s2 l)))).neg.sub
      ((t3 1 0 l).sub (t3 0 1 l))
  refine ⟨tendsto_nhds_unique hS
    (tendsto_const_nhds.congr fun n => (hn n).1.symm), fun j => ?_⟩
  have hH : Tendsto (fun n => eqH (jet (a n) (φ n) z) j) atTop (𝓝 (eqH (jet b ψ z) j)) := by
    unfold eqH
    exact ((t1 j).sub (tendsto_finsetSum _ fun l _ => t3 j l l)).sub
      ((((tendsto_finsetSum _ fun k _ => (hcur k).const_mul _).neg.add (hmom j)).add
        (hdg j)).add (tendsto_finsetSum _ fun l _ => ((hmom l).add (hdg l)).const_mul _))
  exact tendsto_nhds_unique hH (tendsto_const_nhds.congr fun n => ((hn n).2 j).symm)

end Magnetic.FiniteOrder
