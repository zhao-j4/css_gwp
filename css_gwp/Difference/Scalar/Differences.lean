module

public import css_gwp.Difference.Defs
import css_gwp.Difference.Scalar.Potential
import css_gwp.Difference.Scalar.Shift
import css_gwp.Gauge.Potentials.DivX
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.Main.Transfer
import css_gwp.Caloric.MagneticDiff
import css_gwp.Caloric.MagneticPotential
import css_gwp.Caloric.TraceMap.Gradient
import css_gwp.Caloric.DivCurl
import css_gwp.Caloric.SmoothExt
import Mathlib.Analysis.Complex.ExponentialBounds
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The differences `δ𝐃^{(n)}φ(S)`, `1 ≤ n ≤ 4`

The weak distance controls only `M + 1 ≥ 2` derivatives of `δφ` at `s = S`. Parabolic smoothing
from heat-time `S/4` gives the derivatives of order up to four.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- For `s ∈ [S/4, S)`, `‖δ𝐃φ(s)‖₂` is controlled by its value at `S`, the third derivatives in
`L²_{ds/s}` and the difference of the initial magnetic fields. -/
private theorem exists_jetDiff_one_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (B B' : HConn) (ψ ψ' : HPlane → ℂ), IsSmoothExt lam S X B ψ →
    IsSmoothExt lam S X' B' ψ' → ∀ s ∈ Ico (S / 4) S,
    jetDiff B B' 1 2 ψ ψ' s ≤ C * (jetDiff B B' 1 2 ψ ψ' S +
      scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 3 2 ψ ψ') +
      eLpNorm (fun x => X.F x - X'.F x) 2 volume) := by
  obtain ⟨C, hC⟩ := covD_diff_log
  set c : ℝ≥0 := ((S / 4) ^ (-(1 / 2) : ℝ)).toNNReal with hc
  set l : ℝ≥0 := (Real.log 4 ^ (1 / 2 : ℝ)).toNNReal with hl
  refine ⟨C * (1 + l * c), fun X X' B B' ψ ψ' h h' s hs => ?_⟩
  have hs0 : 0 < s := (by positivity : (0 : ℝ) < S / 4).trans_le hs.1
  refine (hC lam S X X' B B' ψ ψ' s hlam h h' ⟨hs0, hs.2.le⟩).trans ?_
  obtain ⟨T1, hT1, f1⟩ := h.flow
  obtain ⟨T2, hT2, f2⟩ := h'.flow
  set T := min T1 T2 with hT
  have hST : S < T := lt_min hT1 hT2
  have g := f1.mono (min_le_left T1 T2)
  have g' := f2.mono (min_le_right T1 T2)
  have hm : AEMeasurable (parNormDiff B B' 0 3 2 ψ ψ') (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNormDiff g.ym.smooth g'.ym.smooth g.smooth g'.smooth _ _ _).mono_set
      (Ioo_subset_Ioo_right hST.le)
  have hsub : Ioo s S ⊆ Ioo 0 S := Ioo_subset_Ioo_left hs0.le
  have hlog : ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ l := by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ?_ ?_ (by norm_num))
    · exact Real.log_nonneg ((one_le_div hs0).2 hs.2.le)
    · refine Real.log_le_log (div_pos hS hs0) ((div_le_iff₀ hs0).2 ?_)
      linarith [hs.1]
  have hsc : scaleNorm (Ioo s S) 2 (parNormDiff B B' (-(1 / 2)) 3 2 ψ ψ') ≤
      c * scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 3 2 ψ ψ') := by
    have hm' : AEMeasurable (parNormDiff B B' (-(1 / 2)) 3 2 ψ ψ') (volume.restrict (Ioo s S)) :=
      (aemeasurable_parNormDiff g.ym.smooth g'.ym.smooth g.smooth g'.smooth _ _ _).mono_set
        (hsub.trans (Ioo_subset_Ioo_right hST.le))
    refine (scaleNorm_mono measurableSet_Ioo (g := fun r => c * parNormDiff B B' 0 3 2 ψ ψ' r)
      hm' fun r hr => ?_).trans ((scaleNorm_const_mul_le c (hm.mono_set hsub)).trans
        (mul_le_mul' le_rfl (scaleNorm_mono_set hsub _ _)))
    have hr0 : 0 < r := hs0.trans hr.1
    unfold parNormDiff
    rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [show (c : ℝ≥0∞) = ENNReal.ofReal ((S / 4) ^ (-(1 / 2) : ℝ)) from rfl,
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_add hr0, zero_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) (hs.1.trans hr.1.le) (by norm_num))
      (by positivity))
  refine le_trans (mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl
    (mul_le_mul' hlog hsc)) le_rfl)) ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  set a := jetDiff B B' 1 2 ψ ψ' S
  set b := scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 3 2 ψ ψ')
  set d := eLpNorm (fun x => X.F x - X'.F x) 2 volume
  have e : ((1 + l * c : ℝ≥0) : ℝ≥0∞) * (a + b + d) =
      (a + l * (c * b) + d) + ((l : ℝ≥0∞) * c * a + b + (l : ℝ≥0∞) * c * d) := by
    push_cast
    ring
  rw [e]
  exact le_self_add

/-- **The differences of the derivatives of `φ` at `s = S`** up to order four. -/
theorem exists_planeNormDiff_end_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ)
    (hN : 2 ≤ N) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 → ∀ n ≤ 3,
    planeNormDiff (A.slice t S) (A'.slice t S) (n + 1) 2 (dslice φ t S) (dslice φ' t S) ≤
      C * ENNReal.ofReal (1 + t) * ENNReal.ofReal (Real.log (S / s₀)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S (X t 0) (X' t 0) (A.slice t)
          (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨Kp, hKp⟩ := exists_eLpNorm_four_pot_le hlam hS
  obtain ⟨Cs, hCs⟩ := exists_jetDiff_end_le (S := S) hlam
  obtain ⟨Cv, hCv⟩ := exists_jetDiff_one_le hlam hS
  obtain ⟨C4, h4⟩ := conn_diff_L4 (S := S) hlam N M
  obtain ⟨Cm, hm⟩ := magField_diff_weighted (S := S) hlam N M
  obtain ⟨CA, hCA⟩ := distA_le_distE0 (S := S) hlam N M
  obtain ⟨Cg, hCg⟩ := eLpNorm_grad_le_div_curl
  set w : ℝ≥0 := ((S / 4) ^ (-(1 / 8) : ℝ)).toNNReal with hw
  set KV : ℝ≥0 := Cv * (2 + CA) with hKV
  set KG : ℝ≥0 := Cg * (w * Cm + 4) with hKG
  set K : ℝ≥0 := Cs * (1 + 2 * Kp) * (KV + w * Cm + C4 + KG) with hK
  refine ⟨K + 1, fun T A A' φ φ' X X' t s₀ h h' hA hA' hdiv hdiv' ht hs₀ hsS n hn => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI := Ioo_subset_Icc_self ht
  obtain ⟨B, ψ, hext, -, hq⟩ := h.exists_sliceGauge hlam hT hS htI
  obtain ⟨B', ψ', hext', -, hq'⟩ := h'.exists_sliceGauge hlam hT hS htI
  have hq := hq hA.caloric
  have hq' := hq' hA'.caloric
  set d := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hd
  have hde : distE0 N M S (X t 0) (X' t 0) B B' ψ ψ' = d := hq.distE0_eq hq' hS _ _ _ _
  have hlog : 1 ≤ Real.log (S / s₀) := by
    have h1 : Real.exp 1 ≤ S / s₀ := by
      rw [le_div_iff₀ hs₀]
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 1 * s₀ ≤ 1000 * s₀ :=
        mul_le_mul_of_nonneg_right (by linarith) hs₀.le
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  set L := ENNReal.ofReal (Real.log (S / s₀)) with hL
  set τ := ENNReal.ofReal (1 + t) with hτ
  set ρ := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hρ
  have hL1 : 1 ≤ L := ENNReal.one_le_ofReal.2 hlog
  have hτ1 : 1 ≤ τ := ENNReal.one_le_ofReal.2 (by linarith [ht.1])
  have hρ0 : ρ ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs₀ _)).ne'
  rcases eq_or_ne d ⊤ with hdt | hdt
  · have h1 : ((K + 1 : ℝ≥0) : ℝ≥0∞) * τ * L ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simp) (zero_lt_one.trans_le hτ1).ne')
        (zero_lt_one.trans_le hL1).ne'
    rw [hdt, add_top, ENNReal.mul_top h1]
    exact le_top
  set E : ℝ≥0∞ := L * (ρ + d) with hE
  have hdE : d ≤ E := le_add_self.trans (le_mul_of_one_le_left' hL1)
  have hS4 : S / 4 ∈ Ioc 0 S := ⟨by positivity, by linarith⟩
  have hS' : S ∈ Ioc 0 S := right_mem_Ioc.2 hS
  -- the difference of the initial magnetic fields
  have hF0 : eLpNorm (fun x => (X t 0).F x - (X' t 0).F x) 2 volume ≤ CA * E := by
    have e : (fun x => (X t 0).F x - (X' t 0).F x) =
        (fun x => (X t 0).da 0 1 x - (X' t 0).da 0 1 x) -
          fun x => (X t 0).da 1 0 x - (X' t 0).da 1 0 x := by
      funext x
      simp only [FEConfig.F, Pi.sub_apply]
      ring
    have h1 : eLpNorm (fun x => (X t 0).F x - (X' t 0).F x) 2 volume ≤
        distA (X t 0) (X' t 0) := by
      rw [e]
      refine (eLpNorm_sub_le one_le_two).trans (le_trans ?_ le_add_self)
      simp only [Fin.sum_univ_two]
      exact add_le_add le_add_self le_self_add
    refine h1.trans ((hCA _ _ B B' ψ ψ' s₀ hext hext' hs₀ hsS).trans ?_)
    rw [hde, mul_assoc]
    refine mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  -- the terms of the distance
  have hj1 : jetDiff B B' 1 2 ψ ψ' S ≤ d := by
    rw [← hde]
    unfold distE0
    refine le_trans ?_ (le_add_right (le_add_right (le_add_left le_rfl)))
    exact Finset.single_le_sum (f := fun m => jetDiff B B' (m + 1) 2 ψ ψ' S)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos M))
  have hj3 : scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 3 2 ψ ψ') ≤ d := by
    rw [← hde]
    unfold distE0
    refine le_trans ?_ (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
    exact Finset.single_le_sum
      (f := fun m => scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 (m + 1) 2 ψ ψ'))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : 2 < N + 2))
  set V : ℝ≥0∞ := KV * E with hV
  have hVb : ∀ s ∈ Ico (S / 4) S, jetDiff B B' 1 2 ψ ψ' s ≤ V := by
    intro s hs
    refine (hCv _ _ B B' ψ ψ' hext hext' s hs).trans ?_
    rw [hV, hKV, ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine (add_le_add (add_le_add (hj1.trans hdE) (hj3.trans hdE)) hF0).trans (le_of_eq ?_)
    push_cast
    ring
  -- the connections at heat-time `S / 4`
  have hpot : ∀ (k : Fin 2), (fun x : Plane => B (S / 4, x) (ex k)) = A.pot t (S / 4) k := by
    intro k
    funext x
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (e k)) (congrFun (hq.eq_a _ hS4) x)
  have hpot' : ∀ (k : Fin 2), (fun x : Plane => B' (S / 4, x) (ex k)) = A'.pot t (S / 4) k := by
    intro k
    funext x
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (e k)) (congrFun (hq'.eq_a _ hS4) x)
  have hpd : ∀ (k : Fin 2), (fun x : Plane => B (S / 4, x) (ex k) - B' (S / 4, x) (ex k)) =
      fun x => A.pot t (S / 4) k x - A'.pot t (S / 4) k x := by
    intro k
    funext x
    rw [congrFun (hpot k) x, congrFun (hpot' k) x]
  set β : ℝ≥0 := 2 * Kp * (1 + t).toNNReal with hβ
  have hβb : ∑ k, (eLpNorm (fun x : Plane => B (S / 4, x) (ex k)) 4 volume +
      eLpNorm (fun x : Plane => B' (S / 4, x) (ex k)) 4 volume) ≤ β := by
    simp only [hpot, hpot']
    rw [Finset.sum_add_distrib]
    have hI : S / 4 ∈ Icc 0 S := Ioc_subset_Icc_self hS4
    refine (add_le_add (hKp T A φ X t _ h hA hdiv ht hI)
      (hKp T A' φ' X' t _ h' hA' hdiv' ht hI)).trans (le_of_eq ?_)
    have e : (β : ℝ≥0∞) = 2 * Kp * τ := by
      rw [hβ]
      push_cast
      rfl
    rw [e]
    ring
  set α : ℝ≥0∞ := C4 * d with hα
  have hαb : ∑ k, eLpNorm (fun x : Plane => B (S / 4, x) (ex k) - B' (S / 4, x) (ex k)) 4
      volume ≤ α := by
    have h1 := h4 _ _ B B' ψ ψ' hext hext'
    rw [hde] at h1
    refine le_trans ?_ (le_add_self.trans h1)
    exact le_supNorm (g := fun s => ∑ k, eLpNorm (fun x : Plane =>
      B (s, x) (ex k) - B' (s, x) (ex k)) 4 volume) (I := Ioc 0 S) hS4
  set δ : ℝ≥0∞ := w * (Cm * d) with hδ
  have hδb : eLpNorm (fun x : Plane => magField B (S / 4, x) - magField B' (S / 4, x)) 2
      volume ≤ δ := by
    have h1 := (le_supNorm (g := fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
      eLpNorm (fun x : Plane => magField B (s, x) - magField B' (s, x)) 2 volume)
      (I := Ioc 0 S) hS4).trans (hm _ _ B B' ψ ψ' hext hext')
    rw [hde] at h1
    have e : (w : ℝ≥0∞) * ENNReal.ofReal ((S / 4) ^ (1 / 8 : ℝ)) = 1 := by
      rw [show (w : ℝ≥0∞) = ENNReal.ofReal ((S / 4) ^ (-(1 / 8) : ℝ)) from rfl,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h1)
    rw [← mul_assoc, e, one_mul]
  -- the gradient of the difference of the connections
  set a : Fin 2 → Plane → ℝ := fun k x => A.pot t (S / 4) k x - A'.pot t (S / 4) k x with ha
  have hsm : ∀ {P : DConn} {χ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig}, IsSmoothDP lam T S P χ Y →
      ∀ s ∈ Icc 0 S, ∀ k : Fin 2, ContDiff ℝ ∞ (P.pot t s k) := fun hP s hs k =>
    contDiff_slice_box (hP.smooth_A.clm_apply (contDiffOn_const (c := dx k))) hs htI
  have hSI : S / 4 ∈ Icc 0 S := Ioc_subset_Icc_self hS4
  have hSS : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have has : ∀ k, ContDiff ℝ ∞ (a k) := fun k => (hsm h _ hSI k).sub (hsm h' _ hSI k)
  have ha4 : ∀ k, MemLp (a k) 4 volume := by
    intro k
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
    have h1 : eLpNorm (a k) 4 volume ≤ α := by
      refine le_trans ?_ hαb
      refine le_trans (le_of_eq (by rw [hpd k])) (Finset.single_le_sum
        (f := fun k => eLpNorm (fun x : Plane => B (S / 4, x) (ex k) - B' (S / 4, x) (ex k)) 4
          volume) (fun _ _ => zero_le) (Finset.mem_univ k))
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hdt.lt_top)
  have hgrad : ∑ j, ∑ k, eLpNorm (fun x => fderiv ℝ (a k) x (e j)) 2 volume ≤ KG * E := by
    have h1 := hCg a (fun j k x => fderiv ℝ (a k) x (e j)) ha4 fun j k =>
      hasWeakDeriv_of_contDiffOn isOpen_univ ((has k).of_le (by simp)).contDiffOn (e j)
    refine h1.trans ?_
    rw [hKG, ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hcurl : (fun x => fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1)) =
        fun x => magField B (S / 4, x) - magField B' (S / 4, x) := by
      funext x
      have m : ∀ {P : DConn} {Q : HConn} {ξ : HPlane → ℂ} {χ : DSpace → ℂ},
          IsSliceEq S Q ξ (P.slice t) (dslice χ t) →
          magField Q (S / 4, x) = fderiv ℝ (P.pot t (S / 4) 1) x (e 0) -
            fderiv ℝ (P.pot t (S / 4) 0) x (e 1) := by
        intro P Q ξ χ hQ
        obtain ⟨T1, hT1, hB, -⟩ := hQ.flow
        have hz : ((S / 4, x) : HPlane) ∈ slab T1 := ⟨⟨hS4.1, hS4.2.trans_lt hT1⟩, mem_univ x⟩
        have hd : DifferentiableAt ℝ Q (S / 4, x) :=
          (hB.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt (by simp)
        have f : ∀ k j : Fin 2, fderiv ℝ (fun y => Q y (ex k)) (S / 4, x) (ex j) =
            fderiv ℝ (P.pot t (S / 4) k) x (e j) := by
          intro k j
          have h1 := fderiv_slice (s := S / 4) (f := fun y => Q y (ex k)) (x := x)
            (hd.clm_apply (differentiableAt_const _)) (e j)
          have e2 : (fun y : Plane => Q (S / 4, y) (ex k)) = P.pot t (S / 4) k := by
            funext y
            exact congrArg (fun L : Plane →L[ℝ] ℝ => L (e k)) (congrFun (hQ.eq_a _ hS4) y)
          rw [e2] at h1
          exact h1.symm
        unfold magField curv
        rw [f, f]
      rw [m hq, m hq']
      simp only [ha]
      rw [fderiv_fun_sub ((hsm h _ hSI 1).differentiable (by simp) x)
          ((hsm h' _ hSI 1).differentiable (by simp) x),
        fderiv_fun_sub ((hsm h _ hSI 0).differentiable (by simp) x)
          ((hsm h' _ hSI 0).differentiable (by simp) x)]
      simp only [sub_apply]
      ring
    have hdv : (fun x => fderiv ℝ (a 0) x (e 0) + fderiv ℝ (a 1) x (e 1)) =
        (fun x => fderiv ℝ (fun y => A.pot t S 0 y - A'.pot t S 0 y) x (e 0)) +
          fun x => fderiv ℝ (fun y => A.pot t S 1 y - A'.pot t S 1 y) x (e 1) := by
      funext x
      have e1 := h.divX_eq hT hS hA.caloric htI hSI x
      have e2 := h'.divX_eq hT hS hA'.caloric htI hSI x
      simp only [DConn.divX, Fin.sum_univ_two] at e1 e2
      have s : ∀ (s : ℝ), s ∈ Icc 0 S → ∀ k : Fin 2,
          fderiv ℝ (fun y => A.pot t s k y - A'.pot t s k y) x (e k) =
            fderiv ℝ (A.pot t s k) x (e k) - fderiv ℝ (A'.pot t s k) x (e k) := by
        intro s hs k
        rw [fderiv_fun_sub ((hsm h s hs k).differentiable (by simp) x)
          ((hsm h' s hs k).differentiable (by simp) x), sub_apply]
      simp only [ha, Pi.add_apply]
      rw [s _ hSI, s _ hSI, s _ hSS, s _ hSS]
      linarith
    have hg1 : ∀ k : Fin 2, eLpNorm (fun x => fderiv ℝ
        (fun y => A.pot t S k y - A'.pot t S k y) x (e k)) 2 volume ≤ d := by
      intro k
      have h1 : gradNorm 1 2 (fun x => A.slice t S x (e k) - A'.slice t S x (e k)) ≤ d := by
        rw [hd]
        unfold distPathE0
        refine le_trans ?_ (le_add_right (le_add_left (le_add_left le_rfl)))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_range.2 (Nat.succ_pos M)))
        exact Finset.single_le_sum
          (f := fun k => gradNorm (0 + 1) 2 fun x => A.slice t S x (e k) - A'.slice t S x (e k))
          (fun _ _ => zero_le) (Finset.mem_univ k)
      refine le_trans ?_ h1
      exact Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 => eLpNorm
        (iterD e (List.ofFn J) fun x => A.slice t S x (e k) - A'.slice t S x (e k)) 2 volume)
        (a := fun _ => k) (fun _ _ => zero_le) (Finset.mem_univ fun _ => k)
    rw [hcurl, hdv]
    refine (add_le_add (hδb.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hdE)))
      ((eLpNorm_add_le one_le_two).trans
        (add_le_add ((hg1 0).trans hdE) ((hg1 1).trans hdE)))).trans ?_
    have e : ((w : ℝ≥0∞) * (Cm * E)) + (E + E) = (w * Cm + 2 : ℝ≥0) * E := by
      push_cast
      ring
    rw [e]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (add_le_add le_rfl (by norm_num))) le_rfl
  have hGb : ∑ j, ∑ k, eLpNorm (fun x : Plane => fderiv ℝ
      (fun y : Plane => B (S / 4, y) (ex k) - B' (S / 4, y) (ex k)) x (e j)) 2 volume ≤
      KG * E := by
    simp only [hpd]
    exact hgrad
  have key := hCs _ _ B B' ψ ψ' hext hext' β V δ α (KG * E) hβb hVb hδb hαb hGb n hn
  have hpl : planeNormDiff (A.slice t S) (A'.slice t S) (n + 1) 2 (dslice φ t S)
      (dslice φ' t S) = jetDiff B B' (n + 1) 2 ψ ψ' S := by
    unfold planeNormDiff jetDiff
    simp only [hq.iterCovD_eq hS', hq'.iterCovD_eq hS']
  rw [hpl]
  refine key.trans ?_
  have hβτ : (1 : ℝ≥0∞) + β ≤ (1 + 2 * Kp : ℝ≥0) * τ := by
    have e : (β : ℝ≥0∞) = 2 * Kp * τ := by
      rw [hβ]
      push_cast
      rfl
    rw [e]
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add hτ1 le_rfl
  have hR : V + δ + α + KG * E ≤ (KV + w * Cm + C4 + KG : ℝ≥0) * E := by
    have e : ((KV + w * Cm + C4 + KG : ℝ≥0) : ℝ≥0∞) * E =
        KV * E + w * (Cm * E) + C4 * E + KG * E := by
      push_cast
      ring
    rw [e]
    exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hdE)))
      (mul_le_mul' le_rfl hdE)) le_rfl
  refine (mul_le_mul' (mul_le_mul' le_rfl hβτ) hR).trans ?_
  have e : (Cs : ℝ≥0∞) * ((1 + 2 * Kp : ℝ≥0) * τ) * ((KV + w * Cm + C4 + KG : ℝ≥0) * E) =
      (K : ℝ≥0∞) * τ * L * (ρ + d) := by
    rw [hE, hK]
    push_cast
    ring
  rw [e]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl) le_rfl)
    le_rfl

end Magnetic
