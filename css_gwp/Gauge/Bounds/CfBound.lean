module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Picard.Defs
import css_gwp.Gauge.Bounds.Common
import css_gwp.Gauge.Helmholtz.Hinf
import css_gwp.Picard.PathHelmholtz.Slice
import css_gwp.Picard.Background.Jet
import css_gwp.Tension.Main.FieldBounds
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Gauge.Potentials
import css_gwp.Magnetic.Covariant.IterD

/-!
# Proposition 7.4, (7.6): the curl free part of the magnetic potential

`ℙ^cf A_x(t, s) = ℙ^cf A_x(t, S)` is the curl free part of
`A_x(t, S) - A_x(0, S) = ∫_0^t F_{tx}(r, S) dr`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

section CfBound

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- `‖∇^{(n)} F_{tx}(r, S)‖_{L²} ≤ K_n`. -/
private theorem cfB_elec {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n : ℕ) : ∃ K : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (r : ℝ),
      IsSmoothDP lam T S A φ X → r ∈ Ioo 0 T → ∀ j : Fin 2,
      gradNorm n 2 (A.elec r S j) ≤ K := by
  obtain ⟨C, hC⟩ := elec_Lp hlam n
  obtain ⟨Kφ, hφ⟩ := exists_eLpNorm_dslice_S_top_le hlam hS
  set M : ℝ≥0∞ := C * (Kφ * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) + ENNReal.ofReal S⁻¹) with hM
  set w : ℝ≥0∞ := ENNReal.ofReal (S ^ ((n : ℝ) / 2)) with hw
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hS _)).ne'
  have hMtop : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩)
  refine ⟨(M / w).toNNReal, fun T A φ X r h hr j => ?_⟩
  have hT : 0 < T := hr.1.trans hr.2
  have hrI : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
  have key := hC T S A φ X r S 2 hS h hr ⟨hS, le_rfl⟩ le_rfl
  have hexp : (1 / 2 : ℝ) - ((2 : ℝ≥0∞)⁻¹).toReal + (n : ℝ) / 2 = (n : ℝ) / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  rw [hexp] at key
  have hD : ∑ j, eLpNorm ((X r 0).Dφ j) 2 volume ≤
      ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
    obtain ⟨-, -, hD, -, -⟩ := MemE.bounds le_rfl hlam hS (h.mem r hrI)
    have ha0 : 0 ≤ S ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hS.le _
    rw [Fin.sum_univ_two, two_mul, ENNReal.ofReal_add ha0 ha0]
    exact add_le_add (hD 0) (hD 1)
  have h1 : w * ∑ j, gradNorm n 2 (A.elec r S j) ≤ M := by
    refine key.trans ?_
    rw [hM]
    gcongr
    exact hφ T A φ X r hT h hrI
  rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hMtop hw0),
    ENNReal.le_div_iff_mul_le (Or.inl hw0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul' le_rfl (Finset.single_le_sum
    (f := fun j => gradNorm n 2 (A.elec r S j)) (fun _ _ => zero_le) (Finset.mem_univ j))).trans h1

/-- At `s = S`, where `A_t = 0`, `∂_tA_k = F_{tk}`. -/
private theorem cfB_dt_eq (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    (hT : 0 < T) (hS : 0 < S) {r : ℝ} (hr : r ∈ Ioo 0 T) (k : Fin 2) :
    (fun x : Plane => dBox T S (some none) (connX A k) (S, (r, x))) = A.elec r S k := by
  funext x
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have hrI : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
  have h0 : dBox T S (some (some k)) (connT A) (S, (r, x)) = 0 := by
    have h1 := congrFun (iterD_slice_eq_boxX hT hS h.hinf_connT.1 hSI hrI [k]) x
    have h2 : (fun x : Plane => connT A (S, (r, x))) = fun _ => (0 : ℝ) :=
      funext fun y => hA.temporal r hrI y
    rw [h2] at h1
    change fderiv ℝ (fun _ : Plane => (0 : ℝ)) x (e k) = _ at h1
    rw [fderiv_const_apply] at h1
    exact h1.symm
  rw [h.elec_eq hSI hr k x]
  unfold elecBox
  rw [h0, sub_zero]

/-- `‖∇^{(n)}(A_x(t, S) - A_x(0, S))‖_{L²} ≤ T K_n`. -/
private theorem cfB_diff (h : IsSmoothDP lam T S A φ X) (hA : IsCaloricTemporal T S A)
    (hT : 0 < T) (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 2) (J : List (Fin 2))
    {Q : ℝ≥0∞} (hQ : ∀ r ∈ Ioo 0 T, eLpNorm (iterD e J (A.elec r S k)) 2 volume ≤ Q) :
    eLpNorm (iterD e J fun x => A.pot t S k x - A.pot 0 S k x) 2 volume ≤
      ENNReal.ofReal T * Q := by
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hg : ContDiffOn ℝ ∞ (connX A k) (dboxClosed T S) := h.smooth_connX k
  set g' := dBox T S (some none) (connX A k) with hg'def
  have hg' : ContDiffOn ℝ ∞ g' (dboxClosed T S) := contDiffOn_dBox hT hS hg _
  set G := boxX T S J (connX A k) with hGdef
  set G' := boxX T S J g' with hG'def
  have hG : ContDiffOn ℝ ∞ G (dboxClosed T S) := contDiffOn_boxX hT hS hg J
  have hG' : ContDiffOn ℝ ∞ G' (dboxClosed T S) := contDiffOn_boxX hT hS hg' J
  have hm : ∀ r ∈ Icc 0 T, ∀ x : Plane, ((S, (r, x)) : DSpace) ∈ dboxClosed T S :=
    fun r hr x => ⟨hSI, hr, mem_univ x⟩
  have hder : ∀ x : Plane, ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun r : ℝ => G (S, (r, x))) (G' (S, (r, x))) r := by
    intro x r hr
    have hrI : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hc : HasDerivAt (fun r : ℝ => ((S, (r, x)) : DSpace)) dt r :=
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) S ((r, x) : HPlane)).comp r
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) r x)).hasDerivAt
    have hGd := (hG.differentiableOn (by simp) _ (hm r hrI x)).hasFDerivWithinAt
    have h1 := (hGd.comp_hasDerivWithinAt r (hc.hasDerivWithinAt (s := Icc 0 T))
      fun y hy => hm y hy x).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have h2 := dBox_t_boxX hT hS hg J (hm r hrI x)
    rw [← hG'def] at h2
    rw [← h2]
    exact h1
  set F : Plane → ℝ → ℝ := fun x r => G' (S, ((projIcc 0 T hT.le r : ℝ), x)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    refine hG'.continuousOn.comp_continuous
      (f := fun p : Plane × ℝ => ((S, ((projIcc 0 T hT.le p.2 : ℝ), p.1)) : DSpace))
      (by fun_prop) fun p => hm _ (projIcc 0 T hT.le p.2).2 p.1
  have hrep : (iterD e J fun x => A.pot t S k x - A.pot 0 S k x) =
      fun x => ∫ r in (0 : ℝ)..t, F x r := by
    have hsl : (fun x => A.pot t S k x - A.pot 0 S k x) =
        fun x => connX A k (S, (t, x)) - connX A k (S, (0, x)) := rfl
    have hsub : (iterD e J fun x => connX A k (S, (t, x)) - connX A k (S, (0, x))) =
        fun x => G (S, (t, x)) - G (S, (0, x)) := by
      have h1 := iterD_slice_eq_boxX hT hS hg hSI ht J
      have h2 := iterD_slice_eq_boxX hT hS hg hSI h0I J
      rw [← hGdef] at h1 h2
      have h3 := iterD_fun_sub (d := e) (contDiff_slice_box hg hSI ht)
        (contDiff_slice_box hg hSI h0I) J
      rw [h3, h1, h2]
    rw [hsl, hsub]
    funext x
    have hsubset : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hFTC : ∫ r in (0 : ℝ)..t, G' (S, (r, x)) = G (S, (t, x)) - G (S, (0, x)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => G (S, (r, x)))
        ht.1 ?_ (fun r hr => hder x r ⟨hr.1, hr.2.trans_le ht.2⟩) ?_
      · exact hG.continuousOn.comp (f := fun r : ℝ => ((S, (r, x)) : DSpace)) (by fun_prop)
          fun r hr => hm r (hsubset hr) x
      · refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
        exact hG'.continuousOn.comp (f := fun r : ℝ => ((S, (r, x)) : DSpace)) (by fun_prop)
          fun r hr => hm r (hsubset hr) x
    rw [← hFTC]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    simp only [hF, projIcc_of_mem hT.le (hsubset hr)]
  have hbound : ∀ r ∈ Icc 0 T, eLpNorm (fun x : Plane => G' (S, (r, x))) 2 volume ≤ Q := by
    intro r hr
    refine eLpNorm_box_le_of_Ioo hT hG'.continuousOn hSI (fun r hr => ?_) hr
    have h1 := iterD_slice_eq_boxX hT hS hg' hSI (Ioo_subset_Icc_self hr) J
    rw [← hG'def, hg'def, cfB_dt_eq h hA hT hS hr k] at h1
    rw [← h1]
    exact hQ r hr
  rw [hrep]
  refine (eLpNorm_two_intervalIntegral_le hFc 0 t (M := Q) fun r hr => ?_).trans ?_
  · rw [uIoc_of_le ht.1] at hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
    simp only [hF, projIcc_of_mem hT.le hrT]
    exact hbound r hrT
  · rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht.2) le_rfl

end CfBound

/-- The difference of two Helmholtz decompositions in `L⁴`. -/
private theorem cfB_helmholtz_sub {a a' b b' c c' : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz 4 a b c) (h' : IsHelmholtz 4 a' b' c') :
    IsHelmholtz 4 (fun k x => a k x - a' k x) (fun k x => b k x - b' k x)
      (fun k x => c k x - c' k x) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have int : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, MemLp (Z k) 4 volume) → ∀ ψ : Plane → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i k : Fin 2,
      Integrable fun x => fderiv ℝ ψ x (e i) * Z k x :=
    fun Z hZ ψ hψ hc i k => integrable_dirD_mul hψ hc ((hZ k).locallyIntegrable h14) _
  refine ⟨fun k => (h.memLp_df k).sub (h'.memLp_df k),
    fun k => (h.memLp_cf k).sub (h'.memLp_cf k), fun k => ?_, fun ψ hψ hc => ?_,
    fun ψ hψ hc => ?_⟩
  · filter_upwards [h.add k, h'.add k] with x hx hx'
    rw [hx, hx']
    ring
  · have i1 := (int b h.memLp_df ψ hψ hc 0 0).add (int b h.memLp_df ψ hψ hc 1 1)
    have i2 := (int b' h'.memLp_df ψ hψ hc 0 0).add (int b' h'.memLp_df ψ hψ hc 1 1)
    have e1 : (fun x => fderiv ℝ ψ x (e 0) * (b 0 x - b' 0 x) +
        fderiv ℝ ψ x (e 1) * (b 1 x - b' 1 x)) = fun x =>
        (fderiv ℝ ψ x (e 0) * b 0 x + fderiv ℝ ψ x (e 1) * b 1 x) -
          (fderiv ℝ ψ x (e 0) * b' 0 x + fderiv ℝ ψ x (e 1) * b' 1 x) := by
      funext x
      ring
    rw [e1]
    exact (integral_sub i1 i2).trans ((congrArg₂ (· - ·) (h.div_free ψ hψ hc)
      (h'.div_free ψ hψ hc)).trans (sub_zero 0))
  · have i1 := (int c h.memLp_cf ψ hψ hc 0 1).sub (int c h.memLp_cf ψ hψ hc 1 0)
    have i2 := (int c' h'.memLp_cf ψ hψ hc 0 1).sub (int c' h'.memLp_cf ψ hψ hc 1 0)
    have e1 : (fun x => fderiv ℝ ψ x (e 0) * (c 1 x - c' 1 x) -
        fderiv ℝ ψ x (e 1) * (c 0 x - c' 0 x)) = fun x =>
        (fderiv ℝ ψ x (e 0) * c 1 x - fderiv ℝ ψ x (e 1) * c 0 x) -
          (fderiv ℝ ψ x (e 0) * c' 1 x - fderiv ℝ ψ x (e 1) * c' 0 x) := by
      funext x
      ring
    rw [e1]
    exact (integral_sub i1 i2).trans ((congrArg₂ (· - ·) (h.curl_free ψ hψ hc)
      (h'.curl_free ψ hψ hc)).trans (sub_zero 0))

/-- **Proposition 7.4, (7.6)** (`eq:Ax-ctc-cf`), with `N` in place of `100`. -/
theorem cf_bound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) : ∃ K : ℝ≥0, ∀ (T : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (B C : Fin 2 → DSpace → ℝ) (t s : ℝ),
    0 < T → IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    IsPotentialDecomp T S A B C → t ∈ Icc 0 T → s ∈ Icc 0 S →
    ∑ k, hNorm N (dslice (C k) t s) ≤ K * ENNReal.ofReal T := by
  choose Kn hKn using fun n => cfB_elec hlam hS n
  refine ⟨∑ n ∈ Finset.range (N + 1), 2 * (2 * (2 ^ n * Kn n)),
    fun T A φ X B C t s hT h hA hdiv hBC ht hs => ?_⟩
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  set v : Fin 2 → Plane → ℝ := fun k x => A.pot t S k x - A.pot 0 S k x with hv
  have hvJ : ∀ (n : ℕ) (k : Fin 2) (J : List (Fin 2)), J.length = n →
      eLpNorm (iterD e J (v k)) 2 volume ≤ ENNReal.ofReal T * Kn n := by
    intro n k J hJ
    refine cfB_diff h hA hT hS ht k J fun r hr => ?_
    refine le_trans ?_ (hKn n T A φ X r h hr k)
    subst hJ
    have := Finset.single_le_sum
      (f := fun I : Fin J.length → Fin 2 => eLpNorm (iterD e (List.ofFn I) (A.elec r S k)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ J.get)
    rw [List.ofFn_get] at this
    exact this
  have hvH : ∀ k, Hinf (v k) := by
    refine fun k => ⟨(contDiff_slice_box (h.smooth_connX k) hSI ht).sub
      (contDiff_slice_box (h.smooth_connX k) hSI h0I), fun J => ?_⟩
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    exact (hvJ _ k J rfl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  obtain ⟨b, c, hb, hc, hbc⟩ := exists_smooth_isHelmholtz hvH
  have hbc0 : IsHelmholtz 2 v b c := hbc []
  obtain ⟨-, -, hbc4, hgrad⟩ := IsHelmholtz.hinf hvH hbc0 hb hc
  have hdec := cfB_helmholtz_sub (hBC.helmholtz t ht S hSI) (hBC.helmholtz 0 h0I S hSI)
  have hC0 := (IsPotentialDecomp.cf_transport_time hT hS h hA hdiv hBC).2
  have hCs : ∀ k, dslice (C k) t s = c k := by
    intro k
    have hae := (hbc4.unique (by norm_num) (by norm_num) hdec k).2
    have e1 : (fun x => dslice (C k) t S x - dslice (C k) 0 S x) = dslice (C k) t S := by
      funext x
      simp only [dslice, hC0 k x, sub_zero]
    rw [e1] at hae
    have hcont : Continuous (dslice (C k) t S) :=
      (contDiff_slice_box (hBC.smooth_cf k) hSI ht).continuous
    have e2 : c k = dslice (C k) t S := ((hc k).continuous.ae_eq_iff_eq volume hcont).1 hae
    rw [e2]
    funext x
    exact (IsPotentialDecomp.cf_transport hT hS h hA.caloric hBC k).2 t ht s hs x
  simp only [hCs]
  unfold hNorm
  rw [Finset.sum_comm, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  refine (hgrad n).2.trans ?_
  have hsum : ∑ k, gradNorm n 2 (v k) ≤ 2 * (2 ^ n * Kn n) * ENNReal.ofReal T := by
    have h1 : ∀ k, gradNorm n 2 (v k) ≤ 2 ^ n * (ENNReal.ofReal T * Kn n) := by
      intro k
      refine (Finset.sum_le_sum fun J _ => hvJ n k (List.ofFn J) List.length_ofFn).trans ?_
      simp
    refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
    rw [Fin.sum_univ_two]
    ring
  refine (mul_le_mul' le_rfl hsum).trans (le_of_eq ?_)
  push_cast
  ring

end Magnetic
