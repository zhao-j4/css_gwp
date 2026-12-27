module

public import css_gwp.Picard.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import css_gwp.Picard.Energy

/-!
# The energy estimate for `∂_s v = Δv + ∂^k p_k + q` (auxiliary file for `HeatBox`)

For paths in `C^∞([0, S]; H^∞)` with `v(0) = 0`:
`‖v(s)‖₂² ≤ e^S ∫_0^s (∑_k ‖p_k(r)‖₂² + ‖q(r)‖₂²) dr`.
-/

open MeasureTheory Set Filter Topology Magnetic.LinEvo
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HeatBox

variable {S : ℝ}

/-- The `L²` norm of the slices of a path is continuous up to the end points. -/
lemma continuousOn_nrm_slice (hS : 0 < S) {f : HPlane → ℂ} (hf : HinfPath S f) :
    ContinuousOn (fun r => nrm fun x => f (r, x)) (Icc 0 S) :=
  HinfPath.continuousOn_l2N hS hf

/-- The differential inequality: `2 Re ⟨v, Δv + ∂^k p_k + q⟩ ≤ ‖v‖² + ∑ ‖p_k‖² + ‖q‖²`. -/
lemma two_ip_le {v q : Plane → ℂ} {p : Fin 2 → Plane → ℂ} (hv : Hinf v) (hq : Hinf q)
    (hp : ∀ k, Hinf (p k)) :
    2 * ip v (fun x => (pd 0 (pd 0 v) x + pd 1 (pd 1 v) x) + (pd 0 (p 0) x + pd 1 (p 1) x) + q x)
      ≤ nrm v ^ 2 + (nrm (p 0) ^ 2 + nrm (p 1) ^ 2 + nrm q ^ 2) := by
  have hvm := hinf_memLp hv
  have d : ∀ j, MemLp (pd j (pd j v)) 2 volume := fun j =>
    hinf_memLp (hinf_pd (hinf_pd hv j) j)
  have dp : ∀ j, MemLp (pd j (p j)) 2 volume := fun j => hinf_memLp (hinf_pd (hp j) j)
  have m1 : MemLp (fun x => pd 0 (pd 0 v) x + pd 1 (pd 1 v) x) 2 volume := (d 0).add (d 1)
  have m2 : MemLp (fun x => pd 0 (p 0) x + pd 1 (p 1) x) 2 volume := (dp 0).add (dp 1)
  have m12 : MemLp (fun x => (pd 0 (pd 0 v) x + pd 1 (pd 1 v) x) + (pd 0 (p 0) x + pd 1 (p 1) x))
      2 volume := m1.add m2
  rw [ip_add_right hvm m12 (hinf_memLp hq), ip_add_right hvm m1 m2,
    ip_add_right hvm (d 0) (d 1), ip_add_right hvm (dp 0) (dp 1)]
  have h1 : ∀ j, ip v (pd j (pd j v)) = -nrm (pd j v) ^ 2 := fun j => by
    unfold ip
    rw [integral_conj_mul_pd hv.1 (contDiff_pd hv.1 j) j hvm (hinf_memLp (hinf_pd hv j))
      (hinf_memLp (hinf_pd hv j)) (d j), integral_conj_mul_self (hinf_memLp (hinf_pd hv j)),
      Complex.neg_re, Complex.ofReal_re]
  have h2 : ∀ j, ip v (pd j (p j)) ≤ nrm (pd j v) ^ 2 + nrm (p j) ^ 2 / 4 := fun j => by
    have e : ip v (pd j (p j)) = -ip (pd j v) (p j) := by
      unfold ip
      rw [integral_conj_mul_pd hv.1 (hp j).1 j hvm (hinf_memLp (hinf_pd hv j))
        (hinf_memLp (hp j)) (dp j), Complex.neg_re]
    have := abs_ip_le (hinf_memLp (hinf_pd hv j)) (hinf_memLp (hp j))
    rw [e]
    nlinarith [neg_le_abs (ip (pd j v) (p j)), sq_nonneg (nrm (pd j v) - nrm (p j) / 2)]
  have h3 : ip v q ≤ (nrm v ^ 2 + nrm q ^ 2) / 2 := by
    have := abs_ip_le hvm (hinf_memLp hq)
    nlinarith [le_abs_self (ip v q), sq_nonneg (nrm v - nrm q)]
  rw [h1, h1]
  nlinarith [h2 0, h2 1, h3, sq_nonneg (nrm (p 0)), sq_nonneg (nrm (p 1))]

/-- The source term of the energy estimate. -/
@[expose] noncomputable def src (p : Fin 2 → HPlane → ℂ) (q : HPlane → ℂ) (r : ℝ) : ℝ :=
  nrm (fun x => p 0 (r, x)) ^ 2 + nrm (fun x => p 1 (r, x)) ^ 2 + nrm (fun x => q (r, x)) ^ 2

/-- The source term is nonnegative. -/
lemma src_nonneg (p : Fin 2 → HPlane → ℂ) (q : HPlane → ℂ) (r : ℝ) : 0 ≤ src p q r := by
  unfold src; positivity

/-- The source term is continuous on `[0, S]`. -/
lemma continuousOn_src (hS : 0 < S) {p : Fin 2 → HPlane → ℂ} {q : HPlane → ℂ}
    (hp : ∀ k, HinfPath S (p k)) (hq : HinfPath S q) : ContinuousOn (src p q) (Icc 0 S) :=
  (((continuousOn_nrm_slice hS (hp 0)).pow 2).add ((continuousOn_nrm_slice hS (hp 1)).pow 2)).add
    ((continuousOn_nrm_slice hS hq).pow 2)

/-- **The energy estimate** for paths: if `∂_s v = Δv + ∂^k p_k + q` and `v(0) = 0`, then
`‖v(s)‖₂² ≤ e^S ∫_0^s (∑ ‖p_k‖₂² + ‖q‖₂²)`. -/
theorem path_energy (hS : 0 < S) {v q : HPlane → ℂ} {p : Fin 2 → HPlane → ℂ}
    (hv : HinfPath S v) (hq : HinfPath S q) (hp : ∀ k, HinfPath S (p k))
    (h0 : ∀ x, v (0, x) = 0)
    (heq : ∀ z ∈ slab S, fderiv ℝ v z es = lap ex v z + (∑ k, fderiv ℝ (p k) z (ex k)) + q z) :
    ∀ s ∈ Icc 0 S, nrm (fun x => v (s, x)) ^ 2 ≤ Real.exp S * ∫ r in (0 : ℝ)..s, src p q r := by
  intro s hs
  set y : ℝ → ℝ := fun r => nrm (fun x => v (r, x)) ^ 2 with hy
  set g := src p q with hg
  have hgc : ContinuousOn g (Icc 0 S) := continuousOn_src hS hp hq
  have hyc : ContinuousOn y (Icc 0 S) := (continuousOn_nrm_slice hS hv).pow 2
  have hI0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hsq : ∀ r ∈ Icc 0 S, ∫ x, ‖v (r, x)‖ ^ 2 = y r := by
    intro r hr
    have h := integral_conj_mul_self (hinf_memLp (hv.slice hS r hr))
    have e : (fun x => conj (v (r, x)) * v (r, x)) = fun x => ((‖v (r, x)‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      rw [Complex.conj_mul']
      norm_cast
    rw [e, integral_complex_ofReal] at h
    exact_mod_cast h
  have hder : ∀ r ∈ Ioo 0 S, ∃ d, HasDerivAt y d r ∧ d ≤ y r + g r := by
    intro r hr
    have hrc := Ioo_subset_Icc_self hr
    have hvs := hv.slice hS r hrc
    have hqs := hq.slice hS r hrc
    have hps := fun k => (hp k).slice hS r hrc
    have h := hv.hasDerivAt_sq hS r hr
    refine ⟨_, h.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      exact (hsq t (Ioo_subset_Icc_self ht)).symm
    have hvo : ContDiffOn ℝ ∞ v (slab S) := hv.1.mono (slab_subset_closed _)
    have hpo : ∀ k, ContDiffOn ℝ ∞ (p k) (slab S) := fun k =>
      (hp k).1.mono (slab_subset_closed _)
    have ht : (fun x => fderiv ℝ v (r, x) es) = fun x =>
        (pd 0 (pd 0 fun x => v (r, x)) x + pd 1 (pd 1 fun x => v (r, x)) x)
          + (pd 0 (fun x => p 0 (r, x)) x + pd 1 (fun x => p 1 (r, x)) x) + q (r, x) := by
      funext x
      have hz : (r, x) ∈ slab S := ⟨hr, mem_univ x⟩
      have hl : lap ex v (r, x) =
          pd 0 (pd 0 fun x => v (r, x)) x + pd 1 (pd 1 fun x => v (r, x)) x := by
        have a : ∀ j : Fin 2, iterD ex [j, j] v (r, x) = pd j (pd j fun x => v (r, x)) x :=
          fun j => by rw [iterD_slice hvo hr]; rfl
        rw [← a 0, ← a 1]
        exact Fin.sum_univ_two _
      have hpk : ∀ k : Fin 2, fderiv ℝ (p k) (r, x) (ex k) = pd k (fun x => p k (r, x)) x :=
        fun k => by
          have := iterD_slice (hpo k) hr [k] x
          exact this
      rw [heq _ hz, hl, Fin.sum_univ_two, hpk, hpk]
    have hint : Integrable fun x => conj (v (r, x)) * fderiv ℝ v (r, x) es := by
      refine integrable_conj_mul (hinf_memLp hvs) ?_
      rw [ht]
      have d : ∀ j, MemLp (pd j (pd j fun x => v (r, x))) 2 volume := fun j =>
        hinf_memLp (hinf_pd (hinf_pd hvs j) j)
      have dp : ∀ j, MemLp (pd j fun x => p j (r, x)) 2 volume := fun j =>
        hinf_memLp (hinf_pd (hps j) j)
      exact (((d 0).add (d 1)).add ((dp 0).add (dp 1))).add (hinf_memLp hqs)
    have hre : ∫ x, (conj (v (r, x)) * fderiv ℝ v (r, x) es).re
        = ip (fun x => v (r, x)) (fun x => fderiv ℝ v (r, x) es) := integral_re hint
    rw [hre, ht]
    have := two_ip_le (p := fun k x => p k (r, x)) hvs hqs hps
    simpa only [hy, hg, src] using this
  -- Gronwall
  set G : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g r with hG
  set h : ℝ → ℝ := fun t => Real.exp (-t) * y t - G t with hh
  have hGd : ∀ r ∈ Ioo 0 S, HasDerivAt G (g r) r := fun r hr => by
    have hrc := Ioo_subset_Icc_self hr
    refine intervalIntegral.integral_hasDerivAt_right
      ((hgc.mono (uIcc_subset_Icc hI0 hrc)).intervalIntegrable)
      ((hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hgc.continuousAt (Icc_mem_nhds hr.1 hr.2))
  have hgi : IntegrableOn g (uIcc 0 S) := by
    rw [uIcc_of_le hS.le]
    exact hgc.integrableOn_Icc
  have hGc : ContinuousOn G (Icc 0 S) := by
    have := intervalIntegral.continuousOn_primitive_interval hgi
    rwa [uIcc_of_le hS.le] at this
  have hhd : ∀ r ∈ Ioo 0 S, ∃ d, HasDerivAt h d r ∧ d ≤ 0 := by
    intro r hr
    obtain ⟨d, hd, hle⟩ := hder r hr
    have h1 := ((hasDerivAt_neg r).exp.mul hd).sub (hGd r hr)
    refine ⟨_, h1, ?_⟩
    have he : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hr.1])
    have h2 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-r)).le
    have h3 := mul_le_mul_of_nonneg_right he (src_nonneg p q r)
    rw [← hg] at h3
    nlinarith
  have hanti : AntitoneOn h (Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 S)
      (((Real.continuous_exp.comp continuous_neg).continuousOn.mul hyc).sub hGc) ?_ ?_
    · rw [interior_Icc]
      intro r hr
      obtain ⟨d, hd, -⟩ := hhd r hr
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      obtain ⟨d, hd, hle⟩ := hhd r hr
      rw [hd.deriv]
      exact hle
  have h00 : h 0 = 0 := by
    have : y 0 = 0 := by
      have e : (fun x => v (0, x)) = 0 := funext h0
      simp [hy, e, nrm]
    simp [hh, hG, this]
  have hle := hanti hI0 hs hs.1
  rw [h00] at hle
  have hG0 : 0 ≤ G s := intervalIntegral.integral_nonneg hs.1 fun r _ => src_nonneg p q r
  have h4 : y s ≤ Real.exp s * G s := by
    have h5 : Real.exp (-s) * y s ≤ G s := by simp only [hh] at hle; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos s).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h6
  exact h4.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) hG0)

end Magnetic.HeatBox
