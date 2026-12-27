module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.BiotSavart.Convolution
import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import css_gwp.Caloric.DivCurl
import css_gwp.Caloric.GeneralMetric.Mollify
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import css_gwp.Magnetic.Covariant.IterD
import css_gwp.Gauge.Helmholtz.Gradient

/-!
# All derivatives of a Coulomb connection with magnetic field in `H^∞`

If `A ∈ L⁴`, `∇A ∈ L²`, `div A = 0` and `curl A = F` with `∂_J F ∈ L²` for every word `J`, then `A`
has weak derivatives of every order, and `‖∇ ∂_K A‖_{L²} ≤ C ‖∂_K F‖_{L²}`. The derivatives are the
`L²` limits of the derivatives of mollifications, for which the div-curl estimate applies.
-/

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution

public section

namespace Magnetic

/-! ### Iterated derivatives of smooth functions -/

/-- The derivatives of a mollification are the mollifications of the weak derivatives. -/
private lemma cj_iterD_moll {V : List (Fin 2) → Plane → ℝ} {N : ℕ∞}
    (hV : ∀ j (J : List (Fin 2)), (J.length : ℕ∞) < N →
      HasWeakDeriv univ (e j) (V J) (V (j :: J))) (n : ℕ) (J : List (Fin 2))
    (hJ : (J.length : ℕ∞) ≤ N) : iterD e J (moll n (V [])) = moll n (V J) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    have h1 : (J.length : ℕ∞) < N :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self J.length) hJ
    funext x
    rw [iterD_cons, ih h1.le]
    exact fderiv_moll_eq (hV j J h1) n x

/-! ### `L⁴` bounds for derivatives of mollifications of `L²` functions -/

private lemma cj_fderiv_conv {ψ f : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hf : LocallyIntegrable f) (v x : Plane) :
    fderiv ℝ (fun x => ∫ y, ψ (x - y) * f y) x v = ∫ y, fderiv ℝ ψ (x - y) v * f y := by
  have e1 : (fun x => ∫ y, ψ (x - y) * f y) = ψ ⋆[lsmul ℝ ℝ, volume] f := by
    funext z
    rw [convolution_eq_swap]
    rfl
  have h := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hψ hf x
  have hex : ConvolutionExistsAt (fderiv ℝ ψ) f x ((lsmul ℝ ℝ).precompL Plane) volume :=
    ((hc.fderiv ℝ).convolutionExists_left _ (hψ.continuous_fderiv (by simp)) hf) x
  have hex' := hex.integrable_swap
  rw [e1, h.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hex']
  exact integral_congr_ae (Eventually.of_forall fun y => by simp [precompL_apply])

private lemma cj_iterD_moll_eq (n : ℕ) {f : Plane → ℝ} (hf : LocallyIntegrable f)
    (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterD e J (mollifier n : Plane → ℝ)) ∧
      HasCompactSupport (iterD e J (mollifier n : Plane → ℝ)) ∧
      iterD e J (moll n f) =
        fun x => ∫ y, iterD e J (mollifier n : Plane → ℝ) (x - y) * f y := by
  induction J with
  | nil =>
    refine ⟨contDiff_mollifier n, hasCompactSupport_mollifier n, funext fun x => ?_⟩
    rw [iterD_nil, iterD_nil, moll_apply]
    rfl
  | cons j J ih =>
    obtain ⟨hs, hc, heq⟩ := ih
    refine ⟨contDiff_iterD (contDiff_mollifier n) (j :: J), hc.fderiv_apply ℝ (e j),
      funext fun x => ?_⟩
    rw [iterD_cons, heq]
    dsimp only
    rw [cj_fderiv_conv (hs.of_le (by exact_mod_cast le_top)) hc hf]
    rfl

private lemma cj_memLp_four_iterD_moll (n : ℕ) {f : Plane → ℝ} (hf : MemLp f 2 volume)
    (J : List (Fin 2)) : MemLp (iterD e J (moll n f)) 4 volume := by
  have hfl : LocallyIntegrable f := hf.locallyIntegrable (by norm_num)
  obtain ⟨hs, hc, heq⟩ := cj_iterD_moll_eq n hfl J
  set k := iterD e J (mollifier n : Plane → ℝ) with hk
  have hkc : Continuous k := hs.continuous
  have hK : ∫⁻ x, ‖k x‖ₑ ^ (4 / 3 : ℝ) ≠ ⊤ := by
    have h1 : MemLp k (4 / 3) volume := hkc.memLp_of_hasCompactSupport hc
    have h43 : (4 / 3 : ℝ≥0∞) ≠ 0 := by
      simp [ENNReal.div_eq_zero_iff]
    have h43' : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h43 h43'
      h1.aestronglyMeasurable).1 h1.eLpNorm_lt_top
    simpa [ENNReal.toReal_div] using this.ne
  have hF : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
    simpa using this.ne
  have hy := lintegral_young_ne_top (K := fun x => ‖k x‖ₑ) (F := fun x => ‖f x‖ₑ)
    hkc.measurable.eNorm hf.aestronglyMeasurable.eNorm (σ := 4 / 3) (r := 2) (m := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK hF
  have hcont : Continuous (iterD e J (moll n f)) :=
    (contDiff_iterD (contDiff_moll n hfl) J).continuous
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 4) (by norm_num) (by norm_num)
    hcont.aestronglyMeasurable).2 (lt_of_le_of_lt (lintegral_mono fun x => ?_) hy.lt_top)
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [heq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  exact lintegral_congr fun y => by rw [eNorm_mul]

/-! ### The div-curl estimate for derivatives -/

private lemma cj_step : ∃ C : ℝ≥0, ∀ (c : Fin 2 → Plane → ℝ), (∀ k, ContDiff ℝ ∞ (c k)) →
    (∀ x, fderiv ℝ (c 0) x (e 0) + fderiv ℝ (c 1) x (e 1) = 0) →
    ∀ (K : List (Fin 2)), (∀ k, MemLp (iterD e K (c k)) 4 volume) →
    ∑ i, ∑ k, eLpNorm (iterD e (i :: K) (c k)) 2 volume ≤
      C * eLpNorm (iterD e K fun x => fderiv ℝ (c 1) x (e 0) - fderiv ℝ (c 0) x (e 1))
        2 volume := by
  obtain ⟨C, hC⟩ := eLpNorm_grad_le_div_curl
  refine ⟨C, fun c hc hdiv K h4 => ?_⟩
  have h := hC (fun k => iterD e K (c k)) (fun j k => iterD e (j :: K) (c k)) h4 (fun j k => by
    exact hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      ((contDiff_iterD (hc k) K).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j))
  have hds : ∀ (i k : Fin 2), ContDiff ℝ ∞ (iterD e [i] (c k)) := fun i k =>
    contDiff_iterD (hc k) [i]
  have hcomm : ∀ (i k : Fin 2), iterD e (i :: K) (c k) = iterD e K (iterD e [i] (c k)) :=
    fun i k => by rw [← iterD_append, iterD_snoc_eq_cons (hc k)]
  have hcurl : (fun x => iterD e (0 :: K) (c 1) x - iterD e (1 :: K) (c 0) x) =
      iterD e K fun x => fderiv ℝ (c 1) x (e 0) - fderiv ℝ (c 0) x (e 1) := by
    rw [hcomm, hcomm]
    exact (iterD_fun_sub (hds 0 1) (hds 1 0) K).symm
  have hdv : (fun x => iterD e (0 :: K) (c 0) x + iterD e (1 :: K) (c 1) x) = 0 := by
    rw [hcomm, hcomm, ← iterD_fun_add (hds 0 0) (hds 1 1) K]
    have h0 : (fun x => iterD e [0] (c 0) x + iterD e [1] (c 1) x) = fun _ => 0 :=
      funext fun x => hdiv x
    rw [h0, iterD_fun_zero]
    rfl
  rw [hcurl, hdv, eLpNorm_zero, add_zero] at h
  exact h

/-! ### The limit -/

/-- **Weak derivatives of a Coulomb connection.** If `F = curl a` has weak derivatives in `L²` up to
order `N ≤ ∞`, then `a` has weak derivatives up to order `N + 1`: `A J k = ∂_J a_k`, and
`‖∇ ∂_K a‖_{L²} ≤ C ‖∂_K F‖_{L²}` for `|K| ≤ N`. -/
theorem exists_coulomb_jet : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ)
    (da : Fin 2 → Fin 2 → Plane → ℝ) (V : List (Fin 2) → Plane → ℝ) (N : ℕ∞),
    (∀ k, MemLp (a k) 4 volume) → (∀ j k, HasWeakDeriv univ (e j) (a k) (da j k)) →
    (∀ j k, MemLp (da j k) 2 volume) → (∀ᵐ x, da 0 0 x + da 1 1 x = 0) →
    V [] =ᵐ[volume] (fun x => da 0 1 x - da 1 0 x) →
    (∀ j (J : List (Fin 2)), (J.length : ℕ∞) < N → HasWeakDeriv univ (e j) (V J) (V (j :: J))) →
    (∀ J : List (Fin 2), (J.length : ℕ∞) ≤ N → MemLp (V J) 2 volume) →
    ∃ A : List (Fin 2) → Fin 2 → Plane → ℝ, (∀ k, A [] k = a k) ∧
      (∀ j (J : List (Fin 2)) k, (J.length : ℕ∞) ≤ N →
        HasWeakDeriv univ (e j) (A J k) (A (j :: J) k)) ∧
      (∀ i (K : List (Fin 2)) k, (K.length : ℕ∞) ≤ N → MemLp (A (i :: K) k) 2 volume) ∧
      ∀ K : List (Fin 2), (K.length : ℕ∞) ≤ N → ∑ i, ∑ k, eLpNorm (A (i :: K) k) 2 volume ≤
          C * eLpNorm (V K) 2 volume := by
  obtain ⟨C, hC⟩ := cj_step
  refine ⟨C, fun a da V N ha hw hda hdiv hF hV hVm => ?_⟩
  have h0N : ((([] : List (Fin 2)).length : ℕ) : ℕ∞) ≤ N := by simp
  have hal : ∀ k, LocallyIntegrable (a k) := fun k => (ha k).locallyIntegrable (by norm_num)
  have hdal : ∀ j k, LocallyIntegrable (da j k) := fun j k =>
    (hda j k).locallyIntegrable (by norm_num)
  set c : ℕ → Fin 2 → Plane → ℝ := fun n k => moll n (a k) with hcdef
  have hc : ∀ n k, ContDiff ℝ ∞ (c n k) := fun n k => contDiff_moll n (hal k)
  have hdc : ∀ n j k, iterD e [j] (c n k) = moll n (da j k) := fun n j k =>
    funext fun x => fderiv_moll_eq (hw j k) n x
  have hsnoc : ∀ n J j k, iterD e (J ++ [j]) (c n k) = iterD e J (moll n (da j k)) := by
    intro n J j k
    rw [iterD_append, hdc]
  have h4 : ∀ n K k, MemLp (iterD e K (c n k)) 4 volume := by
    intro n K k
    rcases List.eq_nil_or_concat K with rfl | ⟨J, j, rfl⟩
    · exact memLp_moll (by norm_num) (by norm_num) n (ha k)
    · rw [List.concat_eq_append, hsnoc]
      exact cj_memLp_four_iterD_moll n (hda j k) J
  have hdivc : ∀ n x, fderiv ℝ (c n 0) x (e 0) + fderiv ℝ (c n 1) x (e 1) = 0 := by
    intro n x
    have h0 : fderiv ℝ (c n 0) x (e 0) = moll n (da 0 0) x := fderiv_moll_eq (hw 0 0) n x
    have h1 : fderiv ℝ (c n 1) x (e 1) = moll n (da 1 1) x := fderiv_moll_eq (hw 1 1) n x
    have h2 : moll n (da 1 1) x = -moll n (da 0 0) x := by
      rw [moll_apply, moll_apply, ← integral_neg]
      refine integral_congr_ae (hdiv.mono fun y hy => ?_)
      simp only [show da 1 1 y = -da 0 0 y by linarith, smul_neg]
    rw [h0, h1, h2, add_neg_cancel]
  have hcurlc : ∀ n, (fun x => fderiv ℝ (c n 1) x (e 0) - fderiv ℝ (c n 0) x (e 1))
      = moll n (V []) := by
    intro n
    funext x
    have h0 : fderiv ℝ (c n 1) x (e 0) = moll n (da 0 1) x := fderiv_moll_eq (hw 0 1) n x
    have h1 : fderiv ℝ (c n 0) x (e 1) = moll n (da 1 0) x := fderiv_moll_eq (hw 1 0) n x
    have h2 : moll n (V []) = moll n (da 0 1 - da 1 0) := by
      funext z
      rw [moll_apply, moll_apply]
      exact integral_congr_ae (hF.mono fun y hy => by simp only [hy, Pi.sub_apply])
    rw [h0, h1, h2, moll_sub n (hdal 0 1) (hdal 1 0)]
    rfl
  -- the uniform bounds
  have hbound : ∀ n (K : List (Fin 2)), (K.length : ℕ∞) ≤ N → ∑ i, ∑ k,
      eLpNorm (iterD e (i :: K) (c n k)) 2 volume ≤
      C * eLpNorm (moll n (V K)) 2 volume := by
    intro n K hK
    have h := hC (c n) (hc n) (hdivc n) K (h4 n K)
    rwa [hcurlc, cj_iterD_moll hV n K hK] at h
  have hdiff : ∀ n m (K : List (Fin 2)), (K.length : ℕ∞) ≤ N → ∑ i, ∑ k,
      eLpNorm (iterD e (i :: K) (c n k) - iterD e (i :: K) (c m k))
      2 volume ≤ C * eLpNorm (moll n (V K) - moll m (V K)) 2 volume := by
    intro n m K hK
    set d : Fin 2 → Plane → ℝ := fun k x => c n k x - c m k x with hd
    have hds : ∀ k, ContDiff ℝ ∞ (d k) := fun k => (hc n k).sub (hc m k)
    have hit : ∀ J k, iterD e J (d k) = iterD e J (c n k) - iterD e J (c m k) := fun J k =>
      iterD_fun_sub (hc n k) (hc m k) J
    have hfd : ∀ (k : Fin 2) (v x : Plane), fderiv ℝ (d k) x v =
        fderiv ℝ (c n k) x v - fderiv ℝ (c m k) x v := by
      intro k v x
      rw [hd]
      simp only
      rw [fderiv_fun_sub ((hc n k).differentiable (by simp) x)
        ((hc m k).differentiable (by simp) x)]
      rfl
    have h := hC d hds (fun x => by
      rw [hfd, hfd]
      linarith [hdivc n x, hdivc m x]) K (fun k => by
      rw [hit]; exact (h4 n K k).sub (h4 m K k))
    have hcu : (fun x => fderiv ℝ (d 1) x (e 0) - fderiv ℝ (d 0) x (e 1)) =
        fun x => moll n (V []) x - moll m (V []) x := by
      funext x
      rw [← congrFun (hcurlc n) x, ← congrFun (hcurlc m) x, hfd, hfd]
      ring
    have hVl : LocallyIntegrable (V []) := (hVm [] h0N).locallyIntegrable (by norm_num)
    rw [hcu, iterD_fun_sub (contDiff_moll n hVl) (contDiff_moll m hVl), cj_iterD_moll hV n K hK,
      cj_iterD_moll hV m K hK] at h
    simp only [hit] at h
    exact h
  have hmem : ∀ n i (K : List (Fin 2)) k, (K.length : ℕ∞) ≤ N →
      MemLp (iterD e (i :: K) (c n k)) 2 volume := by
    intro n i K k hK
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    have h1 : eLpNorm (iterD e (i :: K) (c n k)) 2 volume ≤
        ∑ i, ∑ k, eLpNorm (iterD e (i :: K) (c n k)) 2 volume :=
      (Finset.single_le_sum (f := fun k => eLpNorm (iterD e (i :: K) (c n k)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, eLpNorm (iterD e (i :: K) (c n k)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ i))
    exact (h1.trans (hbound n K hK)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (memLp_moll one_le_two (by norm_num) n (hVm K hK)).eLpNorm_lt_top)
  have hmoll : ∀ K : List (Fin 2), (K.length : ℕ∞) ≤ N →
      Tendsto (fun n => eLpNorm (moll n (V K) - V K) 2 volume) atTop (𝓝 0) :=
    fun K hK => tendsto_eLpNorm_moll_sub one_le_two (by norm_num) (hVm K hK)
  have hlim : ∀ i (K : List (Fin 2)) k, (K.length : ℕ∞) ≤ N → ∃ g : Plane → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (iterD e (i :: K) (c n k) - g) 2 volume) atTop (𝓝 0) := by
    intro i K k hK
    refine exists_lp_limit (fun n => hmem n i K k hK)
      (δ := fun n => (C : ℝ≥0∞) * eLpNorm (moll n (V K) - V K) 2 volume) ?_ fun n m => ?_
    · have := ENNReal.Tendsto.const_mul (hmoll K hK) (Or.inr (ENNReal.coe_ne_top (r := C)))
      rwa [mul_zero] at this
    have h1 : eLpNorm (iterD e (i :: K) (c n k) - iterD e (i :: K) (c m k)) 2 volume ≤
        ∑ i, ∑ k, eLpNorm (iterD e (i :: K) (c n k) - iterD e (i :: K) (c m k)) 2 volume :=
      (Finset.single_le_sum
        (f := fun k => eLpNorm (iterD e (i :: K) (c n k) - iterD e (i :: K) (c m k)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k,
          eLpNorm (iterD e (i :: K) (c n k) - iterD e (i :: K) (c m k)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ i))
    refine (h1.trans (hdiff n m K hK)).trans ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    have hm : ∀ n, MemLp (moll n (V K)) 2 volume := fun n =>
      memLp_moll one_le_two (by norm_num) n (hVm K hK)
    have e1 : moll n (V K) - moll m (V K) = (moll n (V K) - V K) - (moll m (V K) - V K) := by
      abel
    rw [e1]
    exact eLpNorm_sub_le one_le_two
  choose g hg hgl using hlim
  let A : List (Fin 2) → Fin 2 → Plane → ℝ := fun J k =>
    match J with
    | [] => a k
    | i :: K => if h : (K.length : ℕ∞) ≤ N then g i K k h else 0
  have hA0 : ∀ k, A [] k = a k := fun k => rfl
  have hA : ∀ i (K : List (Fin 2)) k (h : (K.length : ℕ∞) ≤ N), A (i :: K) k = g i K k h :=
    fun i K k h => dite_eq_left h
  have hL1 : ∀ {f : ℕ → Plane → ℝ} {f0 : Plane → ℝ}, (∀ n, AEStronglyMeasurable (f n) volume) →
      AEStronglyMeasurable f0 volume →
      Tendsto (fun n => eLpNorm (f n - f0) 2 volume) atTop (𝓝 0) → ∀ S : Set Plane, IsCompact S →
      Tendsto (fun n => ∫⁻ x in S, ‖f n x - f0 x‖ₑ) atTop (𝓝 0) := by
    intro f f0 hfm hf0 ht S hS
    have hle : ∀ n, ∫⁻ x in S, ‖f n x - f0 x‖ₑ ≤
        eLpNorm (f n - f0) 2 volume * volume S ^ (1 / 2 : ℝ) := by
      intro n
      have hm : AEStronglyMeasurable (f n - f0) (volume.restrict S) := ((hfm n).sub hf0).restrict
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S)
        (p := 1) (q := 2) (f := f n - f0) one_le_two hm
      rw [eLpNorm_one_eq_lintegral_eNorm hm, Measure.restrict_apply_univ] at h1
      have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
        norm_num
      rw [e] at h1
      exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    have h2 := ENNReal.Tendsto.mul_const (b := volume S ^ (1 / 2 : ℝ)) ht
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS.measure_lt_top.ne))
    rw [zero_mul] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hle
  have hwd : ∀ j (J : List (Fin 2)) k, (J.length : ℕ∞) ≤ N →
      HasWeakDeriv univ (e j) (A J k) (A (j :: J) k) := by
    intro j J k hJN
    rw [hA j J k hJN]
    cases J with
    | nil =>
      rw [hA0]
      have h1 : g j [] k hJN =ᵐ[volume] da j k := by
        have h2 := tendsto_eLpNorm_moll_sub (p := 2) one_le_two (by norm_num) (hda j k)
        have h3 := hgl j [] k hJN
        simp only [hdc] at h3
        have h4 : eLpNorm (g j [] k hJN - da j k) 2 volume = 0 := by
          have h5 := h3.add h2
          rw [add_zero] at h5
          refine le_antisymm (ge_of_tendsto' h5 fun n => ?_) zero_le
          have e1 : g j [] k hJN - da j k =
              (moll n (da j k) - da j k) - (moll n (da j k) - g j [] k hJN) := by abel
          rw [e1, add_comm (eLpNorm _ _ _)]
          exact eLpNorm_sub_le one_le_two
        have h6 := (eLpNorm_eq_zero_iff two_ne_zero).1 h4
        filter_upwards [h6] with x hx
        exact sub_eq_zero.1 hx
      exact (hw j k).congr_ae Filter.EventuallyEq.rfl (ae_restrict_of_ae h1.symm)
    | cons i K =>
      have hKN : (K.length : ℕ∞) ≤ N :=
        le_trans (by exact_mod_cast Nat.le_succ K.length) hJN
      rw [hA i K k hKN]
      refine HasWeakDeriv.of_forall_isCompact_tendsto
        ((((hg i K k hKN)).locallyIntegrable one_le_two).locallyIntegrableOn univ)
        (((hg j (i :: K) k hJN).locallyIntegrable one_le_two).locallyIntegrableOn univ)
        fun S hS _ => ?_
      refine ⟨fun n => iterD e (i :: K) (c n k), fun n => iterD e (j :: i :: K) (c n k),
        fun n => ?_,
        hL1 (fun n => (hmem n i K k hKN).aestronglyMeasurable)
          (hg i K k hKN).aestronglyMeasurable (hgl i K k hKN) S hS,
        hL1 (fun n => (hmem n j (i :: K) k hJN).aestronglyMeasurable)
          (hg j (i :: K) k hJN).aestronglyMeasurable (hgl j (i :: K) k hJN) S hS⟩
      exact hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
        ((contDiff_iterD (hc n k) (i :: K)).of_le (m := 1)
          (by exact_mod_cast le_top)).contDiffOn (e j)
  refine ⟨A, hA0, hwd, fun i K k h => hA i K k h ▸ hg i K k h, fun K hK => ?_⟩
  have hle : ∀ n, ∑ i, ∑ k, eLpNorm (A (i :: K) k) 2 volume ≤
      (∑ i, ∑ k, eLpNorm (iterD e (i :: K) (c n k) - g i K k hK) 2 volume) +
        C * eLpNorm (V K) 2 volume := by
    intro n
    have h1 : ∀ i k, eLpNorm (A (i :: K) k) 2 volume ≤
        eLpNorm (iterD e (i :: K) (c n k) - g i K k hK) 2 volume +
          eLpNorm (iterD e (i :: K) (c n k)) 2 volume := by
      intro i k
      rw [hA i K k hK, add_comm]
      have e1 : g i K k hK = iterD e (i :: K) (c n k) -
          (iterD e (i :: K) (c n k) - g i K k hK) := by abel
      nth_rewrite 1 [e1]
      exact eLpNorm_sub_le one_le_two
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k).trans ?_
    simp only [Finset.sum_add_distrib (f := fun k => eLpNorm (iterD e (_ :: K) (c n k) -
      g _ K k hK) 2 volume)]
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ((hbound n K hK).trans (mul_le_mul_right ?_ _))
    exact eLpNorm_moll_le one_le_two (by norm_num) n (hVm K hK)
  have h0 : Tendsto (fun n => ∑ i, ∑ k,
      eLpNorm (iterD e (i :: K) (c n k) - g i K k hK) 2 volume) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun (i : Fin 2) _ =>
      tendsto_finsetSum Finset.univ fun (k : Fin 2) _ => hgl i K k hK
    simpa using this
  have h1 := h0.add_const ((C : ℝ≥0∞) * eLpNorm (V K) 2 volume)
  rw [zero_add] at h1
  exact ge_of_tendsto' h1 hle

end Magnetic
