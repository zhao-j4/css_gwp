module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.LinearDefs
import css_gwp.Picard.ConnBounds.Basic
import css_gwp.Picard.PathHelmholtz.Slice
import css_gwp.Configurations.ConnSmooth.Jet
import css_gwp.Configurations.SmoothRep
import css_gwp.Gauge.Helmholtz.Classes
import css_gwp.Gauge.Helmholtz.Gradient
import css_gwp.Magnetic.Covariant.IterD

/-!
# Section 7: smoothness of a divergence free field with curl in `H^∞`

A divergence free field in `L⁴` whose curl `F` is in `H^∞` is smooth, and
`‖∇^{(n+1)} b‖_{L²} ≤ 4 ‖∇^{(n)} F‖_{L²}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

private lemma contDiff_dir {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ fun x => fderiv ℝ f x v :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The `L²` bound of `∇h` for a smooth field `h` with `div h = 0` and `curl h = G`. -/
private lemma sum_eLpNorm_fderiv_le {h : Fin 2 → Plane → ℝ} (hs : ∀ k, ContDiff ℝ ∞ (h k))
    (hm : ∀ j k, MemLp (fun x => fderiv ℝ (h k) x (e j)) 2 volume) {G : Plane → ℝ}
    (hcurl : ∀ x, fderiv ℝ (h 1) x (e 0) - fderiv ℝ (h 0) x (e 1) = G x)
    (hdiv : ∀ x, fderiv ℝ (h 0) x (e 0) + fderiv ℝ (h 1) x (e 1) = 0) :
    ∑ j, ∑ k, eLpNorm (fun x => fderiv ℝ (h k) x (e j)) 2 volume ≤ 4 * eLpNorm G 2 volume := by
  set q : Fin 2 → Fin 2 → Plane → ℝ := fun j k x => fderiv ℝ (h k) x (e j) with hq
  set w : Fin 2 → Plane → ℝ := ![0, fun x => -G x] with hw
  set B : Fin 2 → Plane → ℝ := ![q 1 1, fun x => -q 0 1 x] with hB
  set C : Fin 2 → Plane → ℝ := ![q 0 0, q 1 0] with hC
  have h1 : ∀ k, ContDiff ℝ 1 (h k) := fun k => (hs k).of_le (by exact_mod_cast le_top)
  have H : IsHelmholtz 2 w B C := by
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun η hη hc => ?_, fun η hη hc => ?_⟩
    · fin_cases j
      · exact hm 1 1
      · exact (hm 0 1).neg
    · fin_cases j
      · exact hm 0 0
      · exact hm 1 0
    · refine Eventually.of_forall fun x => ?_
      fin_cases j
      · simp [hw, hB, hC, hq]
        linarith [hdiv x]
      · simp [hw, hB, hC, hq]
        linarith [hcurl x]
    · have := integral_curl_of_contDiff (a := fun _ => h 1) (fun _ => h1 1) hη hc
      have s : ∀ x, fderiv ℝ (q 1 1) x (e 0) = fderiv ℝ (q 0 1) x (e 1) := fun x =>
        fderiv_apply_comm (((hs 1).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt)
          (e 0) (e 1)
      have c := integral_curl_of_contDiff (a := ![q 0 1, q 1 1])
        (fun k => by
          fin_cases k
          · exact (contDiff_dir (hs 1) (e 0)).of_le (by exact_mod_cast le_top)
          · exact (contDiff_dir (hs 1) (e 1)).of_le (by exact_mod_cast le_top)) hη hc
      have z : ∀ x, fderiv ℝ (q 1 1) x (e 0) - fderiv ℝ (q 0 1) x (e 1) = 0 := fun x =>
        sub_eq_zero.2 (s x)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, z, mul_zero, integral_zero,
        neg_zero] at c
      have e1 : (fun x => fderiv ℝ η x (e 0) * B 0 x + fderiv ℝ η x (e 1) * B 1 x) =
          fun x => fderiv ℝ η x (e 0) * q 1 1 x - fderiv ℝ η x (e 1) * q 0 1 x := by
        funext x
        simp only [hB, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1]
      exact c
    · have s : ∀ x, fderiv ℝ (q 1 0) x (e 0) = fderiv ℝ (q 0 0) x (e 1) := fun x =>
        fderiv_apply_comm (((hs 0).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt)
          (e 0) (e 1)
      have c := integral_curl_of_contDiff (a := ![q 0 0, q 1 0])
        (fun k => by
          fin_cases k
          · exact (contDiff_dir (hs 0) (e 0)).of_le (by exact_mod_cast le_top)
          · exact (contDiff_dir (hs 0) (e 1)).of_le (by exact_mod_cast le_top)) hη hc
      have z : ∀ x, fderiv ℝ (q 1 0) x (e 0) - fderiv ℝ (q 0 0) x (e 1) = 0 := fun x =>
        sub_eq_zero.2 (s x)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, z, mul_zero, integral_zero,
        neg_zero] at c
      exact c
  have hw2 : ∑ j, eLpNorm (w j) 2 volume = eLpNorm G 2 volume := by
    have e1 : eLpNorm (fun x => -G x) 2 volume = eLpNorm G 2 volume :=
      eLpNorm_neg G 2 volume
    simp [hw, Fin.sum_univ_two, e1]
  have b := fun k => (H.eLpNorm_le k).1
  have c := fun k => (H.eLpNorm_le k).2
  simp only [hw2] at b c
  have b0 : eLpNorm (q 1 1) 2 volume ≤ eLpNorm G 2 volume := b 0
  have b1 : eLpNorm (q 0 1) 2 volume ≤ eLpNorm G 2 volume := by
    have e1 : eLpNorm (fun x => -q 0 1 x) 2 volume = eLpNorm (q 0 1) 2 volume :=
      eLpNorm_neg (q 0 1) 2 volume
    rw [← e1]
    exact b 1
  have c0 : eLpNorm (q 0 0) 2 volume ≤ eLpNorm G 2 volume := c 0
  have c1 : eLpNorm (q 1 0) 2 volume ≤ eLpNorm G 2 volume := c 1
  simp only [Fin.sum_univ_two]
  refine (add_le_add (add_le_add c0 b1) (add_le_add c1 b0)).trans_eq ?_
  ring

private lemma sum_words_succ (n : ℕ) (f : List (Fin 2) → ℝ≥0∞) :
    ∑ J : Fin (n + 1) → Fin 2, f (List.ofFn J) =
      ∑ K : Fin n → Fin 2, ∑ j, f (j :: List.ofFn K) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun j _ => ?_
  simp [List.ofFn_succ]

/-- A divergence free field in `L⁴` with curl `F ∈ H^∞` has a smooth representative `b`, and
`‖∇^{(n+1)} b‖_{L²} ≲ ‖∇^{(n)} F‖_{L²}`. -/
theorem exists_smooth_df {F : Plane → ℝ} (hF : Hinf F) {B : Fin 2 → Plane → ℝ}
    (hB : ∀ k, MemLp (B k) 4 volume) (hdiv : HasWeakDiv B 0) (hcurl : HasWeakCurl B F) :
    ∃ b : Fin 2 → Plane → ℝ, (∀ k, ContDiff ℝ ∞ (b k)) ∧ (∀ k, B k =ᵐ[volume] b k) ∧
      (∀ j k, Hinf fun x => fderiv ℝ (b k) x (e j)) ∧
      ∀ n, ∑ k, gradNorm (n + 1) 2 (b k) ≤ 4 * gradNorm n 2 F := by
  obtain ⟨da, hda, hda2⟩ := exists_weakDeriv_of_div_curl hB (hF.2 []) hdiv hcurl
  obtain ⟨Cj, hj⟩ := exists_coulomb_jet
  have hBl : ∀ k, LocallyIntegrable (B k) := fun k => (hB k).locallyIntegrable (by norm_num)
  have hdal : ∀ j k, LocallyIntegrable (da j k) := fun j k =>
    (hda2 j k).locallyIntegrable one_le_two
  -- the pointwise identities for the weak derivatives
  have hdiv0 : ∀ᵐ x, da 0 0 x + da 1 1 x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hdal 0 0).add (hdal 1 1))
      fun η hη hc => ?_
    have i : ∀ j k, Integrable fun x => η x • da j k x := fun j k =>
      (hdal j k).integrable_smul_left_of_hasCompactSupport hη.continuous hc
    have h0 := (hda 0 0).2.2 η hη hc (subset_univ _)
    have h1 := (hda 1 1).2.2 η hη hc (subset_univ _)
    have h := hdiv.2 η hη hc
    have i' : ∀ (k : Fin 2) (v : Plane), Integrable fun x => fderiv ℝ η x v * B k x :=
      fun k v => (hBl k).integrable_smul_left_of_hasCompactSupport
        ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
    rw [integral_add (i' 0 _) (i' 1 _)] at h
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at h
    simp only [smul_eq_mul] at h0 h1 i ⊢
    simp only [mul_add]
    rw [integral_add (i 0 0) (i 1 1)]
    linarith
  have hcurlae : F =ᵐ[volume] fun x => da 0 1 x - da 1 0 x := by
    have hz : ∀ᵐ x, F x - (da 0 1 x - da 1 0 x) = 0 := by
      have hFl : LocallyIntegrable F := hcurl.1
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hFl.sub ((hdal 0 1).sub (hdal 1 0)))
        fun η hη hc => ?_
      have i : ∀ j k, Integrable fun x => η x • da j k x := fun j k =>
        (hdal j k).integrable_smul_left_of_hasCompactSupport hη.continuous hc
      have iF : Integrable fun x => η x • F x :=
        hFl.integrable_smul_left_of_hasCompactSupport hη.continuous hc
      have h0 := (hda 0 1).2.2 η hη hc (subset_univ _)
      have h1 := (hda 1 0).2.2 η hη hc (subset_univ _)
      have h := hcurl.2 η hη hc
      have i' : ∀ (k : Fin 2) (v : Plane), Integrable fun x => fderiv ℝ η x v * B k x :=
        fun k v => (hBl k).integrable_smul_left_of_hasCompactSupport
          ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
      rw [integral_sub (i' 1 _) (i' 0 _)] at h
      simp only [smul_eq_mul] at h0 h1 i iF ⊢
      simp only [mul_sub]
      rw [integral_sub (f := fun x => η x * F x)
        (g := fun x => η x * da 0 1 x - η x * da 1 0 x) iF ((i 0 1).sub (i 1 0)),
        integral_sub (i 0 1) (i 1 0)]
      linarith
    exact hz.mono fun x hx => sub_eq_zero.1 hx
  -- all derivatives of `B`
  have hFs : ∀ J, ContDiff ℝ ∞ (iterD e J F) := fun J => (hF.iterD J).1
  obtain ⟨A, hA0, hAw, hAm, -⟩ := hj B da (fun J => iterD e J F) ⊤ hB hda hda2 hdiv0 hcurlae
    (fun j J _ => hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      ((hFs J).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j))
    (fun J _ => hF.2 J)
  have hw : ∀ j (J : List (Fin 2)) k, HasWeakDeriv univ (e j) (A J k) (A (j :: J) k) :=
    fun j J k => hAw j J k le_top
  have hm : ∀ i (K : List (Fin 2)) k, MemLp (A (i :: K) k) 2 volume :=
    fun i K k => hAm i K k le_top
  have hloc : ∀ J k, MemLpLoc (A J k) 2 := by
    intro J k K hK
    cases J with
    | nil =>
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      rw [hA0]
      exact ((hB k).restrict K).mono_exponent (by norm_num)
    | cons i J => exact (hm i J k).restrict K
  have hrep : ∀ k, ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ J, iterD e J g =ᵐ[volume] A J k :=
    fun k => exists_contDiff_rep (V := fun J => A J k) (fun j J => hw j J k) fun J => hloc J k
  choose b hb hbae using hrep
  have hBb : ∀ k, B k =ᵐ[volume] b k := fun k => by
    have := hbae k []
    rw [hA0] at this
    exact this.symm
  -- the derivatives of `b` are in `L²`
  have hne : ∀ (J : List (Fin 2)), J ≠ [] → ∀ k, MemLp (iterD e J (b k)) 2 volume := by
    intro J hJ k
    cases J with
    | nil => exact absurd rfl hJ
    | cons i K => exact (hm i K k).ae_eq (hbae k (i :: K)).symm
  have hHinf : ∀ j k, Hinf fun x => fderiv ℝ (b k) x (e j) := by
    intro j k
    refine ⟨contDiff_dir (hb k) _, fun J => ?_⟩
    have e1 : iterD e J (fun x => fderiv ℝ (b k) x (e j)) = iterD e (J ++ [j]) (b k) := by
      rw [iterD_append]
      rfl
    rw [e1]
    exact hne _ (by simp) k
  refine ⟨b, hb, hBb, hHinf, fun n => ?_⟩
  -- the equations for `b`
  have hbcurl : HasWeakCurl b F := by
    refine ⟨hcurl.1, fun η hη hc => ?_⟩
    rw [← hcurl.2 η hη hc]
    refine integral_congr_ae ?_
    filter_upwards [hBb 0, hBb 1] with x h0 h1
    rw [h0, h1]
  have hbdiv : HasWeakDiv b 0 := by
    refine ⟨hdiv.1, fun η hη hc => ?_⟩
    rw [← hdiv.2 η hη hc]
    refine integral_congr_ae ?_
    filter_upwards [hBb 0, hBb 1] with x h0 h1
    rw [h0, h1]
  have hb1 : ∀ k, ContDiff ℝ 1 (b k) := fun k => (hb k).of_le (by exact_mod_cast le_top)
  have pc : (fun x => fderiv ℝ (b 1) x (e 0) - fderiv ℝ (b 0) x (e 1)) = F :=
    funext fun x => curl_eq_of_hasWeakCurl hb1 hF.1.continuous hbcurl x
  have pd : (fun x => fderiv ℝ (b 0) x (e 0) + fderiv ℝ (b 1) x (e 1)) = fun _ => (0 : ℝ) :=
    funext fun x => div_eq_zero_of_hasWeakDiv hb1 hbdiv x
  have key : ∀ K : List (Fin 2),
      ∑ j, ∑ k, eLpNorm (iterD e (j :: K) (b k)) 2 volume ≤
        4 * eLpNorm (iterD e K F) 2 volume := by
    intro K
    refine sum_eLpNorm_fderiv_le (h := fun k => iterD e K (b k)) (fun k => ?_) (fun j k => ?_)
      (fun x => ?_) (fun x => ?_)
    · exact contDiff_iterD (hb k) K
    · exact hne (j :: K) (by simp) k
    · have h := congrArg (fun f => iterD e K f x) pc
      simp only [iterD_fun_sub (contDiff_dir (hb 1) (e 0)) (contDiff_dir (hb 0) (e 1)),
        AffineBounds.iterD_fderiv_comm (hb 1), AffineBounds.iterD_fderiv_comm (hb 0)] at h
      exact h
    · have h := congrArg (fun f => iterD e K f x) pd
      have z : iterD e K (fun _ : Plane => (0 : ℝ)) x = 0 :=
        congrFun (iterD_fun_zero K) x
      simp only [iterD_fun_add (contDiff_dir (hb 0) (e 0)) (contDiff_dir (hb 1) (e 1)),
        AffineBounds.iterD_fderiv_comm (hb 0), AffineBounds.iterD_fderiv_comm (hb 1), z] at h
      exact h
  have hsum : ∑ k, gradNorm (n + 1) 2 (b k) =
      ∑ K : Fin n → Fin 2, ∑ j, ∑ k, eLpNorm (iterD e (j :: List.ofFn K) (b k)) 2 volume := by
    unfold gradNorm
    rw [Finset.sum_congr rfl fun k _ =>
      sum_words_succ n fun J => eLpNorm (iterD e J (b k)) 2 volume, Finset.sum_comm]
    exact Finset.sum_congr rfl fun K _ => Finset.sum_comm
  rw [hsum]
  unfold gradNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun K _ => key _

end Magnetic
