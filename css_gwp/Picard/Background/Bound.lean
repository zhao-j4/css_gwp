module

public import css_gwp.Picard.Background.Bounded
public import css_gwp.Conservation.Defs
import css_gwp.Picard.Background.L4
import css_gwp.Configurations.ConnSmooth.Jet
import css_gwp.Configurations.SmoothRep
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.IterD

/-!
# The magnetic potential of the background configuration is bounded by its energy

The bound (C.21): `‖Å‖_{L⁴}` and `‖∇^{(n)} Å‖_{L²}`, `1 ≤ n ≤ N + 1`, are bounded in terms of the
covariant energy of order `N ≥ 2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private lemma bg_le_of_sq {x : ℝ≥0∞} {K : ℝ≥0} (h : x ^ 2 ≤ K) : x ≤ (K + 1 : ℝ≥0) := by
  rcases le_total x 1 with h1 | h1
  · exact h1.trans (by exact_mod_cast le_add_self)
  · refine (le_self_pow h1 two_ne_zero).trans (h.trans ?_)
    exact_mod_cast le_self_add

/-- (C.21): the magnetic potential of the background configuration is bounded by its energy. -/
theorem background_bound (N : ℕ) (hN : 2 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (K : ℝ≥0) (X₀ : FEConfig),
    IsBackground X₀ → covEnergy N (conn X₀.a) X₀.φ ≤ K →
    ∑ k, (eLpNorm (X₀.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (N + 1), gradNorm n 2 (X₀.a k)) ≤ C K := by
  obtain ⟨Ci, hi⟩ := magnetic_sobolev_Linfty
  obtain ⟨Cρ, hρ⟩ := eLpNorm_iterD_charge_le N
  obtain ⟨E, hE⟩ := eLpNorm_four_coulomb_le
  obtain ⟨Cj, hj⟩ := exists_coulomb_jet
  set S : ℝ≥0 → ℝ≥0 := fun M => Ci * (1 + M ^ (1 / 3 : ℝ) * M ^ (1 / 3 : ℝ)) with hS
  set B : ℝ≥0 → ℝ≥0 := fun K => Cρ (K + 1) (S (K + 1)) + (K + 1) + (K + 1) with hB
  refine ⟨fun K => ∑ _k : Fin 2, (E (B K + 2 * (K + 1)) +
    ∑ n ∈ Finset.Icc 1 (N + 1), 2 ^ n * (Cj * B K)), fun K X₀ h hcov => ?_⟩
  set M : ℝ≥0 := K + 1 with hM
  -- the data in the energy
  have hsq : ∀ x : ℝ≥0∞, x ^ 2 ≤ covEnergy N (conn X₀.a) X₀.φ → x ≤ M := fun x hx =>
    bg_le_of_sq (hx.trans hcov)
  have hq : eLpNorm (fun x => 1 - ‖X₀.φ x‖ ^ 2) 2 volume ≤ M :=
    hsq _ (le_add_right le_self_add)
  set G : Plane → ℝ := gaussTension X₀.φ (curv (conn X₀.a) (e 0) (e 1)) with hG
  have hGn : ∀ n ≤ N, gradNorm n 2 G ≤ M := fun n hn => by
    refine hsq _ (le_add_right (le_add_left ?_))
    exact Finset.single_le_sum (f := fun n => gradNorm n 2 G ^ 2) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  set U : List (Fin 2) → Plane → ℂ := fun J => iterCovD (conn X₀.a) e J X₀.φ with hU
  have hUn : ∀ n, 1 ≤ n → n ≤ N → jetNorm U n 2 ≤ M := fun n h1 h2 => by
    refine hsq _ (le_add_left ?_)
    exact Finset.single_le_sum (f := fun n => jetNorm U n 2 ^ 2) (fun _ _ => zero_le)
      (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hUI : ∀ I : List (Fin 2), 1 ≤ I.length → I.length ≤ N → eLpNorm (U I) 2 volume ≤ M := by
    intro I h1 h2
    refine le_trans ?_ (hUn _ h1 h2)
    have := Finset.single_le_sum (f := fun J : Fin I.length → Fin 2 =>
        eLpNorm (U (List.ofFn J)) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ I.get)
    simpa [jetNorm, List.ofFn_get] using this
  -- the sup bound of the scalar field
  have hjet : ∀ n, IsCovJet (conn X₀.a) n X₀.φ U := fun n =>
    isCovJet_of_contDiff (contDiff_conn_of h.smooth_a) h.smooth_φ n
  have hA : MemLpLoc (conn X₀.a) 2 := by
    intro T hT
    have : IsFiniteMeasure (volume.restrict T) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hT.measure_lt_top⟩
    have hc := (contDiff_conn_of h.smooth_a).continuous
    obtain ⟨b, hb⟩ := hT.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable b (ae_restrict_of_forall_mem hT.measurableSet hb)
  have hsup : eLpNorm X₀.φ ⊤ volume ≤ S M := by
    have h1 := hi (conn X₀.a) X₀.φ U hA (hjet 2)
      ((hUn 1 le_rfl (by omega)).trans_lt ENNReal.coe_lt_top)
      ((hUn 2 one_le_two hN).trans_lt ENNReal.coe_lt_top) X₀.memLp_charge
    refine h1.trans ?_
    rw [hS]
    push_cast
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    refine mul_le_mul_right (add_le_add le_rfl (mul_le_mul' ?_ ?_)) _
    · exact ENNReal.rpow_le_rpow hq (by norm_num)
    · exact ENNReal.rpow_le_rpow (hUn 2 one_le_two hN) (by norm_num)
  -- the magnetic field
  set ρ : Plane → ℝ := fun x => (1 - ‖X₀.φ x‖ ^ 2) / 2 with hρdef
  set F : Plane → ℝ := curv (conn X₀.a) (e 0) (e 1) with hF
  have hρs : ContDiff ℝ ∞ ρ := (contDiff_const.sub (h.smooth_φ.norm_sq ℝ)).div_const 2
  have hFs : ContDiff ℝ ∞ F := by
    have hc : ∀ (k : Fin 2), ContDiff ℝ ∞ fun y => conn X₀.a y (e k) := fun k =>
      (contDiff_conn_of h.smooth_a).clm_apply contDiff_const
    exact (((hc 1).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (((hc 0).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hGs : ContDiff ℝ ∞ G := hρs.sub hFs
  have hρ0 : eLpNorm ρ 2 volume ≤ M := by
    refine le_trans (eLpNorm_mono hρs.continuous.aestronglyMeasurable fun x => ?_) hq
    rw [hρdef]
    simp only [norm_div, Real.norm_ofNat]
    exact div_le_self (norm_nonneg _) one_le_two
  have hρJ : ∀ J : List (Fin 2), J.length ≤ N →
      eLpNorm (iterD e J ρ) 2 volume ≤ (Cρ M (S M) + M : ℝ≥0) := by
    intro J hJ
    rw [ENNReal.coe_add]
    rcases eq_or_ne J [] with rfl | hJ0
    · exact hρ0.trans le_add_self
    · exact (hρ X₀.a X₀.φ M (S M) h.smooth_a h.smooth_φ hsup hUI J
        (List.length_pos_iff.2 hJ0) hJ).trans le_self_add
  have hFJ : ∀ J : List (Fin 2), J.length ≤ N → eLpNorm (iterD e J F) 2 volume ≤ B K := by
    intro J hJ
    have hsub : iterD e J F = fun x => iterD e J ρ x - iterD e J G x := by
      have h1 : iterD e J (fun x => (-1 : ℝ) • G x) = fun x => (-1 : ℝ) • iterD e J G x :=
        iterD_clm_comp e ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) hGs J
      have h2 := iterD_fun_add (d := e) hρs (hGs.const_smul (-1 : ℝ)) J
      have h3 : (fun x => ρ x + (-1 : ℝ) • G x) = F := by
        funext x
        simp only [smul_eq_mul, hG, gaussTension, hρdef]
        ring
      rw [h3] at h2
      rw [h2]
      funext x
      have h4 := congrFun h1 x
      change _ + iterD e J (fun x => (-1 : ℝ) • G x) x = _
      rw [h4, neg_one_smul, ← sub_eq_add_neg]
    have hGJ : eLpNorm (iterD e J G) 2 volume ≤ M := by
      refine le_trans ?_ (hGn _ hJ)
      have := Finset.single_le_sum (f := fun I : Fin J.length → Fin 2 =>
          eLpNorm (iterD e (List.ofFn I) G) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ J.get)
      simpa [gradNorm, List.ofFn_get] using this
    rw [hsub]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [hB]
    exact (add_le_add (hρJ J hJ) hGJ).trans_eq (by push_cast; rfl)
  have hFm : ∀ J : List (Fin 2), J.length ≤ N → MemLp (iterD e J F) 2 volume := fun J hJ =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hFJ J hJ).trans_lt ENNReal.coe_lt_top)
  have hFw : ∀ j (J : List (Fin 2)), HasWeakDeriv univ (e j) (iterD e J F) (iterD e (j :: J) F) :=
    fun j J => hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      ((contDiff_iterD hFs J).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
  have hFae : X₀.F =ᵐ[volume] F := h.F_ae
  -- the `L⁴` bound
  have h4 : ∀ k, eLpNorm (X₀.a k) 4 volume ≤ E (B K + 2 * M) := by
    intro k
    set V : List (Fin 2) → Plane → ℝ := fun J => if J = [] then X₀.F else iterD e J F with hV
    have hV0 : V [] = X₀.F := ite_eq_left rfl
    have hVj : ∀ j : Fin 2, V [j] = iterD e [j] F := fun j => ite_eq_right (List.cons_ne_nil _ _)
    have hMB : (B K : ℝ≥0∞) ≤ (B K + 2 * M : ℝ≥0) := by exact_mod_cast le_self_add
    have hMM : (M : ℝ≥0∞) ≤ B K := by
      rw [ENNReal.coe_le_coe, hB]
      exact le_add_self
    refine hE (B K + 2 * M) X₀ U V h.coulomb (hjet 2) hV0 (fun j => ?_) ?_ ?_ (fun j => ?_) ?_ k
    · rw [hV0, hVj]
      exact (hFw j []).congr_ae (ae_restrict_of_ae hFae.symm) Filter.EventuallyEq.rfl
    · exact (hρ0.trans hMM).trans hMB
    · rw [hV0, eLpNorm_congr_ae hFae]
      exact (hFJ [] (Nat.zero_le _)).trans hMB
    · rw [hVj]
      exact (hFJ [j] (show 1 ≤ N by omega)).trans hMB
    · have h1 : wordNorm U 1 2 ≤ M := hUn 1 le_rfl (by omega)
      have h2 : wordNorm U 2 2 ≤ M := hUn 2 one_le_two hN
      refine (add_le_add h1 h2).trans ?_
      rw [← two_mul]
      exact_mod_cast (le_add_self : 2 * M ≤ B K + 2 * M)
  -- the derivatives
  obtain ⟨A, hA0, hAw, -, hAb⟩ := hj X₀.a X₀.da (fun J => iterD e J F) (N : ℕ∞) X₀.memLp_a
    X₀.weak_da X₀.memLp_da h.coulomb hFae.symm (fun j J _ => hFw j J)
    (fun J hJ => hFm J (by exact_mod_cast hJ))
  have hcl : ∀ k (J : List (Fin 2)), J.length ≤ N + 1 → iterD e J (X₀.a k) =ᵐ[volume] A J k := by
    intro k J
    induction J with
    | nil => exact fun _ => by rw [hA0]; rfl
    | cons j J ih =>
      intro hJ
      simp only [List.length_cons] at hJ
      have h1 : HasWeakDeriv univ (e j) (iterD e J (X₀.a k)) (iterD e (j :: J) (X₀.a k)) :=
        hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
          ((contDiff_iterD (h.smooth_a k) J).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn
          (e j)
      have h2 := (hAw j J k (by exact_mod_cast (show J.length ≤ N by omega))).congr_ae
        (ae_restrict_of_ae (ih (by omega)).symm) Filter.EventuallyEq.rfl
      have h3 := h1.ae_unique isOpen_univ h2
      rwa [Measure.restrict_univ] at h3
  have hd : ∀ k, ∀ n ∈ Finset.Icc 1 (N + 1), gradNorm n 2 (X₀.a k) ≤ 2 ^ n * (Cj * B K) := by
    intro k n hn
    rw [Finset.mem_Icc] at hn
    have hterm : ∀ J : Fin n → Fin 2,
        eLpNorm (iterD e (List.ofFn J) (X₀.a k)) 2 volume ≤ Cj * B K := by
      intro J
      rw [eLpNorm_congr_ae (hcl k _ (by simp; omega))]
      obtain ⟨i, L, hL⟩ := List.exists_cons_of_length_pos
        (show 0 < (List.ofFn J).length by simp; omega)
      have hLN : L.length ≤ N := by
        have := congrArg List.length hL
        simp at this
        omega
      rw [hL]
      have h1 : eLpNorm (A (i :: L) k) 2 volume ≤ ∑ i, ∑ k, eLpNorm (A (i :: L) k) 2 volume :=
        (Finset.single_le_sum (f := fun k => eLpNorm (A (i :: L) k) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun i => ∑ k, eLpNorm (A (i :: L) k) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ i))
      refine h1.trans ((hAb L (by exact_mod_cast hLN)).trans ?_)
      exact mul_le_mul_right (hFJ L hLN) _
    refine (Finset.sum_le_sum fun J _ => hterm J).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun k _ => ?_
  push_cast
  exact add_le_add (h4 k) (Finset.sum_le_sum (hd k))

end Magnetic
