module

public import css_gwp.Picard.ApproxData.Limits
public import css_gwp.Picard.Defs
public import css_gwp.Conservation.Defs
public import css_gwp.Picard.Background
public import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Magnetic.Covariant.IterD

/-!
# Convergence of the covariant derivatives of the approximations

Auxiliary file for Appendix C (`exists_approx_data`): the covariant derivatives of
`(Å + v_n, φ̊ + u_n)` differ from those of `(Å, φ̊)` by Cauchy sequences in `H^{N-|J|}`, and they
converge to the covariant jet of the limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-- The components of `conn c`. -/
theorem conn_single (c : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) : conn c x (e j) = c j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

/-- A continuous function with finite `L^∞` norm is bounded everywhere. -/
theorem bound_of_top {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) (h : eLpNorm f ⊤ volume ≠ ⊤) : ∃ B : ℝ≥0, ∀ x, ‖f x‖ₑ ≤ B := by
  refine ⟨(eLpNorm f ⊤ volume).toNNReal, fun x => ?_⟩
  rw [ENNReal.coe_toNNReal h]
  have hae : ∀ᵐ y ∂(volume : Measure Plane), ‖f y‖ₑ ≤ eLpNorm f ⊤ volume := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hc : IsClosed {y : Plane | ‖f y‖ₑ ≤ eLpNorm f ⊤ volume} :=
    isClosed_le hf.eNorm continuous_const
  have hd := Measure.dense_of_ae hae
  have hu := hc.closure_eq
  rw [hd.closure_eq] at hu
  exact (hu ▸ mem_univ x : x ∈ {y : Plane | ‖f y‖ₑ ≤ eLpNorm f ⊤ volume})

/-- The derivatives of a function with `gradNorm n ⊤ < ⊤` are bounded. -/
theorem bound_of_gradNorm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n, gradNorm n ⊤ f < ⊤) (J : List (Fin 2)) :
    ∃ B : ℝ≥0, ∀ x, ‖iterD e J (fun y => (f y : ℂ)) x‖ₑ ≤ B := by
  have h1 : eLpNorm (iterD e J f) ⊤ volume ≤ gradNorm J.length ⊤ f := by
    have h2 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
      eLpNorm (iterD e (List.ofFn K) f) ⊤ volume) (fun _ _ => zero_le) (Finset.mem_univ J.get)
    simp only [List.ofFn_get] at h2
    exact h2
  refine bound_of_top
    (contDiff_iterD (f := fun y => (f y : ℂ)) (Complex.ofRealCLM.contDiff.comp hf) J).continuous
    ?_
  rw [eLpNorm_iterD_ofReal hf]
  exact (h1.trans_lt (h _)).ne

/-- A continuous real linear image of an `H^∞` function is in `H^∞`. -/
theorem hinf_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → ℂ}
    (hf : Hinf f) (L : ℂ →L[ℝ] F) : Hinf fun x => L (f x) :=
  ⟨L.contDiff.comp hf.1, fun J => by
    rw [iterD_clm_comp e L hf.1 J]; exact L.comp_memLp' (hf.2 J)⟩

/-- Complexification of a weak jet. -/
theorem weakJet_ofReal {N : ℕ} {f : Plane → ℝ} {V : List (Fin 2) → Plane → ℝ}
    (h : IsWeakJet N f V) : IsWeakJet N (fun x => (f x : ℂ)) (fun J x => (V J x : ℂ)) :=
  ⟨by rw [h.nil], fun j J hJ => (h.cons j J hJ).clm_comp Complex.ofRealCLM⟩

/-- A constant sequence in `H^m`. -/
theorem hc_const {m : ℕ} {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ J : List (Fin 2), J.length ≤ m → MemLp (iterD e J f) 2 volume) :
    HC m fun _ => f :=
  ⟨fun _ => hf, fun J hJ => L2C.const (h J hJ)⟩

/-- Membership in `L²` from a finite `sobNorm`. -/
theorem memLp_of_sobNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    {V : List (Fin 2) → Plane → F} (h : sobNorm V N < ⊤) (J : List (Fin 2)) (hJ : J.length ≤ N) :
    MemLp (V J) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((eLpNorm_le_sobNorm V hJ).trans_lt h)

/-- The differences `𝐃_{Å + r_n}^J (Φ + u_n) - 𝐃_Å^J Φ` form a Cauchy sequence in `H^{N - |J|}`
if `r_n`, `u_n` do so in `H^N`, `N ≥ 3`. -/
theorem hc_iterCovD {N : ℕ} (hN : 3 ≤ N) {Å : Fin 2 → Plane → ℝ} {Φ : Plane → ℂ}
    (hÅs : ∀ k, ContDiff ℝ ∞ (Å k)) (hΦs : ContDiff ℝ ∞ Φ)
    (hÅb : ∀ (k : Fin 2) (J : List (Fin 2)), ∃ B : ℝ≥0, ∀ x,
      ‖iterD e J (fun y => (Å k y : ℂ)) x‖ₑ ≤ B)
    (hbb : ∀ J p : List (Fin 2), ∃ B : ℝ≥0, ∀ x, ‖iterD e p (iterCovD (conn Å) e J Φ) x‖ₑ ≤ B)
    {r : Fin 2 → ℕ → Plane → ℝ} {un : ℕ → Plane → ℂ} (hrs : ∀ k n, ContDiff ℝ ∞ (r k n))
    (hvc : ∀ k, HC N fun n x => (r k n x : ℂ)) (huc : HC N un) :
    ∀ J : List (Fin 2), J.length ≤ N → HC (N - J.length) fun n x =>
      iterCovD (conn fun k x => Å k x + r k n x) e J (fun x => Φ x + un n x) x -
        iterCovD (conn Å) e J Φ x := by
  set Åc : Fin 2 → Plane → ℂ := fun k x => (Å k x : ℂ) with hÅc
  have hÅcs : ∀ k, ContDiff ℝ ∞ (Åc k) := fun k => Complex.ofRealCLM.contDiff.comp (hÅs k)
  set vn : Fin 2 → ℕ → Plane → ℂ := fun k n x => (r k n x : ℂ) with hvn
  set aI : ℕ → Fin 2 → Plane → ℝ := fun n k x => Å k x + r k n x with haI
  set φI : ℕ → Plane → ℂ := fun n x => Φ x + un n x with hφI
  set D : List (Fin 2) → ℕ → Plane → ℂ := fun J n => iterCovD (conn (aI n)) e J (φI n) with hD
  set b : List (Fin 2) → Plane → ℂ := fun J => iterCovD (conn Å) e J Φ with hb
  have hbs : ∀ J, ContDiff ℝ ∞ (b J) := fun J => contDiff_iterCovD_conn hÅs hΦs J
  have hDs : ∀ J n, ContDiff ℝ ∞ (D J n) := fun J n =>
    contDiff_iterCovD_conn (fun k => (hÅs k).add (hrs k n)) (hΦs.add (huc.smooth n)) J
  change ∀ J : List (Fin 2), J.length ≤ N → HC (N - J.length) fun n x => D J n x - b J x
  intro J
  induction J with
  | nil =>
    intro _
    have he : (fun n x => D [] n x - b [] x) = un := by
      funext n x
      exact add_sub_cancel_left (Φ x) (un n x)
    rw [he]
    exact huc
  | cons j J ih =>
    intro hJ
    rw [List.length_cons] at hJ ⊢
    have hw := ih (by omega)
    set m := N - (J.length + 1) with hm
    have hw1 : HC (m + 1) fun n x => D J n x - b J x := hw.mono (by omega)
    have hwm : HC m fun n x => D J n x - b J x := hw.mono (by omega)
    have h1 := hw1.deriv j
    have h2 : HC m fun n x => Åc j x * (D J n x - b J x) := HC.bdd_mul (hÅcs j) (hÅb j) hwm
    have h3 : HC m fun n x => vn j n x * (D J n x - b J x) :=
      (hvc j).mul hwm hN (by omega)
    have h4 : HC m fun n x => b J x * vn j n x :=
      HC.bdd_mul (hbs J) (hbb J) ((hvc j).mono (by omega))
    have hsum := ((h1.sub (h2.const_mul Complex.I)).sub (h3.const_mul Complex.I)).sub
      (h4.const_mul Complex.I)
    have he : (fun n x => D (j :: J) n x - b (j :: J) x) = fun n x =>
        fderiv ℝ (fun y => D J n y - b J y) x (e j) -
          Complex.I * (Åc j x * (D J n x - b J x)) -
          Complex.I * (vn j n x * (D J n x - b J x)) - Complex.I * (b J x * vn j n x) := by
      funext n x
      have h5 : D (j :: J) n x = fderiv ℝ (D J n) x (e j) -
          Complex.I * (aI n j x : ℂ) * D J n x := by
        rw [← conn_single (aI n) x j]; rfl
      have h6 : b (j :: J) x = fderiv ℝ (b J) x (e j) -
          Complex.I * (Å j x : ℂ) * b J x := by
        rw [← conn_single Å x j]; rfl
      have h7 : (aI n j x : ℂ) = Åc j x + vn j n x := by
                simp only [haI, hÅc, hvn, Complex.ofReal_add]
      have h8 : (Å j x : ℂ) = Åc j x := rfl
      rw [h5, h6, h7, h8, fderiv_fun_sub ((hDs J n).differentiable (by simp) x)
        ((hbs J).differentiable (by simp) x), sub_apply]
      ring
    rw [he]
    exact hsum

/-- The covariant derivatives `D J n` of smooth approximations `(a_n, D [] n)` which converge in
`L²` converge to the covariant jet `U` of the limit. -/
theorem tendsto_iterCovD {X : FEConfig} {U : List (Fin 2) → Plane → ℂ}
    (hU : IsCovJet (conn X.a) 3 X.φ U)
    (hUfin : ∀ J : List (Fin 2), J ≠ [] → J.length ≤ 3 → MemLp (U J) 2 volume)
    (hU0m : AEStronglyMeasurable (U []) volume)
    (hU0 : ∀ K : Set Plane, IsCompact K → MemLp (U []) 2 (volume.restrict K))
    (hXa : ∀ (j : Fin 2) (K : Set Plane), IsCompact K →
      MemLp (fun x => (X.a j x : ℂ)) 2 (volume.restrict K))
    {D : List (Fin 2) → ℕ → Plane → ℂ} {aI : ℕ → Fin 2 → Plane → ℝ}
    (hDs : ∀ J n, ContDiff ℝ ∞ (D J n)) (haIs : ∀ n k, ContDiff ℝ ∞ (aI n k))
    (hrec : ∀ (j : Fin 2) (J : List (Fin 2)) (n : ℕ) (x : Plane), D (j :: J) n x =
      fderiv ℝ (D J n) x (e j) - Complex.I * (aI n j x : ℂ) * D J n x)
    (haIt : ∀ j, Tendsto (fun n => eLpNorm (fun x => (aI n j x : ℂ) - (X.a j x : ℂ)) 2 volume)
      atTop (𝓝 0))
    (hD0 : Tendsto (fun n => eLpNorm (fun x => D [] n x - U [] x) 2 volume) atTop (𝓝 0))
    (hDl : ∀ J : List (Fin 2), J ≠ [] → J.length ≤ 3 → L2C (D J)) :
    ∀ J : List (Fin 2), J.length ≤ 3 →
      Tendsto (fun n => eLpNorm (fun x => D J n x - U J x) 2 volume) atTop (𝓝 0) := by
  have hloc : ∀ (f : Plane → ℂ), Continuous f → ∀ K : Set Plane, IsCompact K →
      MemLp f 2 (volume.restrict K) := by
    intro f hf K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hK.measurableSet).mono hC)
  have hUloc : ∀ J : List (Fin 2), J.length ≤ 3 → ∀ K : Set Plane, IsCompact K →
      MemLp (U J) 2 (volume.restrict K) := by
    intro J hJ K hK
    rcases eq_or_ne J [] with rfl | hJ0
    · exact hU0 K hK
    · exact (hUfin J hJ0 hJ).restrict K
  intro J
  induction J with
  | nil => exact fun _ => hD0
  | cons j J ih =>
    intro hJ
    rw [List.length_cons] at hJ
    have hJt := ih (by omega)
    obtain ⟨h, hh, hht⟩ := (hDl (j :: J) (List.cons_ne_nil _ _)
      (by rw [List.length_cons]; omega)).exists_limit
    have hUm : AEStronglyMeasurable (U J) volume := by
      rcases eq_or_ne J [] with rfl | hJ0
      · exact hU0m
      · exact (hUfin J hJ0 (by omega)).aestronglyMeasurable
    have hDm : ∀ n K, IsCompact K → MemLp (D J n) 2 (volume.restrict K) := fun n K hK =>
      hloc _ (hDs J n).continuous K hK
    have haIm : ∀ n K, IsCompact K →
        MemLp (fun x => (aI n j x : ℂ)) 2 (volume.restrict K) := fun n K hK =>
      hloc _ (Complex.continuous_ofReal.comp (haIs n j).continuous) K hK
    have hprod : ∀ K, IsCompact K → Tendsto (fun n => ∫⁻ x in K,
        ‖(aI n j x : ℂ) * D J n x - (X.a j x : ℂ) * U J x‖ₑ) atTop (𝓝 0) := fun K hK =>
      tendsto_lintegral_mul (hXa j K hK) (hUloc J (by omega) K hK) (fun n => haIm n K hK)
        (fun n => hDm n K hK) (haIt j) hJt
    have hprodL : LocallyIntegrable (fun x => (X.a j x : ℂ) * U J x) volume := by
      refine locallyIntegrable_iff.2 fun K hK => ?_
      exact (hXa j K hK).integrable_mul (hUloc J (by omega) K hK)
    have hUL : LocallyIntegrable (U J) volume := by
      refine locallyIntegrable_iff.2 fun K hK => ?_
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
      exact (hUloc J (by omega) K hK).integrable one_le_two
    have haUL : LocallyIntegrable (fun x => Complex.I * (X.a j x : ℂ) * U J x) volume := by
      have he : (fun x => Complex.I * (X.a j x : ℂ) * U J x) =
          fun x => Complex.I • ((X.a j x : ℂ) * U J x) := by
        funext x; rw [smul_eq_mul, mul_assoc]
      rw [he]
      exact hprodL.smul Complex.I
    have hsumL := (hh.locallyIntegrable one_le_two).add haUL
    have hweak : HasWeakDeriv univ (e j) (U J)
        (fun x => h x + Complex.I * (X.a j x : ℂ) * U J x) := by
      refine HasWeakDeriv.of_forall_isCompact_tendsto (hUL.locallyIntegrableOn _)
        (hsumL.locallyIntegrableOn _) fun K hK _ => ?_
      refine ⟨D J, fun n x => fderiv ℝ (D J n) x (e j),
        fun n => weakDeriv_smooth (hDs J n) j,
        tendsto_lintegral_of_L2 (fun n => (hDs J n).continuous.aestronglyMeasurable) hUm hJt hK,
        ?_⟩
      have h1 := tendsto_lintegral_of_L2
        (fun n => (hDs (j :: J) n).continuous.aestronglyMeasurable)
        hh.aestronglyMeasurable hht hK
      have h2 := h1.add (hprod K hK)
      rw [add_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun _ => zero_le) fun n => ?_
      have hm : AEStronglyMeasurable (fun x => D (j :: J) n x - h x) (volume.restrict K) :=
        ((hDs (j :: J) n).continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable).restrict
      rw [← lintegral_add_left' hm.eNorm]
      refine lintegral_mono fun x => le_of_eq_of_le (congrArg _ ?_)
        ((eNorm_add_le (D (j :: J) n x - h x)
          (Complex.I * ((aI n j x : ℂ) * D J n x - (X.a j x : ℂ) * U J x))).trans
          (add_le_add le_rfl (le_of_eq ?_)))
      · rw [hrec j J n x]
        ring
      · rw [eNorm_mul, ← ofReal_norm Complex.I, Complex.norm_I, ENNReal.ofReal_one, one_mul]
    have hcov : HasWeakCovD univ (conn X.a) (e j) (U J) h := by
      have he : ∀ x, (conn X.a x (e j) : ℂ) = (X.a j x : ℂ) := fun x => by rw [conn_single]
      refine ⟨?_, ?_⟩
      · simp only [he]
        exact hprodL.locallyIntegrableOn _
      · simp only [he]
        exact hweak
    have hae : h =ᵐ[volume] U (j :: J) :=
      hcov.ae_eq_of_ae_eq (hU.cons j J (by omega)) EventuallyEq.rfl
    refine hht.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

end Magnetic.FiniteOrder
