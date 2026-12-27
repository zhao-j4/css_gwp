module

public import css_gwp.Difference.Source.Norms
public import css_gwp.Difference.Source.Algebra
import css_gwp.Tension.Main.Differences
import css_gwp.Tension.SchrodingerDiff.Words
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Covariant.IterD

/-!
# Section 10: the difference of the commutator sources at `s = S`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The weighted difference of one word of two real fields. -/
private theorem eLpNorm_weighted_sub_le {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (K : List (Fin 2)) (p : ℝ≥0∞) {w : ℝ} (hw : 0 ≤ w) :
    eLpNorm (fun x => (w : ℂ) * ((iterD e K f x : ℝ) : ℂ) -
        (w : ℂ) * ((iterD e K g x : ℝ) : ℂ)) p volume ≤
      ENNReal.ofReal w * gradNorm K.length p (fun x => f x - g x) := by
  have hc : ∀ h : Plane → ℝ, ContDiff ℝ ∞ h → ContDiff ℝ ∞ fun x => (h x : ℂ) := fun h hh =>
    Complex.ofRealCLM.contDiff.comp hh
  have key : ∀ h : Plane → ℝ, ContDiff ℝ ∞ h → ∀ x,
      iterD e K (fun y => (h y : ℂ)) x = ((iterD e K h x : ℝ) : ℂ) := fun h hh x =>
    iterD_ofReal isOpen_univ hh.contDiffOn e K (mem_univ x)
  have e1 : (fun x => (w : ℂ) * ((iterD e K f x : ℝ) : ℂ) -
        (w : ℂ) * ((iterD e K g x : ℝ) : ℂ)) =
      fun x => (w : ℂ) * ((iterD e K (fun y => f y - g y) x : ℝ) : ℂ) := by
    funext x
    have h1 := congrFun (iterD_fun_sub (d := e) (hc f hf) (hc g hg) K) x
    have e2 : (fun y => (f y : ℂ) - (g y : ℂ)) = fun y => ((f y - g y : ℝ) : ℂ) := by
      funext y
      rw [Complex.ofReal_sub]
    rw [e2, key (fun y => f y - g y) (hf.sub hg), key f hf, key g hg] at h1
    rw [h1, mul_sub]
  rw [e1, eLpNorm_ofReal_mul_left hw]
  exact mul_le_mul' le_rfl (eLpNorm_iterD_ofReal_le_gradNorm (hf.sub hg) p K)

/-- The difference of the commutator sources at `s = S`. -/
theorem exists_srcSum_diff_end {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N M n : ℕ}
    (hn : n ≤ M) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ)
    (J : List (Fin 2)), J.length = n + 1 →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t) ≠ ⊤ →
    eLpNorm (fun x =>
        srcSum lam n c d J (eJet A t S) (mJet A t S) (uJet A φ t S) x -
          srcSum lam n c d J (eJet A' t S) (mJet A' t S) (uJet A' φ' t S) x) 2 volume ≤
      C * ENNReal.ofReal (Real.log (S / s₀)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
          distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
            (dslice φ' t)) := by
  obtain ⟨Cu, hCu⟩ := exists_dslice_top_le hlam hS
  obtain ⟨Cs, hCs⟩ := exists_scalar_jet_slice_bounds hlam hS (M + 2)
  obtain ⟨Cf, hCf⟩ := exists_field_jet_bounds hlam hS (M + 2)
  obtain ⟨Ce, hCe⟩ := exists_mag_zero_end_le hlam hS
  choose ce hce using fun a => elec_diff_end hlam hS a N M
  choose cf hcf using fun a => exists_mag_diff_le hlam hS N M a
  set cM : ℝ≥0 := Cu + Cs with hcM
  set h0 : ℝ≥0 := Real.toNNReal (√S) * Cs with hh0
  set kΔ : ℝ≥0 := ∑ k ∈ Finset.range (M + 1), Real.toNNReal (S ^ (((k : ℝ) + 1) / 2)) with hkΔ
  set Z : ℝ≥0 := Cf + Ce with hZ
  set ka : ℝ≥0 := (∑ a ∈ Finset.range (M + 1),
      Real.toNNReal (S ^ (((a : ℝ) + 1) / 2)) * ce a) +
    ∑ a ∈ Finset.range (M + 2), cf a with hka
  set r : ℝ≥0 := Real.toNNReal (√S) * Cf with hr
  set Kt : ℝ≥0 := ka * cM + cf 0 * cM + (Z + 3 * cM ^ 2 + 1) * kΔ + (Cf + r) +
    2 * cM * (cM + h0) with hKt
  refine ⟨srcConst lam n c d * Kt, fun T A A' φ φ' X X' t s₀ J hJ h h' hA hA' ht hs₀ hsS
    hdt => ?_⟩
  set l : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hl
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  set Lw := ENNReal.ofReal l with hLw
  set d' := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hd'
  have hlog := one_le_log_div hs₀ hsS
  have hl1 : 1 ≤ l := Real.one_le_rpow hlog (by norm_num)
  have hLw1 : 1 ≤ Lw := by rwa [hLw, ENNReal.one_le_ofReal]
  have hLL : ENNReal.ofReal (Real.log (S / s₀)) = Lw ^ 2 := by
    rw [hLw, ← ENNReal.ofReal_pow (zero_le_one.trans hl1), hl, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (zero_le_one.trans hlog)]
  have hLw2 : Lw ≤ Lw ^ 2 := le_self_pow hLw1 two_ne_zero
  have hDd : D ≤ d' := le_add_self
  have hT : 0 < T := ht.1.trans ht.2
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hSc : S ∈ Ioc 0 S := right_mem_Ioc.2 hS
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have hℓ : logWeight S S = 1 := by
    rw [logWeight, div_self hS.ne', Real.log_one, Real.zero_rpow (by norm_num), add_zero,
      ENNReal.ofReal_one]
  obtain ⟨B, ψ, E, Ψ, g⟩ := h.exists_sourceGauge hlam hS ht hA.caloric
  obtain ⟨B', ψ', E', Ψ', g'⟩ := h'.exists_sourceGauge hlam hS ht hA'.caloric
  obtain ⟨T1, hST, hf, hf'⟩ := g.tension.ext.common_flow g'.tension.ext
  -- the jets of `φ`
  have hsf : ∀ w : List (Fin 2), w ≠ [] → (ENNReal.ofReal (√S) * Cs : ℝ≥0∞) = h0 := by
    intro _ _
    rw [hh0, ENNReal.coe_mul]
    rfl
  have hu : ∀ (A₀ : DConn) (φ₀ : DSpace → ℂ) (X₀ : ℝ → ℝ → FEConfig),
      IsSmoothDP lam T S A₀ φ₀ X₀ → ∀ w : List (Fin 2), w.length ≤ M + 2 →
      eLpNorm (uJet A₀ φ₀ t S w) ⊤ volume ≤ cM ∧
        (w ≠ [] → eLpNorm (uJet A₀ φ₀ t S w) ⊤ volume ≤ cM ∧
          eLpNorm (uJet A₀ φ₀ t S w) 2 volume ≤ h0) := by
    intro A₀ φ₀ X₀ h₀ w hw
    have H := hCs T A₀ φ₀ X₀ t S h₀ ht hSc
    have htop : eLpNorm (uJet A₀ φ₀ t S w) ⊤ volume ≤ cM := by
      refine (H.1 w hw).trans ?_
      split_ifs
      · rw [hℓ, mul_one]
        exact ENNReal.coe_le_coe.2 le_add_self
      · exact ENNReal.coe_le_coe.2 le_add_self
    exact ⟨htop, fun h0' => ⟨htop, (H.2 w h0' hw).trans_eq (hsf w h0')⟩⟩
  set dS : ℝ≥0∞ := ∑ k ∈ Finset.range (M + 1),
    ENNReal.ofReal (S ^ (((k : ℝ) + 1) / 2)) *
      planeNormDiff (A.slice t S) (A'.slice t S) (k + 1) 2 (dslice φ t S) (dslice φ' t S) with hdS
  have hdSb : dS ≤ kΔ * D := by
    rw [hdS, hkΔ, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => mul_le_mul' le_rfl ?_
    exact planeNormDiff_le_distPathE0 (Finset.mem_range.1 hk)
  have hρb : normL2Linf (fun x => uJet A φ t S [] x - uJet A' φ' t S [] x) ≤ D := by
    have e1 : (fun x => uJet A φ t S [] x - uJet A' φ' t S [] x) =
        fun x => dslice φ t S x - dslice φ' t S x := by
      funext x
      simp [uJet, iterCovD]
    rw [e1]
    refine le_trans (iInf_le _ 0) ?_
    simp only [eLpNorm_zero, zero_add, Pi.zero_apply, sub_zero]
    exact eLpNorm_top_sub_le_distPathE0
  have hfac : ∀ w : List (Fin 2), w.length ≤ n + 1 →
      IsDiffFactor cM cM h0 dS D (!w.isEmpty) (uJet A φ t S w) (uJet A' φ' t S w) := by
    intro w hw
    have a1 := hu A φ X h w (by omega)
    have a2 := hu A' φ' X' h' w (by omega)
    refine ⟨h.continuous_uJet htI hSI w, h'.continuous_uJet htI hSI w, a1.1, a2.1,
      fun he => ?_, fun he => ?_⟩
    · have hne : w ≠ [] := by
        rintro rfl
        simp at he
      have hpos : 0 < w.length := List.length_pos_iff.2 hne
      refine ⟨(a1.2 hne).1, (a2.2 hne).1, (a1.2 hne).2, (a2.2 hne).2, ?_⟩
      have e1 : (fun x => uJet A φ t S w x - uJet A' φ' t S w x) =
          fun x => ((S ^ ((w.length : ℝ) / 2) : ℝ) : ℂ) *
            (iterCovD (A.slice t S) e w (dslice φ t S) x -
              iterCovD (A'.slice t S) e w (dslice φ' t S) x) := by
        funext x
        simp only [uJet, mul_sub]
      obtain ⟨k, hk⟩ : ∃ k, w.length = k + 1 := ⟨w.length - 1, by omega⟩
      rw [e1, eLpNorm_ofReal_mul_left (Real.rpow_nonneg hS.le _), hdS]
      have hterm : ENNReal.ofReal (S ^ ((w.length : ℝ) / 2)) *
          eLpNorm (fun x => iterCovD (A.slice t S) e w (dslice φ t S) x -
            iterCovD (A'.slice t S) e w (dslice φ' t S) x) 2 volume ≤
          ENNReal.ofReal (S ^ (((k : ℝ) + 1) / 2)) *
            planeNormDiff (A.slice t S) (A'.slice t S) (k + 1) 2 (dslice φ t S)
              (dslice φ' t S) := by
        have e2 : (w.length : ℝ) / 2 = ((k : ℝ) + 1) / 2 := by rw [hk]; push_cast; ring
        rw [e2, ← hk]
        refine mul_le_mul' le_rfl ?_
        have := Finset.single_le_sum (f := fun I : Fin w.length → Fin 2 =>
          eLpNorm (fun x => iterCovD (A.slice t S) e (List.ofFn I) (dslice φ t S) x -
            iterCovD (A'.slice t S) e (List.ofFn I) (dslice φ' t S) x) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ w.get)
        simpa [planeNormDiff, List.ofFn_get] using this
      exact hterm.trans (Finset.single_le_sum (f := fun k : ℕ =>
        ENNReal.ofReal (S ^ (((k : ℝ) + 1) / 2)) *
          planeNormDiff (A.slice t S) (A'.slice t S) (k + 1) 2 (dslice φ t S) (dslice φ' t S))
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega)))
    · have hnil : w = [] := by simpa using he
      subst hnil
      exact hρb
  -- the fields
  have hE : ∀ j, ContDiff ℝ ∞ (A.elec t S j) := h.contDiff_elec_slice ht hSI
  have hE' : ∀ j, ContDiff ℝ ∞ (A'.elec t S j) := h'.contDiff_elec_slice ht hSI
  have hF : ContDiff ℝ ∞ (A.mag t S) := h.contDiff_mag_slice htI hSI
  have hF' : ContDiff ℝ ∞ (A'.mag t S) := h'.contDiff_mag_slice htI hSI
  have H' := hCf T A' φ' X' t S h' ht hSc
  rw [hℓ, mul_one] at H'
  have hrc : (ENNReal.ofReal (√S) * Cf : ℝ≥0∞) = r := by
    rw [hr, ENNReal.coe_mul]
    rfl
  rw [hrc] at H'
  have hmagD : ∀ K : List (Fin 2), K.length ≤ M + 1 →
      eLpNorm (fun x => mJet A t S K x - mJet A' t S K x) 2 volume ≤ cf K.length * Lw * d' := by
    intro K _
    have key := hcf K.length T A A' φ φ' X X' t s₀ S h h' hA hA' ht hs₀ hsS hSc
    refine le_trans ?_ key
    exact eLpNorm_weighted_sub_le hF hF' K 2 (Real.rpow_nonneg hS.le _)
  have hcfle : ∀ k ≤ M + 1, cf k ≤ ∑ a ∈ Finset.range (M + 2), cf a := fun k hk =>
    Finset.single_le_sum (f := cf) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  have helecD : ∀ (j : Fin 2) (K : List (Fin 2)), K.length ≤ n →
      eLpNorm (fun x => eJet A t S j K x - eJet A' t S j K x) 2 volume ≤ ka * Lw * d' := by
    intro j K hK
    have key := hce K.length T A A' φ φ' X X' t s₀ h h' hA.caloric hA'.caloric ht hs₀ hsS
    refine (eLpNorm_weighted_sub_le (hE j) (hE' j) K 2 (Real.rpow_nonneg hS.le _)).trans ?_
    have h1 : gradNorm K.length 2 (fun x => A.elec t S j x - A'.elec t S j x) ≤
        ce K.length * Lw * d' :=
      (Finset.single_le_sum (f := fun j => gradNorm K.length 2
        (fun x => A.elec t S j x - A'.elec t S j x)) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans key
    refine (mul_le_mul' le_rfl h1).trans ?_
    have h2 : Real.toNNReal (S ^ (((K.length : ℝ) + 1) / 2)) * ce K.length ≤ ka :=
      (Finset.single_le_sum (f := fun a : ℕ => Real.toNNReal (S ^ (((a : ℝ) + 1) / 2)) * ce a)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))).trans le_self_add
    have e1 : ENNReal.ofReal (S ^ (((K.length : ℝ) + 1) / 2)) * (ce K.length * Lw * d') =
        ((Real.toNNReal (S ^ (((K.length : ℝ) + 1) / 2)) * ce K.length : ℝ≥0) : ℝ≥0∞) *
          Lw * d' := by
      rw [ENNReal.coe_mul]
      simp only [ENNReal.ofReal, mul_assoc]
    rw [e1]
    exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 h2) le_rfl) le_rfl
  have hZ1 : (Cf : ℝ≥0∞) ≤ Z := ENNReal.coe_le_coe.2 le_self_add
  have key := eLpNorm_srcSum_sub_le lam n c d hJ (qE := eJet A t S) (qE' := eJet A' t S)
    (qF := mJet A t S) (qF' := mJet A' t S) (f := uJet A φ t S) (f' := uJet A' φ' t S)
    (M := cM) (g := cM) (h := h0) (Δ := dS) (ρ := D) (Z := Z) (a := ka * Lw * d')
    (F0 := cf 0 * Lw * d') (q := Cf) (r := r)
    ENNReal.coe_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
    ENNReal.coe_ne_top
    (fun L => h.continuous_uJet htI hSI L) (fun L => h'.continuous_uJet htI hSI L)
    (fun j K => h.continuous_eJet ht hSI j K) (fun j K => h'.continuous_eJet ht hSI j K)
    (fun K => h.continuous_mJet htI hSI K) (fun K => h'.continuous_mJet htI hSI K)
    hfac ?_ ?_ ?_ ?_ ?_ ?_
  · refine key.trans ?_
    rw [ENNReal.coe_mul (srcConst lam n c d), hLL, mul_assoc (srcConst lam n c d : ℝ≥0∞),
      mul_assoc (srcConst lam n c d : ℝ≥0∞)]
    refine mul_le_mul' le_rfl ?_
    rw [mul_assoc (Kt : ℝ≥0∞)]
    set Y : ℝ≥0∞ := Lw ^ 2 * d' with hY
    have h1 : Lw * d' ≤ Y := mul_le_mul' hLw2 le_rfl
    have h2 : D ≤ Y := hDd.trans (le_mul_of_one_le_left' (one_le_pow₀ hLw1))
    have t1 : (ka : ℝ≥0∞) * Lw * d' * cM ≤ ((ka * cM : ℝ≥0) : ℝ≥0∞) * Y := by
      have e1 : (ka : ℝ≥0∞) * Lw * d' * cM = ((ka * cM : ℝ≥0) : ℝ≥0∞) * (Lw * d') := by
        rw [ENNReal.coe_mul]; ring
      rw [e1]
      exact mul_le_mul' le_rfl h1
    have t2 : (cf 0 : ℝ≥0∞) * Lw * d' * cM ≤ ((cf 0 * cM : ℝ≥0) : ℝ≥0∞) * Y := by
      have e1 : (cf 0 : ℝ≥0∞) * Lw * d' * cM = ((cf 0 * cM : ℝ≥0) : ℝ≥0∞) * (Lw * d') := by
        rw [ENNReal.coe_mul]; ring
      rw [e1]
      exact mul_le_mul' le_rfl h1
    have t3 : ((Z : ℝ≥0∞) + 3 * (cM : ℝ≥0∞) ^ 2 + 1) * dS ≤
        (((Z + 3 * cM ^ 2 + 1) * kΔ : ℝ≥0) : ℝ≥0∞) * Y := by
      have e1 : ((Z : ℝ≥0∞) + 3 * (cM : ℝ≥0∞) ^ 2 + 1) =
          ((Z + 3 * cM ^ 2 + 1 : ℝ≥0) : ℝ≥0∞) := by
        push_cast
        ring
      rw [e1, ENNReal.coe_mul (Z + 3 * cM ^ 2 + 1), mul_assoc]
      exact mul_le_mul' le_rfl (hdSb.trans (mul_le_mul' le_rfl h2))
    have t4 : D * ((Cf : ℝ≥0∞) + r) ≤ ((Cf + r : ℝ≥0) : ℝ≥0∞) * Y := by
      rw [mul_comm, ENNReal.coe_add]
      exact mul_le_mul' le_rfl h2
    have t5 : 2 * D * (cM : ℝ≥0∞) * ((cM : ℝ≥0∞) + h0) ≤
        ((2 * cM * (cM + h0) : ℝ≥0) : ℝ≥0∞) * Y := by
      have e1 : 2 * D * (cM : ℝ≥0∞) * ((cM : ℝ≥0∞) + h0) =
          ((2 * cM * (cM + h0) : ℝ≥0) : ℝ≥0∞) * D := by
        push_cast
        ring
      rw [e1]
      exact mul_le_mul' le_rfl h2
    refine (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5).trans_eq ?_
    rw [hKt]
    push_cast
    ring
  · intro j K hK
    exact ⟨(H'.1 j K (by omega)).2.trans hZ1, helecD j K hK⟩
  · intro j K hK
    exact ⟨(H'.1 j K (by omega)).2, (H'.1 j K (by omega)).1⟩
  · intro K hK
    by_cases h0' : K = []
    · subst h0'
      exact (hCe T A' φ' X' t h' ht).trans (ENNReal.coe_le_coe.2 le_add_self)
    · exact (H'.2 K h0' (by omega)).2.trans hZ1
  · intro K _ hK
    refine (hmagD K (by omega)).trans (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl)
    exact ENNReal.coe_le_coe.2 ((hcfle _ (by omega)).trans le_add_self)
  · exact hmagD [] (Nat.zero_le _)
  · intro K hK
    have h0' : K ≠ [] := by
      rintro rfl
      simp at hK
    exact ⟨(H'.2 K h0' (by omega)).2, (H'.2 K h0' (by omega)).1⟩

end Magnetic
