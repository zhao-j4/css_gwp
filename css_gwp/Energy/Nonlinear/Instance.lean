module

public import css_gwp.Energy.Nonlinear.Factors
public import css_gwp.Tension.Defs
public import css_gwp.Strichartz.Defs
public import css_gwp.Paradifferential.Defs
import css_gwp.Tension.Main.Envelopes
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.MagneticField.Basic
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Caloric.DyadicSmoothing
import css_gwp.Caloric.DyadicSmoothing.Envelope
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.SmoothExt
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The factors of the covariant Schrödinger source for a smooth solution

For a smooth solution of (dP-CSS) with a frequency envelope `c`, the bounds collected in
`NonlinFactors` follow from the smoothing estimates of Section 3 and from Propositions 6.1 and 6.2.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private theorem eLpNorm_word_le_planeNorm (a : Plane → Plane →L[ℝ] ℝ) (u : Plane → ℂ)
    (p : ℝ≥0∞) (w : List (Fin 2)) :
    eLpNorm (iterCovD a e w u) p volume ≤ planeNorm a w.length p u := by
  have := Finset.single_le_sum (f := fun J : Fin w.length → Fin 2 =>
    eLpNorm (iterCovD a e (List.ofFn J) u) p volume) (fun _ _ => zero_le) (Finset.mem_univ w.get)
  simpa [planeNorm, List.ofFn_get] using this

private theorem eLpNorm_word_le_gradNorm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ≥0∞)
    (w : List (Fin 2)) :
    eLpNorm (iterCovD 0 e w (fun x => (f x : ℂ))) p volume ≤ gradNorm w.length p f := by
  have hc : Continuous (iterD e w f) :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e w)).continuous
  have h1 : eLpNorm (iterCovD 0 e w (fun x => (f x : ℂ))) p volume =
      eLpNorm (iterD e w f) p volume := by
    rw [iterCovD_zero_conn_ofReal hf]
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
  rw [h1]
  have := Finset.single_le_sum (f := fun J : Fin w.length → Fin 2 =>
    eLpNorm (iterD e (List.ofFn J) f) p volume) (fun _ _ => zero_le) (Finset.mem_univ w.get)
  simpa [gradNorm, List.ofFn_get] using this

private theorem arith {m D Q : ℝ≥0∞} {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1)
    (hD : D ≤ ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)))
    (hQ : m * m + ENNReal.ofReal S⁻¹ ≤ Q) :
    1 ≤ Q ∧ m * m ≤ Q ∧ m * (1 + m + D) ≤ 16 * Q ∧ (1 + m + D) * D ≤ 16 * Q ∧
      m * D ≤ 16 * Q ∧ D * D ≤ 16 * Q ∧ m * D + ENNReal.ofReal S⁻¹ ≤ 16 * Q := by
  have hI : (1 : ℝ≥0∞) ≤ ENNReal.ofReal S⁻¹ := by
    rw [ENNReal.one_le_ofReal]
    exact (one_le_inv₀ hS).2 hS1
  have h1 : 1 ≤ Q := hI.trans (le_add_self.trans hQ)
  have hmm : m * m ≤ Q := le_self_add.trans hQ
  have hIQ : ENNReal.ofReal S⁻¹ ≤ Q := le_add_self.trans hQ
  have hm : m ≤ Q := by
    rcases le_total m 1 with h | h
    · exact h.trans h1
    · exact (le_mul_of_one_le_left' h).trans hmm
  have hr : S ^ (-(1 / 2) : ℝ) * S ^ (-(1 / 2) : ℝ) = S⁻¹ := by
    rw [← Real.rpow_add hS, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hDD : D * D ≤ 4 * Q := by
    refine (mul_le_mul' hD hD).trans ?_
    have h0 : 0 ≤ 2 * S ^ (-(1 / 2) : ℝ) := mul_nonneg zero_le_two (Real.rpow_nonneg hS.le _)
    rw [← ENNReal.ofReal_mul h0, mul_mul_mul_comm, hr, ENNReal.ofReal_mul (by norm_num),
      show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hIQ _
  have hD2 : D ≤ 4 * Q := by
    rcases le_total D 1 with h | h
    · exact h.trans (h1.trans (le_mul_of_one_le_left' (by norm_num)))
    · exact (le_mul_of_one_le_left' h).trans hDD
  have hmD : m * D ≤ 5 * Q := by
    have h2 : m * D ≤ m * m + D * D := by
      rcases le_total m D with h | h
      · exact (mul_le_mul_left h _).trans le_add_self
      · exact (mul_le_mul_right h _).trans le_self_add
    refine h2.trans ((add_le_add hmm hDD).trans_eq ?_)
    ring
  have h16 : ∀ k : ℝ≥0∞, k ≤ 16 → ∀ x : ℝ≥0∞, x ≤ k * Q → x ≤ 16 * Q :=
    fun k hk x hx => hx.trans (mul_le_mul_left hk _)
  refine ⟨h1, hmm, ?_, ?_, h16 5 (by norm_num) _ hmD, h16 4 (by norm_num) _ hDD, ?_⟩
  · refine h16 7 (by norm_num) _ ?_
    calc m * (1 + m + D) = m + m * m + m * D := by ring
      _ ≤ Q + Q + 5 * Q := add_le_add (add_le_add hm hmm) hmD
      _ = 7 * Q := by ring
  · refine h16 13 (by norm_num) _ ?_
    calc (1 + m + D) * D = D + m * D + D * D := by ring
      _ ≤ 4 * Q + 5 * Q + 4 * Q := add_le_add (add_le_add hD2 hmD) hDD
      _ = 13 * Q := by ring
  · refine h16 6 (by norm_num) _ ?_
    refine (add_le_add hmD hIQ).trans_eq ?_
    ring

/-- The bounds on the factors on one slice of a smooth solution of (dP-CSS). -/
theorem exists_nonlinFactors {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (N : ℕ) : ∃ K' : ℝ≥0,
    ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞) (t s : ℝ),
    0 < S → IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    NonlinFactors K' N s (A.slice t s) (dslice φ t s) (schrSlice lam A φ t s) (A.mag t s)
      (A.elec t s) (eLpNorm (dslice φ t s) ⊤ volume)
      (∑ j, eLpNorm ((X t 0).Dφ j) 2 volume) (cSharp S X φ t s) (c s)
      (ENNReal.ofReal S⁻¹) := by
  choose Cd hCd using fun n => dyadic_smoothing hlam n
  choose Cc hCc using fun n => covD_smoothing n
  choose Cm hCm using fun n => magField_Lp n
  choose Cv hCv using fun n => magField_envelope n
  choose Ce hCe using fun n => elec_Lp hlam n
  choose Cf hCf using fun n => elec_envelope hlam K n
  obtain ⟨C0, hC0⟩ := exists_mag_bound_cSharp hlam 0
  obtain ⟨Cs, hCs⟩ := schr_envelope hlam K N
  set K' : ℝ≥0 := ∑ n ∈ Finset.range (N + 1), (Cd n + Cc n + Cm n + Cv n + Ce n + Cf n) + C0 + Cs
    with hK'
  have hsum : ∀ n ≤ N, Cd n + Cc n + Cm n + Cv n + Ce n + Cf n ≤ K' := fun n hn => by
    refine le_trans ?_ (le_self_add.trans le_self_add)
    exact Finset.single_le_sum (f := fun n => Cd n + Cc n + Cm n + Cv n + Ce n + Cf n)
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  have hd : ∀ n ≤ N, (Cd n : ℝ≥0∞) ≤ K' := fun n hn => ENNReal.coe_le_coe.2
    ((le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      le_self_add)))).trans (hsum n hn))
  have hc' : ∀ n ≤ N, (Cc n : ℝ≥0∞) ≤ K' := fun n hn => ENNReal.coe_le_coe.2
    ((le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      le_self_add)))).trans (hsum n hn))
  have hm' : ∀ n ≤ N, (Cm n : ℝ≥0∞) ≤ K' := fun n hn => ENNReal.coe_le_coe.2
    ((le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hsum n hn))
  have hv' : ∀ n ≤ N, (Cv n : ℝ≥0∞) ≤ K' := fun n hn => ENNReal.coe_le_coe.2
    ((le_add_self.trans (le_self_add.trans le_self_add)).trans (hsum n hn))
  have he' : ∀ n ≤ N, (Ce n : ℝ≥0∞) ≤ K' := fun n hn => ENNReal.coe_le_coe.2
    ((le_add_self.trans le_self_add).trans (hsum n hn))
  have hf' : ∀ n ≤ N, (Cf n : ℝ≥0∞) ≤ K' := fun n hn => ENNReal.coe_le_coe.2
    (le_add_self.trans (hsum n hn))
  have h0' : (C0 : ℝ≥0∞) ≤ K' := ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add)
  have hs' : (Cs : ℝ≥0∞) ≤ K' := ENNReal.coe_le_coe.2 le_add_self
  refine ⟨K', fun T S A φ X c t s hS h ht hs hc => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have hs0 : 0 < s := hs.1
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS htI
  obtain ⟨S', hSS', hext'⟩ := hext.exists_longer hlam
  obtain ⟨hS', -, hF', -, -⟩ := hext'.basic hlam
  obtain ⟨-, hS1, -, hDb, -⟩ := hext.basic hlam
  have hsS' : s ∈ Ioo 0 S' := ⟨hs0, hs.2.trans_lt hSS'⟩
  set a := A.slice t s with ha
  set u := dslice φ t s with hu
  set m := eLpNorm u ⊤ volume with hm
  set D := ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume with hD
  set Q := cSharp S X φ t s with hQ
  have has : ContDiff ℝ ∞ a := hg.smooth_a s hs
  have hus : ContDiff ℝ ∞ u := hg.smooth_u s hs
  have hDtop : D ≠ ⊤ := (X t 0).dNorm_ne_top
  have hmtop : m ≠ ⊤ := by
    rw [hm, ← hg.eLpNorm_eq hs]
    exact hext.eLpNorm_scalar_top_ne_top hlam hs
  have hZ : m * D + ENNReal.ofReal S⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hmtop hDtop, ENNReal.ofReal_ne_top⟩
  have hSQ : m * m + ENNReal.ofReal S⁻¹ ≤ Q := by
    rw [hQ, cSharp, ← sq]
    exact add_le_add le_add_self le_rfl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := arith hS hS1.le hDb hSQ
  -- the fields
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hAs := h.contDiffOn_atS hsI
  have hF : ContDiff ℝ ∞ (A.mag t s) :=
    contDiffOn_univ.1 (contDiffOn_curv isOpen_univ has.contDiffOn (e 0) (e 1))
  have hE : ∀ j, ContDiff ℝ ∞ (A.elec t s j) := fun j =>
    contDiff_slice (contDiffOn_curv hΩ hAs es (ex j)) ht
  have hpn : ∀ (n : ℕ) (α : ℝ) (p : ℝ≥0∞) (w : List (Fin 2)), w.length = n →
      parWeight s (α + n / 2) * eLpNorm (iterCovD a e w u) p volume ≤
        parNorm B α n p ψ s := by
    intro n α p w hw
    rw [hg.parNorm_eq hs]
    subst hw
    exact mul_le_mul_right (eLpNorm_word_le_planeNorm a u p w) _
  have utwo : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ N →
      parWeight s (((w.length : ℝ) - 1) / 2) * eLpNorm (iterCovD a e w u) 2 volume ≤ K' * D := by
    intro w h1 h2
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by omega⟩
    have key := hCc n S' (X t 0) B ψ 2 hS' hext'.toFlow hF' le_rfl
    have e1 : ((w.length : ℝ) - 1) / 2 = -((2 : ℝ≥0∞)⁻¹).toReal + ((n + 1 : ℕ) : ℝ) / 2 := by
      rw [hn, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; push_cast; ring
    rw [e1]
    refine (hpn (n + 1) _ 2 w hn).trans ((le_supNorm hsS').trans (le_self_add.trans
      (key.trans (mul_le_mul_left (hc' n (by omega)) _))))
  have Fword : ∀ (p : ℝ≥0∞) (w : List (Fin 2)) (α : ℝ),
      parWeight s α * eLpNorm (iterCovD 0 e w (fun x => (A.mag t s x : ℂ))) p volume ≤
        parWeight s α * gradNorm w.length p (A.mag t s) := fun p w α =>
    mul_le_mul_right (eLpNorm_word_le_gradNorm hF p w) _
  have Eword : ∀ (j : Fin 2) (w : List (Fin 2)) (α : ℝ),
      parWeight s α * eLpNorm (iterCovD 0 e w (fun x => (A.elec t s j x : ℂ))) 2 volume ≤
        parWeight s α * ∑ k, gradNorm w.length 2 (A.elec t s k) := fun j w α =>
    mul_le_mul_right ((eLpNorm_word_le_gradNorm (hE j) 2 w).trans
      (Finset.single_le_sum (f := fun k => gradNorm w.length 2 (A.elec t s k))
        (fun _ _ => zero_le) (Finset.mem_univ j))) _
  have fin_of : ∀ (α : ℝ) (x y : ℝ≥0∞), parWeight s α * x ≤ y → y ≠ ⊤ → x ≠ ⊤ := by
    intro α x y hxy hy hx
    have h0 : parWeight s α ≠ 0 := by
      rw [parWeight, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact Real.rpow_pos_of_pos hs0 _
    rw [hx, ENNReal.mul_top h0] at hxy
    exact hy (top_le_iff.1 hxy)
  have Ftwo : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ N →
      parWeight s (((w.length : ℝ) - 1) / 2) *
          eLpNorm (iterCovD 0 e w (fun x => (A.mag t s x : ℂ))) 2 volume ≤
        K' * (m * D + ENNReal.ofReal S⁻¹) := by
    intro w h1 h2
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by omega⟩
    have key := hCm n lam T S A φ X t s 2 hlam hT hS h htI hs le_rfl
    have e1 : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal + n / 2 = ((w.length : ℝ) - 1) / 2 := by
      rw [hn, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; push_cast; ring
    rw [e1, ← hn] at key
    refine (Fword 2 w _).trans (key.trans (mul_le_mul' (hm' n (by omega)) ?_))
    exact le_rfl
  have Etwo : ∀ (j : Fin 2) (w : List (Fin 2)), w.length ≤ N →
      parWeight s ((w.length : ℝ) / 2) *
          eLpNorm (iterCovD 0 e w (fun x => (A.elec t s j x : ℂ))) 2 volume ≤
        K' * (m * D + ENNReal.ofReal S⁻¹) := by
    intro j w h2
    have key := hCe w.length T S A φ X t s 2 hS h ht hs le_rfl
    have e1 : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal + (w.length : ℝ) / 2 = (w.length : ℝ) / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
    rw [e1] at key
    refine (Eword j w _).trans (key.trans (mul_le_mul' (he' _ h2) ?_))
    exact le_rfl
  refine
    { s_pos := hs0
      smooth_a := has
      smooth_u := hus
      smooth_F := hF
      smooth_E := hE
      one_le := q1
      m_sq := q2
      m_A := q3
      D_A := q4
      m_D := q5
      DD := q6
      u_top := le_rfl
      u_env := ?_
      u_two := utwo
      u_fin := fun w h1 h2 => fin_of _ _ _ (utwo w h1 h2)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hDtop)
      u_sup := ?_
      F_top := ?_
      F_two := Ftwo
      F_env := ?_
      F_fin := fun w h1 h2 => fin_of _ _ _ (Ftwo w h1 h2)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hZ)
      Z_Q := q7
      E_two := Etwo
      E_env := ?_
      E_fin := fun j w h2 => fin_of _ _ _ (Etwo j w h2)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hZ)
      v_two := ?_ }
  · intro w h1 h2
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 2 := ⟨w.length - 2, by omega⟩
    have key := hCd n S (X t 0) B ψ c s hext (hg.isFreqEnvelope hc).toIsEnvelope hs
    have e1 : ((w.length : ℝ) - 1) / 2 = -(1 / 2) + ((n + 2 : ℕ) : ℝ) / 2 := by
      rw [hn]; push_cast; ring
    rw [e1]
    exact (hpn (n + 2) _ 2 w hn).trans (le_add_self.trans
      (key.trans (mul_le_mul_left (hd n (by omega)) _)))
  · intro w h1 h2
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by omega⟩
    have key := hCc n S' (X t 0) B ψ ⊤ hS' hext'.toFlow hF' le_top
    have e1 : (w.length : ℝ) / 2 = -((⊤ : ℝ≥0∞)⁻¹).toReal + ((n + 1 : ℕ) : ℝ) / 2 := by
      rw [hn, ENNReal.inv_top, ENNReal.toReal_zero, neg_zero, zero_add]
    rw [e1]
    refine (hpn (n + 1) _ ⊤ w hn).trans ((le_supNorm hsS').trans (le_self_add.trans
      (key.trans (mul_le_mul_left (hc' n (by omega)) _))))
  · have key := hC0 T S A φ X t s [] rfl hS h ht hs
    rw [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at key
    have e1 : eLpNorm (fun x => (A.mag t s x : ℂ)) ⊤ volume = eLpNorm (A.mag t s) ⊤ volume :=
      eLpNorm_congr_norm_ae
        (Complex.continuous_ofReal.comp hF.continuous).aestronglyMeasurable
        hF.continuous.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
    rw [e1]
    exact key.trans (mul_le_mul_left h0' _)
  · intro w h1 h2
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 2 := ⟨w.length - 2, by omega⟩
    have key := hCv n lam S (X t 0) B ψ c s hlam hext (hg.isFreqEnvelope hc).toIsEnvelope hs
    rw [hg.eLpNorm_eq hs] at key
    obtain ⟨T', hT', hB, -⟩ := hg.flow
    have hsT : s ∈ Ioo 0 T' := ⟨hs0, hs.2.trans_lt hT'⟩
    have hmag : ContDiffOn ℝ ∞ (magField B) (slab T') :=
      contDiffOn_curv (isOpen_Ioo.prod isOpen_univ) hB (ex 0) (ex 1)
    have he : (fun x : Plane => magField B (s, x)) = A.mag t s :=
      funext fun x => hg.curv_eq hs 0 1 x
    rw [parNorm_zero_ofReal hmag hsT, he] at key
    have e1 : ((w.length : ℝ) - 1) / 2 = -(1 / 2) + ((n + 2 : ℕ) : ℝ) / 2 := by
      rw [hn]; push_cast; ring
    rw [e1]
    refine (Fword 2 w _).trans ?_
    rw [hn]
    exact key.trans (mul_le_mul_left (mul_le_mul_left (hv' n (by omega)) _) _)
  · intro j w h1 h2
    obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by omega⟩
    have key := hCf n T S A φ X c t s hS h ht hs hc
    have e1 : ((n : ℝ) + 1) / 2 = (w.length : ℝ) / 2 := by
      rw [hn]; push_cast; ring
    rw [e1, ← hn] at key
    exact (Eword j w _).trans (key.trans (mul_le_mul_left (mul_le_mul_left (hf' n (by omega)) _) _))
  · intro w hw
    have key := hCs T S A φ X c t s hS h ht hs hc
    have e1 : ((N : ℝ) - 1) / 2 = -(1 / 2) + (N : ℝ) / 2 := by ring
    rw [e1]
    subst hw
    refine le_trans (mul_le_mul_right (eLpNorm_word_le_planeNorm a _ 2 w) _) ?_
    refine key.trans (mul_le_mul_left (mul_le_mul_left hs' _) _)

end Magnetic
