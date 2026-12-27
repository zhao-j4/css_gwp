module

public import css_gwp.Difference.Source.Jets
public import css_gwp.Energy.Defs
public import css_gwp.Strichartz.Defs
public import css_gwp.Tension.SchrodingerDiff.Pointwise
import css_gwp.Energy.Nonlinear.Instance
import css_gwp.Tension.Main.Envelopes
import css_gwp.Tension.Main.FieldBounds
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.Main.Transfer
import css_gwp.Tension.HeatTools.Uniqueness
import css_gwp.Tension.SchrodingerDiff.Words
import css_gwp.Tension.SchrodingerDiff.Fields
import css_gwp.Caloric.SmoothExt
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Strichartz.LowHigh.Fields

/-!
# Section 10: bounds for the factors of one smooth solution

The weighted jets of a smooth solution of (dP-CSS) on one heat-time slice, in terms of
`ℓ(s) = 1 + log^{1/2}(S/s)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `ℓ(s) = 1 + log^{1/2}(S/s)`. -/
@[expose] noncomputable def logWeight (S s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ))

/-- `ℓ(s) ≥ 1` on `(0, S]`. -/
theorem one_le_logWeight {S s : ℝ} (hs : s ∈ Ioc 0 S) : 1 ≤ logWeight S s := by
  refine ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right (Real.rpow_nonneg ?_ _))
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ hs.1, one_mul]
  exact hs.2

/-- `‖φ(t, s)‖_∞ ≤ C ℓ(s)` for `s ∈ (0, S]`. -/
theorem exists_dslice_top_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ),
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    eLpNorm (dslice φ t s) ⊤ volume ≤ C * logWeight S s := by
  obtain ⟨C, hC⟩ := exists_scalar_top_bound lam S hlam hS
  refine ⟨C, fun T A φ X t s h ht hs => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS htI
  have hlt : ∀ r ∈ Ioo 0 S, eLpNorm (dslice φ t r) ⊤ volume ≤ C * logWeight S r := by
    intro r hr
    rw [← hg.eLpNorm_eq (Ioo_subset_Ioc_self hr)]
    exact hC _ _ _ hext r hr
  rcases hs.2.lt_or_eq with hsS | hsS
  · exact hlt s ⟨hs.1, hsS⟩
  subst hsS
  have hc : Continuous (dslice φ t s) :=
    (h.contDiff_dslice (Ioc_subset_Icc_self hs) htI).continuous
  have hpt : ∀ x : Plane, ‖dslice φ t s x‖ₑ ≤ C * logWeight s s := by
    intro x
    have hcont : ContinuousOn (fun r => φ (r, (t, x))) (Icc 0 s) :=
      h.smooth_φ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨hr, htI, mem_univ _⟩
    have hlim : Tendsto (fun r => ‖dslice φ t r x‖ₑ) (𝓝[Ioo 0 s] s) (𝓝 ‖dslice φ t s x‖ₑ) := by
      have h1 := (hcont s (right_mem_Icc.2 hs.1.le)).mono Ioo_subset_Icc_self
      exact (continuous_eNorm.tendsto _).comp h1
    have hw : Tendsto (fun r => (C : ℝ≥0∞) * logWeight s r) (𝓝[Ioo 0 s] s)
        (𝓝 (C * logWeight s s)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
      refine ENNReal.tendsto_ofReal (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      have h0 : s / s ≠ 0 := by
        rw [div_self hs.1.ne']
        exact one_ne_zero
      have h1 : ContinuousAt (fun r => s / r) s := continuousAt_const.div continuousAt_id hs.1.ne'
      exact ((h1.log h0).rpow_const (Or.inr (by norm_num))).const_add 1
    have hne : (𝓝[Ioo 0 s] s).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [closure_Ioo hs.1.ne]
      exact right_mem_Icc.2 hs.1.le
    refine le_of_tendsto_of_tendsto hlim hw ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hc' : Continuous (dslice φ t r) :=
      (h.contDiff_dslice (Ioo_subset_Icc_self hr) htI).continuous
    exact (eNorm_le_eLpNorm_top_of_continuous hc' x).trans (hlt r hr)
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hpt)

/-- One word of `gradNorm`, for a real field seen as a complex one. -/
theorem eLpNorm_iterD_ofReal_le_gradNorm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ≥0∞)
    (w : List (Fin 2)) :
    eLpNorm (fun x => ((iterD e w f x : ℝ) : ℂ)) p volume ≤ gradNorm w.length p f := by
  have hc : Continuous (iterD e w f) :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e w)).continuous
  have h1 : eLpNorm (fun x => ((iterD e w f x : ℝ) : ℂ)) p volume =
      eLpNorm (iterD e w f) p volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
  rw [h1]
  have := Finset.single_le_sum (f := fun J : Fin w.length → Fin 2 =>
    eLpNorm (iterD e (List.ofFn J) f) p volume) (fun _ _ => zero_le) (Finset.mem_univ w.get)
  simpa [gradNorm, List.ofFn_get] using this

/-- A weighted word of a real field is bounded by the weighted gradient norm. -/
private theorem eLpNorm_field_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ≥0∞)
    (w : List (Fin 2)) {s α : ℝ} (hs : 0 ≤ s) :
    eLpNorm (fun x => ((s ^ α : ℝ) : ℂ) * ((iterD e w f x : ℝ) : ℂ)) p volume ≤
      ENNReal.ofReal (s ^ α) * gradNorm w.length p f := by
  rw [eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs _)]
  exact mul_le_mul' le_rfl (eLpNorm_iterD_ofReal_le_gradNorm hf p w)

private theorem rpow_sqrt {s α β : ℝ} (hs : 0 < s) (h : α = 1 / 2 + β) :
    ENNReal.ofReal (s ^ α) = ENNReal.ofReal (√s) * ENNReal.ofReal (s ^ β) := by
  rw [h, Real.rpow_add hs, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.sqrt_eq_rpow]

/-- The bounds for the electric and magnetic jets of one smooth solution. -/
theorem exists_field_jet_bounds {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ),
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    (∀ (j : Fin 2) (K : List (Fin 2)), K.length ≤ N →
      eLpNorm (eJet A t s j K) 2 volume ≤ ENNReal.ofReal (√s) * (C * logWeight S s) ∧
      eLpNorm (eJet A t s j K) ⊤ volume ≤ C * logWeight S s) ∧
    (∀ K : List (Fin 2), K ≠ [] → K.length ≤ N →
      eLpNorm (mJet A t s K) 2 volume ≤ ENNReal.ofReal (√s) * (C * logWeight S s) ∧
      eLpNorm (mJet A t s K) ⊤ volume ≤ C * logWeight S s) := by
  choose Ce hCe using fun n => elec_Lp hlam n
  choose Cm hCm using fun n => magField_Lp n
  obtain ⟨Cu, hCu⟩ := exists_dslice_top_le hlam hS
  set D : ℝ≥0 := Real.toNNReal (2 * S ^ (-(1 / 2) : ℝ)) with hD
  set K0 : ℝ≥0 := Cu * D + Real.toNNReal S⁻¹ with hK0
  set C : ℝ≥0 := (∑ n ∈ Finset.range (N + 1), (Ce n + Cm n)) * K0 with hC
  refine ⟨C, fun T A φ X t s h ht hs => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have hs0 : 0 < s := hs.1
  set m := eLpNorm (dslice φ t s) ⊤ volume with hm
  set Dφ := ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume with hDφ
  have hDb : Dφ ≤ D := by
    obtain ⟨B, ψ, hext, -⟩ := h.exists_sliceGauge hlam hT hS htI
    exact (hext.basic hlam).2.2.2.1
  have hR : m * Dφ + ENNReal.ofReal S⁻¹ ≤ K0 * logWeight S s := by
    rw [hK0, ENNReal.coe_add, ENNReal.coe_mul, add_mul]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul' (hCu T A φ X t s h ht hs) hDb).trans_eq ?_
      ring
    · exact le_mul_of_one_le_right' (one_le_logWeight hs)
  have hCn : ∀ n ≤ N, ∀ k : ℝ≥0, k ≤ Ce n + Cm n →
      (k : ℝ≥0∞) * (m * Dφ + ENNReal.ofReal S⁻¹) ≤ C * logWeight S s := by
    intro n hn k hk
    refine (mul_le_mul' le_rfl hR).trans ?_
    rw [← mul_assoc, hC, ENNReal.coe_mul]
    refine mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (hk.trans ?_)) le_rfl) le_rfl
    exact Finset.single_le_sum (f := fun n => Ce n + Cm n) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega))
  have hE : ∀ j, ContDiff ℝ ∞ (A.elec t s j) := fun j => h.contDiff_elec_slice ht hsI j
  have hF : ContDiff ℝ ∞ (A.mag t s) := h.contDiff_mag_slice htI hsI
  refine ⟨fun j K hK => ?_, fun K hK0' hK => ?_⟩
  · have hsum : ∀ p : ℝ≥0∞, gradNorm K.length p (A.elec t s j) ≤
        ∑ i, gradNorm K.length p (A.elec t s i) := fun p =>
      Finset.single_le_sum (f := fun i => gradNorm K.length p (A.elec t s i))
        (fun _ _ => zero_le) (Finset.mem_univ j)
    constructor
    · have key := hCe K.length T S A φ X t s 2 hS h ht hs le_rfl
      have e1 : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal + (K.length : ℝ) / 2 =
          (K.length : ℝ) / 2 := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
      rw [e1] at key
      refine (eLpNorm_field_le (hE j) 2 K hs0.le).trans ?_
      rw [rpow_sqrt hs0 (β := (K.length : ℝ) / 2) (by ring), mul_assoc]
      refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (hsum 2)).trans (key.trans ?_))
      exact hCn K.length hK _ le_self_add
    · have key := hCe K.length T S A φ X t s ⊤ hS h ht hs le_top
      have e1 : (1 : ℝ) / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + (K.length : ℝ) / 2 =
          ((K.length : ℝ) + 1) / 2 := by
        rw [ENNReal.inv_top, ENNReal.toReal_zero]; ring
      rw [e1] at key
      refine (eLpNorm_field_le (hE j) ⊤ K hs0.le).trans ?_
      refine (mul_le_mul' le_rfl (hsum ⊤)).trans (key.trans ?_)
      exact hCn K.length hK _ le_self_add
  · obtain ⟨n, hn⟩ : ∃ n, K.length = n + 1 :=
      ⟨K.length - 1, by have := List.length_pos_iff.2 hK0'; omega⟩
    constructor
    · have key := hCm n lam T S A φ X t s 2 hlam hT hS h htI hs le_rfl
      have e1 : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal + (n : ℝ) / 2 = (n : ℝ) / 2 := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
      rw [e1, ← hn] at key
      refine (eLpNorm_field_le hF 2 K hs0.le).trans ?_
      rw [rpow_sqrt hs0 (β := (n : ℝ) / 2) (by rw [hn]; push_cast; ring), mul_assoc]
      refine mul_le_mul' le_rfl (key.trans ?_)
      exact hCn n (by omega) _ le_add_self
    · have key := hCm n lam T S A φ X t s ⊤ hlam hT hS h htI hs le_top
      have e1 : (1 : ℝ) / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + (n : ℝ) / 2 = (K.length : ℝ) / 2 := by
        rw [ENNReal.inv_top, ENNReal.toReal_zero, hn]; push_cast; ring
      rw [e1, ← hn] at key
      refine (eLpNorm_field_le hF ⊤ K hs0.le).trans (key.trans ?_)
      exact hCn n (by omega) _ le_add_self

/-- The bounds for the jets of `φ`. -/
theorem exists_scalar_jet_slice_bounds {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ),
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    (∀ w : List (Fin 2), w.length ≤ N → eLpNorm (uJet A φ t s w) ⊤ volume ≤
      if w = [] then C * logWeight S s else (C : ℝ≥0∞)) ∧
    (∀ w : List (Fin 2), w ≠ [] → w.length ≤ N →
      eLpNorm (uJet A φ t s w) 2 volume ≤ ENNReal.ofReal (√s) * C) := by
  obtain ⟨Ke, hKe⟩ := exists_isPathEnvelope
  obtain ⟨K', hF⟩ := exists_nonlinFactors hlam Ke N
  obtain ⟨Cu, hCu⟩ := exists_dslice_top_le hlam hS
  set D : ℝ≥0 := Real.toNNReal (2 * S ^ (-(1 / 2) : ℝ)) with hD
  refine ⟨K' * D + Cu, fun T A φ X t s h ht hs => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have hs0 : 0 < s := hs.1
  obtain ⟨c, hc⟩ := hKe lam T S A φ X t hlam hT hS h htI
  have H := hF T S A φ X c t s hS h ht hs hc
  have hDb : ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume ≤ D := by
    obtain ⟨B, ψ, hext, -⟩ := h.exists_sliceGauge hlam hT hS htI
    exact (hext.basic hlam).2.2.2.1
  have hle : ∀ x : ℝ≥0∞, x ≤ (K' : ℝ≥0∞) * ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume →
      x ≤ (K' * D + Cu : ℝ≥0) := by
    intro x hx
    refine hx.trans ((mul_le_mul' le_rfl hDb).trans ?_)
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 le_self_add
  refine ⟨fun w hw => ?_, fun w hw0 hw => ?_⟩
  · split_ifs with h0
    · subst h0
      have e : uJet A φ t s [] = dslice φ t s := by
        funext x
        simp [uJet, iterCovD]
      rw [e]
      exact (hCu T A φ X t s h ht hs).trans
        (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl)
    · have h1 : 1 ≤ w.length := List.length_pos_iff.2 h0
      refine hle _ ?_
      unfold uJet
      rw [eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs0.le _)]
      exact H.u_sup w h1 hw
  · have h1 : 1 ≤ w.length := List.length_pos_iff.2 hw0
    have key := H.u_two w h1 hw
    unfold uJet
    rw [eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs0.le _),
      rpow_sqrt hs0 (β := ((w.length : ℝ) - 1) / 2) (by ring), mul_assoc]
    exact mul_le_mul' le_rfl (hle _ key)

/-- `‖F₁₂(t, s)‖_∞ ≤ C (‖Ḡ‖_∞ + ℓ(s)²)`. -/
theorem exists_mag_zero_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ),
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    eLpNorm (mJet A t s []) ⊤ volume ≤
      C * (eLpNorm (X t 0).G ⊤ volume + logWeight S s ^ 2) := by
  obtain ⟨C0, hC0⟩ := exists_mag_bound_cSharp hlam 0
  obtain ⟨Cu, hCu⟩ := exists_dslice_top_le hlam hS
  refine ⟨C0 * (1 + Cu ^ 2 + Real.toNNReal S⁻¹), fun T A φ X t s h ht hs => ?_⟩
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have key := hC0 T S A φ X t s [] rfl hS h ht hs
  rw [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at key
  have hF : ContDiff ℝ ∞ (A.mag t s) := h.contDiff_mag_slice htI hsI
  have e1 : eLpNorm (mJet A t s []) ⊤ volume = eLpNorm (iterD e [] (A.mag t s)) ⊤ volume := by
    refine eLpNorm_congr_norm_ae (h.continuous_mJet htI hsI []).aestronglyMeasurable
      hF.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp [mJet, iterD]
  rw [e1, ENNReal.coe_mul, mul_assoc]
  refine key.trans (mul_le_mul' le_rfl ?_)
  have hw : 1 ≤ logWeight S s ^ 2 := one_le_pow₀ (one_le_logWeight hs)
  set G := eLpNorm (X t 0).G ⊤ volume with hG
  set L := logWeight S s with hL
  have hm : eLpNorm (dslice φ t s) ⊤ volume ^ 2 ≤ (Cu : ℝ≥0∞) ^ 2 * L ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left' (hCu T A φ X t s h ht hs) 2
  unfold cSharp
  push_cast
  refine (add_le_add (add_le_add le_rfl hm)
    (le_mul_of_one_le_right' (a := ENNReal.ofReal S⁻¹) hw)).trans ?_
  have e2 : G + (Cu : ℝ≥0∞) ^ 2 * L ^ 2 + ENNReal.ofReal S⁻¹ * L ^ 2 =
      G + ((Cu : ℝ≥0∞) ^ 2 + ENNReal.ofReal S⁻¹) * L ^ 2 := by ring
  rw [e2, ENNReal.ofReal, add_assoc 1, add_mul 1, one_mul, mul_add]
  exact add_le_add (le_add_right le_rfl) le_add_self

/-- `‖F₁₂(t, S)‖_∞ ≤ C`, without the norm of the Gauss tension field. -/
theorem exists_mag_zero_end_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t : ℝ),
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → eLpNorm (mJet A t S []) ⊤ volume ≤ C := by
  obtain ⟨C0, hC0⟩ := magField_smoothing 0
  set Q : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hQ
  set w : ℝ := S ^ (1 / 2 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hS _
  refine ⟨Real.toNNReal w⁻¹ * (C0 * Real.toNNReal (S ^ (-(1 / 2) : ℝ))), fun T A φ X t h ht => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS htI
  obtain ⟨T', hT', hf⟩ := hext.flow
  have hF₀ : eLpNorm (X t 0).F 2 volume ≤ Q := (hext.basic hlam).2.2.1
  have key := hC0 ⊤ T' B (X t 0).F le_top hf.ym hf.mag
  have hST : S ∈ Ioo 0 T' := ⟨hS, hT'⟩
  have h2 := (le_supNorm (g := parNorm 0 (1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal) 0 ⊤
    (fun z => (magField B z : ℂ))) hST).trans (key.trans (mul_le_mul' le_rfl hF₀))
  have e0 : (1 : ℝ) / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp
  have h3 := eLpNorm_word_le_parNorm 0 (1 / 2) ⊤ (fun z => (magField B z : ℂ)) S []
  rw [e0] at h2
  simp only [List.length_nil, Nat.cast_zero, zero_div, add_zero, iterCovD_zero, iterD] at h3
  have hmag : (fun x : Plane => (magField B (S, x) : ℂ)) = mJet A t S [] := by
    funext x
    have hc := hg.curv_eq (right_mem_Ioc.2 hS) 0 1 x
    simp only [mJet, List.length_nil, Nat.cast_zero, zero_div, Real.rpow_zero,
      Complex.ofReal_one, one_mul, iterD]
    exact congrArg _ hc
  simp only [hmag] at h3
  have h4 := h3.trans h2
  have hinv : ENNReal.ofReal w⁻¹ * ENNReal.ofReal w = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hw0.le), inv_mul_cancel₀ hw0.ne', ENNReal.ofReal_one]
  calc eLpNorm (mJet A t S []) ⊤ volume
      = ENNReal.ofReal w⁻¹ * (ENNReal.ofReal w * eLpNorm (mJet A t S []) ⊤ volume) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal w⁻¹ * (C0 * Q) := mul_le_mul' le_rfl h4
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul]
        rfl

/-- The `L²_x` norms of the slices of a continuous function are measurable in the heat-time. -/
theorem aemeasurable_eLpNorm_slab {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {S : ℝ} {H : HPlane → F}
    (hH : ContinuousOn H (slab S)) :
    AEMeasurable (fun s => eLpNorm (fun x : Plane => H (s, x)) 2 volume)
      (volume.restrict (Ioo 0 S)) := by
  have hm : MeasurableSet (slab S) := (isOpen_Ioo.prod isOpen_univ).measurableSet
  set G : HPlane → F := (slab S).indicator H with hG
  have hGm : Measurable G := by
    refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
    · have e : (slab S).domRestrict G = (slab S).domRestrict H := by
        funext z
        exact indicator_of_mem z.2 H
      rw [e]
      exact (continuousOn_iff_continuous_domRestrict.1 hH).measurable
    · have e : (slab S)ᶜ.domRestrict G = fun _ => 0 := by
        funext z
        exact indicator_of_notMem z.2 H
      rw [e]
      exact measurable_const
  have h2 : Measurable fun s => (∫⁻ x : Plane, ‖G (s, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    ((hGm.eNorm.pow_const (2 : ℝ)).lintegral_prod_right').pow_const _
  refine h2.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have e : (fun x : Plane => G (s, x)) = fun x => H (s, x) := by
    funext x
    exact indicator_of_mem (show ((s, x) : HPlane) ∈ slab S from mem_slab.2 hs) H
  have hc : Continuous fun x : Plane => H (s, x) :=
    continuous_slice_of_continuousOn_slab hH hs
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hc.aestronglyMeasurable, ENNReal.toReal_ofNat]
  refine congrArg (fun u : Plane → F => (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) e

end Magnetic
