module

public import css_gwp.Difference.Defs
public import css_gwp.Strichartz.Defs
import css_gwp.Difference.Source.High
import css_gwp.Difference.Source.End
import css_gwp.Difference.Source.Potential
import css_gwp.Tension.Main.Differences
import css_gwp.Tension.SchrodingerDiff.Words
import css_gwp.Caloric.LowHigh

/-!
# Section 10: the difference of the sources, (10.8) and (10.9)

The source of the Schrödinger equation for `𝐃_J φ(s)`, `|J| = n + 1`, is weighted by
`s^{(n+1)/2}` and split into the commutator terms `srcSum` and the term `𝐃_J CSS`, see
`css_gwp.Difference.Source.Jets`. The commutator terms are estimated one solution at a time for
`s < s₀` and in differences for `s ≥ s₀`. The term `𝐃_J CSS` is the estimate (6.14).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The weighted source terms of one solution are continuous functions of `(s, x)`. -/
private theorem exists_continuousOn_src {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hlam : 0 < lam) (hS : 0 < S)
    (ht : t ∈ Ioo 0 T) (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    (J : List (Fin 2)) : ∃ H K : HPlane → ℂ, ContinuousOn H (slab S) ∧ ContinuousOn K (slab S) ∧
      ∀ s ∈ Ioo 0 S,
        (fun x => H (s, x)) = srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s) ∧
        (fun x => K (s, x)) = cJet lam A φ t s J := by
  obtain ⟨B, ψ, E, Ψ, g⟩ := h.exists_sourceGauge hlam hS ht hA
  obtain ⟨qE, qF, f, cc, hqE, hqF, hf, hcc, he⟩ := g.exists_continuousOn_jets h ht
  refine ⟨srcSum lam n c d J qE qF f, cc J, continuousOn_srcSum lam n c d J hqE hqF hf, hcc J,
    fun s hs => ⟨funext fun x => ?_, funext fun x => (he s hs).2.2.2 J x⟩⟩
  have a1 : ∀ j K, qE j K (s, x) = eJet A t s j K x := fun j K => (he s hs).1 j K x
  have a2 : ∀ K, qF K (s, x) = mJet A t s K x := fun K => (he s hs).2.1 K x
  have a3 : ∀ K, f K (s, x) = uJet A φ t s K x := fun K => (he s hs).2.2.1 K x
  simp only [srcSum, a1, a2, a3]

/-- One word of `pathNormDiff` bounds the difference of the terms `𝐃_J CSS`. -/
private theorem cJet_sub_le {lam t s : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} (hs : 0 < s)
    {n : ℕ} (J : List (Fin 2)) (hJ : J.length = n + 1) :
    eLpNorm (fun x => cJet lam A φ t s J x - cJet lam A' φ' t s J x) 2 volume ≤
      pathNormDiff (A.slice t) (A'.slice t) 0 (n + 1) 2 (schrSlice lam A φ t)
        (schrSlice lam A' φ' t) s := by
  have e1 : (fun x => cJet lam A φ t s J x - cJet lam A' φ' t s J x) = fun x =>
      ((s ^ ((J.length : ℝ) / 2) : ℝ) : ℂ) *
        (iterCovD (A.slice t s) e J (schrSlice lam A φ t s) x -
          iterCovD (A'.slice t s) e J (schrSlice lam A' φ' t s) x) := by
    funext x
    simp only [cJet, mul_sub]
  rw [e1, eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs.le _), hJ, pathNormDiff, zero_add]
  refine mul_le_mul' le_rfl ?_
  rw [← hJ]
  have := Finset.single_le_sum (f := fun I : Fin J.length → Fin 2 =>
    eLpNorm (fun x => iterCovD (A.slice t s) e (List.ofFn I) (schrSlice lam A φ t s) x -
      iterCovD (A'.slice t s) e (List.ofFn I) (schrSlice lam A' φ' t s) x) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ J.get)
  simpa [planeNormDiff, List.ofFn_get] using this

/-- The commutator source of one solution at the heat-times below `s₀`. -/
private theorem exists_srcSum_low {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s₀ : ℝ)
    (J : List (Fin 2)), J.length = n + 1 → IsSmoothDP lam T S A φ X →
    (∀ z ∈ dboxClosed T S, A z ds = 0) → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    eLpNorm (X t 0).G ⊤ volume ≠ ⊤ →
    scaleNorm (Ioo 0 s₀) 2 (fun s => eLpNorm
        (srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s)) 2 volume) ≤
      C * (eLpNorm (X t 0).G ⊤ volume + 1) * ENNReal.ofReal (Real.log (S / s₀)) *
        ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cs, hCs⟩ := exists_scalar_jet_slice_bounds hlam hS (n + 1)
  obtain ⟨Cf, hCf⟩ := exists_field_jet_bounds hlam hS (n + 1)
  obtain ⟨C0, hC0⟩ := exists_mag_zero_le hlam hS
  set K : ℝ≥0 := 4 * (Cf * Cs + C0 * Cs + Cs ^ 2 * Cs + Cs) with hK
  refine ⟨srcConst lam n c d * K * 24, fun T A φ X t s₀ J hJ h hA ht hs₀ hsS hG => ?_⟩
  set G := eLpNorm (X t 0).G ⊤ volume with hGd
  have hs₀S : s₀ < S := by linarith
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hpt : ∀ s ∈ Ioo 0 s₀, eLpNorm
        (srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s)) 2 volume ≤
      ((srcConst lam n c d * K : ℝ≥0) : ℝ≥0∞) * (G + 1) *
        ENNReal.ofReal (√s * (1 + Real.log (S / s))) := by
    intro s hs
    have hsc : s ∈ Ioc 0 S := ⟨hs.1, (hs.2.trans hs₀S).le⟩
    have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hsc
    set ℓ := logWeight S s with hℓ
    set w := ENNReal.ofReal (√s) with hw
    have hℓ1 : 1 ≤ ℓ := one_le_logWeight hsc
    have Hu := hCs T A φ X t s h ht hsc
    have Hf := hCf T A φ X t s h ht hsc
    have htop : ∀ u : List (Fin 2), u.length ≤ n + 1 →
        eLpNorm (uJet A φ t s u) ⊤ volume ≤ Cs * ℓ := by
      intro u hu
      refine (Hu.1 u hu).trans ?_
      split_ifs
      · exact le_rfl
      · exact le_mul_of_one_le_right' hℓ1
    have key := eLpNorm_srcSum_le lam n c d hJ (qE := eJet A t s) (qF := mJet A t s)
      (f := uJet A φ t s) (M := Cs * ℓ) (h := w * Cs) (z := w * (Cf * ℓ))
      (Q := C0 * (G + ℓ ^ 2))
      (fun L => h.continuous_uJet htI hsI L) (fun j L => h.continuous_eJet ht hsI j L)
      (fun L => h.continuous_mJet htI hsI L) htop (fun u h0 hu => Hu.2 u h0 hu)
      (fun j L hL => (Hf.1 j L (by omega)).1) (fun L h0 hL => (Hf.2 L h0 hL).1)
      (hC0 T A φ X t s h ht hsc)
    refine key.trans ?_
    have hℓ2 : ℓ ^ 2 ≤ 2 * ENNReal.ofReal (1 + Real.log (S / s)) := by
      have h0 : 0 ≤ Real.log (S / s) := by
        refine Real.log_nonneg ?_
        rw [le_div_iff₀ hs.1, one_mul]
        exact hsc.2
      rw [hℓ, logWeight, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e := Real.sq_sqrt h0
      nlinarith [sq_nonneg (√(Real.log (S / s)) - 1)]
    set Y : ℝ≥0∞ := (G + 1) * ℓ ^ 2 with hY
    have hsq : ℓ ≤ ℓ ^ 2 := le_self_pow hℓ1 two_ne_zero
    have h1 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
    have hY1 : ℓ ^ 2 ≤ Y := le_mul_of_one_le_left' le_add_self
    have hYG : G + ℓ ^ 2 ≤ 2 * Y := by
      rw [two_mul]
      exact add_le_add (le_self_add.trans (le_mul_of_one_le_right' h1)) hY1
    have t1 : w * (Cf * ℓ) * (Cs * ℓ) ≤ w * (((Cf * Cs : ℝ≥0) : ℝ≥0∞) * (2 * Y)) := by
      have e : w * (Cf * ℓ) * (Cs * ℓ) = w * (((Cf * Cs : ℝ≥0) : ℝ≥0∞) * ℓ ^ 2) := by
        rw [ENNReal.coe_mul]
        ring
      rw [e, two_mul]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hY1.trans le_self_add))
    have t2 : C0 * (G + ℓ ^ 2) * (w * Cs) ≤
        w * (((C0 * Cs : ℝ≥0) : ℝ≥0∞) * (2 * Y)) := by
      have e : C0 * (G + ℓ ^ 2) * (w * Cs) =
          w * (((C0 * Cs : ℝ≥0) : ℝ≥0∞) * (G + ℓ ^ 2)) := by
        rw [ENNReal.coe_mul]
        ring
      rw [e]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hYG)
    have t3 : (Cs * ℓ) ^ 2 * (w * Cs) ≤
        w * (((Cs ^ 2 * Cs : ℝ≥0) : ℝ≥0∞) * (2 * Y)) := by
      have e : (Cs * ℓ) ^ 2 * (w * Cs) = w * (((Cs ^ 2 * Cs : ℝ≥0) : ℝ≥0∞) * ℓ ^ 2) := by
        rw [ENNReal.coe_mul, ENNReal.coe_pow]
        ring
      rw [e, two_mul]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hY1.trans le_self_add))
    have t4 : w * Cs ≤ w * ((Cs : ℝ≥0∞) * (2 * Y)) := by
      refine mul_le_mul' le_rfl (le_mul_of_one_le_right' ?_)
      rw [two_mul]
      exact (h1.trans hY1).trans le_self_add
    refine (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add t1 t2) t3) t4)).trans ?_
    have e : ∀ a b c' d' : ℝ≥0∞, w * (a * (2 * Y)) + w * (b * (2 * Y)) + w * (c' * (2 * Y)) +
        w * (d' * (2 * Y)) = (a + b + c' + d') * (w * (2 * Y)) := by
      intro a b c' d'
      ring
    rw [e, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← hw]
    have h4 : w * (2 * Y) ≤ 4 * ((G + 1) * (w * ENNReal.ofReal (1 + Real.log (S / s)))) := by
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hℓ2))).trans_eq ?_
      ring
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h4)).trans_eq ?_
    rw [hK, ENNReal.coe_mul (srcConst lam n c d), ENNReal.coe_mul 4, ENNReal.coe_ofNat]
    ring
  have hm : AEMeasurable (fun s => eLpNorm
      (srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s)) 2 volume)
      (volume.restrict (Ioo 0 s₀)) := by
    obtain ⟨H, _, hH, _, he⟩ := exists_continuousOn_src h hlam hS ht hA n c d J
    have hsub : Ioo 0 s₀ ⊆ Ioo 0 S := Ioo_subset_Ioo_right hs₀S.le
    refine (AEMeasurable.mono_set hsub (aemeasurable_eLpNorm_slab hH)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (he s (hsub hs)).1
  refine (scaleNorm_mono measurableSet_Ioo hm hpt).trans ?_
  have hct : ((srcConst lam n c d * K : ℝ≥0) : ℝ≥0∞) * (G + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hG, ENNReal.one_ne_top⟩)
  refine (scaleNorm_two_const_mul_le hct _).trans ?_
  refine (mul_le_mul' le_rfl (scaleNorm_two_sqrt_log_le hs₀ hs₀S
    (one_le_log_div hs₀ hsS))).trans_eq ?_
  rw [ENNReal.coe_mul (srcConst lam n c d * K), ENNReal.coe_ofNat]
  ring

/-- The difference of the sources in `L²_{ds/s} L²_x`, (10.8) and (10.9). -/
theorem wordSource_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N : ℕ} (M : ℕ) {n : ℕ}
    (hn : n ≤ N + 1) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (t s₀ : ℝ) (J : Fin (n + 1) → Fin 2),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) *
        eLpNorm (fun x => wordSource lam n c d (List.ofFn J) A φ s (t, x) -
          wordSource lam n c d (List.ofFn J) A' φ' s (t, x)) 2 volume) ≤
      C * (eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t)) *
        ENNReal.ofReal (Real.log (S / s₀)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S (X t 0) (X' t 0) (A.slice t)
          (A'.slice t)
          (dslice φ t) (dslice φ' t)) := by
  obtain ⟨Ch, hhigh⟩ := exists_srcSum_diff_high hlam hS N M hn c d
  obtain ⟨Cl, hlow⟩ := exists_srcSum_low hlam hS n c d
  obtain ⟨Cc, hcss⟩ := schr_diff hlam hS N M
  obtain ⟨K, hK⟩ := exists_pot_four_le_time hlam hS
  set Ct : ℝ≥0 := Ch + 2 * Cl + Cc * (1 + 2 * K) with hCt
  refine ⟨Ct + 1, fun T A A' φ φ' X X' t s₀ J h h' hA hA' hdiv hdiv' ht hs₀ hsS => ?_⟩
  set J' := List.ofFn J with hJ'
  have hJ : J'.length = n + 1 := by rw [hJ', List.length_ofFn]
  set G := eLpNorm (X t 0).G ⊤ volume with hGd
  set G' := eLpNorm (X' t 0).G ⊤ volume with hG'd
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  set d' := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hd'
  set Γ := G + G' + ENNReal.ofReal (1 + t) with hΓ
  set L := ENNReal.ofReal (Real.log (S / s₀)) with hL
  have hlog := one_le_log_div hs₀ hsS
  have hs₀S : s₀ < S := by linarith
  have h1t : 1 ≤ ENNReal.ofReal (1 + t) := ENNReal.one_le_ofReal.2 (by linarith [ht.1])
  by_cases htop : Γ = ⊤ ∨ D = ⊤
  · have c0 : ((Ct + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le le_add_self).ne'
    have L0 : L ≠ 0 := by
      rw [hL, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact zero_lt_one.trans_le hlog
    have d0 : d' ≠ 0 := by
      refine (lt_of_lt_of_le ?_ le_self_add).ne'
      exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs₀ _)
    have Γ0 : Γ ≠ 0 := (zero_lt_one.trans_le (h1t.trans le_add_self)).ne'
    have key : ((Ct + 1 : ℝ≥0) : ℝ≥0∞) * Γ * L * d' = ⊤ := by
      rcases htop with hg | hd
      · rw [hg, ENNReal.mul_top c0, ENNReal.top_mul L0, ENNReal.top_mul d0]
      · have e : d' = ⊤ := by rw [hd', hd, add_top]
        rw [e, ENNReal.mul_top (mul_ne_zero (mul_ne_zero c0 Γ0) L0)]
    rw [key]
    exact le_top
  rw [not_or] at htop
  obtain ⟨hΓt, hDt⟩ := htop
  have hGt : G ≠ ⊤ := ne_top_of_le_ne_top hΓt (le_self_add.trans le_self_add)
  have hG't : G' ≠ ⊤ := ne_top_of_le_ne_top hΓt (le_add_self.trans le_self_add)
  obtain ⟨H, Kc, hH, hKc, he⟩ := exists_continuousOn_src h hlam hS ht hA.caloric n c d J'
  obtain ⟨H', Kc', hH', hKc', he'⟩ := exists_continuousOn_src h' hlam hS ht hA'.caloric n c d J'
  set a : ℝ → ℝ≥0∞ := fun s => eLpNorm
    (srcSum lam n c d J' (eJet A t s) (mJet A t s) (uJet A φ t s)) 2 volume with ha
  set b : ℝ → ℝ≥0∞ := fun s => eLpNorm
    (srcSum lam n c d J' (eJet A' t s) (mJet A' t s) (uJet A' φ' t s)) 2 volume with hb
  set δ : ℝ → ℝ≥0∞ := fun s => eLpNorm (fun x =>
    srcSum lam n c d J' (eJet A t s) (mJet A t s) (uJet A φ t s) x -
      srcSum lam n c d J' (eJet A' t s) (mJet A' t s) (uJet A' φ' t s) x) 2 volume with hδ
  set κ : ℝ → ℝ≥0∞ := fun s => eLpNorm (fun x =>
    cJet lam A φ t s J' x - cJet lam A' φ' t s J' x) 2 volume with hκ
  have hmδ : AEMeasurable δ (volume.restrict (Ioo 0 S)) := by
    refine (aemeasurable_eLpNorm_slab (hH.sub hH')).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (funext fun x => ?_)
    simp only [Pi.sub_apply, congrFun (he s hs).1 x, congrFun (he' s hs).1 x]
  have hmκ : AEMeasurable κ (volume.restrict (Ioo 0 S)) := by
    refine (aemeasurable_eLpNorm_slab (hKc.sub hKc')).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (funext fun x => ?_)
    simp only [Pi.sub_apply, congrFun (he s hs).2 x, congrFun (he' s hs).2 x]
  set f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) *
    eLpNorm (fun x => wordSource lam n c d J' A φ s (t, x) -
      wordSource lam n c d J' A' φ' s (t, x)) 2 volume with hf
  have hfe : ∀ s ∈ Ioo 0 S, f s = eLpNorm (fun x =>
      (srcSum lam n c d J' (eJet A t s) (mJet A t s) (uJet A φ t s) x -
        srcSum lam n c d J' (eJet A' t s) (mJet A' t s) (uJet A' φ' t s) x) +
      (cJet lam A φ t s J' x - cJet lam A' φ' t s J' x)) 2 volume := by
    intro s hs
    have hsc := Ioo_subset_Ioc_self hs
    simp only [hf]
    rw [← eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs.1.le _)]
    refine congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (funext fun x => ?_)
    rw [mul_sub, h.rpow_mul_wordSource ht hsc n c d hJ x, h'.rpow_mul_wordSource ht hsc n c d hJ x]
    ring
  have hmf : AEMeasurable f (volume.restrict (Ioo 0 S)) := by
    refine (aemeasurable_eLpNorm_slab ((hH.sub hH').add (hKc.sub hKc'))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hfe s hs]
    refine congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (funext fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, congrFun (he s hs).1 x, congrFun (he' s hs).1 x,
      congrFun (he s hs).2 x, congrFun (he' s hs).2 x]
  have hsplit : scaleNorm (Ioo 0 S) 2 f ≤ scaleNorm (Ioo 0 S) 2 δ + scaleNorm (Ioo 0 S) 2 κ := by
    refine (scaleNorm_mono measurableSet_Ioo hmf (g := fun s => δ s + κ s) fun s hs => ?_).trans
      (scaleNorm_add_le one_le_two _ _)
    rw [hfe s hs]
    exact eLpNorm_add_le one_le_two
  have hsub0 : Ioo 0 s₀ ⊆ Ioo 0 S := Ioo_subset_Ioo_right hs₀S.le
  have hlo : scaleNorm (Ioo 0 s₀) 2 δ ≤ ((2 * Cl : ℝ≥0) : ℝ≥0∞) * Γ * L * d' := by
    have h1 : scaleNorm (Ioo 0 s₀) 2 δ ≤ scaleNorm (Ioo 0 s₀) 2 a + scaleNorm (Ioo 0 s₀) 2 b := by
      refine (scaleNorm_mono measurableSet_Ioo (hmδ.mono_set hsub0) (g := fun s => a s + b s)
        fun s _ => ?_).trans (scaleNorm_add_le one_le_two _ _)
      exact eLpNorm_sub_le one_le_two
    have h2 : ∀ (g : ℝ≥0∞), g + 1 ≤ Γ → Cl * (g + 1) * L * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) ≤
        Cl * Γ * L * d' := fun g hg =>
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hg) le_rfl) le_self_add
    have k1 := (hlow T A φ X t s₀ J' hJ h hA.caloric ht hs₀ hsS hGt).trans
      (h2 G (add_le_add le_self_add h1t))
    have k2 := (hlow T A' φ' X' t s₀ J' hJ h' hA'.caloric ht hs₀ hsS hG't).trans
      (h2 G' (add_le_add le_add_self h1t))
    refine h1.trans ((add_le_add k1 k2).trans_eq ?_)
    push_cast
    ring
  have hhi : scaleNorm (Ioo s₀ S) 2 δ ≤ Ch * Γ * L * d' :=
    hhigh T A A' φ φ' X X' t s₀ J' hJ h h' hA hA' ht hs₀ hsS hG't hDt
  have hcs : scaleNorm (Ioo 0 S) 2 κ ≤ ((Cc * (1 + 2 * K) : ℝ≥0) : ℝ≥0∞) * Γ * L * d' := by
    have h1 : scaleNorm (Ioo 0 S) 2 κ ≤ scaleNorm (Ioo 0 S) 2
        (pathNormDiff (A.slice t) (A'.slice t) 0 (n + 1) 2 (schrSlice lam A φ t)
          (schrSlice lam A' φ' t)) :=
      scaleNorm_mono measurableSet_Ioo hmκ fun s hs => cJet_sub_le hs.1 J' hJ
    have h2 := (h1.trans le_add_self).trans
      (hcss T A A' φ φ' X X' t s₀ n h h' hA.caloric hA'.caloric ht hs₀ hsS hn)
    have hpot : 1 + ∑ k, (eLpNorm ((X t 0).a k) 4 volume + eLpNorm ((X' t 0).a k) 4 volume) ≤
        ((1 + 2 * K : ℝ≥0) : ℝ≥0∞) * Γ := by
      have h3 := add_le_add (hK T A φ X t h hA hdiv ht) (hK T A' φ' X' t h' hA' hdiv' ht)
      rw [← Finset.sum_add_distrib] at h3
      have h4 : ENNReal.ofReal (1 + t) ≤ Γ := le_add_self
      refine (add_le_add (h1t.trans h4) (h3.trans (add_le_add (mul_le_mul' le_rfl h4)
        (mul_le_mul' le_rfl h4)))).trans_eq ?_
      push_cast
      ring
    have hl : ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) ≤ L := by
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      rw [Real.rpow_one]
    refine h2.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hpot) hl) le_rfl).trans_eq ?_)
    rw [← hD, ← hd', ENNReal.coe_mul Cc]
    ring
  have hδS : scaleNorm (Ioo 0 S) 2 δ ≤
      ((2 * Cl : ℝ≥0) : ℝ≥0∞) * Γ * L * d' + Ch * Γ * L * d' :=
    (scaleNorm_le_split hs₀ hs₀S.le one_le_two δ).trans (add_le_add hlo hhi)
  refine hsplit.trans ((add_le_add hδS hcs).trans ?_)
  have e : ((2 * Cl : ℝ≥0) : ℝ≥0∞) * Γ * L * d' + Ch * Γ * L * d' +
      ((Cc * (1 + 2 * K) : ℝ≥0) : ℝ≥0∞) * Γ * L * d' = (Ct : ℝ≥0∞) * Γ * L * d' := by
    rw [hCt, ENNReal.coe_add, ENNReal.coe_add Ch]
    ring
  rw [e]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl) le_rfl)
    le_rfl

/-- The difference of the sources at `s = S`. -/
theorem wordSource_diff_end {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N M n : ℕ} (hMN : M ≤ N)
    (hn : n ≤ M) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (t s₀ : ℝ) (J : Fin (n + 1) → Fin 2),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    eLpNorm (fun x => wordSource lam n c d (List.ofFn J) A φ S (t, x) -
          wordSource lam n c d (List.ofFn J) A' φ' S (t, x)) 2 volume ≤
      C * ENNReal.ofReal (1 + t) * ENNReal.ofReal (Real.log (S / s₀)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S (X t 0) (X' t 0) (A.slice t)
          (A'.slice t)
          (dslice φ t) (dslice φ' t)) := by
  obtain ⟨Ch, hsrc⟩ := exists_srcSum_diff_end (N := N) (M := M) hlam hS hn c d
  obtain ⟨Cc, hcss⟩ := schr_diff hlam hS N M
  obtain ⟨K, hK⟩ := exists_pot_four_le_time hlam hS
  set α : ℝ := ((n : ℝ) + 1) / 2 with hα
  set w : ℝ≥0 := Real.toNNReal (S ^ α) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Ne, Real.toNNReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hS _
  set Ct : ℝ≥0 := w⁻¹ * (Ch + Cc * (1 + 2 * K)) with hCt
  refine ⟨Ct + 1, fun T A A' φ φ' X X' t s₀ J h h' hA hA' hdiv hdiv' ht hs₀ hsS => ?_⟩
  set J' := List.ofFn J with hJ'
  have hJ : J'.length = n + 1 := by rw [hJ', List.length_ofFn]
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  set d' := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hd'
  set τ := ENNReal.ofReal (1 + t) with hτ
  set L := ENNReal.ofReal (Real.log (S / s₀)) with hL
  have hlog := one_le_log_div hs₀ hsS
  have h1t : 1 ≤ τ := ENNReal.one_le_ofReal.2 (by linarith [ht.1])
  by_cases hDt : D = ⊤
  · have c0 : ((Ct + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le le_add_self).ne'
    have L0 : L ≠ 0 := by
      rw [hL, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact zero_lt_one.trans_le hlog
    have τ0 : τ ≠ 0 := (zero_lt_one.trans_le h1t).ne'
    have e : d' = ⊤ := by rw [hd', hDt, add_top]
    rw [e, ENNReal.mul_top (mul_ne_zero (mul_ne_zero c0 τ0) L0)]
    exact le_top
  have hSc : S ∈ Ioc 0 S := right_mem_Ioc.2 hS
  have hsrc' := hsrc T A A' φ φ' X X' t s₀ J' hJ h h' hA hA' ht hs₀ hsS hDt
  rw [← hD, ← hd', ← hL] at hsrc'
  have hκ : eLpNorm (fun x => cJet lam A φ t S J' x - cJet lam A' φ' t S J' x) 2 volume ≤
      ((Cc * (1 + 2 * K) : ℝ≥0) : ℝ≥0∞) * τ * L * d' := by
    have h2 := hcss T A A' φ φ' X X' t s₀ (n + 1) h h' hA.caloric hA'.caloric ht hs₀ hsS
      (by omega)
    have h3 := (le_supNorm (g := pathNormDiff (A.slice t) (A'.slice t) 0 (n + 1) 2
      (schrSlice lam A φ t) (schrSlice lam A' φ' t)) hSc).trans (le_self_add.trans h2)
    refine (cJet_sub_le hS J' hJ).trans (h3.trans ?_)
    have hpot : 1 + ∑ k, (eLpNorm ((X t 0).a k) 4 volume + eLpNorm ((X' t 0).a k) 4 volume) ≤
        ((1 + 2 * K : ℝ≥0) : ℝ≥0∞) * τ := by
      have h4 := add_le_add (hK T A φ X t h hA hdiv ht) (hK T A' φ' X' t h' hA' hdiv' ht)
      rw [← Finset.sum_add_distrib, ← hτ] at h4
      refine (add_le_add h1t h4).trans_eq ?_
      push_cast
      ring
    have hl : ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) ≤ L := by
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
      rw [Real.rpow_one]
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hpot) hl) le_rfl).trans_eq ?_
    rw [← hD, ← hd', ENNReal.coe_mul Cc]
    ring
  set δw : Plane → ℂ := fun x => wordSource lam n c d J' A φ S (t, x) -
    wordSource lam n c d J' A' φ' S (t, x) with hδw
  have hweq : (w : ℝ≥0∞) * eLpNorm δw 2 volume = eLpNorm (fun x =>
      (srcSum lam n c d J' (eJet A t S) (mJet A t S) (uJet A φ t S) x -
        srcSum lam n c d J' (eJet A' t S) (mJet A' t S) (uJet A' φ' t S) x) +
      (cJet lam A φ t S J' x - cJet lam A' φ' t S J' x)) 2 volume := by
    change ENNReal.ofReal (S ^ α) * _ = _
    rw [← eLpNorm_ofReal_mul_left (Real.rpow_nonneg hS.le _)]
    refine congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (funext fun x => ?_)
    rw [hδw]
    simp only [hα]
    rw [mul_sub, h.rpow_mul_wordSource ht hSc n c d hJ x, h'.rpow_mul_wordSource ht hSc n c d hJ x]
    ring
  have hsum : (w : ℝ≥0∞) * eLpNorm δw 2 volume ≤
      ((Ch + Cc * (1 + 2 * K) : ℝ≥0) : ℝ≥0∞) * τ * L * d' := by
    rw [hweq]
    refine (eLpNorm_add_le one_le_two).trans ?_
    have h1 : (Ch : ℝ≥0∞) * L * d' ≤ Ch * τ * L * d' :=
      mul_le_mul' (mul_le_mul' (le_mul_of_one_le_right' h1t) le_rfl) le_rfl
    refine (add_le_add (hsrc'.trans h1) hκ).trans_eq ?_
    rw [ENNReal.coe_add Ch]
    ring
  have hinv : ((w⁻¹ : ℝ≥0) : ℝ≥0∞) * w = 1 := by
    rw [← ENNReal.coe_mul, inv_mul_cancel₀ hw0, ENNReal.coe_one]
  calc eLpNorm δw 2 volume = ((w⁻¹ : ℝ≥0) : ℝ≥0∞) * (w * eLpNorm δw 2 volume) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ((w⁻¹ : ℝ≥0) : ℝ≥0∞) *
        (((Ch + Cc * (1 + 2 * K) : ℝ≥0) : ℝ≥0∞) * τ * L * d') := mul_le_mul' le_rfl hsum
    _ = (Ct : ℝ≥0∞) * τ * L * d' := by
        rw [hCt, ENNReal.coe_mul w⁻¹]
        ring
    _ ≤ ((Ct + 1 : ℝ≥0) : ℝ≥0∞) * τ * L * d' :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl)
          le_rfl) le_rfl

end Magnetic
