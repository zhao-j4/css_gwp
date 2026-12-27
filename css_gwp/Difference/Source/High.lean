module

public import css_gwp.Difference.Source.Norms
public import css_gwp.Difference.Source.Algebra
import css_gwp.Difference.Source.High.Steps
import css_gwp.Tension.SchrodingerDiff.High
import css_gwp.Tension.Main.Differences
import css_gwp.Tension.SchrodingerDiff.Words
import css_gwp.Tension.SchrodingerDiff.Fields
import css_gwp.Caloric.MagneticDiff.Energy
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 10: the difference of the commutator sources at heat-times above `s₀`

The norms in the heat-time are estimated in `css_gwp.Difference.Source.High.Steps`. Here: the
bound at a fixed heat-time `s ∈ (s₀, S)`, and its integration.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### The estimate at a fixed heat-time -/

/-- The difference of `φ` in `L²L^∞` is at most twice `log (S / s₀) ^ (1/2)` times the distance
of the solutions. -/
private lemma normL2Linf_phi_le {lam S t s₀ s : ℝ} (hS : 0 < S) (N M : ℕ) {A A' : DConn}
    {φ φ' : DSpace → ℂ} {Y Y' : FEConfig} {B B' : HConn} {ψ ψ' Ψ Ψ' : HPlane → ℂ}
    {E E' : Fin 2 → HPlane → ℝ} (g : IsSourceGauge lam S t A φ Y B ψ E Ψ)
    (g' : IsSourceGauge lam S t A' φ' Y' B' ψ' E' Ψ') (hs₀ : 0 < s₀)
    (hlog : 1 ≤ Real.log (S / s₀)) (hs : s ∈ Ioo s₀ S) :
    normL2Linf (fun x : Plane => ψ (s, x) - ψ' (s, x)) ≤
      2 * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        distPathE0 N M S Y Y' (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t) := by
  set D := distPathE0 N M S Y Y' (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t) with hD
  set Lw := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hLw
  have hLw1 : 1 ≤ Lw := by
    rw [hLw, ENNReal.one_le_ofReal]
    exact Real.one_le_rpow hlog (by norm_num)
  have hs0 : 0 < s := hs₀.trans hs.1
  have hsc : s ∈ Ioc 0 S := ⟨hs0, hs.2.le⟩
  obtain ⟨T1, hST, hf, hf'⟩ := g.tension.ext.common_flow g'.tension.ext
  have hdist : distE0 N M S Y Y' B B' ψ ψ' = D := g.slice.distE0_eq g'.slice hS N M _ _
  refine (phi_diff hST hf hf' hsc).trans ?_
  have parts := le_distE0_parts N M S Y Y' B B' ψ ψ'
  rw [hdist] at parts
  have h3 : scaleNorm (Ioo s S) 2 (parNormDiff B B' 0 2 2 ψ ψ') ≤ D :=
    (scaleNorm_mono_set (Ioo_subset_Ioo hs0.le le_rfl) _ _).trans parts.2.2.2.2
  have h4 : ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ Lw := by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.log_nonneg ?_) ?_ (by norm_num))
    · rw [le_div_iff₀ hs0, one_mul]
      exact hs.2.le
    · exact Real.log_le_log (div_pos hS hs0) (div_le_div_of_nonneg_left hS.le hs₀ hs.1.le)
  rw [two_mul, add_mul]
  exact add_le_add (parts.2.1.trans (le_mul_of_one_le_left' hLw1)) (mul_le_mul' h4 h3)

/-- The source difference of two gauged solutions at a heat-time `s`, from the bounds of the
factors `uJet`, of the second solution's fields (by `e` in `L^∞`, by `r` in `L²`), of its
magnetic field (by `Z`), and of the difference of the magnetic fields (by `F0`). -/
private lemma eLpNorm_srcSum_gauge_sub_le {lam T S t s : ℝ} {n N : ℕ} (hn : n ≤ N + 1)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    {J : List (Fin 2)} (hJ : J.length = n + 1) {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') {Y Y' : FEConfig} {B B' : HConn}
    {ψ ψ' Ψ Ψ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ}
    (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (g' : IsSourceGauge lam S t A' φ' Y' B' ψ' E' Ψ')
    (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 S) {m gs hh Δ ρ Z F0 e r : ℝ≥0∞} (hm : m ≠ ⊤)
    (hgs : gs ≠ ⊤) (hhh : hh ≠ ⊤) (he : e ≠ ⊤) (hr : r ≠ ⊤) (heZ : e ≤ Z)
    (hfac : ∀ w : List (Fin 2), w.length ≤ n + 1 →
      IsDiffFactor m gs hh Δ ρ (!w.isEmpty) (uJet A φ t s w) (uJet A' φ' t s w))
    (hE' : ∀ (j : Fin 2) (K : List (Fin 2)), K.length ≤ n + 1 →
      eLpNorm (eJet A' t s j K) 2 volume ≤ r ∧ eLpNorm (eJet A' t s j K) ⊤ volume ≤ e)
    (hF' : ∀ K : List (Fin 2), K ≠ [] → K.length ≤ n + 1 →
      eLpNorm (mJet A' t s K) 2 volume ≤ r ∧ eLpNorm (mJet A' t s K) ⊤ volume ≤ e)
    (hF0top : eLpNorm (mJet A' t s []) ⊤ volume ≤ Z)
    (hF0 : eLpNorm (fun x => mJet A t s [] x - mJet A' t s [] x) 2 volume ≤ F0) :
    eLpNorm (fun x =>
        srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s) x -
          srcSum lam n c d J (eJet A' t s) (mJet A' t s) (uJet A' φ' t s) x) 2 volume ≤
      srcConst lam n c d * (srcFieldDiffSum N B B' E E' s * m + F0 * gs +
        (Z + 3 * m ^ 2 + 1) * Δ + ρ * (min (srcFieldSum N B' E' s) e + r) +
        2 * ρ * m * (gs + hh)) := by
  have hBs := g.smooth_B
  have hBs' := g'.smooth_B
  have hs0 : 0 < s := hs.1
  set aS := srcFieldDiffSum N B B' E E' s with haS
  set qS := srcFieldSum N B' E' s with hqS
  have haS1 : ∀ (j : Fin 2) (a : ℕ), a < N + 2 →
      parNorm 0 (1 / 2) a 2 (fun z => (E j z : ℂ) - (E' j z : ℂ)) s ≤ aS ∧
        parNorm 0 0 (a + 1) 2 (fun z => ((magField B z - magField B' z : ℝ) : ℂ)) s ≤ aS := by
    intro j a ha
    set f : Fin 2 → ℝ≥0∞ := fun j =>
      parNorm 0 (1 / 2) a 2 (fun z => (E j z : ℂ) - (E' j z : ℂ)) s with hf
    have h1 : (∑ j, f j) +
        parNorm 0 0 (a + 1) 2 (fun z => ((magField B z - magField B' z : ℝ) : ℂ)) s ≤ aS :=
      Finset.single_le_sum (f := fun a =>
        (∑ j, parNorm 0 (1 / 2) a 2 (fun z => (E j z : ℂ) - (E' j z : ℂ)) s) +
          parNorm 0 0 (a + 1) 2 (fun z => ((magField B z - magField B' z : ℝ) : ℂ)) s)
        (fun _ _ => zero_le) (Finset.mem_range.2 ha)
    refine ⟨le_trans ?_ (le_self_add.trans h1), le_add_self.trans h1⟩
    exact Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hqS1 : ∀ (j : Fin 2) (a : ℕ), a < N + 2 →
      parNorm 0 (1 / 2) a ⊤ (fun w => (E' j w : ℂ)) s ≤ qS ∧
        parNorm 0 (1 / 2) a ⊤ (dMag B' j) s ≤ qS := by
    intro j a ha
    set f : ℕ → Fin 2 → ℝ≥0∞ := fun a j =>
      parNorm 0 (1 / 2) a ⊤ (fun w => (E' j w : ℂ)) s + parNorm 0 (1 / 2) a ⊤ (dMag B' j) s
      with hf
    have h1 : f a j ≤ qS :=
      (Finset.single_le_sum (f := f a) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ j, f a j) (fun _ _ => zero_le)
          (Finset.mem_range.2 ha))
    exact ⟨le_self_add.trans h1, le_add_self.trans h1⟩
  refine eLpNorm_srcSum_sub_le lam n c d hJ (qE := eJet A t s) (qE' := eJet A' t s)
    (qF := mJet A t s) (qF' := mJet A' t s) (f := uJet A φ t s) (f' := uJet A' φ' t s)
    (M := m) (g := gs) (h := hh) (Δ := Δ) (ρ := ρ) (Z := Z) (a := aS)
    (F0 := F0) (q := min qS e) (r := r) hm hgs hhh
    (ne_top_of_le_ne_top he (min_le_right _ _)) hr
    (fun L => h.continuous_uJet (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) L)
    (fun L => h'.continuous_uJet (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) L)
    (fun j K => h.continuous_eJet ht (Ioo_subset_Icc_self hs) j K)
    (fun j K => h'.continuous_eJet ht (Ioo_subset_Icc_self hs) j K)
    (fun K => h.continuous_mJet (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) K)
    (fun K => h'.continuous_mJet (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) K)
    hfac ?_ ?_ ?_ ?_ hF0 ?_
  · intro j K hK
    refine ⟨(hE' j K (by omega)).2.trans heZ, ?_⟩
    rw [g.eJet_eq h ht hs, g'.eJet_eq h' ht hs]
    exact (eLpNorm_jetQ_sub_le hs (g.smooth_elecC j) (g'.smooth_elecC j) K 2).trans
      (haS1 j _ (by omega)).1
  · intro j K hK
    refine ⟨le_min ?_ (hE' j K (by omega)).2, (hE' j K (by omega)).1⟩
    rw [g'.eJet_eq h' ht hs]
    exact (eLpNorm_jetQ_le hs0 _ K ⊤).trans (hqS1 j _ (by omega)).1
  · intro K hK
    by_cases h0 : K = []
    · subst h0
      exact hF0top
    · exact (hF' K h0 hK).2.trans heZ
  · intro K h0 hK
    obtain ⟨K0, j, rfl⟩ := (List.eq_nil_or_concat' K).resolve_left h0
    have hK0 : K0.length < N + 2 := by
      rw [List.length_append, List.length_singleton] at hK
      omega
    rw [g.mJet_append_eq h ht hs, g'.mJet_append_eq h' ht hs]
    exact (eLpNorm_jetQ_dMag_sub_le hs hBs hBs' j K0 2).trans (haS1 j _ hK0).2
  · intro K hK
    have hK0 : K ≠ [] := by
      rintro rfl
      simp at hK
    refine ⟨le_min ?_ (hF' K hK0 (by omega)).2, (hF' K hK0 (by omega)).1⟩
    obtain ⟨K0, j, rfl⟩ := (List.eq_nil_or_concat' K).resolve_left hK0
    have hK1 : K0.length < N + 2 := by
      rw [List.length_append, List.length_singleton] at hK
      omega
    rw [g'.mJet_append_eq h' ht hs]
    exact (eLpNorm_jetQ_le hs0 _ K0 ⊤).trans (hqS1 j _ hK1).2

/-- `C₀ (G + ℓ²) ≤ (2 Cf + 5 C₀) Γ Lw²` when `ℓ ≤ 2 Lw` and `G ≤ Γ`. -/
private lemma mag_top_arith {C0 Cf G Γ Lw l : ℝ≥0∞} (hG : G ≤ Γ) (hΓ : 1 ≤ Γ)
    (hLw : 1 ≤ Lw) (hl : l ≤ 2 * Lw) :
    C0 * (G + l ^ 2) ≤ (2 * Cf + 5 * C0) * Γ * Lw ^ 2 := by
  have h1 : G + l ^ 2 ≤ 5 * (Γ * Lw ^ 2) := by
    have h2 : G ≤ Γ * Lw ^ 2 := hG.trans (le_mul_of_one_le_right' (one_le_pow₀ hLw))
    have h3 : l ^ 2 ≤ 4 * Lw ^ 2 := by
      refine (pow_le_pow_left' hl 2).trans_eq ?_
      ring
    have h4 : G + l ^ 2 ≤ Γ * Lw ^ 2 + 3 * Lw ^ 2 + Lw ^ 2 := by
      refine (add_le_add h2 h3).trans_eq ?_
      ring
    have h5 : Lw ^ 2 ≤ Γ * Lw ^ 2 := le_mul_of_one_le_left' hΓ
    refine h4.trans ((add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl h5)) h5).trans_eq ?_)
    ring
  refine (mul_le_mul' le_rfl h1).trans ?_
  rw [← mul_assoc, mul_assoc (2 * Cf + 5 * C0)]
  refine mul_le_mul' ?_ le_rfl
  rw [mul_comm]
  exact le_add_self

/-- The arithmetic which puts the bound of `eLpNorm_srcSum_sub_le` in the form
`∑ (coefficient) · (norm)`. -/
private lemma src_arith {a gs Δ qS w Lw Γ D d' Z : ℝ≥0∞} {cM kZ kr c1 CF Cf C0 : ℝ≥0}
    (hkZ : kZ = 2 * Cf + 5 * C0 + 3 * cM ^ 2 + 1) (hΓ : 1 ≤ Γ) (hLw : 1 ≤ Lw) (hD : D ≤ d')
    (hZ : Z = (2 * (Cf : ℝ≥0∞) + 5 * C0) * Γ * Lw ^ 2) :
    a * (cM * Lw) + CF * Lw * d' * gs + (Z + 3 * (cM * Lw) ^ 2 + 1) * Δ +
        2 * Lw * D * (min qS (kr * Lw) + w * (kr * Lw)) +
        2 * (2 * Lw * D) * (cM * Lw) * (gs + w * c1) ≤
      cM * Lw * a + kZ * Γ * Lw ^ 2 * Δ + 2 * Lw * d' * qS +
        (CF * Lw + 4 * cM * Lw ^ 2) * d' * gs + (2 * kr + 4 * cM * c1) * Lw ^ 2 * d' * w := by
  have e1 : a * (cM * Lw) = cM * Lw * a := mul_comm _ _
  have e2 : (Z + 3 * (cM * Lw) ^ 2 + 1) * Δ ≤ kZ * Γ * Lw ^ 2 * Δ := by
    refine mul_le_mul' ?_ le_rfl
    have h1 : (1 : ℝ≥0∞) ≤ Γ * Lw ^ 2 := one_le_mul hΓ (one_le_pow₀ hLw)
    have h2 : (cM * Lw) ^ 2 ≤ (cM : ℝ≥0∞) ^ 2 * (Γ * Lw ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul' le_rfl (le_mul_of_one_le_left' hΓ)
    have e : (kZ : ℝ≥0∞) * Γ * Lw ^ 2 = (2 * (Cf : ℝ≥0∞) + 5 * C0) * (Γ * Lw ^ 2) +
        3 * ((cM : ℝ≥0∞) ^ 2 * (Γ * Lw ^ 2)) + Γ * Lw ^ 2 := by
      have ek : (kZ : ℝ≥0∞) = 2 * (Cf : ℝ≥0∞) + 5 * C0 + 3 * (cM : ℝ≥0∞) ^ 2 + 1 := by
        rw [hkZ, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul 2,
          ENNReal.coe_mul 5, ENNReal.coe_mul 3, ENNReal.coe_pow, ENNReal.coe_ofNat,
          ENNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.coe_one]
      rw [ek]
      ring
    rw [e, hZ, mul_assoc (_ + _)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl h2)) h1
  have hρd : 2 * Lw * D ≤ 2 * Lw * d' := mul_le_mul' le_rfl hD
  have e3 : 2 * Lw * D * (min qS (kr * Lw) + w * (kr * Lw)) ≤
      2 * Lw * d' * qS + 2 * kr * Lw ^ 2 * d' * w := by
    refine (mul_le_mul' hρd (add_le_add (min_le_left _ _) le_rfl)).trans_eq ?_
    ring
  have e4 : 2 * (2 * Lw * D) * (cM * Lw) * (gs + w * c1) ≤
      4 * cM * Lw ^ 2 * d' * gs + 4 * cM * c1 * Lw ^ 2 * d' * w := by
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hρd) le_rfl) le_rfl).trans_eq ?_
    ring
  rw [e1]
  refine (add_le_add (add_le_add (add_le_add le_rfl e2) e3) e4).trans_eq ?_
  ring

/-- The source difference at a heat-time `s ∈ (s₀, S)`, as a combination of the five norms
whose `L²_{ds/s}` norms are known. -/
private lemma exists_srcSum_diff_slice {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ)
    {n : ℕ} (hn : n ≤ N + 1) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) : ∃ c1 cM kZ kr CF : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ)
    (J : List (Fin 2)), J.length = n + 1 →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    ∀ (B B' : HConn) (ψ ψ' Ψ Ψ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ),
    IsSourceGauge lam S t A φ (X t 0) B ψ E Ψ →
    IsSourceGauge lam S t A' φ' (X' t 0) B' ψ' E' Ψ' →
    scaleNorm (Ioo s₀ S) 2 (fun s => srcJetSum N B ψ s + srcJetSum N B' ψ' s) ≤ 2 * c1 ∧
    ∀ Lw Γ d' : ℝ≥0∞, Lw = ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) →
    Γ = eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t) →
    d' = ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S (X t 0) (X' t 0)
      (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t) →
    ∀ s ∈ Ioo s₀ S,
      eLpNorm (fun x =>
          srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s) x -
            srcSum lam n c d J (eJet A' t s) (mJet A' t s) (uJet A' φ' t s) x) 2 volume ≤
        srcConst lam n c d *
          (cM * Lw * srcFieldDiffSum N B B' E E' s +
            kZ * Γ * Lw ^ 2 * srcJetDiffSum N B B' ψ ψ' s +
            2 * Lw * d' * srcFieldSum N B' E' s +
            (CF * Lw + 4 * cM * Lw ^ 2) * d' * (srcJetSum N B ψ s + srcJetSum N B' ψ' s) +
            (2 * kr + 4 * cM * c1) * Lw ^ 2 * d' * ENNReal.ofReal (√s)) := by
  obtain ⟨c1, hc1⟩ := exists_scalar_jet_bounds lam S hlam hS (N + 2)
  obtain ⟨Cu, hCu⟩ := exists_dslice_top_le hlam hS
  obtain ⟨Cf, hCf⟩ := exists_field_jet_bounds hlam hS (N + 2)
  obtain ⟨C0, hC0⟩ := exists_mag_zero_le hlam hS
  obtain ⟨CF, hCF⟩ := exists_mag_diff_le hlam hS N M 0
  set cM : ℝ≥0 := Cu * 2 + c1 * 2 with hcM
  set kZ : ℝ≥0 := 2 * Cf + 5 * C0 + 3 * cM ^ 2 + 1 with hkZ
  set kr : ℝ≥0 := 2 * Cf with hkr
  refine ⟨c1, cM, kZ, kr, CF,
    fun T A A' φ φ' X X' t s₀ J hJ h h' hA hA' ht hs₀ hsS B B' ψ ψ' Ψ Ψ' E E' g g' => ?_⟩
  have hsub : Ioo s₀ S ⊆ Ioo 0 S := Ioo_subset_Ioo hs₀.le le_rfl
  refine ⟨?_, fun Lw Γ d' hLwd hΓd hd'd s hs => ?_⟩
  · refine (scaleNorm_mono_set hsub _ _).trans ((scaleNorm_add_le one_le_two _ _).trans ?_)
    rw [two_mul]
    exact add_le_add (hc1 _ _ _ g.tension.ext).1 (hc1 _ _ _ g'.tension.ext).1
  subst d'
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  have hlog := one_le_log_div hs₀ hsS
  have hLw1 : 1 ≤ Lw := hLwd ▸ ENNReal.one_le_ofReal.2 (Real.one_le_rpow hlog (by norm_num))
  have hLwt : Lw ≠ ⊤ := hLwd ▸ ENNReal.ofReal_ne_top
  have hΓ1 : 1 ≤ Γ := hΓd ▸ le_add_left (ENNReal.one_le_ofReal.2 (by linarith [ht.1]))
  have hs0 : 0 < s := hs₀.trans hs.1
  have hsS' : s ∈ Ioo 0 S := hsub hs
  have hsc : s ∈ Ioc 0 S := Ioo_subset_Ioc_self hsS'
  have hℓ : logWeight S s ≤ 2 * Lw := hLwd ▸ logWeight_le_two_mul hS hs₀ hlog hs.1.le hs.2.le
  set w : ℝ≥0∞ := ENNReal.ofReal (√s) with hw
  have hwt : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsq : w = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) := by rw [hw, Real.sqrt_eq_rpow]
  -- Step 1: the bounds of the jets of `ψ`
  have hbounds : ∀ (B₀ : HConn) (ψ₀ : HPlane → ℂ) (Y : FEConfig),
      IsSmoothExt lam S Y B₀ ψ₀ → (∀ k < N + 2, parNorm B₀ 0 (k + 1) ⊤ ψ₀ s ≤ cM * Lw ∧
        parNorm B₀ 0 (k + 1) 2 ψ₀ s ≤ w * c1) ∧ srcJetSum N B₀ ψ₀ s ≠ ⊤ := by
    intro B₀ ψ₀ Y hY
    have htop : srcJetSum N B₀ ψ₀ s ≤ c1 := (hc1 Y B₀ ψ₀ hY).2.1 s hsS'
    refine ⟨fun k hk => ⟨?_, ?_⟩, ne_top_of_le_ne_top ENNReal.coe_ne_top htop⟩
    · refine ((Finset.single_le_sum (f := fun k => parNorm B₀ 0 (k + 1) ⊤ ψ₀ s)
        (fun _ _ => zero_le) (Finset.mem_range.2 hk)).trans htop).trans
        (le_trans ?_ (le_mul_of_one_le_right' hLw1))
      rw [ENNReal.coe_le_coe, hcM, mul_two c1]
      exact le_add_left le_self_add
    · rw [hsq]
      exact (hc1 Y B₀ ψ₀ hY).2.2 _ hk s hsS'
  have hnil : ∀ (A₀ : DConn) (φ₀ : DSpace → ℂ) (B₀ : HConn) (ψ₀ : HPlane → ℂ),
      eLpNorm (dslice φ₀ t s) ⊤ volume ≤ Cu * logWeight S s →
      uJet A₀ φ₀ t s [] = jetW s B₀ ψ₀ [] → eLpNorm (jetW s B₀ ψ₀ []) ⊤ volume ≤ cM * Lw := by
    intro A₀ φ₀ B₀ ψ₀ h1 e0
    have e1 : uJet A₀ φ₀ t s [] = dslice φ₀ t s := by
      funext x
      simp [uJet, iterCovD]
    rw [← e0, e1]
    refine h1.trans ((mul_le_mul' le_rfl hℓ).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [hcM, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
    exact le_self_add
  have hb := hbounds B ψ _ g.tension.ext
  have hb' := hbounds B' ψ' _ g'.tension.ext
  -- Step 2: the factors
  have hfac : ∀ v : List (Fin 2), v.length ≤ n + 1 →
      IsDiffFactor (cM * Lw) (srcJetSum N B ψ s + srcJetSum N B' ψ' s) (w * c1)
        (srcJetDiffSum N B B' ψ ψ' s) (2 * Lw * D) (!v.isEmpty) (uJet A φ t s v)
        (uJet A' φ' t s v) := by
    intro v hv
    rw [g.uJet_eq hsc, g'.uJet_eq hsc]
    exact isDiffFactor_jetW hsS' g.smooth_B g'.smooth_B g.smooth_ψ g'.smooth_ψ
      (hnil A φ B ψ (hCu T A φ X t s h ht hsc) (g.uJet_eq hsc []))
      (hnil A' φ' B' ψ' (hCu T A' φ' X' t s h' ht hsc) (g'.uJet_eq hsc [])) hb.1 hb'.1
      (hLwd ▸ normL2Linf_phi_le hS N M g g' hs₀ hlog hs) (by omega)
  -- Step 3: the fields of the second solution, and the difference of the magnetic fields
  set Z : ℝ≥0∞ := (2 * (Cf : ℝ≥0∞) + 5 * C0) * Γ * Lw ^ 2 with hZ
  have hCfL : (Cf : ℝ≥0∞) * logWeight S s ≤ kr * Lw := by
    refine (mul_le_mul' le_rfl hℓ).trans_eq ?_
    rw [hkr, ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  have hkZle : (kr : ℝ≥0∞) * Lw ≤ Z := by
    rw [hZ, hkr, ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc (_ + _)]
    exact mul_le_mul' le_self_add
      ((le_self_pow hLw1 two_ne_zero).trans (le_mul_of_one_le_left' hΓ1))
  have H' := hCf T A' φ' X' t s h' ht hsc
  have hE' : ∀ (j : Fin 2) (K : List (Fin 2)), K.length ≤ n + 1 →
      eLpNorm (eJet A' t s j K) 2 volume ≤ w * (kr * Lw) ∧
        eLpNorm (eJet A' t s j K) ⊤ volume ≤ kr * Lw := by
    intro j K hK
    obtain ⟨h1, h2⟩ := H'.1 j K (by omega)
    exact ⟨h1.trans (mul_le_mul' le_rfl hCfL), h2.trans hCfL⟩
  have hF' : ∀ K : List (Fin 2), K ≠ [] → K.length ≤ n + 1 →
      eLpNorm (mJet A' t s K) 2 volume ≤ w * (kr * Lw) ∧
        eLpNorm (mJet A' t s K) ⊤ volume ≤ kr * Lw := by
    intro K h0 hK
    obtain ⟨h1, h2⟩ := H'.2 K h0 (by omega)
    exact ⟨h1.trans (mul_le_mul' le_rfl hCfL), h2.trans hCfL⟩
  have hF0top : eLpNorm (mJet A' t s []) ⊤ volume ≤ Z :=
    (hC0 T A' φ' X' t s h' ht hsc).trans
      (mag_top_arith (hΓd ▸ le_add_self.trans le_self_add) hΓ1 hLw1 hℓ)
  have hF0 : eLpNorm (fun x => mJet A t s [] x - mJet A' t s [] x) 2 volume ≤
      CF * Lw * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D) := by
    subst hLwd
    have key := hCF T A A' φ φ' X X' t s₀ s h h' hA hA' ht hs₀ hsS hsc
    rw [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at key
    have hm : ContDiff ℝ ∞ (fun x => A.mag t s x - A'.mag t s x) :=
      (h.contDiff_mag_slice (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hsS')).sub
        (h'.contDiff_mag_slice (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hsS'))
    have e : (fun x => mJet A t s [] x - mJet A' t s [] x) = fun x =>
        ((iterD e [] (fun y => A.mag t s y - A'.mag t s y) x : ℝ) : ℂ) := by
      funext x
      simp [mJet, iterD]
    rw [e]
    exact (eLpNorm_iterD_ofReal_le_gradNorm hm 2 []).trans key
  -- Step 4: the source difference and the arithmetic
  refine (eLpNorm_srcSum_gauge_sub_le hn c d hJ h h' g g' ht hsS'
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hLwt) (ENNReal.add_ne_top.2 ⟨hb.2, hb'.2⟩)
    (ENNReal.mul_ne_top hwt ENNReal.coe_ne_top) (ENNReal.mul_ne_top ENNReal.coe_ne_top hLwt)
    (ENNReal.mul_ne_top hwt (ENNReal.mul_ne_top ENNReal.coe_ne_top hLwt)) hkZle hfac hE' hF'
    hF0top hF0).trans (mul_le_mul' le_rfl ?_)
  exact src_arith hkZ hΓ1 hLw1 le_add_self hZ

/-! ### Measurability and the sum of the norms -/

/-- The `L²` norm of the source difference is measurable in the heat-time. -/
private lemma aemeasurable_eLpNorm_srcSum_sub {lam T S t s₀ : ℝ} (n : ℕ)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    (J : List (Fin 2)) {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X') {Y Y' : FEConfig}
    {B B' : HConn} {ψ ψ' Ψ Ψ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ}
    (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (g' : IsSourceGauge lam S t A' φ' Y' B' ψ' E' Ψ')
    (ht : t ∈ Ioo 0 T) (hs₀ : 0 ≤ s₀) :
    AEMeasurable (fun s => eLpNorm (fun x =>
      srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s) x -
        srcSum lam n c d J (eJet A' t s) (mJet A' t s) (uJet A' φ' t s) x) 2 volume)
      (volume.restrict (Ioo s₀ S)) := by
  have hsub : Ioo s₀ S ⊆ Ioo 0 S := Ioo_subset_Ioo hs₀ le_rfl
  obtain ⟨qE, qF, f, cc, hqE, hqF, hf1, -, he⟩ := g.exists_continuousOn_jets h ht
  obtain ⟨qE', qF', f', cc', hqE', hqF', hf1', -, he'⟩ := g'.exists_continuousOn_jets h' ht
  refine (AEMeasurable.mono_set hsub (aemeasurable_eLpNorm_slab
    ((continuousOn_srcSum lam n c d J hqE hqF hf1).sub
      (continuousOn_srcSum lam n c d J hqE' hqF' hf1')))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsS' := hsub hs
  refine congrArg (fun F : Plane → ℂ => eLpNorm F 2 volume) (funext fun x => ?_)
  have a1 : (fun j K => qE j K (s, x)) = fun j K => eJet A t s j K x :=
    funext fun j => funext fun K => (he s hsS').1 j K x
  have a2 : (fun K => qF K (s, x)) = fun K => mJet A t s K x :=
    funext fun K => (he s hsS').2.1 K x
  have a3 : (fun K => f K (s, x)) = fun K => uJet A φ t s K x :=
    funext fun K => (he s hsS').2.2.1 K x
  have b1 : (fun j K => qE' j K (s, x)) = fun j K => eJet A' t s j K x :=
    funext fun j => funext fun K => (he' s hsS').1 j K x
  have b2 : (fun K => qF' K (s, x)) = fun K => mJet A' t s K x :=
    funext fun K => (he' s hsS').2.1 K x
  have b3 : (fun K => f' K (s, x)) = fun K => uJet A' φ' t s K x :=
    funext fun K => (he' s hsS').2.2.1 K x
  have congr_src : ∀ (q1 q2 : Fin 2 → List (Fin 2) → HPlane → ℂ)
      (F1 F2 u1 u2 : List (Fin 2) → HPlane → ℂ) (z : HPlane) (y : Plane)
      (p1 p2 : Fin 2 → List (Fin 2) → Plane → ℂ) (G1 G2 v1 v2 : List (Fin 2) → Plane → ℂ),
      (fun j K => q1 j K z) = (fun j K => p1 j K y) → (fun K => F1 K z) = (fun K => G1 K y) →
      (fun K => u1 K z) = (fun K => v1 K y) → (fun j K => q2 j K z) = (fun j K => p2 j K y) →
      (fun K => F2 K z) = (fun K => G2 K y) → (fun K => u2 K z) = (fun K => v2 K y) →
      srcSum lam n c d J q1 F1 u1 z - srcSum lam n c d J q2 F2 u2 z =
        srcSum lam n c d J p1 G1 v1 y - srcSum lam n c d J p2 G2 v2 y := by
    intro q1 q2 F1 F2 u1 u2 z y p1 p2 G1 G2 v1 v2 h1 h2 h3 h4 h5 h6
    have h1' := fun j K => congrFun (congrFun h1 j) K
    have h2' := fun K => congrFun h2 K
    have h3' := fun K => congrFun h3 K
    have h4' := fun j K => congrFun (congrFun h4 j) K
    have h5' := fun K => congrFun h5 K
    have h6' := fun K => congrFun h6 K
    simp only [srcSum, h1', h2', h3', h4', h5', h6']
  exact congr_src _ _ _ _ _ _ _ x _ _ _ _ _ _ a1 a2 a3 b1 b2 b3

/-- The final arithmetic: each of the five products is at most its constant times
`Γ Lw² d'`. -/
private lemma total_arith {Lw Γ d' : ℝ≥0∞} {cM Ka kZ Kq CF c1 kr : ℝ≥0} (m : ℕ)
    (hΓ : 1 ≤ Γ) (hLw : 1 ≤ Lw) :
    cM * Lw * (Ka * Lw * d') + kZ * Γ * Lw ^ 2 * (m * d') + 2 * Lw * d' * (Kq * Lw) +
        (CF * Lw + 4 * cM * Lw ^ 2) * d' * (2 * c1) +
        (2 * kr + 4 * cM * c1) * Lw ^ 2 * d' ≤
      ((cM * Ka + kZ * m + 2 * Kq + (CF + 4 * cM) * (2 * c1) + (2 * kr + 4 * cM * c1) : ℝ≥0) :
          ℝ≥0∞) * (Γ * Lw ^ 2 * d') := by
  have hΓL : Lw ^ 2 * d' ≤ Γ * Lw ^ 2 * d' := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left' hΓ
  have hLw2 : Lw ≤ Lw ^ 2 := le_self_pow hLw two_ne_zero
  have esum : ((cM * Ka + kZ * m + 2 * Kq + (CF + 4 * cM) * (2 * c1) +
        (2 * kr + 4 * cM * c1) : ℝ≥0) : ℝ≥0∞) * (Γ * Lw ^ 2 * d') =
      ((cM * Ka : ℝ≥0) : ℝ≥0∞) * (Γ * Lw ^ 2 * d') +
        ((kZ * m : ℝ≥0) : ℝ≥0∞) * (Γ * Lw ^ 2 * d') +
        ((2 * Kq : ℝ≥0) : ℝ≥0∞) * (Γ * Lw ^ 2 * d') +
        (((CF + 4 * cM) * (2 * c1) : ℝ≥0) : ℝ≥0∞) * (Γ * Lw ^ 2 * d') +
        ((2 * kr + 4 * cM * c1 : ℝ≥0) : ℝ≥0∞) * (Γ * Lw ^ 2 * d') := by
    rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, add_mul, add_mul,
      add_mul, add_mul]
  rw [esum]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · have e : cM * Lw * (Ka * Lw * d') = ((cM * Ka : ℝ≥0) : ℝ≥0∞) * (Lw ^ 2 * d') := by
      rw [ENNReal.coe_mul]
      ring
    rw [e]
    exact mul_le_mul' le_rfl hΓL
  · refine le_of_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    ring
  · have e : 2 * Lw * d' * (Kq * Lw) = ((2 * Kq : ℝ≥0) : ℝ≥0∞) * (Lw ^ 2 * d') := by
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
      ring
    rw [e]
    exact mul_le_mul' le_rfl hΓL
  · have eC : ((CF + 4 * cM : ℝ≥0) : ℝ≥0∞) = CF + 4 * (cM : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_mul 4, ENNReal.coe_ofNat]
    have h1 : (CF * Lw + 4 * cM * Lw ^ 2) * d' ≤
        ((CF + 4 * cM : ℝ≥0) : ℝ≥0∞) * (Lw ^ 2 * d') := by
      rw [eC, ← mul_assoc, add_mul (CF : ℝ≥0∞)]
      exact mul_le_mul' (add_le_add (mul_le_mul' le_rfl hLw2) le_rfl) le_rfl
    refine (mul_le_mul' h1 le_rfl).trans ?_
    have e : ((CF + 4 * cM : ℝ≥0) : ℝ≥0∞) * (Lw ^ 2 * d') * (2 * c1) =
        (((CF + 4 * cM) * (2 * c1) : ℝ≥0) : ℝ≥0∞) * (Lw ^ 2 * d') := by
      rw [ENNReal.coe_mul (CF + 4 * cM), ENNReal.coe_mul 2 c1, ENNReal.coe_ofNat]
      ring
    rw [e]
    exact mul_le_mul' le_rfl hΓL
  · have e : (2 * kr + 4 * cM * c1) * Lw ^ 2 * d' =
        ((2 * kr + 4 * cM * c1 : ℝ≥0) : ℝ≥0∞) * (Lw ^ 2 * d') := by
      push_cast
      ring
    rw [e]
    exact mul_le_mul' le_rfl hΓL

/-- The difference of the commutator sources in `L²_{ds/s} L²_x (s₀, S)`. -/
theorem exists_srcSum_diff_high {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) {n : ℕ}
    (hn : n ≤ N + 1) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ)
    (J : List (Fin 2)), J.length = n + 1 →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    eLpNorm (X' t 0).G ⊤ volume ≠ ⊤ →
    distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t) ≠ ⊤ →
    scaleNorm (Ioo s₀ S) 2 (fun s => eLpNorm (fun x =>
        srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s) x -
          srcSum lam n c d J (eJet A' t s) (mJet A' t s) (uJet A' φ' t s) x) 2 volume) ≤
      C * (eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume + ENNReal.ofReal (1 + t)) *
        ENNReal.ofReal (Real.log (S / s₀)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
          distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
            (dslice φ' t)) := by
  obtain ⟨c1, cM, kZ, kr, CF, hslice⟩ := exists_srcSum_diff_slice hlam hS N M hn c d
  obtain ⟨Ka, hKa⟩ := exists_scaleNorm_srcFieldDiffSum_le hlam hS N M
  obtain ⟨Kq, hKq⟩ := exists_scaleNorm_srcFieldSum_le hlam hS N
  set Kt : ℝ≥0 := cM * Ka + kZ * (N + 2 : ℕ) + 2 * Kq + (CF + 4 * cM) * (2 * c1) +
    (2 * kr + 4 * cM * c1) with hKt
  refine ⟨srcConst lam n c d * Kt + 1, fun T A A' φ φ' X X' t s₀ J hJ h h' hA hA' ht hs₀ hsS hG'
    hdt => ?_⟩
  set l : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hl
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  set Lw := ENNReal.ofReal l with hLw
  set d' := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hd'
  set Γ := eLpNorm (X t 0).G ⊤ volume + eLpNorm (X' t 0).G ⊤ volume +
    ENNReal.ofReal (1 + t) with hΓ
  have hlog := one_le_log_div hs₀ hsS
  have hl1 : 1 ≤ l := Real.one_le_rpow hlog (by norm_num)
  have hLw1 : 1 ≤ Lw := by rwa [hLw, ENNReal.one_le_ofReal]
  have hLwt : Lw ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLL : ENNReal.ofReal (Real.log (S / s₀)) = Lw ^ 2 := by
    rw [hLw, ← ENNReal.ofReal_pow (zero_le_one.trans hl1), hl, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (zero_le_one.trans hlog)]
  have hd't : d' ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hdt⟩
  have hΓ1 : 1 ≤ Γ := le_add_left (ENNReal.one_le_ofReal.2 (by linarith [ht.1]))
  -- Step 1: the case of an infinite right side
  by_cases hΓt : Γ = ⊤
  · have h1 : ((srcConst lam n c d * Kt + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le le_add_self).ne'
    have h2 : ENNReal.ofReal (Real.log (S / s₀)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact zero_lt_one.trans_le hlog
    have h3 : d' ≠ 0 := by
      refine (lt_of_lt_of_le ?_ le_self_add).ne'
      exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs₀ _)
    rw [hΓt, ENNReal.mul_top h1, ENNReal.top_mul h2, ENNReal.top_mul h3]
    exact le_top
  -- Step 2: the two solutions in the source gauge
  obtain ⟨B, ψ, E, Ψ, g⟩ := h.exists_sourceGauge hlam hS ht hA.caloric
  obtain ⟨B', ψ', E', Ψ', g'⟩ := h'.exists_sourceGauge hlam hS ht hA'.caloric
  -- Step 3: the estimate at each heat-time, and the norms in the heat-time
  obtain ⟨nG, hpt⟩ := hslice T A A' φ φ' X X' t s₀ J hJ h h' hA hA' ht hs₀ hsS B B' ψ ψ' Ψ Ψ'
    E E' g g'
  replace hpt := hpt Lw Γ d' (by rw [hLw, hl]) hΓ hd'
  have nD : scaleNorm (Ioo s₀ S) 2 (srcJetDiffSum N B B' ψ ψ') ≤ (N + 2 : ℕ) * d' :=
    scaleNorm_srcJetDiffSum_le N M g g' hs₀
  have nA : scaleNorm (Ioo s₀ S) 2 (srcFieldDiffSum N B B' E E') ≤ Ka * Lw * d' :=
    hKa T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hsS B B' ψ ψ' Ψ Ψ' E E' g g'
  have nQ : scaleNorm (Ioo s₀ S) 2 (srcFieldSum N B' E') ≤ Kq * Lw :=
    hKq T A' φ' X' t s₀ h' ht hs₀ hsS B' ψ' Ψ' E' g'
  have nW : scaleNorm (Ioo s₀ S) 2 (fun s => ENNReal.ofReal (√s)) ≤ 1 := by
    refine (scaleNorm_mono_set (Ioo_subset_Ioo hs₀.le le_rfl) _ _).trans ?_
    rw [scaleNorm_two_sqrt hS.le, ENNReal.ofReal_le_one, Real.sqrt_le_one]
    exact (g.tension.ext.basic hlam).2.1.le
  -- Step 4: integrate the pointwise bound
  have hfin : ∀ k : ℝ≥0, (k : ℝ≥0∞) * Lw ≠ ⊤ := fun k =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top hLwt
  have hfin2 : ∀ k : ℝ≥0, (k : ℝ≥0∞) * Lw ^ 2 ≠ ⊤ := fun k =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top hLwt)
  refine (scaleNorm_mono measurableSet_Ioo
    (aemeasurable_eLpNorm_srcSum_sub n c d J h h' g g' ht hs₀.le) hpt).trans ?_
  refine (scaleNorm_two_const_mul_le ENNReal.coe_ne_top _).trans ?_
  refine le_trans (mul_le_mul' le_rfl (scaleNorm_two_five_le (hfin cM) ?_ ?_ ?_ ?_
    nA nD nQ nG nW)) ?_
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hΓt)
      (ENNReal.pow_ne_top hLwt)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hLwt) hd't
  · refine ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hfin CF, ?_⟩) hd't
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top hLwt)
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top hLwt)) hd't
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) ENNReal.coe_ne_top⟩
  -- Step 5: collect the constants
  rw [hLL]
  refine le_trans ?_ (le_of_eq (show ((srcConst lam n c d * Kt : ℝ≥0) : ℝ≥0∞) *
    (Γ * Lw ^ 2 * d') = ((srcConst lam n c d * Kt : ℝ≥0) : ℝ≥0∞) * Γ * Lw ^ 2 * d' by ring)
    |>.trans (mul_le_mul' (mul_le_mul' (mul_le_mul'
      (ENNReal.coe_le_coe.2 le_self_add) le_rfl) le_rfl) le_rfl))
  rw [ENNReal.coe_mul, mul_assoc (srcConst lam n c d : ℝ≥0∞)]
  exact mul_le_mul' le_rfl (total_arith (N + 2) hΓ1 hLw1)

end Magnetic
