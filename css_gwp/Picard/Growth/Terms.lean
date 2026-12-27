module

public import css_gwp.Picard.Growth.Fields
public import css_gwp.Picard.Fields.Step
import css_gwp.Picard.Fields
import css_gwp.Picard.PathHelmholtz
import css_gwp.Picard.Background
import css_gwp.Picard.Algebra
import css_gwp.Picard.ConnBounds.Basic

/-!
# The terms in the equation for `𝐃_J ψ` at a fixed time (Appendix C)

Every admissible term `∂_K f · 𝐃_L ψ` of an iteration step is bounded in `L²` linearly in the norms
of the highest order.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace Growth

/-- The bounds on a coefficient field `f` which the product estimate of order `m` uses. -/
structure FieldBound (f : Plane → ℝ) (m : ℕ) (B : ℝ≥0) (Z : ℝ≥0∞) : Prop where
  smooth : ContDiff ℝ ∞ f
  sup : eLpNorm f ⊤ volume ≤ B
  one : gradNorm 1 2 f ≤ B
  high : ∀ k ≤ m, 1 ≤ k ∨ k = m → gradNorm k 2 f ≤ B * Z

/-- `‖∂_K f · 𝐃_L p‖_{L²}`, `|K| + |L| = m`. -/
theorem prod_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A : Fin 2 → Plane → ℝ) (f : Plane → ℝ) (p : Plane → ℂ)
    (K L : List (Fin 2)) (B M : ℝ≥0) (Z : ℝ≥0∞), K.length + L.length = m →
    (∀ k, ContDiff ℝ ∞ (A k)) → ContDiff ℝ ∞ p → FieldBound f m B Z → Z ≠ ⊤ →
    eLpNorm p ⊤ volume ≤ M → jetNorm (fun J => iterCovD (conn A) e J p) 1 2 ≤ M →
    (∀ k, 1 ≤ k → k ≤ m → jetNorm (fun J => iterCovD (conn A) e J p) k 2 < ⊤) →
    (1 ≤ m → jetNorm (fun J => iterCovD (conn A) e J p) m 2 ≤ Z) →
    eLpNorm (fun x => ((iterD e K f x : ℝ) : ℂ) * iterCovD (conn A) e L p x) 2 volume ≤
      (C * B * (1 + M) : ℝ≥0) * Z := by
  obtain ⟨C, hC⟩ := tame_product m
  refine ⟨2 * C + 1, fun A f p K L B M Z hKL hA hp hf hZ hsup h1 hfin htop => ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hK : K = [] := List.length_eq_zero_iff.1 (by omega)
    have hL : L = [] := List.length_eq_zero_iff.1 (by omega)
    subst hK hL
    have h0 : gradNorm 0 2 f ≤ B * Z := by
      exact hf.high 0 (by omega) (Or.inr hm.symm)
    have h0' : eLpNorm f 2 volume ≤ B * Z := by
      simpa [gradNorm] using h0
    have hae : ∀ᵐ x : Plane, ‖((iterD e [] f x : ℝ) : ℂ) * iterCovD (conn A) e [] p x‖ ≤
        (M : ℝ) * ‖f x‖ := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup p volume] with x hx
      have hx' : ‖p x‖ₑ ≤ M := hx.trans (by
        rwa [← eLpNorm_exponent_top hp.continuous.aestronglyMeasurable])
      have hx'' : ‖p x‖ ≤ M := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hx'
        exact (ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).1 hx'
      rw [iterD_nil, iterCovD_nil, norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right hx'' (norm_nonneg _)
    have hmeas : AEStronglyMeasurable
        (fun x => ((iterD e [] f x : ℝ) : ℂ) * iterCovD (conn A) e [] p x) volume :=
      ((Complex.continuous_ofReal.comp hf.smooth.continuous).mul
        hp.continuous).aestronglyMeasurable
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hae 2).trans ?_
    rw [ENNReal.ofReal_coe_nnreal]
    refine (mul_le_mul' le_rfl h0').trans ?_
    rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
    calc B * M ≤ 1 * B * (1 + M) := by
          rw [one_mul]
          exact mul_le_mul' le_rfl le_add_self
      _ ≤ (2 * C + 1) * B * (1 + M) :=
          mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl
  · have hgm : gradNorm m 2 f ≤ B * Z := hf.high m le_rfl (Or.inl hm)
    have hff : ∀ k, 1 ≤ k → k ≤ m → gradNorm k 2 f < ⊤ := fun k hk hkm =>
      (hf.high k hkm (Or.inl hk)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hZ.lt_top)
    refine (hC A f p K L hKL hA hf.smooth hp hff hfin).trans ?_
    calc (C : ℝ≥0∞) * ((eLpNorm f ⊤ volume + gradNorm 1 2 f) *
            jetNorm (fun J => iterCovD (conn A) e J p) m 2 +
          (eLpNorm p ⊤ volume + jetNorm (fun J => iterCovD (conn A) e J p) 1 2) *
            gradNorm m 2 f)
        ≤ C * ((B + B) * Z + (M + M) * (B * Z)) :=
          mul_le_mul' le_rfl (add_le_add
            (mul_le_mul' (add_le_add hf.sup hf.one) (htop hm))
            (mul_le_mul' (add_le_add hsup h1) hgm))
      _ = ((2 * C : ℝ≥0) * B * (1 + M) : ℝ≥0) * Z := by
          push_cast
          ring
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
          exact mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl

/-- The sup norm from the `H²` norm. -/
theorem eLpNorm_top_le : ∃ C : ℝ≥0, ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → hNorm 2 f < ⊤ →
    eLpNorm f ⊤ volume ≤ C * (gradNorm 0 2 f + gradNorm 1 2 f + gradNorm 2 2 f) := by
  obtain ⟨C, hC⟩ := norm_le_hNorm_two
  refine ⟨C, fun f hf hfin => ?_⟩
  have h : hNorm 2 f = gradNorm 0 2 f + gradNorm 1 2 f + gradNorm 2 2 f := by
    simp [hNorm, Finset.sum_range_succ]
  rw [← h, eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall (hC f hf hfin))

/-- The bounds at time `r` of the two scalar fields and of the Gauss tension field, in terms of the
low order constant `M` and the top order quantity `Z`. -/
structure TimeBounds (N : ℕ) (T r : ℝ) (a : Pot) (φ : HPlane → ℂ) (b : Pot) (ψ : HPlane → ℂ)
    (G : Plane → ℝ) (M : ℝ≥0) (Z : ℝ≥0∞) : Prop where
  one_le : 1 ≤ M
  ne_top : Z ≠ ⊤
  old : SliceData T r a φ
  new : SliceData T r b ψ
  old_sup : eLpNorm (sl φ r) ⊤ volume ≤ M
  old_low : ∀ k, 1 ≤ k → k ≤ 3 → jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) k 2 ≤ M
  old_high : ∀ k, 1 ≤ k → k ≤ N → jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) k 2 ≤ Z
  new_sup : eLpNorm (sl ψ r) ⊤ volume ≤ M
  new_low : jetNorm (fun J => iterCovD (conn (b.at r)) e J (sl ψ r)) 1 2 ≤ M
  new_high : ∀ k, 1 ≤ k → k ≤ N → jetNorm (fun J => iterCovD (conn (b.at r)) e J (sl ψ r)) k 2 ≤ Z
  smooth_G : ContDiff ℝ ∞ G
  low_G : ∀ k ≤ 3, gradNorm k 2 G ≤ M
  high_G : ∀ k ≤ N, gradNorm k 2 G ≤ Z

/-- The bounds for the fields `F̂₁₂ = ρ(q) - G` and `V = lam ρ(q)`. -/
theorem charge_field (N : ℕ) (hN : 3 ≤ N) (c d : ℝ) : ∃ D : ℝ≥0, ∀ (T r : ℝ) (a : Pot)
    (φ : HPlane → ℂ) (b : Pot) (ψ : HPlane → ℂ) (G : Plane → ℝ) (M : ℝ≥0) (Z : ℝ≥0∞),
    TimeBounds N T r a φ b ψ G M Z → ∀ m, 1 ≤ m → m ≤ N →
    FieldBound (fun x => c * ((1 - ‖sl φ r x‖ ^ 2) / 2) + d * G x) m (D * M ^ 2) Z := by
  choose Cρ hCρ using fun k : ℕ => charge_le (k + 1) (Nat.succ_pos k)
  obtain ⟨Ca, hCa⟩ := eLpNorm_top_le
  set S : ℝ≥0 := ∑ k ∈ Finset.range N, Cρ k with hS
  refine ⟨(‖c‖₊ + ‖d‖₊) * (S + 3 * Ca + 1), fun T r a φ b ψ G M Z h m hm hmN => ?_⟩
  set D : ℝ≥0 := (‖c‖₊ + ‖d‖₊) * (S + 3 * Ca + 1) with hD
  set q := sl φ r with hq
  set ρ : Plane → ℝ := fun x => (1 - ‖q x‖ ^ 2) / 2 with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp h.old.contDiff_φ)).div_const _
  have hM : 1 ≤ M := h.one_le
  have hMM : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
  have h1M : 1 ≤ M ^ 2 := one_le_pow₀ hM
  -- the charge density
  have hρk : ∀ k, 1 ≤ k → k ≤ N → gradNorm k 2 ρ ≤
      S * M * jetNorm (fun J => iterCovD (conn (a.at r)) e J q) k 2 := by
    intro k hk hkN
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine (hCρ l T r a φ M h.old h.old_sup (h.old_low 1 le_rfl (by omega))
      (fun n hn hnl => (h.old_high n hn (by omega)).trans_lt h.ne_top.lt_top)).trans ?_
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast mul_le_mul' (Finset.single_le_sum (f := Cρ) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega : l < N))) le_rfl
  have hρsup : eLpNorm ρ ⊤ volume ≤ (M ^ 2 : ℝ≥0) := by
    have hae : ∀ᵐ x : Plane, ‖ρ x‖ₑ ≤ (M ^ 2 : ℝ≥0) := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup q volume] with x hx
      have hx' : ‖q x‖ₑ ≤ M := hx.trans (by
        rw [← eLpNorm_exponent_top h.old.contDiff_φ.continuous.aestronglyMeasurable]
        exact h.old_sup)
      have hx'' : ‖q x‖ ≤ M := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hx'
        exact (ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).1 hx'
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖q x‖ ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx'' 2
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
      have h0 : 0 ≤ ‖q x‖ ^ 2 := sq_nonneg _
      rw [NNReal.coe_pow, Real.norm_eq_abs, abs_le, hρ]
      constructor <;> simp only <;> linarith only [hsq, h1, h0]
    rw [eLpNorm_exponent_top hρs.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hae
  have hGsup : eLpNorm G ⊤ volume ≤ (3 * Ca * M : ℝ≥0) := by
    have hfin : hNorm 2 G < ⊤ := by
      refine ENNReal.sum_lt_top.2 fun k hk => ?_
      exact (h.low_G k (by rw [Finset.mem_range] at hk; omega)).trans_lt ENNReal.coe_lt_top
    refine (hCa G h.smooth_G hfin).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (add_le_add (h.low_G 0 (by omega))
      (h.low_G 1 (by omega))) (h.low_G 2 (by omega)))).trans (le_of_eq ?_)
    push_cast
    ring
  have hlin : ∀ k, gradNorm k 2 (fun x => c * ρ x + d * G x) ≤
      ‖c‖ₑ * gradNorm k 2 ρ + ‖d‖ₑ * gradNorm k 2 G := fun k =>
    gradNorm_lin_le hρs h.smooth_G c d k 2 one_le_two
  have hcD : ‖c‖₊ * (S + 3 * Ca + 1) + ‖d‖₊ * (S + 3 * Ca + 1) = D := by
    rw [hD]
    ring
  have hS1 : S ≤ S + 3 * Ca + 1 := le_self_add.trans le_self_add
  have h1S : 1 ≤ S + 3 * Ca + 1 := le_add_self
  have hCS : 3 * Ca ≤ S + 3 * Ca + 1 := le_add_self.trans le_self_add
  have comb : ∀ {u v : ℝ≥0∞} {Y : ℝ≥0∞}, u ≤ (S + 3 * Ca + 1 : ℝ≥0) * Y →
      v ≤ (S + 3 * Ca + 1 : ℝ≥0) * Y → ‖c‖ₑ * u + ‖d‖ₑ * v ≤ (D : ℝ≥0∞) * Y := by
    intro u v Y hu hv
    refine (add_le_add (mul_le_mul' le_rfl hu) (mul_le_mul' le_rfl hv)).trans (le_of_eq ?_)
    rw [← hcD, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    push_cast
    ring
  refine ⟨(contDiff_const.mul hρs).add (contDiff_const.mul h.smooth_G), ?_, ?_, ?_⟩
  · have e1 : (fun x => c * ρ x + d * G x) = c • ρ + d • G := rfl
    rw [e1]
    refine (eLpNorm_add_le le_top).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, ENNReal.coe_mul]
    refine comb ?_ ?_
    · refine hρsup.trans ?_
      exact_mod_cast le_mul_of_one_le_left' h1S
    · refine hGsup.trans ?_
      exact_mod_cast mul_le_mul' hCS hMM
  · refine (hlin 1).trans ?_
    rw [ENNReal.coe_mul]
    refine comb ?_ ?_
    · refine (hρk 1 le_rfl (by omega)).trans ?_
      refine (mul_le_mul' le_rfl (h.old_low 1 le_rfl (by omega))).trans ?_
      rw [mul_assoc, ← ENNReal.coe_mul M, ← sq]
      exact mul_le_mul' (ENNReal.coe_le_coe.2 hS1) le_rfl
    · refine (h.low_G 1 (by omega)).trans ?_
      exact_mod_cast hMM.trans (le_mul_of_one_le_left' h1S)
  · intro k hkm hk
    have hk1 : 1 ≤ k := by omega
    have hkN : k ≤ N := hkm.trans hmN
    refine (hlin k).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    refine comb ?_ ?_
    · refine (hρk k hk1 hkN).trans ?_
      refine (mul_le_mul' le_rfl (h.old_high k hk1 hkN)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul' (ENNReal.coe_le_coe.2 hS1) (mul_le_mul' (ENNReal.coe_le_coe.2 hMM) le_rfl)
    · refine (h.high_G k hkN).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_left' (by exact_mod_cast h1S))
      exact le_mul_of_one_le_left' (by exact_mod_cast h1M)

/-- The bounds for the electric field `F̂_{tj} = g_j + ∂_j G`, where `‖∇^{(k)} g‖` is controlled by
the flux `K`. -/
theorem electric_field (N : ℕ) (hN : 3 ≤ N) : ∃ D : ℝ≥0, ∀ (T r : ℝ) (a : Pot)
    (φ : HPlane → ℂ) (b : Pot) (ψ : HPlane → ℂ) (G : Plane → ℝ) (M : ℝ≥0) (Z : ℝ≥0∞),
    TimeBounds N T r a φ b ψ G M Z → ∀ g : Fin 2 → Plane → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) →
    (∀ k, ∑ j, gradNorm k 2 (g j) ≤ 8 * ∑ j, gradNorm k 2 fun x => fluxK a φ j (r, x)) →
    ∀ (j : Fin 2) (m : ℕ), m + 1 ≤ N →
      FieldBound (fun x => g j x + fderiv ℝ G x (e j)) m (D * M ^ 2) Z := by
  choose CK hCK using flux_le
  obtain ⟨Ca, hCa⟩ := eLpNorm_top_le
  set S : ℝ≥0 := ∑ k ∈ Finset.range N, CK k with hS
  refine ⟨48 * Ca * S + 3 * Ca + 16 * S + 1, fun T r a φ b ψ G M Z h g hg hgK j m hm => ?_⟩
  set D : ℝ≥0 := 48 * Ca * S + 3 * Ca + 16 * S + 1 with hD
  set q := sl φ r with hq
  have hM : 1 ≤ M := h.one_le
  have hMM : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
  have h1M : 1 ≤ M ^ 2 := one_le_pow₀ hM
  set dG : Plane → ℝ := fun x => fderiv ℝ G x (e j) with hdG
  have hdGs : ContDiff ℝ ∞ dG := (h.smooth_G.fderiv_right (by simp)).clm_apply contDiff_const
  -- the flux part
  have hgk : ∀ k, k + 1 ≤ N → ∀ Y : ℝ≥0∞,
      jetNorm (fun J => iterCovD (conn (a.at r)) e J q) (k + 1) 2 ≤ Y →
      gradNorm k 2 (g j) ≤ (16 * S * M : ℝ≥0) * Y := by
    intro k hk Y hY
    have hK : ∀ l : Fin 2, gradNorm k 2 (fun x => fluxK a φ l (r, x)) ≤ (S * M : ℝ≥0) * Y := by
      intro l
      refine (hCK k T r a φ M l h.old h.old_sup (h.old_low 1 le_rfl (by omega))
        (fun n hn hnk => (h.old_high n hn (by omega)).trans_lt h.ne_top.lt_top)).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := CK)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : k < N)))) le_rfl) hY
    calc gradNorm k 2 (g j) ≤ ∑ j, gradNorm k 2 (g j) :=
          Finset.single_le_sum (f := fun j => gradNorm k 2 (g j)) (fun _ _ => zero_le)
            (Finset.mem_univ j)
      _ ≤ 8 * ∑ l, gradNorm k 2 fun x => fluxK a φ l (r, x) := hgK k
      _ ≤ 8 * ∑ _l : Fin 2, (S * M : ℝ≥0) * Y :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ => hK l)
      _ = (16 * S * M : ℝ≥0) * Y := by
          rw [Fin.sum_univ_two]
          push_cast
          ring
  have hglow : ∀ k ≤ 2, gradNorm k 2 (g j) ≤ (16 * S * M ^ 2 : ℝ≥0) := by
    intro k hk
    refine (hgk k (by omega) M (h.old_low (k + 1) (by omega) (by omega))).trans (le_of_eq ?_)
    rw [← ENNReal.coe_mul, sq]
    congr 1
    ring
  have hdGlow : ∀ k ≤ 2, gradNorm k 2 dG ≤ M := fun k hk =>
    (AffineBounds.gradNorm_fderiv_le k 2 G j).trans (h.low_G (k + 1) (by omega))
  have hfinsum : ∀ (f : Plane → ℝ) (B : ℝ≥0), (∀ k ≤ 2, gradNorm k 2 f ≤ B) →
      ContDiff ℝ ∞ f → eLpNorm f ⊤ volume ≤ (3 * Ca * B : ℝ≥0) := by
    intro f B hf hfs
    have hfin : hNorm 2 f < ⊤ := by
      refine ENNReal.sum_lt_top.2 fun k hk => ?_
      exact (hf k (by rw [Finset.mem_range] at hk; omega)).trans_lt ENNReal.coe_lt_top
    refine (hCa f hfs hfin).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (add_le_add (hf 0 (by omega))
      (hf 1 (by omega))) (hf 2 (by omega)))).trans (le_of_eq ?_)
    push_cast
    ring
  have hlin : ∀ k, gradNorm k 2 (fun x => g j x + dG x) ≤
      gradNorm k 2 (g j) + gradNorm k 2 dG := fun k => by
    have := gradNorm_lin_le (hg j) hdGs 1 1 k 2 one_le_two
    simpa using this
  have hD1 : 16 * S + 1 ≤ D := by
    rw [hD]
    calc 16 * S + 1 ≤ (48 * Ca * S + 3 * Ca) + (16 * S + 1) := le_add_self
      _ = _ := by ring
  have hD2 : 48 * Ca * S + 3 * Ca ≤ D := by
    rw [hD]
    calc 48 * Ca * S + 3 * Ca ≤ (48 * Ca * S + 3 * Ca) + (16 * S + 1) := le_self_add
      _ = _ := by ring
  refine ⟨(hg j).add hdGs, ?_, ?_, ?_⟩
  · have e1 : (fun x => g j x + dG x) = g j + dG := rfl
    rw [e1]
    refine (eLpNorm_add_le le_top).trans ?_
    refine (add_le_add (hfinsum (g j) _ hglow (hg j)) (hfinsum dG _ hdGlow hdGs)).trans ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
    calc 3 * Ca * (16 * S * M ^ 2) + 3 * Ca * M
        ≤ 3 * Ca * (16 * S * M ^ 2) + 3 * Ca * M ^ 2 :=
          add_le_add le_rfl (mul_le_mul' le_rfl hMM)
      _ = (48 * Ca * S + 3 * Ca) * M ^ 2 := by ring
      _ ≤ D * M ^ 2 := mul_le_mul' hD2 le_rfl
  · refine (hlin 1).trans ?_
    refine (add_le_add (hglow 1 (by omega)) (hdGlow 1 (by omega))).trans ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
    calc 16 * S * M ^ 2 + M ≤ 16 * S * M ^ 2 + M ^ 2 := add_le_add le_rfl hMM
      _ = (16 * S + 1) * M ^ 2 := by ring
      _ ≤ D * M ^ 2 := mul_le_mul' hD1 le_rfl
  · intro k hkm _
    have hkN : k + 1 ≤ N := by omega
    refine (hlin k).trans ?_
    have h1 := hgk k hkN Z (h.old_high (k + 1) (by omega) hkN)
    have h2 : gradNorm k 2 dG ≤ Z :=
      (AffineBounds.gradNorm_fderiv_le k 2 G j).trans (h.high_G (k + 1) hkN)
    refine (add_le_add h1 h2).trans ?_
    have h3 : ((16 * S * M : ℝ≥0) : ℝ≥0∞) * Z + Z = ((16 * S * M + 1 : ℝ≥0) : ℝ≥0∞) * Z := by
      push_cast
      ring
    rw [h3]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
    calc 16 * S * M + 1 ≤ 16 * S * M ^ 2 + M ^ 2 := add_le_add (mul_le_mul' le_rfl hMM) h1M
      _ = (16 * S + 1) * M ^ 2 := by ring
      _ ≤ D * M ^ 2 := mul_le_mul' hD1 le_rfl

section Step

variable {lam T r : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- The electric field of an iteration step at time `r`, in both cases of `IsPrev`. -/
theorem electric_split (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hr : r ∈ Ioo 0 T) :
    ∃ g : Fin 2 → Plane → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ k, ∑ j, gradNorm k 2 (g j) ≤ 8 * ∑ j, gradNorm k 2 fun x => fluxK a φ j (r, x)) ∧
      ∀ j x, curv (dtConn (Magnetic.hat adf acf)) es (ex j) (r, x) =
        g j x + fderiv ℝ (gaussI aI φI) x (e j) := by
  have hK : ∀ j, Hinf fun x : Plane => fluxK a φ j (r, x) := fun j => h.hinf_fluxK hr j
  have hmono : ∀ k (g : Fin 2 → Plane → ℝ), (∀ j, g j = fun x => fluxK a φ j (r, x)) →
      ∑ j, gradNorm k 2 (g j) ≤ 8 * ∑ j, gradNorm k 2 fun x => fluxK a φ j (r, x) := by
    intro k g hg
    simp only [hg]
    exact le_mul_of_one_le_left' (by norm_num)
  rcases h.prev with ⟨hV, _⟩ | ⟨_, hφ⟩
  · refine ⟨fun j x => fluxK a φ j (r, x), fun j => (hK j).1, fun k => hmono k _ fun _ => rfl,
      fun j x => ?_⟩
    exact iterate_electric h hV (r, x) ⟨hr, mem_univ x⟩ j
  · obtain ⟨Kdf, Kcf, hH, he⟩ := iterate_electric_first h hφ r hr
    obtain ⟨B, C, hB, hC, hJ⟩ := exists_smooth_isHelmholtz hK
    have h0 : IsHelmholtz 2 (fun j x => fluxK a φ j (r, x)) B C := hJ []
    have hu := fun j => hH.unique one_le_two ENNReal.ofNat_ne_top h0 j
    refine ⟨C, hC, fun k => ?_, fun j x => ?_⟩
    · refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (helmholtz_gradNorm_le h0 hK hB hC k)
      exact le_add_self
    · have hae : (fun x : Plane => curv (dtConn (Magnetic.hat adf acf)) es (ex j) (r, x)) =ᵐ[volume]
          fun x => C j x + fderiv ℝ (gaussI aI φI) x (e j) := by
        filter_upwards [he j, (hu j).2] with y hy hy'
        rw [hy, hy']
      have hc2 : Continuous fun x => C j x + fderiv ℝ (gaussI aI φI) x (e j) :=
        (hC j).continuous.add
          ((h.contDiff_gaussI.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      exact congrFun (((h.contDiff_electric hr j).continuous.ae_eq_iff_eq volume hc2).1 hae) x

end Step

/-- Every admissible term of order `n ∈ [1, N]` is bounded in `L²` by `C(M) Z`. -/
theorem term_le (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (τ : CTerm) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hτ : τ.IsAdmissible n) : ∃ D : ℝ≥0, ∀ (T r : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ)
    (φI : Plane → ℂ) (a adf acf : Pot) (φ ψ : HPlane → ℂ) (M : ℝ≥0) (Z : ℝ≥0∞),
    IterationStep lam T X₀ aI φI a φ adf acf ψ →
    TimeBounds N T r a φ (Magnetic.hat adf acf) ψ (gaussI aI φI) M Z →
    eLpNorm (fun x => τ.eval (Magnetic.hat adf acf) (higgsV lam φ) ψ (r, x)) 2 volume ≤
      (D * M ^ 2 * (1 + M) : ℝ≥0) * Z := by
  obtain ⟨⟨i, K⟩, L⟩ := τ
  obtain ⟨C0, hC0⟩ := charge_field N hN 1 (-1)
  obtain ⟨C3, hC3⟩ := charge_field N hN lam 0
  obtain ⟨CE, hCE⟩ := electric_field N hN
  choose CP hCP using prod_le
  set m : ℕ := K.length + L.length with hm
  set D : ℝ≥0 := C0 + C3 + CE with hD
  refine ⟨CP m * D, fun T r X₀ aI φI a adf acf φ ψ M Z h hb => ?_⟩
  set b := Magnetic.hat adf acf with hbdef
  set V := higgsV lam φ with hVdef
  have hr : r ∈ Ioo 0 T := hb.old.time
  have hmn : m ≤ n := by
    simp only [CTerm.IsAdmissible] at hτ
    split_ifs at hτ <;> omega
  -- the coefficient field
  have hfield : ∃ f : Plane → ℝ, FieldBound f m (D * M ^ 2) Z ∧
      (∀ x, commField b V i (r, x) = f x) ∧ ContDiffOn ℝ ∞ (commField b V i) (slab T) := by
    have mono : ∀ {f : Plane → ℝ} {E : ℝ≥0}, E ≤ D → FieldBound f m (E * M ^ 2) Z →
        FieldBound f m (D * M ^ 2) Z := by
      intro f E hE hf
      have hE' : E * M ^ 2 ≤ D * M ^ 2 := mul_le_mul' hE le_rfl
      exact ⟨hf.smooth, hf.sup.trans (ENNReal.coe_le_coe.2 hE'),
        hf.one.trans (ENNReal.coe_le_coe.2 hE'), fun k hk hk' =>
          (hf.high k hk hk').trans (mul_le_mul' (ENNReal.coe_le_coe.2 hE') le_rfl)⟩
    have hΩ := isOpen_slab_picard T
    have hρ : ContDiffOn ℝ ∞ (fun z => ‖φ z‖ ^ 2) (slab T) :=
      (contDiff_norm_sq ℝ).comp_contDiffOn hb.old.smooth_φ
    have electric : ∀ j : Fin 2, i = (if j = 0 then 1 else 2) →
        commField b V i = curv (dtConn b) es (ex j) → m + 1 = n →
        ∃ f : Plane → ℝ, FieldBound f m (D * M ^ 2) Z ∧
          (∀ x, commField b V i (r, x) = f x) ∧ ContDiffOn ℝ ∞ (commField b V i) (slab T) := by
      intro j _ hcf hmn'
      obtain ⟨g, hg, hgK, he⟩ := electric_split h hr
      refine ⟨fun x => g j x + fderiv ℝ (gaussI aI φI) x (e j),
        mono le_add_self (hCE T r a φ b ψ _ M Z hb g hg hgK j m (by omega)),
        fun x => by rw [hcf]; exact he j x, ?_⟩
      rw [hcf]
      have hA : ContDiffOn ℝ ∞ (dtConn b) (slab T) :=
        contDiffOn_dtConn (m := ∞) hΩ hb.new.smooth_a (by simp)
      have hd : ∀ u v : HPlane, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => dtConn b y v) z u)
          (slab T) := fun u v =>
        ((hA.clm_apply contDiffOn_const).fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
      exact (hd es (ex j)).sub (hd (ex j) es)
    fin_cases i
    · have hmn' : m = n := by simpa [CTerm.IsAdmissible] using hτ
      have hcf : ∀ z ∈ slab T, commField b V 0 z = chargeField φ z - gaussI aI φI z.2 :=
        iterate_curv h
      refine ⟨fun x => 1 * ((1 - ‖sl φ r x‖ ^ 2) / 2) + (-1) * gaussI aI φI x,
        mono (le_self_add.trans le_self_add)
          (hC0 T r a φ b ψ _ M Z hb m (by omega) (by omega)), fun x => ?_, ?_⟩
      · refine (hcf (r, x) ⟨hr, mem_univ x⟩).trans ?_
        simp only [chargeField, sl]
        ring
      · refine ContDiffOn.congr ?_ hcf
        exact ((contDiffOn_const.sub hρ).div_const _).sub
          (hb.smooth_G.comp contDiff_snd).contDiffOn
    · have hmn' : m + 1 = n := by simpa [CTerm.IsAdmissible] using hτ
      exact electric 0 rfl rfl hmn'
    · have hmn' : m + 1 = n := by simpa [CTerm.IsAdmissible] using hτ
      exact electric 1 rfl rfl hmn'
    · have hmn' : K ≠ [] ∧ m = n := by simpa [CTerm.IsAdmissible] using hτ
      refine ⟨fun x => lam * ((1 - ‖sl φ r x‖ ^ 2) / 2) + 0 * gaussI aI φI x,
        mono (le_add_self.trans le_self_add)
          (hC3 T r a φ b ψ _ M Z hb m (by omega) (by omega)), fun x => ?_,
        h.contDiffOn_V⟩
      change lam / 2 * (1 - ‖φ (r, x)‖ ^ 2) = _
      simp only [sl]
      ring
  obtain ⟨f, hf, he, hsm⟩ := hfield
  have heval : (fun x => CTerm.eval b V ψ ((i, K), L) (r, x)) =
      fun x => ((iterD e K f x : ℝ) : ℂ) * iterCovD (conn (b.at r)) e L (sl ψ r) x := by
    funext x
    have h1 : iterD ex K (commField b V i) (r, x) = iterD e K f x := by
      rw [iterD_slice hsm hr]
      exact congrArg (fun g => iterD e K g x) (funext he)
    simp only [CTerm.eval, h1, hb.new.jet]
  rw [heval]
  have hjfin : ∀ k, 1 ≤ k → k ≤ m →
      jetNorm (fun J => iterCovD (conn (b.at r)) e J (sl ψ r)) k 2 < ⊤ := fun k hk hkm =>
    (hb.new_high k hk (by omega)).trans_lt hb.ne_top.lt_top
  refine (hCP m (b.at r) f (sl ψ r) K L (D * M ^ 2) M Z hm.symm hb.new.contDiff_a
    hb.new.contDiff_φ hf hb.ne_top hb.new_sup hb.new_low hjfin
    (fun h1 => hb.new_high m h1 (by omega))).trans (le_of_eq ?_)
  congr 2
  ring

end Growth

end Magnetic
