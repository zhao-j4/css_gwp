module

public import css_gwp.Continuation.Defs
public import Mathlib.Data.Finsupp.Basic
import css_gwp.Continuation.GagliardoNirenberg
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.MagneticJet.Tools
import css_gwp.Magnetic.Analysis.CovJet
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import css_gwp.Picard.ConnBounds.Fields

/-!
# The right side of the equation for `𝐃_J φ` in `L²`

For smooth `(A, φ)` on `ℝ²` with `G ∈ H^∞`, every term of the right side of the equation of
`𝐃_J φ`, `|J| = n ≥ 1`, is bounded in `L²` by
`𝓒[A, φ] (‖𝐃^{(n)} φ‖₂ + ‖∇^{(n)} G‖₂)` (paper, proof of Proposition 4.7).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The exponent with reciprocal `b`. -/
private noncomputable def heExp (b : ℝ) : ℝ≥0∞ := (ENNReal.ofReal b)⁻¹

private lemma heExp_of_pos {b c : ℝ} (hb : 0 < b) (h : b⁻¹ = c) : heExp b = ENNReal.ofReal c := by
  rw [heExp, ← ENNReal.ofReal_inv_of_pos hb, h]

/-- Hölder's inequality with the exponents written through their reciprocals. -/
private lemma eLpNorm_mul_le_heExp {f g : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c = d) :
    eLpNorm (fun x => f x * g x) (heExp d) volume ≤
      eLpNorm f (heExp b) volume * eLpNorm g (heExp c) volume := by
  have : ENNReal.HolderTriple (heExp b) (heExp c) (heExp d) :=
    ⟨by simp only [heExp, inv_inv, ← h, ENNReal.ofReal_add hb hc]⟩
  exact eLpNorm_smul_le_mul_eLpNorm (p := heExp b) (q := heExp c) (r := heExp d) (f := g) (φ := f)
    hf hg

variable {A : Plane → Plane →L[ℝ] ℝ} {Φ : Plane → ℂ}

/-- The interpolation bounds for `𝐃_K φ`, `|K| = a ≤ n`, in `L^{2n/a}`. -/
private theorem exists_covD_bound {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ≥0,
    ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ), ContDiff ℝ ∞ A → ContDiff ℝ ∞ Φ →
      (∀ K : List (Fin 2), K ≠ [] → K.length ≤ n → MemLp (iterCovD A e K Φ) 2 volume) →
      ∀ K : List (Fin 2), K.length ≤ n →
        eLpNorm (iterCovD A e K Φ) (heExp ((K.length : ℝ) / (2 * n))) volume ≤
          C * controlParam A Φ ^ ((1 - (K.length : ℝ) / n) / 2) *
            jetNorm (fun J => iterCovD A e J Φ) n 2 ^ ((K.length : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ a : ℕ, ∃ C : ℝ≥0, 1 ≤ a → a ≤ n → ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ)
      (U : List (Fin 2) → Plane → ℂ), MemLpLoc A 2 → IsCovJet A n Φ U →
      (∀ m, 1 ≤ m → m ≤ n → jetNorm U m 2 < ⊤) → jetNorm U a (ENNReal.ofReal (2 * n / a)) ≤
        C * jetNorm U 1 2 ^ (1 - (a : ℝ) / n) * jetNorm U n 2 ^ ((a : ℝ) / n) := by
    intro a
    by_cases ha : 1 ≤ a ∧ a ≤ n
    · obtain ⟨C, hC⟩ := magnetic_gagliardo_nirenberg ha.1 ha.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ha⟩
  choose Cg hCg using h
  refine ⟨1 + ∑ a ∈ Finset.range (n + 1), 2 * Cg a, fun A Φ hA hΦ hmem K hK => ?_⟩
  set κ := controlParam A Φ with hκ
  set U : List (Fin 2) → Plane → ℂ := fun J => iterCovD A e J Φ with hU
  set a := K.length with ha
  set θ : ℝ := (a : ℝ) / n with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK) hn0.le
  have hsq : ∀ x : ℝ≥0∞, x ^ 2 ≤ κ → x ≤ κ ^ (1 / 2 : ℝ) := by
    intro x hx
    have := ENNReal.rpow_le_rpow hx (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this
  rcases Nat.eq_zero_or_pos a with h0 | h1
  · have hK0 : K = [] := List.length_eq_zero_iff.1 (ha ▸ h0)
    have hθz : θ = 0 := by rw [hθ, h0, Nat.cast_zero, zero_div]
    have he : heExp ((a : ℝ) / (2 * n)) = ⊤ := by simp [heExp, h0]
    rw [he, hθz, hK0, sub_zero, ENNReal.rpow_zero, mul_one]
    have h2 : eLpNorm Φ ⊤ volume ≤ κ ^ (1 / 2 : ℝ) := hsq _ le_add_self
    exact h2.trans (le_mul_of_one_le_left zero_le (by exact_mod_cast le_self_add))
  have har : (0 : ℝ) < a := by exact_mod_cast h1
  have hA2 : MemLpLoc A 2 := fun S hS => by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hA.continuous.continuousOn
    exact MemLp.of_bound hA.continuous.aestronglyMeasurable C
      ((ae_restrict_iff' hS.measurableSet).2 (Eventually.of_forall hC))
  have hjet : IsCovJet A n Φ U := isCovJet_of_contDiff hA hΦ n
  have hfin : ∀ m, 1 ≤ m → m ≤ n → jetNorm U m 2 < ⊤ := by
    intro m h1m hmn
    refine ENNReal.sum_lt_top.2 fun J _ => (hmem _ ?_ ?_).eLpNorm_lt_top
    · rw [← List.length_pos_iff_ne_nil, List.length_ofFn]; omega
    · rwa [List.length_ofFn]
  have hg := hCg a h1 hK A Φ U hA2 hjet hfin
  have hX : jetNorm U 1 2 ≤ 2 * κ ^ (1 / 2 : ℝ) := by
    have h1' : ∀ J : Fin 1 → Fin 2, eLpNorm (U (List.ofFn J)) 2 volume ≤ κ ^ (1 / 2 : ℝ) := by
      intro J
      refine hsq _ ?_
      have e1 : U (List.ofFn J) = covD A (e (J 0)) Φ := by
        rw [List.ofFn_succ, List.ofFn_zero]
        rfl
      rw [e1]
      refine le_trans ?_ (le_add_right le_add_self)
      exact Finset.single_le_sum (f := fun j => eLpNorm (covD A (e j) Φ) 2 volume ^ 2)
        (fun _ _ => zero_le) (Finset.mem_univ (J 0))
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun J _ => h1' J).trans_eq ?_
    simp [nsmul_eq_mul]
  have e2 : heExp ((a : ℝ) / (2 * n)) = ENNReal.ofReal (2 * n / a) :=
    heExp_of_pos (by positivity) (inv_div _ _)
  rw [e2]
  have h3 : eLpNorm (U K) (ENNReal.ofReal (2 * n / a)) volume ≤
      jetNorm U a (ENNReal.ofReal (2 * n / a)) := eLpNorm_le_jetNorm U K _
  refine h3.trans (hg.trans ?_)
  have h4 : jetNorm U 1 2 ^ (1 - θ) ≤ 2 * κ ^ ((1 - θ) / 2) := by
    refine (ENNReal.rpow_le_rpow hX (sub_nonneg.2 hθ1)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hθ1), ← ENNReal.rpow_mul,
      show 1 / 2 * (1 - θ) = (1 - θ) / 2 by ring]
    refine mul_le_mul_left ?_ _
    conv_rhs => rw [← ENNReal.rpow_one 2]
    exact ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h5 : 2 * Cg a ≤ 1 + ∑ a ∈ Finset.range (n + 1), 2 * Cg a :=
    le_add_left (Finset.single_le_sum (f := fun a => 2 * Cg a) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega)))
  refine (mul_le_mul_left (mul_le_mul_right h4 _) _).trans ?_
  refine mul_le_mul_left ?_ _
  rw [← mul_assoc, mul_comm (Cg a : ℝ≥0∞) 2]
  exact mul_le_mul_left (by exact_mod_cast h5) _

/-- The interpolation bounds for `∂_K G`, `|K| = a ≤ n`, in `L^{2n/a}`. -/
private theorem exists_gauss_bound {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ≥0,
    ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ),
      Hinf (gaussTension Φ (curv A (e 0) (e 1))) →
      ∀ K : List (Fin 2), K.length ≤ n →
        eLpNorm (iterD e K (gaussTension Φ (curv A (e 0) (e 1))))
            (heExp ((K.length : ℝ) / (2 * n))) volume ≤
          C * controlParam A Φ ^ (1 - (K.length : ℝ) / n) *
            gradNorm n 2 (gaussTension Φ (curv A (e 0) (e 1))) ^ ((K.length : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ a : ℕ, ∃ C : ℝ≥0, 1 ≤ a → a ≤ n → ∀ f : Plane → ℝ, Hinf f →
      gradNorm a (ENNReal.ofReal (2 * n / a)) f ≤
        C * eLpNorm f ⊤ volume ^ (1 - (a : ℝ) / n) * gradNorm n 2 f ^ ((a : ℝ) / n) := by
    intro a
    by_cases ha : 1 ≤ a ∧ a ≤ n
    · obtain ⟨C, hC⟩ := gagliardo_nirenberg_top ha.1 ha.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ha⟩
  choose Cg hCg using h
  refine ⟨1 + ∑ a ∈ Finset.range (n + 1), Cg a, fun A Φ hG K hK => ?_⟩
  set κ := controlParam A Φ with hκ
  set G := gaussTension Φ (curv A (e 0) (e 1)) with hGdef
  set a := K.length with ha
  have hθ1 : (a : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK) hn0.le
  have hGκ : eLpNorm G ⊤ volume ≤ κ := le_add_self.trans (le_self_add.trans le_self_add)
  rcases Nat.eq_zero_or_pos a with h0 | h1
  · have hK0 : K = [] := List.length_eq_zero_iff.1 (ha ▸ h0)
    have he : heExp ((a : ℝ) / (2 * n)) = ⊤ := by simp [heExp, h0]
    rw [he, hK0, h0, Nat.cast_zero, zero_div, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero,
      mul_one]
    exact hGκ.trans (le_mul_of_one_le_left zero_le (by exact_mod_cast le_self_add))
  have har : (0 : ℝ) < a := by exact_mod_cast h1
  have e2 : heExp ((a : ℝ) / (2 * n)) = ENNReal.ofReal (2 * n / a) :=
    heExp_of_pos (by positivity) (inv_div _ _)
  rw [e2]
  have h3 : eLpNorm (iterD e K G) (ENNReal.ofReal (2 * n / a)) volume ≤
      gradNorm a (ENNReal.ofReal (2 * n / a)) G := by
    have := Finset.single_le_sum (f := fun J : Fin K.length → Fin 2 =>
      eLpNorm (iterD e (List.ofFn J) G) (ENNReal.ofReal (2 * n / K.length)) volume)
      (fun _ _ => zero_le) (Finset.mem_univ K.get)
    rw [List.ofFn_get] at this
    rw [ha]
    exact this
  refine h3.trans ((hCg a h1 hK G hG).trans ?_)
  have h5 : Cg a ≤ 1 + ∑ a ∈ Finset.range (n + 1), Cg a :=
    le_add_left (Finset.single_le_sum (f := Cg) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega)))
  exact mul_le_mul_left (mul_le_mul' (by exact_mod_cast h5)
    (ENNReal.rpow_le_rpow hGκ (sub_nonneg.2 hθ1))) _

/-- The `L²` estimate for the right side of the equation of `𝐃_J φ`, `|J| = n ≥ 1` (paper, proof of
Proposition 4.7). -/
theorem exists_forcing_bound {n : ℕ} (hn : 1 ≤ n) (c₁ : List (Fin 2) →₀ ℂ)
    (c₂ : (List (Fin 2) × List (Fin 2) × List (Fin 2)) →₀ ℂ)
    (c₃ : (List (Fin 2) × List (Fin 2)) →₀ ℂ) (h₁ : ∀ K ∈ c₁.support, K.length = n)
    (h₂ : ∀ τ ∈ c₂.support, τ.1.length + τ.2.1.length + τ.2.2.length = n)
    (h₃ : ∀ τ ∈ c₃.support, τ.1.length + τ.2.length = n) : ∃ C : ℝ≥0,
    ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ), ContDiff ℝ ∞ A → ContDiff ℝ ∞ Φ →
      (∀ K : List (Fin 2), K ≠ [] → K.length ≤ n → MemLp (iterCovD A e K Φ) 2 volume) →
      Hinf (gaussTension Φ (curv A (e 0) (e 1))) →
      eLpNorm (fun x => (c₁.sum fun K w => w * iterCovD A e K Φ x) +
          (c₂.sum fun τ w => w * (conj (iterCovD A e τ.1 Φ x) * iterCovD A e τ.2.1 Φ x *
            iterCovD A e τ.2.2 Φ x)) +
          c₃.sum fun τ w => w * ((iterD e τ.1 (gaussTension Φ (curv A (e 0) (e 1))) x : ℝ) : ℂ) *
            iterCovD A e τ.2 Φ x) 2 volume ≤
        C * controlParam A Φ * (jetNorm (fun J => iterCovD A e J Φ) n 2 +
          gradNorm n 2 (gaussTension Φ (curv A (e 0) (e 1)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨CD, hD⟩ := exists_covD_bound hn
  obtain ⟨CG, hG'⟩ := exists_gauss_bound hn
  refine ⟨(∑ K ∈ c₁.support, ‖c₁ K‖₊) + (∑ τ ∈ c₂.support, ‖c₂ τ‖₊) * CD ^ 3 +
    (∑ τ ∈ c₃.support, ‖c₃ τ‖₊) * (CG * CD), fun A Φ hA hΦ hmem hG => ?_⟩
  set κ := controlParam A Φ with hκ
  set G := gaussTension Φ (curv A (e 0) (e 1)) with hGdef
  set U : List (Fin 2) → Plane → ℂ := fun J => iterCovD A e J Φ with hU
  set Y := jetNorm U n 2 with hY
  set Z := gradNorm n 2 G with hZ
  have hκ1 : 1 ≤ κ := le_self_add.trans (le_self_add.trans le_self_add)
  have hUc : ∀ J, ContDiff ℝ ∞ (U J) := fun J =>
    contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ hA.contDiffOn hΦ.contDiffOn e J)
  have hUm : ∀ J, AEStronglyMeasurable (U J) volume := fun J =>
    (hUc J).continuous.aestronglyMeasurable
  have hUcm : ∀ J, AEStronglyMeasurable (fun x => conj (U J x)) volume := fun J =>
    (Complex.continuous_conj.comp (hUc J).continuous).aestronglyMeasurable
  have hGm : ∀ J, AEStronglyMeasurable (fun x => ((iterD e J G x : ℝ) : ℂ)) volume := fun J =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hG.2 J).aestronglyMeasurable
  have h2 : heExp (1 / 2) = 2 := by
    rw [heExp_of_pos (by norm_num) (show (1 / 2 : ℝ)⁻¹ = 2 by norm_num), ENNReal.ofReal_ofNat]
  -- the linear terms
  have t1 : ∀ K ∈ c₁.support, eLpNorm (U K) 2 volume ≤ κ * Y := by
    intro K hK
    refine le_trans ?_ (le_mul_of_one_le_left zero_le hκ1)
    rw [hY, ← h₁ K hK]
    exact eLpNorm_le_jetNorm U K 2
  -- the cubic terms
  have t2 : ∀ τ ∈ c₂.support,
      eLpNorm (fun x => conj (U τ.1 x) * U τ.2.1 x * U τ.2.2 x) 2 volume ≤ CD ^ 3 * (κ * Y) := by
    rintro ⟨K, L, M⟩ hτ
    have hlen := h₂ _ hτ
    simp only at hlen ⊢
    have hsum : (K.length : ℝ) + L.length + M.length = n := by exact_mod_cast hlen
    have hθ : ∀ i : ℕ, i ≤ n → 0 ≤ (i : ℝ) / n ∧ 0 ≤ (1 - (i : ℝ) / n) / 2 := by
      intro i hi
      have : (i : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) hn0.le
      exact ⟨by positivity, by linarith⟩
    have hK := hθ K.length (by omega)
    have hL := hθ L.length (by omega)
    have hM := hθ M.length (by omega)
    have hc : eLpNorm (fun x => conj (U K x)) (heExp ((K.length : ℝ) / (2 * n))) volume =
        eLpNorm (U K) (heExp ((K.length : ℝ) / (2 * n))) volume :=
      eLpNorm_congr_norm_ae (hUcm K) (hUm K) (Eventually.of_forall fun x => RCLike.norm_conj _)
    have s1 := eLpNorm_mul_le_heExp (hUcm K) (hUm L) (b := (K.length : ℝ) / (2 * n))
      (c := (L.length : ℝ) / (2 * n)) (by positivity) (by positivity) rfl
    have s2 := eLpNorm_mul_le_heExp ((hUcm K).mul (hUm L)) (hUm M)
      (b := (K.length : ℝ) / (2 * n) + (L.length : ℝ) / (2 * n))
      (c := (M.length : ℝ) / (2 * n)) (d := 1 / 2) (by positivity) (by positivity) (by
        rw [← add_div, ← add_div, hsum]
        field_simp)
    rw [h2] at s2
    refine s2.trans ((mul_le_mul_left (s1.trans (by rw [hc])) _).trans ?_)
    refine (mul_le_mul' (mul_le_mul' (hD A Φ hA hΦ hmem K (by omega))
      (hD A Φ hA hΦ hmem L (by omega))) (hD A Φ hA hΦ hmem M (by omega))).trans_eq ?_
    have eκ : κ ^ ((1 - (K.length : ℝ) / n) / 2) * κ ^ ((1 - (L.length : ℝ) / n) / 2) *
        κ ^ ((1 - (M.length : ℝ) / n) / 2) = κ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hK.2 hL.2,
        ← ENNReal.rpow_add_of_nonneg _ _ (add_nonneg hK.2 hL.2) hM.2]
      conv_rhs => rw [← ENNReal.rpow_one κ]
      congr 1
      field_simp
      linarith
    have eY : Y ^ ((K.length : ℝ) / n) * Y ^ ((L.length : ℝ) / n) *
        Y ^ ((M.length : ℝ) / n) = Y := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hK.1 hL.1,
        ← ENNReal.rpow_add_of_nonneg _ _ (add_nonneg hK.1 hL.1) hM.1]
      conv_rhs => rw [← ENNReal.rpow_one Y]
      congr 1
      rw [← add_div, ← add_div, hsum, div_self hn0.ne']
    conv_rhs => rw [← eκ, ← eY]
    rw [eκ, eY]
    conv_lhs => rw [← hκ, ← hY]
    calc _ = (CD : ℝ≥0∞) ^ 3 * ((κ ^ ((1 - (K.length : ℝ) / n) / 2) *
            κ ^ ((1 - (L.length : ℝ) / n) / 2) * κ ^ ((1 - (M.length : ℝ) / n) / 2)) *
          (Y ^ ((K.length : ℝ) / n) * Y ^ ((L.length : ℝ) / n) * Y ^ ((M.length : ℝ) / n))) := by
          ring
      _ = _ := by rw [eκ, eY]
  -- the terms with the Gauss tension field
  have t3 : ∀ τ ∈ c₃.support,
      eLpNorm (fun x => ((iterD e τ.1 G x : ℝ) : ℂ) * U τ.2 x) 2 volume ≤
        CG * CD * (κ * (Y + Z)) := by
    rintro ⟨K, L⟩ hτ
    have hlen := h₃ _ hτ
    simp only at hlen ⊢
    have hsum : (K.length : ℝ) + L.length = n := by exact_mod_cast hlen
    set θ : ℝ := (K.length : ℝ) / n with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : K.length ≤ n)) hn0.le
    have hθL : (L.length : ℝ) / n = 1 - θ := by
      rw [hθ, eq_sub_iff_add_eq, ← add_div, add_comm, hsum, div_self hn0.ne']
    have hc : eLpNorm (fun x => ((iterD e K G x : ℝ) : ℂ)) (heExp ((K.length : ℝ) / (2 * n)))
        volume = eLpNorm (iterD e K G) (heExp ((K.length : ℝ) / (2 * n))) volume :=
      eLpNorm_congr_norm_ae (hGm K) (hG.2 K).aestronglyMeasurable
        (Eventually.of_forall fun x => Complex.norm_real _)
    have s1 := eLpNorm_mul_le_heExp (hGm K) (hUm L) (b := (K.length : ℝ) / (2 * n))
      (c := (L.length : ℝ) / (2 * n)) (d := 1 / 2) (by positivity) (by positivity) (by
        rw [← add_div, hsum]
        field_simp)
    rw [h2, hc] at s1
    refine s1.trans ((mul_le_mul' (hG' A Φ hG K (by omega))
      (hD A Φ hA hΦ hmem L (by omega))).trans ?_)
    change (CG : ℝ≥0∞) * κ ^ (1 - θ) * Z ^ θ *
      (CD * κ ^ ((1 - (L.length : ℝ) / n) / 2) * Y ^ ((L.length : ℝ) / n)) ≤ _
    rw [hθL, sub_sub_cancel]
    have eκ : κ ^ (1 - θ) * κ ^ (θ / 2) ≤ κ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]
      conv_rhs => rw [← ENNReal.rpow_one κ]
      exact ENNReal.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
    have eY : Z ^ θ * Y ^ (1 - θ) ≤ Y + Z := by
      refine (mul_le_mul' (ENNReal.rpow_le_rpow (le_add_self : Z ≤ Y + Z) hθ0)
        (ENNReal.rpow_le_rpow (le_self_add : Y ≤ Y + Z) (by linarith))).trans_eq ?_
      rw [← ENNReal.rpow_add_of_nonneg _ _ hθ0 (by linarith), add_sub_cancel, ENNReal.rpow_one]
    calc _ = (CG : ℝ≥0∞) * CD * ((κ ^ (1 - θ) * κ ^ (θ / 2)) * (Z ^ θ * Y ^ (1 - θ))) := by
          ring
      _ ≤ _ := mul_le_mul_right (mul_le_mul' eκ eY) _
  -- the sum
  have s1 := AffineBounds.norm_sum_le_finsupp c₁ U (B := κ * Y) t1
  have s2 := AffineBounds.norm_sum_le_finsupp c₂ (fun τ x => conj (U τ.1 x) * U τ.2.1 x * U τ.2.2 x)
    (B := CD ^ 3 * (κ * Y)) t2
  have s3 : eLpNorm (fun x => c₃.sum fun τ w => w * ((iterD e τ.1 G x : ℝ) : ℂ) * U τ.2 x)
      2 volume ≤ (∑ τ ∈ c₃.support, ‖c₃ τ‖ₑ) * (CG * CD * (κ * (Y + Z))) := by
    simpa only [mul_assoc] using AffineBounds.norm_sum_le_finsupp c₃
      (fun τ x => ((iterD e τ.1 G x : ℝ) : ℂ) * U τ.2 x) (B := CG * CD * (κ * (Y + Z))) t3
  change eLpNorm ((fun x => c₁.sum fun K w => w * U K x) +
    (fun x => c₂.sum fun τ w => w * (conj (U τ.1 x) * U τ.2.1 x * U τ.2.2 x)) +
    fun x => c₃.sum fun τ w => w * ((iterD e τ.1 G x : ℝ) : ℂ) * U τ.2 x) 2 volume ≤ _
  have hYZ : κ * Y ≤ κ * (Y + Z) := mul_le_mul_right le_self_add _
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add
    ((eLpNorm_add_le one_le_two).trans (add_le_add
      (s1.trans (mul_le_mul_right hYZ _))
      (s2.trans (mul_le_mul_right (mul_le_mul_right hYZ _) _)))) s3).trans_eq ?_)
  have e : ∀ z : ℂ, ‖z‖ₑ = (‖z‖₊ : ℝ≥0∞) := fun _ => rfl
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.ofNNReal_finsetSum, e]
  ring

end Magnetic
