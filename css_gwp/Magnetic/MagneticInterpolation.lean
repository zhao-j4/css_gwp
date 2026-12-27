module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.MagneticJet
import css_gwp.Magnetic.Analysis.MagneticJet.Tools
import css_gwp.Magnetic.Analysis.MagneticJet.BethuelSmets
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Magnetic interpolation inequalities at a fixed time

Paper, §2.3: the magnetic Bethuel–Smets and Agmon inequalities, the Gagliardo–Nirenberg
inequalities for iterated covariant derivatives, the `L^p` interpolation between
`𝐃^{(n)} Φ` and `𝐃^{(n+2)} Φ`, and the Sobolev inequality bounding `‖Φ‖_∞`.
No regularity of the connection beyond `A ∈ L²_loc` is used.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### `L²` interpolation -/

/-- Gagliardo–Nirenberg (1), with constant one, for the maximum over all words. -/
theorem magnetic_L2_interpolation_sup {n j : ℕ} (hj : j ≤ n) {A : Plane → Plane →L[ℝ] ℝ}
    {Φ : Plane → ℂ} {U : List (Fin 2) → Plane → ℂ} (hA : MemLpLoc A 2) (hΦ : MemHA A n Φ U) :
    (⨆ J : Fin j → Fin 2, eLpNorm (U (List.ofFn J)) 2 volume) ≤
      eLpNorm Φ 2 volume ^ (1 - (j : ℝ) / n) *
        (⨆ J : Fin n → Fin 2, eLpNorm (U (List.ofFn J)) 2 volume) ^ ((j : ℝ) / n) := by
  set M : ℕ → ℝ≥0∞ := fun i => ⨆ J : Fin i → Fin 2, eLpNorm (U (List.ofFn J)) 2 volume with hM
  have le_M : ∀ (L : List (Fin 2)) (i : ℕ), L.length = i → eLpNorm (U L) 2 volume ≤ M i := by
    intro L i h
    subst h
    have := le_iSup (fun J : Fin L.length → Fin 2 => eLpNorm (U (List.ofFn J)) 2 volume) L.get
    simpa only [List.ofFn_get] using this
  have M0 : M 0 = eLpNorm Φ 2 volume := by
    rw [hM]
    simp only [List.ofFn_zero, hΦ.1.nil, ciSup_const]
  have hmem : ∀ L : List (Fin 2), L.length ≤ n → MemLp (U L) 2 := fun L hL =>
    memLp_of_jetNorm two_ne_zero rfl (hΦ.2 _ hL)
  change M j ≤ _ ^ _ * M n ^ _
  rw [← M0]
  refine le_of_logConvex hj (fun i hi => ?_) (fun i hi => ?_)
  · refine lt_of_le_of_lt (iSup_le fun J => ?_) (hΦ.2 i hi)
    exact Finset.single_le_sum (f := fun J : Fin i → Fin 2 => eLpNorm (U (List.ofFn J)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ J)
  have hroot : M (i + 1) ≤ (M i * M (i + 2)) ^ (1 / 2 : ℝ) := by
    refine iSup_le fun J => ?_
    rw [List.ofFn_succ]
    set k := J 0
    set L := List.ofFn fun i => J (Fin.succ i) with hLdef
    have hL : L.length = i := by simp [hLdef]
    have h := eLpNorm_covD_sq_le hA (k := k) (W := U L) (DW := fun l => U (l :: L))
      (DDW := fun l => U (l :: k :: L))
      (fun l => hΦ.1.cons l L (by omega))
      (fun l => hΦ.1.cons l (k :: L) (by simp only [List.length_cons]; omega))
      (hmem L (by omega)) (fun l => hmem _ (by simp only [List.length_cons]; omega))
      (fun l => hmem _ (by simp only [List.length_cons]; omega))
    have h' : eLpNorm (U (k :: L)) 2 volume ^ 2 ≤ M i * M (i + 2) :=
      h.trans (mul_le_mul' (le_M L i hL) (le_M _ _ (by simp [hL])))
    have h'' := ENNReal.rpow_le_rpow h' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h''
  refine (pow_le_pow_left' hroot 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- Gagliardo–Nirenberg (1), with explicit constant `2^j`. -/
theorem magnetic_L2_interpolation {n j : ℕ} (hj : j ≤ n) {A : Plane → Plane →L[ℝ] ℝ}
    {Φ : Plane → ℂ} {U : List (Fin 2) → Plane → ℂ} (hA : MemLpLoc A 2) (hΦ : MemHA A n Φ U) :
    jetNorm U j 2 ≤ 2 ^ j * eLpNorm Φ 2 volume ^ (1 - (j : ℝ) / n) *
      jetNorm U n 2 ^ ((j : ℝ) / n) := by
  have h1 : jetNorm U j 2 ≤ 2 ^ j * ⨆ J : Fin j → Fin 2, eLpNorm (U (List.ofFn J)) 2 volume := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun J _ =>
      le_iSup (fun J : Fin j → Fin 2 => eLpNorm (U (List.ofFn J)) 2 volume) J).trans_eq ?_
    simp [nsmul_eq_mul]
  have h2 : (⨆ J : Fin n → Fin 2, eLpNorm (U (List.ofFn J)) 2 volume) ≤ jetNorm U n 2 :=
    iSup_le fun J => Finset.single_le_sum
      (f := fun J : Fin n → Fin 2 => eLpNorm (U (List.ofFn J)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ J)
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_right ((magnetic_L2_interpolation_sup hj hA hΦ).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow h2 ?_) _)) _)
  positivity

/-! ### Bethuel–Smets -/

/-- Magnetic Bethuel–Smets. -/
theorem magnetic_bethuel_smets : ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ), MemLpLoc A 2 → MemXA A 2 Φ U →
    jetNorm U 1 4 ≤ C * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) * jetNorm U 2 2 ^ (1 / 2 : ℝ) := by
  refine ⟨4, fun A Φ U hA ⟨hU, htop, hfin⟩ => ?_⟩
  have h1 := hfin 1 le_rfl one_le_two
  have h2 := hfin 2 one_le_two le_rfl
  have hΦt : MemLp Φ ⊤ := memLp_of_eLpNorm_lt_top' ENNReal.top_ne_zero htop
  have key : ∀ j : Fin 2, eLpNorm (U [j]) 4 volume ≤
      2 * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) * jetNorm U 2 2 ^ (1 / 2 : ℝ) := by
    intro j
    have hw : ∀ k, HasWeakCovD univ A (e k) (U [j]) (U [k, j]) := fun k =>
      hU.cons k [j] (by simp)
    have hw2 : MemLp (U [j]) 2 := memLp_of_jetNorm two_ne_zero rfl h1
    have hD : ∀ k, MemLp (U [k, j]) 2 := fun k => memLp_of_jetNorm two_ne_zero rfl h2
    have hΦw : HasWeakCovD univ A (e j) Φ (U [j]) := by
      simpa only [hU.nil] using hU.cons j [] (by simp)
    refine (eLpNorm_four_le hA hΦw (hw j) hΦt hw2 (memLp_four_of_covariant hw hw2 hD)
      (hD j)).trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
    exact eLpNorm_le_jetNorm U [j, j] 2
  refine (Finset.sum_le_card_nsmul Finset.univ _
    (2 * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) * jetNorm U 2 2 ^ (1 / 2 : ℝ)) fun J _ => ?_).trans_eq ?_
  · rw [List.ofFn_succ, List.ofFn_zero]
    exact key (J 0)
  · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one, nsmul_eq_mul,
      Nat.cast_ofNat, ENNReal.coe_ofNat]
    ring

/-! ### Gagliardo–Nirenberg -/

/-- Gagliardo–Nirenberg (2). -/
theorem magnetic_gagliardo_nirenberg {n j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) :
    ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ),
      MemLpLoc A 2 → IsCovJet A n Φ U → (∀ m, 1 ≤ m → m ≤ n → jetNorm U m 2 < ⊤) →
      jetNorm U j (ENNReal.ofReal (2 * n / j)) ≤
        C * jetNorm U 1 2 ^ (1 - (j : ℝ) / n) * jetNorm U n 2 ^ ((j : ℝ) / n) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hj1.trans hj
  rcases hj.eq_or_lt with rfl | hjn
  · refine ⟨1, fun A Φ U _ _ _ => ?_⟩
    rw [mul_div_cancel_right₀ _ hj0.ne', ENNReal.ofReal_ofNat, div_self hj0.ne']
    simp
  have hp : 2 ≤ 2 * (n : ℝ) / j := by
    rw [le_div_iff₀ hj0]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by norm_num)
  obtain ⟨C, hC⟩ := gn_covariant hp
  refine ⟨2 ^ j * (C * 2), fun A Φ U hA hU hfin => ?_⟩
  set X := jetNorm U 1 2 with hX
  set Y := jetNorm U n 2 with hY
  set θ : ℝ := (j : ℝ) / n with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  have hpθ : 2 / (2 * (n : ℝ) / j) = θ := by rw [hθ]; field_simp
  have hmem : ∀ L : List (Fin 2), 1 ≤ L.length → L.length ≤ n → MemLp (U L) 2 :=
    fun L h1 h2 => memLp_of_jetNorm two_ne_zero rfl (hfin _ h1 h2)
  have hn2 : 2 ≤ n := by omega
  have hn1r : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  set α : ℝ := ((j : ℝ) - 1) / ((n : ℝ) - 1) with hα
  set β : ℝ := (j : ℝ) / ((n : ℝ) - 1) with hβ
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjn1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hn1r.le
  have hα1 : 0 ≤ 1 - α := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) hn1r.le)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : 0 ≤ 1 - β := sub_nonneg.2 (div_le_one_of_le₀ hjn1 hn1r.le)
  -- the `L²` bounds through the jet of `𝐃_k Φ`
  have low : ∀ (k : Fin 2) (i : ℕ) (L : List (Fin 2)), L.length = i → i ≤ n - 1 →
      eLpNorm (U (L ++ [k])) 2 volume ≤
        X ^ (1 - (i : ℝ) / ((n : ℝ) - 1)) * Y ^ ((i : ℝ) / ((n : ℝ) - 1)) := by
    intro k i L hL hi
    have hV : MemHA A (n - 1) (U [k]) (fun J => U (J ++ [k])) := by
      refine ⟨⟨rfl, fun l J hJ => hU.cons l (J ++ [k]) ?_⟩, fun m hm => ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      refine ENNReal.sum_lt_top.2 fun J _ => (hmem _ ?_ ?_).eLpNorm_lt_top
      · simp
      · simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega
    have h := magnetic_L2_interpolation_sup hi hA hV
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at h
    subst hL
    have h1 := le_iSup (fun J : Fin L.length → Fin 2 =>
      eLpNorm (U (List.ofFn J ++ [k])) 2 volume) L.get
    simp only [List.ofFn_get] at h1
    refine h1.trans (h.trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ ?_)
      (ENNReal.rpow_le_rpow (iSup_le fun J => ?_) ?_)))
    · exact eLpNorm_le_jetNorm U [k] 2
    · exact sub_nonneg.2 (div_le_one_of_le₀ (by rw [← hcast]; exact_mod_cast hi) hn1r.le)
    · have h2 := eLpNorm_le_jetNorm U (List.ofFn J ++ [k]) 2
      have hlen : (List.ofFn J ++ [k]).length = n := by
        simp only [List.length_append, List.length_ofFn, List.length_singleton]; omega
      rwa [hlen] at h2
    · positivity
  have key : ∀ J : List (Fin 2), J.length = j →
      eLpNorm (U J) (ENNReal.ofReal (2 * n / j)) volume ≤ C * 2 * X ^ (1 - θ) * Y ^ θ := by
    intro J hJ
    have hW : ∀ k, HasWeakCovD univ A (e k) (U J) (U (k :: J)) := fun k =>
      hU.cons k J (by omega)
    have h := hC A (U J) (fun k => U (k :: J)) hW (hmem J (by omega) (by omega))
      (fun k => hmem _ (by simp) (by simp only [List.length_cons]; omega))
    rw [hpθ] at h
    have ha : eLpNorm (U J) 2 volume ≤ X ^ (1 - α) * Y ^ α := by
      obtain ⟨J', k, rfl⟩ : ∃ J' k, J = J' ++ [k] := by
        rcases List.eq_nil_or_concat J with h0 | ⟨J', k, h0⟩
        · simp only [h0, List.length_nil] at hJ; omega
        · exact ⟨J', k, by rw [h0, List.concat_eq_append]⟩
      have hlen : J'.length = j - 1 := by
        simp only [List.length_append, List.length_singleton] at hJ; omega
      have h' := low k (j - 1) J' hlen (by omega)
      rwa [Nat.cast_sub hj1, Nat.cast_one] at h'
    have hb : ∀ k : Fin 2, eLpNorm (U (k :: J)) 2 volume ≤ X ^ (1 - β) * Y ^ β := by
      intro k
      obtain ⟨J', l, hJ'⟩ : ∃ J' l, k :: J = J' ++ [l] := by
        rcases List.eq_nil_or_concat (k :: J) with h0 | ⟨J', l, h0⟩
        · simp at h0
        · exact ⟨J', l, by rw [h0, List.concat_eq_append]⟩
      have hlen : J'.length = j := by
        have := congrArg List.length hJ'
        simp only [List.length_cons, List.length_append, List.length_nil] at this
        omega
      rw [hJ']
      exact low l j J' hlen (by omega)
    have hsum : ∑ k : Fin 2, eLpNorm (U (k :: J)) 2 volume ≤ 2 * (X ^ (1 - β) * Y ^ β) := by
      rw [Fin.sum_univ_two, two_mul]
      exact add_le_add (hb 0) (hb 1)
    refine h.trans ((mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow ha hθ0) _)
      (ENNReal.rpow_le_rpow hsum hθ')).trans ?_)
    have h2 : (2 : ℝ≥0∞) ^ (1 - θ) ≤ 2 := by
      conv_rhs => rw [← ENNReal.rpow_one 2]
      exact ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have eX : (1 - α) * θ + (1 - β) * (1 - θ) = 1 - θ := by
      rw [hα, hβ, hθ]; field_simp; ring
    have eY : α * θ + β * (1 - θ) = θ := by
      rw [hα, hβ, hθ]; field_simp; ring
    have pX : X ^ (1 - θ) = X ^ ((1 - α) * θ) * X ^ ((1 - β) * (1 - θ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hα1 hθ0) (mul_nonneg hβ1 hθ'), eX]
    have pY : Y ^ θ = Y ^ (α * θ) * Y ^ (β * (1 - θ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hα0 hθ0) (mul_nonneg hβ0 hθ'), eY]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.mul_rpow_of_nonneg _ _ hθ',
      ENNReal.mul_rpow_of_nonneg _ _ hθ', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, pX, pY]
    refine le_trans (le_of_eq ?_) (mul_le_mul_left (mul_le_mul_left
      (mul_le_mul_right h2 (C : ℝ≥0∞)) _) _)
    ring
  refine (Finset.sum_le_card_nsmul Finset.univ _ (C * 2 * X ^ (1 - θ) * Y ^ θ)
    fun J _ => key _ (List.length_ofFn)).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  ring

/-! ### Agmon -/

/-- Magnetic Agmon. -/
theorem magnetic_agmon : ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ), MemLpLoc A 2 → MemHA A 2 Φ U →
    eLpNorm Φ ⊤ volume ≤ C * eLpNorm Φ 2 volume ^ (1 / 2 : ℝ) * jetNorm U 2 2 ^ (1 / 2 : ℝ) := by
  obtain ⟨Cs, hCs⟩ := sobolev_scalar_Linfty
  obtain ⟨Cb, hCb⟩ := magnetic_bethuel_smets
  refine ⟨Cs ^ 2 * Cb, fun A Φ U hA ⟨hU, hfin⟩ => ?_⟩
  have hmem : ∀ L : List (Fin 2), L.length ≤ 2 → MemLp (U L) 2 := fun L hL =>
    memLp_of_jetNorm two_ne_zero rfl (hfin _ hL)
  have hΦ2 : MemLp Φ 2 := by simpa only [hU.nil] using hmem [] (by simp)
  have hW : ∀ k, HasWeakCovD univ A (e k) Φ (U [k]) := fun k => by
    simpa only [hU.nil] using hU.cons k [] (by simp)
  have hΦ4 : MemLp Φ 4 := memLp_four_of_covariant hW hΦ2 fun k => hmem _ (by simp)
  have hD4 : ∀ k : Fin 2, MemLp (U [k]) 4 := fun k =>
    memLp_four_of_covariant (fun l => hU.cons l [k] (by simp)) (hmem _ (by simp))
      fun l => hmem _ (by simp)
  obtain ⟨g, hg, hle, hm⟩ := exists_weakDeriv_norm hW
  have hg4 : ∀ k, MemLp (g k) 4 := fun k =>
    (hD4 k).of_le (hm k) (Eventually.of_forall fun x => hle k x)
  have hsob := hCs (fun x => ‖Φ x‖) g hΦ4.norm hg hg4
  rw [eLpNorm_norm _ hΦ2.aestronglyMeasurable, eLpNorm_norm _ hΦ2.aestronglyMeasurable] at hsob
  have hsum : ∑ k, eLpNorm (g k) 4 volume ≤ ∑ k : Fin 2, eLpNorm (U [k]) 4 volume :=
    Finset.sum_le_sum fun k _ => eLpNorm_mono (hm k) (hle k)
  have hsumtop : ∑ k : Fin 2, eLpNorm (U [k]) 4 volume < ⊤ :=
    ENNReal.sum_lt_top.2 fun k _ => (hD4 k).eLpNorm_lt_top
  have htop : eLpNorm Φ ⊤ volume < ⊤ :=
    hsob.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hΦ4.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hsum.trans_lt hsumtop).ne))
  have hbs := hCb A Φ U hA ⟨hU, htop, fun m _ hm => hfin m hm⟩
  have hjet : ∑ k : Fin 2, eLpNorm (U [k]) 4 volume = jetNorm U 1 4 := by
    unfold jetNorm
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)).symm _ _ fun k => ?_
    simp [List.ofFn_succ]
  have h4 := eLpNorm_le_two_top hΦ2.aestronglyMeasurable (p := 4) (by norm_num)
  have e4 : 2 * ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  rw [e4, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h4
  have main := hsob.trans (mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow h4 (by norm_num)) _)
    (ENNReal.rpow_le_rpow ((hsum.trans_eq hjet).trans hbs) (by norm_num)))
  have hX : eLpNorm Φ 2 volume ≠ ⊤ := hΦ2.eLpNorm_ne_top
  have hY : jetNorm U 2 2 ≠ ⊤ := (hfin 2 le_rfl).ne
  set M := eLpNorm Φ ⊤ volume
  set X := eLpNorm Φ 2 volume
  set Y := jetNorm U 2 2
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hrhs : ((Cs ^ 2 * Cb : ℝ≥0) : ℝ≥0∞) * X ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg h2 hX)) (ENNReal.rpow_ne_top_of_nonneg h2 hY)
  rw [← ENNReal.toReal_le_toReal htop.ne hrhs]
  have hmain := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h2 (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h2 hX)
      (ENNReal.rpow_ne_top_of_nonneg h2 htop.ne))))
    (ENNReal.rpow_ne_top_of_nonneg h2 (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg h2 htop.ne)) (ENNReal.rpow_ne_top_of_nonneg h2 hY)))) main
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, ← Real.sqrt_eq_rpow,
    NNReal.coe_mul, NNReal.coe_pow] at hmain ⊢
  set m := M.toReal
  set x := X.toReal
  set y := Y.toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hsq := pow_le_pow_left₀ hm0 hmain 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hsq' : m * m ≤ ((Cs : ℝ) ^ 2 * Cb * √x * √y) * m := by
    refine (pow_two m).symm.trans_le (hsq.trans_eq ?_)
    have := Real.mul_self_sqrt hm0
    linear_combination ((Cs : ℝ) ^ 2 * Cb * √x * √y) * this
  rcases hm0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  exact le_of_mul_le_mul_right hsq' h0

/-! ### `L^p` interpolation -/

/-- `L^p`-interpolation between `𝐃^{(n)} Φ` and `𝐃^{(n+2)} Φ` in `L²`, `2 ≤ p ≤ ∞`: the fixed-time
form of the parabolic interpolation lemma. -/
theorem magnetic_Lp_interpolation : ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ) (n : ℕ) (p : ℝ≥0∞), MemLpLoc A 2 → IsCovJet A (n + 2) Φ U →
    2 ≤ p → (∀ m, n ≤ m → m ≤ n + 2 → jetNorm U m 2 < ⊤) →
    jetNorm U n p ≤ C * jetNorm U n 2 ^ (1 / 2 + (p⁻¹).toReal) *
      jetNorm U (n + 2) 2 ^ (1 / 2 - (p⁻¹).toReal) := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  refine ⟨max C 1, fun A Φ U n p hA hU hp hfin => ?_⟩
  set θ := (p⁻¹).toReal with hθ
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθ2 : θ ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (by norm_num) (ENNReal.inv_le_inv.2 hp)
    rwa [ENNReal.toReal_inv 2, ENNReal.toReal_ofNat, ← hθ, ← one_div] at h
  set a : (Fin n → Fin 2) → ℝ≥0∞ := fun J => eLpNorm (U (List.ofFn J)) 2 volume with ha
  set b : (Fin n → Fin 2) → ℝ≥0∞ := fun J => jetNorm (fun J' => U (J' ++ List.ofFn J)) 2 2 with hb
  have hsa : ∑ J, a J = jetNorm U n 2 := rfl
  have hsb : ∑ J, b J = jetNorm U (n + 2) 2 := by
    rw [hb, sum_jetNorm_append, add_comm]
  have key : ∀ J : Fin n → Fin 2, eLpNorm (U (List.ofFn J)) p volume ≤
      (max C 1 : ℝ≥0) * (a J ^ (1 / 2 + θ) * b J ^ (1 / 2 - θ)) := by
    intro J
    have hHA : MemHA A 2 (U (List.ofFn J)) (fun J' => U (J' ++ List.ofFn J)) := by
      refine ⟨⟨rfl, fun l J' hJ' => hU.cons l (J' ++ List.ofFn J) ?_⟩, fun m hm => ?_⟩
      · simp only [List.length_append, List.length_ofFn]; omega
      have h1 := Finset.single_le_sum (f := fun J : Fin n → Fin 2 =>
        jetNorm (fun J' => U (J' ++ List.ofFn J)) m 2) (fun _ _ => zero_le) (Finset.mem_univ J)
      rw [sum_jetNorm_append] at h1
      exact h1.trans_lt (hfin (m + n) (by omega) (by omega))
    have hmem : MemLp (U (List.ofFn J)) 2 :=
      memLp_of_jetNorm two_ne_zero List.length_ofFn (hfin n le_rfl (by omega))
    have hinf := hC A _ _ hA hHA
    have h := eLpNorm_le_two_top hmem.aestronglyMeasurable hp
    rw [← hθ] at h
    have h1 : 0 ≤ 1 - 2 * θ := by linarith
    have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    refine h.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow hinf h1) _).trans ?_)
    change a J ^ (2 * θ) * (C * a J ^ (1 / 2 : ℝ) * b J ^ (1 / 2 : ℝ)) ^ (1 - 2 * θ) ≤ _
    have hCle : (C : ℝ≥0∞) ^ (1 - 2 * θ) ≤ (max C 1 : ℝ≥0) := by
      refine (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 (le_max_left C 1)) h1).trans ?_
      conv_rhs => rw [← ENNReal.rpow_one (max C 1 : ℝ≥0)]
      exact ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_max_right C 1)
        (by linarith)
    have ea : a J ^ (1 / 2 + θ) = a J ^ (2 * θ) * a J ^ (1 / 2 * (1 - 2 * θ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (mul_nonneg h2 h1)]
      congr 1
      ring
    have eb : b J ^ (1 / 2 - θ) = b J ^ (1 / 2 * (1 - 2 * θ)) := by
      congr 1
      ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1, ENNReal.mul_rpow_of_nonneg _ _ h1,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ea, eb]
    refine le_trans (le_of_eq ?_) (mul_le_mul_left hCle _)
    ring
  have holder : ∑ J, a J ^ (1 / 2 + θ) * b J ^ (1 / 2 - θ) ≤
      (∑ J, a J) ^ (1 / 2 + θ) * (∑ J, b J) ^ (1 / 2 - θ) := by
    rcases hθ2.eq_or_lt with h | h
    · rw [h]
      norm_num
    have hα : 0 < 1 / 2 + θ := by linarith
    have hβ : 0 < 1 / 2 - θ := by linarith
    have hpq : (1 / (1 / 2 + θ)).HolderConjugate (1 / (1 / 2 - θ)) := by
      refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hα]; linarith
      · simp only [one_div, inv_inv]; ring
    have h1 := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun J => a J ^ (1 / 2 + θ))
      (fun J => b J ^ (1 / 2 - θ)) hpq
    have c : ∀ (x : ℝ≥0∞) (t : ℝ), 0 < t → (x ^ t) ^ (1 / t) = x := fun x t ht => by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one]
    simp only [c _ _ hα, c _ _ hβ, one_div_one_div] at h1
    exact h1
  rw [mul_assoc, ← hsa, ← hsb]
  refine le_trans ?_ (mul_le_mul_right holder _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun J _ => key J

/-! ### Sobolev -/

/-- Under the hypotheses of the Sobolev inequality, `Φ` is bounded. -/
private lemma eLpNorm_top_lt_top {A : Plane → Plane →L[ℝ] ℝ} {Φ : Plane → ℂ}
    {U : List (Fin 2) → Plane → ℂ} (hU : IsCovJet A 2 Φ U) (h1 : jetNorm U 1 2 < ⊤)
    (h2 : jetNorm U 2 2 < ⊤) (hw : MemLp (fun x => 1 - ‖Φ x‖ ^ 2) 2) :
    eLpNorm Φ ⊤ volume < ⊤ := by
  have hW : ∀ k, HasWeakCovD univ A (e k) Φ (U [k]) := fun k => by
    simpa only [hU.nil] using hU.cons k [] (by simp)
  have hD2 : ∀ k : Fin 2, MemLp (U [k]) 2 := fun k => memLp_of_jetNorm two_ne_zero rfl h1
  have hD4 : ∀ k : Fin 2, MemLp (U [k]) 4 := fun k =>
    memLp_four_of_covariant (fun l => hU.cons l [k] (by simp)) (hD2 k)
      fun l => memLp_of_jetNorm two_ne_zero rfl h2
  obtain ⟨g, hg, hle, hm⟩ := exists_weakDeriv_norm hW
  obtain ⟨ρ, K, hK0, hρ, hρ', hρb, hρ3⟩ := exists_truncation
  set v : Plane → ℝ := fun x => ρ ‖Φ x‖ with hv
  set v' : Fin 2 → Plane → ℝ := fun k x => fderiv ℝ ρ ‖Φ x‖ (g k x) with hv'
  have hvd : ∀ k, HasWeakDeriv univ (e k) v (v' k) := fun k =>
    (hg k).comp_smooth isOpen_univ hρ hρ'
  have hΦm : AEStronglyMeasurable Φ volume := by
    have h := (hW 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at h
  have hvm : AEStronglyMeasurable v volume :=
    hρ.continuous.comp_aestronglyMeasurable hΦm.norm
  have hv'm : ∀ k, AEStronglyMeasurable (v' k) volume := fun k => by
    have h := (hvd k).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at h
  have hv'le : ∀ k x, ‖v' k x‖ ≤ K * ‖U [k] x‖ := fun k x =>
    ((fderiv ℝ ρ ‖Φ x‖).le_opNorm _).trans (mul_le_mul (hρ' _) (hle k x) (norm_nonneg _) hK0)
  have hv2 : MemLp v 2 :=
    hw.of_le hvm (Eventually.of_forall fun x => hρb _ (norm_nonneg _))
  have hv'2 : ∀ k, MemLp (v' k) 2 := fun k =>
    (hD2 k).of_le_mul (hv'm k) (Eventually.of_forall (hv'le k))
  have hv'4 : ∀ k, MemLp (v' k) 4 := fun k =>
    (hD4 k).of_le_mul (hv'm k) (Eventually.of_forall (hv'le k))
  have hv4 : MemLp v 4 := by
    obtain ⟨C, hC⟩ := gn_scalar (p := 4) (by norm_num)
    have h := hC v v' hv2 hvd hv'2
    rw [show ENNReal.ofReal 4 = 4 by norm_num] at h
    refine memLp_of_eLpNorm_lt_top' (by norm_num) (h.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hv2.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)))
    exact (ENNReal.sum_lt_top.2 fun k _ => (hv'2 k).eLpNorm_lt_top).ne
  have hvtop : eLpNorm v ⊤ volume < ⊤ := by
    obtain ⟨C, hC⟩ := sobolev_scalar_Linfty
    refine (hC v v' hv4 hvd hv'4).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.coe_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hv4.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_))
    exact (ENNReal.sum_lt_top.2 fun k _ => (hv'4 k).eLpNorm_lt_top).ne
  rw [eLpNorm_exponent_top hΦm]
  refine eLpNormEssSup_lt_top_of_ae_bound (C := 3 + (eLpNorm v ⊤ volume).toReal) ?_
  have hb : ∀ᵐ x, ‖v x‖ ≤ (eLpNorm v ⊤ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top hvm] at hx
    have := ENNReal.toReal_mono hvtop.ne hx
    rwa [toReal_eNorm] at this
  filter_upwards [hb] with x hx
  rcases le_or_gt ‖Φ x‖ 3 with h | h
  · exact h.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have e : v x = ‖Φ x‖ := hρ3 _ h.le
  rw [e, norm_norm] at hx
  exact hx.trans (le_add_of_nonneg_left (by norm_num))

/-- Sobolev-type inequality. Boundedness of `Φ` is a conclusion, not a hypothesis. -/
theorem magnetic_sobolev_Linfty : ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ), MemLpLoc A 2 → IsCovJet A 2 Φ U →
    jetNorm U 1 2 < ⊤ → jetNorm U 2 2 < ⊤ → MemLp (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume →
    eLpNorm Φ ⊤ volume ≤ C * (1 + eLpNorm (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume ^ (1 / 3 : ℝ) *
      jetNorm U 2 2 ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cs, hCs⟩ := sobolev_scalar_Linfty
  obtain ⟨Cb, hCb⟩ := magnetic_bethuel_smets
  set D : ℝ≥0 := 4 * (Cs + 1) ^ 2 * (Cb + 1) with hD
  refine ⟨D + 1, fun A Φ U hA hU h1 h2 hw => ?_⟩
  have htop : eLpNorm Φ ⊤ volume < ⊤ := eLpNorm_top_lt_top hU h1 h2 hw
  have hW : ∀ k, HasWeakCovD univ A (e k) Φ (U [k]) := fun k => by
    simpa only [hU.nil] using hU.cons k [] (by simp)
  have hD2 : ∀ k : Fin 2, MemLp (U [k]) 2 := fun k => memLp_of_jetNorm two_ne_zero rfl h1
  have hD4 : ∀ k : Fin 2, MemLp (U [k]) 4 := fun k =>
    memLp_four_of_covariant (fun l => hU.cons l [k] (by simp)) (hD2 k)
      fun l => memLp_of_jetNorm two_ne_zero rfl h2
  have hΦt : MemLp Φ ⊤ := memLp_of_eLpNorm_lt_top' ENNReal.top_ne_zero htop
  have hΦm := hΦt.aestronglyMeasurable
  have hbs := hCb A Φ U hA ⟨hU, htop, fun m hm1 hm2 => by
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    exacts [h1, h2]⟩
  set M : ℝ := (eLpNorm Φ ⊤ volume).toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMb : ∀ᵐ x, ‖Φ x‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := Φ) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top hΦm] at hx
    have := ENNReal.toReal_mono htop.ne hx
    rwa [toReal_eNorm] at this
  -- the weak derivatives of `w = 1 - |Φ|²`
  set w : Plane → ℝ := fun x => 1 - ‖Φ x‖ ^ 2 with hwdef
  set w' : Fin 2 → Plane → ℝ := fun k x => -(2 * (conj (Φ x) * U [k] x).re) with hw'
  have hΦ4 : MemLpLoc Φ 4 := fun K hK => by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (hΦt.restrict K).mono_exponent le_top
  have hwd : ∀ k, HasWeakDeriv univ (e k) w (w' k) := by
    intro k
    have hp := covariant_product_rule (memLpLoc_apply hA (e k)) (hW k) (hW k) hΦ4 hΦ4
      (memLpLoc_of_memLp (hD2 k)) (memLpLoc_of_memLp (hD2 k))
    have hre := hp.clm_comp Complex.reCLM
    have hone := hasWeakDeriv_of_contDiffOn isOpen_univ
      (contDiffOn_const (c := (1 : ℝ)) : ContDiffOn ℝ 1 (fun _ : Plane => (1 : ℝ)) univ) (e k)
    have h := hone.sub hre
    refine h.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simp only [hwdef, Complex.reCLM_apply, RCLike.conj_mul]
      norm_cast
    · simp only [hw', Complex.reCLM_apply, fderiv_const_apply, zero_apply,
        zero_sub, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have hw'm : ∀ k, AEStronglyMeasurable (w' k) volume := fun k => by
    have h := (hwd k).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at h
  have hw'le : ∀ k, ∀ᵐ x, ‖w' k x‖ ≤ 2 * M * ‖U [k] x‖ := by
    intro k
    filter_upwards [hMb] with x hx
    rw [hw']
    simp only [norm_neg, norm_mul, Real.norm_two]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hw'4 : ∀ k, MemLp (w' k) 4 := fun k => (hD4 k).of_le_mul (hw'm k) (hw'le k)
  have hwm : AEStronglyMeasurable w volume := hw.aestronglyMeasurable
  have hwtop : eLpNorm w ⊤ volume < ⊤ := by
    rw [eLpNorm_exponent_top hwm]
    refine eLpNormEssSup_lt_top_of_ae_bound (C := 1 + M ^ 2) ?_
    filter_upwards [hMb] with x hx
    rw [hwdef]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, norm_norm]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) 1
  set N : ℝ := (eLpNorm w ⊤ volume).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have eN : eLpNorm w ⊤ volume = ENNReal.ofReal N := (ENNReal.ofReal_toReal hwtop.ne).symm
  have eM : eLpNorm Φ ⊤ volume = ENNReal.ofReal M := (ENNReal.ofReal_toReal htop.ne).symm
  -- `‖w‖₄ ≤ ‖w‖₂^{1/2} ‖w‖_∞^{1/2}`
  have h4 : eLpNorm w 4 volume ≤
      eLpNorm w 2 volume ^ (1 / 2 : ℝ) * eLpNorm w ⊤ volume ^ (1 / 2 : ℝ) := by
    have hm : AEStronglyMeasurable (fun x => (w x : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hwm
    have h := eLpNorm_le_two_top hm (p := 4) (by norm_num)
    have e4 : 2 * ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    rw [e4, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    have en : ∀ p, eLpNorm (fun x => (w x : ℂ)) p volume = eLpNorm w p volume := fun p =>
      eLpNorm_congr_norm_ae hm hwm (Eventually.of_forall fun x => by
        simp only [Complex.norm_real])
    simpa only [en] using h
  have hw4 : MemLp w 4 := memLp_of_eLpNorm_lt_top' (by norm_num) (h4.trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw.eLpNorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hwtop.ne)))
  have hsob := hCs w w' hw4 hwd hw'4
  set E : ℝ := (eLpNorm w 2 volume).toReal with hEdef
  set Y : ℝ := (jetNorm U 2 2).toReal with hYdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hY0 : 0 ≤ Y := ENNReal.toReal_nonneg
  have eE : eLpNorm w 2 volume = ENNReal.ofReal E := (ENNReal.ofReal_toReal hw.eLpNorm_ne_top).symm
  have eY : jetNorm U 2 2 = ENNReal.ofReal Y := (ENNReal.ofReal_toReal h2.ne).symm
  have hroot : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ^ (1 / 2 : ℝ) = ENNReal.ofReal (√t) :=
    fun t ht => by
      rw [ENNReal.ofReal_rpow_of_nonneg ht (by norm_num), ← Real.sqrt_eq_rpow]
  have h4' : eLpNorm w 4 volume ≤ ENNReal.ofReal (√E * √N) := by
    rw [eE, eN, hroot E hE0, hroot N hN0, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h4
    exact h4
  have hsum : ∑ k, eLpNorm (w' k) 4 volume ≤
      ENNReal.ofReal (2 * M * (Cb * √M * √Y)) := by
    have hk : ∀ k, eLpNorm (w' k) 4 volume ≤
        ENNReal.ofReal (2 * M) * eLpNorm (U [k]) 4 volume := fun k =>
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hw'm k) (hw'le k) 4
    have hjet : ∑ k : Fin 2, eLpNorm (U [k]) 4 volume = jetNorm U 1 4 := by
      unfold jetNorm
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)).symm _ _ fun k => ?_
      simp [List.ofFn_succ]
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [← Finset.mul_sum, hjet, ENNReal.ofReal_mul (p := 2 * M) (by positivity)]
    refine mul_le_mul_right (hbs.trans_eq ?_) _
    rw [eM, eY, hroot M hM0, hroot Y hY0, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul Cb.coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg Cb.coe_nonneg (Real.sqrt_nonneg _))]
  have hN : N ≤ Cs * √(√E * √N) * √(2 * M * (Cb * √M * √Y)) := by
    have h := hsob.trans (mul_le_mul' (mul_le_mul_right
      (ENNReal.rpow_le_rpow h4' (by norm_num)) _) (ENNReal.rpow_le_rpow hsum (by norm_num)))
    rw [eN, hroot _ (by positivity), hroot _ (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul Cs.coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg Cs.coe_nonneg (Real.sqrt_nonneg _))] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg Cs.coe_nonneg
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).1 h
  -- solve for `N`, then for `M`
  set B : ℝ := (E * Y) ^ (1 / 3 : ℝ) with hBdef
  have hB0 : 0 ≤ B := Real.rpow_nonneg (mul_nonneg hE0 hY0) _
  have hB3 : B ^ 3 = E * Y := by
    rw [hBdef, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hE0 hY0)]
    norm_num
  have hNB : N ≤ D * B * M := by
    have hsq := pow_le_pow_left₀ hN0 hN 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hsq2 := pow_le_pow_left₀ (sq_nonneg N) hsq 2
    have hfour : N * N ^ 3 ≤ N * (64 * (Cs : ℝ) ^ 4 * (Cb : ℝ) ^ 2 * (E * Y) * M ^ 3) / 16 := by
      have e1 := Real.sq_sqrt hE0
      have e2 := Real.sq_sqrt hN0
      have e3 := Real.sq_sqrt hM0
      have e4 := Real.sq_sqrt hY0
      have key : ((Cs : ℝ) ^ 2 * (√E * √N) * (2 * M * (Cb * √M * √Y))) ^ 2 =
          4 * (Cs : ℝ) ^ 4 * (Cb : ℝ) ^ 2 * M ^ 2 * (√E ^ 2 * √N ^ 2 * √M ^ 2 * √Y ^ 2) := by
        ring
      rw [key, e1, e2, e3, e4] at hsq2
      exact (show N * N ^ 3 = (N ^ 2) ^ 2 by ring).trans_le (hsq2.trans_eq (by ring))
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    have hcube : N ^ 3 ≤ (D * B * M) ^ 3 := by
      have h3 : N ^ 3 ≤ 4 * (Cs : ℝ) ^ 4 * (Cb : ℝ) ^ 2 * (E * Y) * M ^ 3 := by
        refine le_of_mul_le_mul_left (hfour.trans_eq ?_) h0
        ring
      refine h3.trans ?_
      rw [mul_pow, mul_pow, hB3]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hE0 hY0))
        (pow_nonneg hM0 3)
      have hc : (Cs : ℝ) ^ 4 ≤ ((Cs : ℝ) + 1) ^ 6 :=
        (pow_le_pow_left₀ Cs.coe_nonneg (le_add_of_nonneg_right zero_le_one) 4).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_left Cs.coe_nonneg) (by norm_num))
      have hb : (Cb : ℝ) ^ 2 ≤ ((Cb : ℝ) + 1) ^ 3 :=
        (pow_le_pow_left₀ Cb.coe_nonneg (le_add_of_nonneg_right zero_le_one) 2).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_left Cb.coe_nonneg) (by norm_num))
      have eD : (D : ℝ) ^ 3 = 64 * ((Cs : ℝ) + 1) ^ 6 * ((Cb : ℝ) + 1) ^ 3 := by
        rw [hD]; push_cast; ring
      rw [eD]
      exact mul_le_mul (mul_le_mul (by norm_num) hc (by positivity) (by norm_num)) hb
        (by positivity) (by positivity)
    exact (pow_le_pow_iff_left₀ hN0 (mul_nonneg (mul_nonneg D.coe_nonneg hB0) hM0)
      (by norm_num)).1 hcube
  have hM2 : M ^ 2 ≤ 1 + N := by
    have hwb : ∀ᵐ x, ‖w x‖ ≤ N := by
      filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume)] with x hx
      rw [← eLpNorm_exponent_top hwm] at hx
      have := ENNReal.toReal_mono hwtop.ne hx
      rwa [toReal_eNorm] at this
    have hΦs : eLpNorm Φ ⊤ volume ≤ ENNReal.ofReal (√(1 + N)) := by
      rw [eLpNorm_exponent_top hΦm]
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [hwb] with x hx
      refine Real.le_sqrt_of_sq_le ?_
      have h := (abs_le.1 (show |1 - ‖Φ x‖ ^ 2| ≤ N from hx)).1
      linarith only [h]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΦs
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
    exact (Real.le_sqrt hM0 (by positivity)).1 h
  have hMfinal : M ≤ 1 + D * B := by
    have h := hM2.trans (add_le_add_right hNB 1)
    have hDB : 0 ≤ (D : ℝ) * B := mul_nonneg D.coe_nonneg hB0
    by_contra hc
    rw [not_le] at hc
    have h1M : 1 < M := by linarith only [hc, hDB]
    have h5 := mul_lt_mul_of_pos_right hc (zero_lt_one.trans h1M)
    nlinarith only [h, h5, h1M]
  have hfinal : M ≤ ((D + 1 : ℝ≥0) : ℝ) * (1 + B) := by
    push_cast
    exact hMfinal.trans (by nlinarith only [D.coe_nonneg, hB0])
  have eB : eLpNorm w 2 volume ^ (1 / 3 : ℝ) * jetNorm U 2 2 ^ (1 / 3 : ℝ) = ENNReal.ofReal B := by
    rw [eE, eY, ENNReal.ofReal_rpow_of_nonneg hE0 (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hY0 (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hE0 _), hBdef, Real.mul_rpow hE0 hY0]
  rw [eB, eM, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hB0,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hfinal

end Magnetic
