module

public import css_gwp.Energy.Nonlinear.Terms
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The terms of the right side of the covariant Schrödinger equation

From bounds on the factors on one time and heat-time slice (collected in `NonlinFactors`) we
bound each term which occurs in the proof of Proposition 9.3: the electric and magnetic
commutator terms, the cubic term, and the linear terms.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The bounds on the factors on a slice, for derivatives of total order at most `N`. Here `u` is
the scalar field, `v` the Schrödinger tension field, `F` the magnetic field, `E` the electric field,
`m = ‖u‖_∞`, `D = ‖𝐃φ̄‖₂`, `Q` is the control parameter, `c` the value of the envelope and
`σ = S⁻¹`. -/
structure NonlinFactors (K : ℝ≥0) (N : ℕ) (s : ℝ) (a : Plane → Plane →L[ℝ] ℝ) (u v : Plane → ℂ)
    (F : Plane → ℝ) (E : Fin 2 → Plane → ℝ) (m D Q c σ : ℝ≥0∞) : Prop where
  s_pos : 0 < s
  smooth_a : ContDiff ℝ ∞ a
  smooth_u : ContDiff ℝ ∞ u
  smooth_F : ContDiff ℝ ∞ F
  smooth_E : ∀ j, ContDiff ℝ ∞ (E j)
  one_le : 1 ≤ Q
  m_sq : m * m ≤ Q
  m_A : m * (1 + m + D) ≤ 16 * Q
  D_A : (1 + m + D) * D ≤ 16 * Q
  m_D : m * D ≤ 16 * Q
  DD : D * D ≤ 16 * Q
  u_top : eLpNorm u ⊤ volume ≤ m
  u_env : ∀ w : List (Fin 2), 2 ≤ w.length → w.length ≤ N →
    parWeight s (((w.length : ℝ) - 1) / 2) * eLpNorm (iterCovD a e w u) 2 volume ≤ K * c
  u_two : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ N →
    parWeight s (((w.length : ℝ) - 1) / 2) * eLpNorm (iterCovD a e w u) 2 volume ≤ K * D
  u_fin : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ N →
    eLpNorm (iterCovD a e w u) 2 volume ≠ ⊤
  u_sup : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ N →
    parWeight s ((w.length : ℝ) / 2) * eLpNorm (iterCovD a e w u) ⊤ volume ≤ K * D
  F_top : eLpNorm (fun x => (F x : ℂ)) ⊤ volume ≤ K * Q
  F_two : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ N →
    parWeight s (((w.length : ℝ) - 1) / 2) *
        eLpNorm (iterCovD 0 e w (fun x => (F x : ℂ))) 2 volume ≤
      K * (m * D + σ)
  F_env : ∀ w : List (Fin 2), 2 ≤ w.length → w.length ≤ N →
    parWeight s (((w.length : ℝ) - 1) / 2) *
        eLpNorm (iterCovD 0 e w (fun x => (F x : ℂ))) 2 volume ≤ K * (1 + m + D) * c
  F_fin : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ N →
    eLpNorm (iterCovD 0 e w (fun x => (F x : ℂ))) 2 volume ≠ ⊤
  Z_Q : m * D + σ ≤ 16 * Q
  E_two : ∀ (j : Fin 2) (w : List (Fin 2)), w.length ≤ N →
    parWeight s ((w.length : ℝ) / 2) *
        eLpNorm (iterCovD 0 e w (fun x => (E j x : ℂ))) 2 volume ≤
      K * (m * D + σ)
  E_env : ∀ (j : Fin 2) (w : List (Fin 2)), 1 ≤ w.length → w.length ≤ N →
    parWeight s ((w.length : ℝ) / 2) *
        eLpNorm (iterCovD 0 e w (fun x => (E j x : ℂ))) 2 volume ≤ K * (1 + m + D) * c
  E_fin : ∀ (j : Fin 2) (w : List (Fin 2)), w.length ≤ N →
    eLpNorm (iterCovD 0 e w (fun x => (E j x : ℂ))) 2 volume ≠ ⊤
  v_two : ∀ w : List (Fin 2), w.length = N →
    parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (iterCovD a e w v) 2 volume ≤
      K * (m * D + σ) * c

/-- The bilinear estimate for two derivatives of the scalar field. -/
private theorem scalar_pair (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (N : ℕ) (s : ℝ)
    (a : Plane → Plane →L[ℝ] ℝ) (u v : Plane → ℂ) (F : Plane → ℝ) (E : Fin 2 → Plane → ℝ)
    (m D Q c σ : ℝ≥0∞), NonlinFactors K N s a u v F E m D Q c σ → ∀ p q : List (Fin 2),
    1 ≤ p.length → 1 ≤ q.length → p.length + q.length ≤ N →
    parWeight s (((p.length + q.length : ℝ) - 1) / 2) *
        eLpNorm (fun x => iterCovD a e p u x * iterCovD a e q u x) 2 volume ≤
      C * (D * c) := by
  obtain ⟨Cb, hb⟩ := weighted_bilinear_le
  refine ⟨4 * Cb * K * K, fun N s a u v F E m D Q c σ H p q hp hq hpq => ?_⟩
  have next : ∀ r : List (Fin 2), 1 ≤ r.length → r.length + 1 ≤ N → ∀ j,
      parWeight s (((r.length : ℝ) - 1) / 2 + 1 / 2) * eLpNorm (iterCovD a e (j :: r) u) 2 volume ≤
        K * c := by
    intro r hr hrN j
    have h1 := H.u_env (j :: r) (by simp; omega) (by simp; omega)
    have e1 : ((((j :: r).length : ℝ)) - 1) / 2 = ((r.length : ℝ) - 1) / 2 + 1 / 2 := by
      rw [List.length_cons]; push_cast; ring
    rwa [e1] at h1
  have h := hb s (((p.length : ℝ) - 1) / 2) (((q.length : ℝ) - 1) / 2)
    (((p.length + q.length : ℝ) - 1) / 2) a a u u p q (K * D) (K * c) (K * D) (K * c) H.s_pos
    (by ring) H.smooth_a H.smooth_a H.smooth_u H.smooth_u (H.u_fin p hp (by omega))
    (H.u_fin q hq (by omega)) (H.u_two p hp (by omega)) (next p hp (by omega))
    (H.u_two q hq (by omega)) (next q hq (by omega))
  refine h.trans_eq ?_
  push_cast
  ring

/-- One constant for all terms. -/
theorem exists_nonlin_term_bounds (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (N : ℕ) (s : ℝ)
    (a : Plane → Plane →L[ℝ] ℝ) (u v : Plane → ℂ) (F : Plane → ℝ) (E : Fin 2 → Plane → ℝ)
    (m D Q c σ : ℝ≥0∞), NonlinFactors K N s a u v F E m D Q c σ → 2 ≤ N →
    (∀ (j : Fin 2) (p q : List (Fin 2)), p.length + q.length + 1 = N →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
        iterCovD 0 e p (fun y => (E j y : ℂ)) x * iterCovD a e q u x) 2 volume ≤ C * (Q * c)) ∧
    (∀ (p q : List (Fin 2)), p.length + q.length = N →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
        iterCovD 0 e p (fun y => (F y : ℂ)) x * iterCovD a e q u x) 2 volume ≤ C * (Q * c)) ∧
    (∀ (p q r : List (Fin 2)), p.length + q.length + r.length = N →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x =>
        conj (iterCovD a e p u x) * iterCovD a e q u x * iterCovD a e r u x) 2 volume ≤
          C * (Q * c)) ∧
    (∀ w : List (Fin 2), w.length = N →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (iterCovD a e w u) 2 volume ≤ C * (Q * c)) ∧
    (∀ w : List (Fin 2), w.length = N →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (iterCovD a e w v) 2 volume ≤ C * (Q * c)) := by
  obtain ⟨Cb, hb⟩ := weighted_bilinear_le
  obtain ⟨Cp, hpair⟩ := scalar_pair K
  set C : ℝ≥0 := 200 * (Cb + Cp + K + 1) * (K + 1) * (K + 1) with hC
  refine ⟨C, fun N s a u v F E m D Q c σ H hN => ?_⟩
  have hs := H.s_pos
  have h0a : ContDiff ℝ ∞ (0 : Plane → Plane →L[ℝ] ℝ) := contDiff_const
  have hFc : ContDiff ℝ ∞ (fun x => (F x : ℂ)) :=
    ContDiff.comp (Complex.ofRealCLM.contDiff (n := ∞)) H.smooth_F
  have hEc : ∀ j, ContDiff ℝ ∞ (fun x => (E j x : ℂ)) := fun j =>
    ContDiff.comp (Complex.ofRealCLM.contDiff (n := ∞)) (H.smooth_E j)
  have cu : ∀ w, Continuous (iterCovD a e w u) := fun w =>
    (contDiff_iterCovD_plane H.smooth_a H.smooth_u w).continuous
  -- the arithmetic of the constants
  have fin : ∀ (k : ℝ≥0) (x : ℝ≥0∞), k ≤ C → x ≤ (k : ℝ≥0∞) * (Q * c) → x ≤ C * (Q * c) :=
    fun k x hk hx => hx.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hk) _)
  have le1 : ∀ k x y z : ℝ≥0, k ≤ 200 → x ≤ Cb + Cp + K + 1 → y ≤ K + 1 → z ≤ K + 1 →
      k * x * y * z ≤ C := fun k x y z hk hx hy hz => by
    rw [hC]; gcongr
  have hK1 : K ≤ K + 1 := le_self_add
  have hone : (1 : ℝ≥0) ≤ K + 1 := le_add_self
  have hone' : (1 : ℝ≥0) ≤ Cb + Cp + K + 1 := le_add_self
  have hKX : K ≤ Cb + Cp + K + 1 := le_add_self.trans le_self_add
  have hCbX : Cb ≤ Cb + Cp + K + 1 := le_self_add.trans (le_self_add.trans le_self_add)
  have hCpX : Cp ≤ Cb + Cp + K + 1 := le_add_self.trans (le_self_add.trans le_self_add)
  have cK1 : (K : ℝ≥0) ≤ C := by
    simpa using le1 1 K 1 1 (by norm_num) hKX hone hone
  have cK : 16 * K ≤ C := by
    simpa using le1 16 K 1 1 (by norm_num) hKX hone hone
  have cKK : K * K ≤ C := by
    simpa using le1 1 K K 1 (by norm_num) hKX hK1 hone
  have cKm : 128 * Cb * K * K ≤ C := le1 128 Cb K K (by norm_num) hCbX hK1 hK1
  have cCp : 16 * Cp ≤ C := by
    simpa using le1 16 Cp 1 1 (by norm_num) hCpX hone hone
  have cCpK : 16 * Cp * K ≤ C := by
    simpa using le1 16 Cp K 1 (by norm_num) hCpX hK1 hone
  have mQ : ∀ x : ℝ≥0∞, x ≤ (K : ℝ≥0∞) * c * (16 * Q) → x ≤ C * (Q * c) := by
    intro x hx
    refine fin (16 * K) _ cK (hx.trans_eq ?_)
    push_cast
    ring
  -- the bilinear term with one factor from the fields
  have mixed : ∀ (G : Plane → ℂ) (p q : List (Fin 2)) (α : ℝ), ContDiff ℝ ∞ G →
      α + ((q.length : ℝ) - 1) / 2 + 1 / 2 = ((N : ℝ) - 1) / 2 →
      1 ≤ q.length → q.length + 1 ≤ N →
      eLpNorm (iterCovD 0 e p G) 2 volume ≠ ⊤ →
      parWeight s α * eLpNorm (iterCovD 0 e p G) 2 volume ≤
        K * (m * D + σ) →
      (∀ j, parWeight s (α + 1 / 2) * eLpNorm (iterCovD 0 e (j :: p) G) 2 volume ≤
        K * (1 + m + D) * c) →
      parWeight s (((N : ℝ) - 1) / 2) *
        eLpNorm (fun x => iterCovD 0 e p G x * iterCovD a e q u x) 2 volume ≤ C * (Q * c) := by
    intro G p q α hG hα hq hqN hfin hX0 hX1
    have h := hb s α (((q.length : ℝ) - 1) / 2) (((N : ℝ) - 1) / 2) 0 a G u p q
      (K * (m * D + σ)) (K * (1 + m + D) * c) (K * D) (K * c) hs hα h0a
      H.smooth_a hG H.smooth_u hfin (H.u_fin q hq (by omega)) hX0 hX1 (H.u_two q hq (by omega))
      (fun j => by
        have h1 := H.u_env (j :: q) (by simp; omega) (by simp; omega)
        have e1 : ((((j :: q).length : ℝ)) - 1) / 2 = ((q.length : ℝ) - 1) / 2 + 1 / 2 := by
          rw [List.length_cons]; push_cast; ring
        rwa [e1] at h1)
    refine fin (128 * Cb * K * K) _ cKm (h.trans ?_)
    have key : (1 + m + D) * D + (m * D + σ) ≤ 32 * Q := by
      refine (add_le_add H.D_A H.Z_Q).trans_eq ?_
      ring
    have e2 : 2 * (K * (1 + m + D) * c) * (K * D) +
        K * (m * D + σ) * (2 * (K * c)) =
        2 * K * K * c * ((1 + m + D) * D + (m * D + σ)) := by ring
    rw [e2]
    refine (mul_le_mul_right (mul_le_mul_right key _) _).trans ?_
    have e3 : (Cb : ℝ≥0∞) * (2 * K * K * c * (32 * Q)) = 64 * Cb * K * K * (Q * c) := by ring
    rw [e3]
    push_cast
    gcongr
    norm_num
  -- a bounded factor `u` in front of a factor from the envelope
  have sup_u : ∀ (g : Plane → ℂ) (Y : ℝ≥0∞),
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm g 2 volume ≤ Y →
      parWeight s (((N : ℝ) - 1) / 2) * eLpNorm (fun x => u x * g x) 2 volume ≤ m * Y := by
    intro g Y hg
    refine weighted_mul_top_le hs (zero_add _) H.smooth_u.continuous ?_ hg
    rw [parWeight_zero, one_mul]
    exact H.u_top
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j p q hpq
    rcases eq_or_ne q [] with rfl | hq
    · rw [List.length_nil, add_zero] at hpq
      have e1 : ((N : ℝ) - 1) / 2 = (p.length : ℝ) / 2 := by rw [← hpq]; push_cast; ring
      have h1 := sup_u _ _ (e1 ▸ H.E_env j p (by omega) (by omega))
      simp only [iterCovD_nil, mul_comm (iterCovD 0 e p _ _)]
      refine mQ _ (h1.trans ?_)
      calc m * (K * (1 + m + D) * c) = K * c * (m * (1 + m + D)) := by ring
        _ ≤ _ := mul_le_mul_right H.m_A _
    · have hq' : 1 ≤ q.length := List.length_pos_of_ne_nil hq
      refine mixed _ p q ((p.length : ℝ) / 2) (hEc j) ?_ hq' (by omega)
        (H.E_fin j p (by omega)) (H.E_two j p (by omega)) fun k => ?_
      · rw [← hpq]; push_cast; ring
      · have h1 := H.E_env j (k :: p) (by simp) (by simp; omega)
        have e1 : (((k :: p).length : ℝ)) / 2 = (p.length : ℝ) / 2 + 1 / 2 := by
          rw [List.length_cons]; push_cast; ring
        rwa [e1] at h1
  · intro p q hpq
    rcases eq_or_ne q [] with rfl | hq
    · rw [List.length_nil, add_zero] at hpq
      have h1 := sup_u _ _ (hpq ▸ H.F_env p (by omega) (by omega))
      simp only [iterCovD_nil, mul_comm (iterCovD 0 e p _ _)]
      refine mQ _ (h1.trans ?_)
      calc m * (K * (1 + m + D) * c) = K * c * (m * (1 + m + D)) := by ring
        _ ≤ _ := mul_le_mul_right H.m_A _
    have hq' : 1 ≤ q.length := List.length_pos_of_ne_nil hq
    rcases eq_or_ne p [] with rfl | hp
    · rw [List.length_nil, zero_add] at hpq
      have h1 : parWeight s (((N : ℝ) - 1) / 2) *
          eLpNorm (fun x => (F x : ℂ) * iterCovD a e q u x) 2 volume ≤ (K * Q) * (K * c) := by
        refine weighted_mul_top_le hs (zero_add _) hFc.continuous ?_
          (hpq ▸ H.u_env q (by omega) (by omega))
        rw [parWeight_zero, one_mul]
        exact H.F_top
      refine fin (K * K) _ cKK (h1.trans_eq ?_)
      push_cast
      ring
    have hp' : 1 ≤ p.length := List.length_pos_of_ne_nil hp
    refine mixed _ p q (((p.length : ℝ) - 1) / 2) hFc ?_ hq' (by omega)
      (H.F_fin p hp' (by omega)) (H.F_two p hp' (by omega)) fun k => ?_
    · rw [← hpq]; push_cast; ring
    · have h1 := H.F_env (k :: p) (by simp; omega) (by simp; omega)
      have e1 : (((k :: p).length : ℝ) - 1) / 2 = ((p.length : ℝ) - 1) / 2 + 1 / 2 := by
        rw [List.length_cons]; push_cast; ring
      rwa [e1] at h1
  · intro p q r hpqr
    -- two factors without derivatives
    have two : ∀ w : List (Fin 2), w.length = N → parWeight s (((N : ℝ) - 1) / 2) *
        eLpNorm (fun x => u x * (u x * iterCovD a e w u x)) 2 volume ≤ C * (Q * c) := by
      intro w hw
      have h0 := H.u_env w (by omega) (by omega)
      rw [hw] at h0
      have h1 := sup_u _ _ (sup_u _ _ h0)
      refine fin K _ cK1 (h1.trans ?_)
      calc m * (m * (K * c)) = K * c * (m * m) := by ring
        _ ≤ K * c * Q := mul_le_mul_right H.m_sq _
        _ = _ := by ring
    -- one factor without derivatives
    have one : ∀ v w : List (Fin 2), 1 ≤ v.length → 1 ≤ w.length → v.length + w.length = N →
        parWeight s (((N : ℝ) - 1) / 2) *
          eLpNorm (fun x => u x * (iterCovD a e v u x * iterCovD a e w u x)) 2 volume ≤
            C * (Q * c) := by
      intro v w hv hw hvw
      have e1 : ((N : ℝ) - 1) / 2 = ((v.length + w.length : ℝ) - 1) / 2 := by
        rw [← hvw]; push_cast; ring
      have h0 := hpair N s a u _ F E m D Q c σ H v w hv hw hvw.le
      rw [← e1] at h0
      refine fin (16 * Cp) _ cCp ((sup_u _ _ h0).trans ?_)
      calc m * (Cp * (D * c)) = Cp * c * (m * D) := by ring
        _ ≤ Cp * c * (16 * Q) := mul_le_mul_right H.m_D _
        _ = _ := by push_cast; ring
    -- no factor without derivatives
    have three : ∀ v w z : List (Fin 2), 1 ≤ v.length → 1 ≤ w.length → 1 ≤ z.length →
        v.length + w.length + z.length = N → parWeight s (((N : ℝ) - 1) / 2) *
          eLpNorm (fun x => iterCovD a e z u x * (iterCovD a e v u x * iterCovD a e w u x))
            2 volume ≤ C * (Q * c) := by
      intro v w z hv hw hz hvw
      have h0 := hpair N s a u _ F E m D Q c σ H v w hv hw (by omega)
      have h1 := weighted_mul_top_le hs (α := (z.length : ℝ) / 2)
        (β := ((v.length + w.length : ℝ) - 1) / 2) (γ := ((N : ℝ) - 1) / 2)
        (by rw [← hvw]; push_cast; ring) (cu z) (H.u_sup z hz (by omega)) h0
      refine fin (16 * Cp * K) _ cCpK (h1.trans ?_)
      calc (K : ℝ≥0∞) * D * (Cp * (D * c)) = Cp * K * c * (D * D) := by ring
        _ ≤ Cp * K * c * (16 * Q) := mul_le_mul_right H.DD _
        _ = _ := by push_cast; ring
    have hn : eLpNorm (fun x => conj (iterCovD a e p u x) * iterCovD a e q u x *
          iterCovD a e r u x) 2 volume =
        eLpNorm (fun x => iterCovD a e p u x * iterCovD a e q u x * iterCovD a e r u x)
          2 volume :=
      eLpNorm_congr_norm_ae
        (((Complex.continuous_conj.comp (cu p)).mul (cu q)).mul (cu r)).aestronglyMeasurable
        (((cu p).mul (cu q)).mul (cu r)).aestronglyMeasurable
        (Eventually.of_forall fun x => by simp only [norm_mul, RCLike.norm_conj])
    rw [hn]
    rcases eq_or_ne p [] with rfl | hp <;> rcases eq_or_ne q [] with rfl | hq <;>
      rcases eq_or_ne r [] with rfl | hr
    · simp only [List.length_nil] at hpqr; omega
    · simp only [List.length_nil, zero_add] at hpqr
      simp only [iterCovD_nil, mul_assoc]
      exact two r hpqr
    · simp only [List.length_nil, zero_add, add_zero] at hpqr
      have e1 : (fun x => u x * iterCovD a e q u x * u x) =
          fun x => u x * (u x * iterCovD a e q u x) := by funext x; ring
      simp only [iterCovD_nil, e1]
      exact two q hpqr
    · simp only [List.length_nil, zero_add] at hpqr
      simp only [iterCovD_nil, mul_assoc]
      exact one q r (List.length_pos_of_ne_nil hq) (List.length_pos_of_ne_nil hr) hpqr
    · simp only [List.length_nil, add_zero] at hpqr
      have e1 : (fun x => iterCovD a e p u x * u x * u x) =
          fun x => u x * (u x * iterCovD a e p u x) := by funext x; ring
      simp only [iterCovD_nil, e1]
      exact two p hpqr
    · simp only [List.length_nil, add_zero] at hpqr
      have e1 : (fun x => iterCovD a e p u x * u x * iterCovD a e r u x) =
          fun x => u x * (iterCovD a e p u x * iterCovD a e r u x) := by funext x; ring
      simp only [iterCovD_nil, e1]
      exact one p r (List.length_pos_of_ne_nil hp) (List.length_pos_of_ne_nil hr) hpqr
    · simp only [List.length_nil, add_zero] at hpqr
      have e1 : (fun x => iterCovD a e p u x * iterCovD a e q u x * u x) =
          fun x => u x * (iterCovD a e p u x * iterCovD a e q u x) := by funext x; ring
      simp only [iterCovD_nil, e1]
      exact one p q (List.length_pos_of_ne_nil hp) (List.length_pos_of_ne_nil hq) hpqr
    · have e1 : (fun x => iterCovD a e p u x * iterCovD a e q u x * iterCovD a e r u x) =
          fun x => iterCovD a e r u x * (iterCovD a e p u x * iterCovD a e q u x) := by
        funext x; ring
      rw [e1]
      exact three p q r (List.length_pos_of_ne_nil hp) (List.length_pos_of_ne_nil hq)
        (List.length_pos_of_ne_nil hr) hpqr
  · intro w hw
    have h1 := hw ▸ H.u_env w (by omega) (by omega)
    refine fin K _ cK1 (h1.trans (mul_le_mul_right ?_ _))
    exact le_mul_of_one_le_left' H.one_le
  · intro w hw
    refine fin (16 * K) _ cK ((H.v_two w hw).trans ?_)
    calc (K : ℝ≥0∞) * (m * D + σ) * c ≤ K * (16 * Q) * c :=
          mul_le_mul_left (mul_le_mul_right H.Z_Q _) _
      _ = _ := by push_cast; ring

end Magnetic
