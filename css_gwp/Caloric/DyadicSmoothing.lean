module

public import css_gwp.Caloric.DyadicSmoothing.Tools
public import css_gwp.Caloric.DyadicSmoothing.Envelope
import css_gwp.Caloric.DyadicSmoothing.Induction
import css_gwp.Magnetic.HeatPropagator
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# Dyadic parabolic smoothing

`prop:no-loss`: every number of derivatives of the Gauss tension field `e^{sΔ}Ḡ` and of the
covariant Hessian of `φ(s)` is controlled by a frequency envelope of the energy profile. The module
also provides the envelope bounds `gauss_envelope` and `magField_envelope`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat HigherEnergyAux DyadicAux SobolevScalar

/-- Two derivatives commute with the heat propagator. -/
private lemma iterD_two_heat' {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hm : ∀ L : List (Fin 2), L.length ≤ 2 → MemLp (iterD e L f) 2 volume) (a b : Fin 2)
    {t : ℝ} (ht : 0 < t) : iterD e [a, b] (heat t f) = heat t (iterD e [a, b] f) := by
  have hs : ∀ L, ContDiff ℝ ∞ (iterD e L f) := fun L =>
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e L)
  have h0 : MemLp f 2 volume := hm [] (by simp)
  have ha := heatAdm_of_memLp one_le_two h0
  have ha₁ := heatAdm_of_memLp one_le_two (hm [b] (by simp))
  have ha₂ := heatAdm_of_memLp one_le_two (hm [a, b] (by simp))
  have e1 : (fun x => fderiv ℝ (heat t f) x (e b)) = heat t (iterD e [b] f) :=
    funext fun x => fderiv_heat_of_hasWeakPartial ha ha₁
      (hasWeakPartial_of_contDiff hf fun _ => rfl) ht x
  funext x
  simp only [iterD_cons, iterD_nil]
  rw [e1]
  exact fderiv_heat_of_hasWeakPartial ha₁ ha₂
    (hasWeakPartial_of_contDiff (hs [b]) fun _ => rfl) ht x

/-- The Gauss tension field part of `prop:no-loss`. -/
private theorem gauss_dyadic (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (s : ℝ),
    IsEnvelope S c (rootProfile X A φ) → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) * gradNorm (n + 2) 2 (heat s X.G) ≤ C * c s := by
  obtain ⟨Cn, hCn⟩ := heat_smoothing n
  set P2 : ℝ≥0 := ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)).toNNReal with hP2
  refine ⟨P2 * (4 * Cn) * 2, fun S X A φ c s hc hs => ?_⟩
  have hs0 : 0 < s := hs.1
  set t := s / 2 with htdef
  have ht0 : 0 < t := by positivity
  have hts : t ≤ s := by rw [htdef]; linarith
  have htS : t ∈ Ioc 0 S := ⟨ht0, hts.trans hs.2⟩
  have htt : t + t = s := by rw [htdef]; ring
  set Gc : Plane → ℂ := fun x => (X.G x : ℂ) with hGc
  have hGm : MemLp Gc 2 volume := X.memLp_G_two.ofReal
  have hGa := heatAdm_of_memLp one_le_two hGm
  have hGr := heatAdm_of_memLp one_le_two X.memLp_G_two
  have hreal : ∀ r, 0 < r → ∀ J : List (Fin 2),
      eLpNorm (iterD e J (heat r Gc)) 2 volume = eLpNorm (iterD e J (heat r X.G)) 2 volume := by
    intro r hr J
    have h1 : heat r Gc = fun x => ((heat r X.G x : ℝ) : ℂ) := by
      funext x
      exact heat_clm hGr Complex.ofRealCLM hr x
    have h2 : iterD e J (heat r Gc) = fun x => ((iterD e J (heat r X.G) x : ℝ) : ℂ) := by
      funext x
      rw [h1]
      exact iterD_ofReal isOpen_univ (contDiff_heat hGr hr).contDiffOn e J (mem_univ x)
    rw [h2, eLpNorm_two_ofReal]
  set H : Plane → ℂ := heat t Gc with hH
  have hHs : ContDiff ℝ ∞ H := contDiff_heat hGa ht0
  have hHm : ∀ L : List (Fin 2), MemLp (iterD e L H) 2 volume := by
    intro L
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    obtain ⟨Ck, hCk⟩ := heat_smoothing L.length
    have h1 := hCk 2 2 Gc t one_le_two le_rfl hGm ht0
    have h2 : eLpNorm (iterD e L H) 2 volume ≤ gradNorm L.length 2 H :=
      HigherEnergyAux.le_sum_word (fun M => eLpNorm (iterD e M H) 2 volume) rfl
    exact h2.trans_lt ((le_ofReal_rpow_mul ht0 h1).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hGm.eLpNorm_lt_top)))
  set b2 : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * c t with hb2
  have hHg : gradNorm 2 2 (heat t X.G) ≤ b2 :=
    le_ofReal_rpow_mul ht0 ((gradNorm_two_le_rootProfile X A φ t).trans (hc.under t htS))
  have hH2 : ∀ a b : Fin 2, eLpNorm (iterD e [a, b] H) 2 volume ≤ b2 := by
    intro a b
    rw [hreal t ht0]
    exact (HigherEnergyAux.le_sum_word (fun M => eLpNorm (iterD e M (heat t X.G)) 2 volume)
      (m := 2) (L := [a, b]) rfl).trans hHg
  have hQ : ∀ a b : Fin 2, gradNorm n 2 (heat t (iterD e [a, b] H)) ≤
      ENNReal.ofReal (t ^ (-((n : ℝ) / 2))) * (Cn * b2) := by
    intro a b
    have h1 := hCn 2 2 (iterD e [a, b] H) t one_le_two le_rfl (hHm _) ht0
    rw [sub_self, zero_add] at h1
    exact (le_ofReal_rpow_mul ht0 h1).trans
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hH2 a b)))
  have hrep : heat s Gc = heat t H := by
    rw [hH, heat_heat hGa ht0 ht0, htt]
  have hJ : ∀ (a b : Fin 2) (J : List (Fin 2)),
      eLpNorm (iterD e (J ++ [a] ++ [b]) (heat s X.G)) 2 volume =
        eLpNorm (iterD e J (heat t (iterD e [a, b] H))) 2 volume := by
    intro a b J
    rw [← hreal s hs0, hrep, List.append_assoc, iterD_append]
    change eLpNorm (iterD e J (iterD e [a, b] (heat t H))) 2 volume = _
    rw [iterD_two_heat' hHs (fun L _ => hHm L) a b ht0]
  have hsum : gradNorm (n + 2) 2 (heat s X.G) ≤
      ∑ b : Fin 2, ∑ a : Fin 2, gradNorm n 2 (heat t (iterD e [a, b] H)) := by
    have hsplit : ∀ F : List (Fin 2) → ℝ≥0∞, ∑ L : Fin (n + 2) → Fin 2, F (List.ofFn L) =
        ∑ b : Fin 2, ∑ a : Fin 2, ∑ K : Fin n → Fin 2, F (List.ofFn K ++ [a] ++ [b]) := by
      intro F
      rw [sum_words_snoc (n + 1) F]
      exact Finset.sum_congr rfl fun b _ => sum_words_snoc n fun K => F (K ++ [b])
    rw [gradNorm, hsplit (fun L => eLpNorm (iterD e L (heat s X.G)) 2 volume)]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun K _ => (hJ a b _).le
  set E : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(((n : ℝ) + 1) / 2))) with hE
  have htot : gradNorm (n + 2) 2 (heat s X.G) ≤ E * ((4 * Cn : ℝ≥0) * c t) := by
    refine hsum.trans ((Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun a _ => hQ a b).trans_eq ?_)
    have e1 : E = ENNReal.ofReal (t ^ (-((n : ℝ) / 2))) *
        ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) := by
      rw [hE, ofReal_rpow_mul_rpow ht0]
      refine congrArg (fun x => ENNReal.ofReal (t ^ x)) ?_
      ring
    simp only [Fin.sum_univ_two]
    rw [e1, hb2]
    push_cast
    ring
  have hpow : ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) * E = P2 := by
    have e2 : s = 2 * t := by rw [htdef]; ring
    rw [e2, hE, Real.mul_rpow zero_le_two ht0.le, ENNReal.ofReal_mul (by positivity),
      mul_assoc, ofReal_rpow_mul_rpow ht0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one]
    rfl
  refine (mul_le_mul' le_rfl htot).trans ?_
  rw [← mul_assoc, hpow]
  have hcts : c t ≤ 2 * c s := hc.le_two_mul hs0 (by rw [htdef]; linarith) hts hs.2
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcts)).trans_eq ?_
  push_cast
  ring

/-- **Dyadic parabolic smoothing** (paper: `prop:no-loss`, `eq:no-loss`): for every order `n`, the
derivatives of order `n` of `∇^{(2)} e^{sΔ}Ḡ` and of `𝐃^{(2)} φ(s)` are bounded, with their
parabolic weights, by any envelope `c` of `rootProfile`. -/
theorem dyadic_smoothing {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (s : ℝ), IsSmoothExt lam S X A φ →
    IsEnvelope S c (rootProfile X A φ) → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) * gradNorm (n + 2) 2 (heat s X.G) +
        parNorm A (-(1 / 2)) (n + 2) 2 φ s ≤ C * c s := by
  obtain ⟨CG, hG⟩ := gauss_dyadic n
  obtain ⟨C0, C1, hB⟩ := bounds hlam (n + 2) (by omega)
  refine ⟨CG + C0, fun S X A φ c s h hc hs => ?_⟩
  rw [ENNReal.coe_add, add_mul]
  refine add_le_add (hG S X A φ c s hc hs) ?_
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  have hs0 := hs.1
  have hlow := (hB S S' X A φ c ⟨hlam, h, h', hSS', hc⟩).1 (n + 2) (by omega) le_rfl s hs
  have hpar : parNorm A (-(1 / 2)) (n + 2) 2 φ s =
      P s (((n : ℝ) + 1) / 2) * wn A φ (n + 2) s := by
    rw [parNorm, wn]
    refine congrArg (fun x => ENNReal.ofReal (s ^ x) * _) ?_
    push_cast; ring
  rw [hpar]
  refine (mul_le_mul' le_rfl hlow).trans_eq ?_
  have h1 : P s (((n : ℝ) + 1) / 2) * P s (-((((n + 2 : ℕ) : ℝ) - 1) / 2)) = 1 := by
    rw [P_mul hs0, show ((n : ℝ) + 1) / 2 + -((((n + 2 : ℕ) : ℝ) - 1) / 2) = 0 by push_cast; ring]
    simp [P]
  calc _ = (P s (((n : ℝ) + 1) / 2) * P s (-((((n + 2 : ℕ) : ℝ) - 1) / 2))) * (C0 * c s) := by
        ring
    _ = C0 * c s := by rw [h1, one_mul]

end Magnetic
