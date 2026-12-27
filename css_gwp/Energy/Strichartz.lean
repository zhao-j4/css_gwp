module

public import css_gwp.Energy.Defs
public import css_gwp.Tension.Main.Envelopes
public import css_gwp.Gauge.Defs
import css_gwp.Energy.Strichartz.Gauge
import css_gwp.Energy.Envelope
import css_gwp.Energy.Fields
import css_gwp.Energy.Nonlinear
import css_gwp.Strichartz.Strichartz
import css_gwp.Gauge.Existence
import css_gwp.Caloric.DyadicSmoothing
import css_gwp.Tension.Main.Slices
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 9: the covariant Strichartz estimate

The estimate (9.3) of the paper for the covariant Hessian `(s𝐃^{(2)}) φ` of a smooth solution of
(dP-CSS), when `2c` is an envelope at all times and `∫ 𝒞^♯(t, s) dt ≤ 1`. In the caloric-temporal
gauge with Coulomb data this follows from the Strichartz estimate of Section 8 and the bound of
`prop:non-linear`. The statement is gauge invariant.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- Covariant derivatives of a jet of length `n` are bounded by jets of length `k + n`. -/
private lemma strich_planeNorm_iterCovD (a : Plane → Plane →L[ℝ] ℝ) (u : Plane → ℂ) (p : ℝ≥0∞)
    (k : ℕ) {n : ℕ} (J : Fin n → Fin 2) :
    planeNorm a k p (iterCovD a e (List.ofFn J) u) ≤ planeNorm a (k + n) p u := by
  have h : ∀ I : Fin k → Fin 2, iterCovD a e (List.ofFn I) (iterCovD a e (List.ofFn J) u) =
      iterCovD a e (List.ofFn (Fin.append I J)) u := fun I => by
    rw [List.ofFn_fin_append, iterCovD_append]
  have hinj : Function.Injective fun I : Fin k → Fin 2 => Fin.append I J := by
    intro I I' hI
    funext i
    simpa only [Fin.append_left] using congrFun hI (Fin.castAdd n i)
  unfold planeNorm
  simp only [h]
  rw [← Finset.sum_image (s := Finset.univ) (f := fun L : Fin (k + n) → Fin 2 =>
    eLpNorm (iterCovD a e (List.ofFn L) u) p volume) hinj.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The Strichartz estimate for one word, from bounds on the data and on the source. -/
private lemma strich_word {w v M Ks D c Ex E : ℝ≥0∞} {F G : ℝ → ℝ≥0∞} {I : Set ℝ} {CD CF : ℝ≥0}
    (hI : MeasurableSet I) (hv : v ≠ ⊤) (hc : c ≠ ⊤) (hmain : w * M ≤ Ks * (D + ∫⁻ t in I, F t) * E)
    (hD : v * D ≤ CD * c) (hF : ∀ t ∈ I, v * F t ≤ CF * c * G t) (hG : ∫⁻ t in I, G t ≤ 1)
    (hE : E ≤ Ex) : w * v * M ≤ Ks * ((CD + CF) * c) * Ex := by
  have hInt : v * ∫⁻ t in I, F t ≤ CF * c := by
    have hcc : (CF : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hc
    rw [← lintegral_const_mul' v F hv]
    refine (setLIntegral_mono' hI hF).trans ?_
    rw [lintegral_const_mul' _ G hcc]
    exact (mul_le_mul' le_rfl hG).trans_eq (mul_one _)
  calc w * v * M = v * (w * M) := by ring
    _ ≤ v * (Ks * (D + ∫⁻ t in I, F t) * E) := mul_le_mul' le_rfl hmain
    _ = Ks * (v * D + v * ∫⁻ t in I, F t) * E := by ring
    _ ≤ Ks * (CD * c + CF * c) * Ex := mul_le_mul' (mul_le_mul' le_rfl (add_le_add hD hInt)) hE
    _ = Ks * ((CD + CF) * c) * Ex := by rw [add_mul]

/-- `(s^{1/2}𝐃)^{(≤ 1)}` is the sum of the function and its weighted first derivatives. -/
private lemma strich_scaledNormLe_one (a : Plane → Plane →L[ℝ] ℝ) (s : ℝ) (f : Plane → ℂ) :
    scaledNormLe a s 1 f =
      planeNorm a 0 2 f + ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * planeNorm a 1 2 f := by
  simp [scaledNormLe, scaledNorm, Finset.sum_range_succ]

/-- **The estimate (9.3) in the caloric-temporal gauge with Coulomb data.** -/
private lemma strich_gauged {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (K : ℝ≥0) (n : ℕ)
    {p q : ℝ≥0∞} (hpq : IsAdmissible p q) : ∃ C : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞), 0 < T → T ≤ 1 → IsSmoothDP lam T S A φ X →
    IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    (∀ t ∈ Icc 0 T, IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) fun s => 2 * c s) →
    (∀ s ∈ Ioc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ 1) →
    ∀ s ∈ Ioc 0 S, ∑ m ∈ Finset.range (n + 1),
      hessMixed (Ioo 0 T) p q ((p⁻¹).toReal / 2 - 1 / 2) m A φ s ≤ C * c s := by
  obtain ⟨Cg, hpara⟩ := para_strichartz hlam
  obtain ⟨Ks, hKs⟩ := hpara S 1 p q hS hpq
  obtain ⟨K', henv⟩ := IsWeakEnvelope.exists_isPathEnvelope K
  choose C0 h0 using fun m => word_source_bound hlam K' 0 m
  choose C1 h1 using fun m => word_source_bound hlam K' 1 m
  choose Cd hd using fun m => dyadic_smoothing hlam m
  set Ex : ℝ≥0 := (Real.exp Cg).toNNReal with hEx
  set B : ℕ → ℝ≥0 := fun m =>
    2 ^ (m + 2) * (Ks * (((Cd m + Cd (m + 1)) * 2 + (C0 m + C1 m) * 2)) * Ex) with hB
  refine ⟨∑ m ∈ Finset.range (n + 1), B m, fun T A φ X c hT hT1 h hct hdiv hweak hsm s hs => ?_⟩
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have h2c : (2 : ℝ≥0∞) * c s ≠ ⊤ := (hweak 0 h0T).finite s hs
  have hc : c s ≠ ⊤ := fun hcon => h2c (by rw [hcon, ENNReal.mul_top two_ne_zero])
  set w : ℝ≥0∞ := ENNReal.ofReal (s ^ ((p⁻¹).toReal / 2)) with hw
  set v : ℝ≥0∞ := ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) with hv
  set r : ℝ≥0∞ := ENNReal.ofReal (s ^ (1 / 2 : ℝ)) with hr
  have hvr : v * r = ENNReal.ofReal (s ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2)) := by
    rw [hv, hr, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1]
    congr 2
    push_cast
    ring
  have hweight : ENNReal.ofReal (s ^ ((p⁻¹).toReal / 2 - 1 / 2 + (m : ℝ) / 2 + 1)) = w * v := by
    rw [hw, hv, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1]
    congr 2
    ring
  -- one word
  have hword : ∀ J : Fin (m + 2) → Fin 2,
      w * v * mixedNorm (Ioo 0 T) p q (covPath A φ s (List.ofFn J)) ≤
        (Ks * (((Cd m + Cd (m + 1)) * 2 + (C0 m + C1 m) * 2)) * Ex : ℝ≥0) * c s := by
    intro J
    set u : HPlane → ℂ := covPath A φ s (List.ofFn J) with hu
    have hJne : List.ofFn J ≠ [] := by simp
    have huP : HinfPath T u := h.hinfPath_covPath hT hS hsI hJne
    have hmain := hKs T A φ X u s hT hT1 h hct hdiv huP hs
    -- the data at `t = 0`
    have hD : v * scaledNormLe (A.slice 0 s) s 1 (sl u 0) ≤
        ((Cd m + Cd (m + 1)) * 2 : ℝ≥0) * c s := by
      obtain ⟨c', hc', hle⟩ := henv lam T S A φ X 0 _ hlam hT hS h h0T (hweak 0 h0T)
      obtain ⟨Bf, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS h0T
      have hdy : ∀ k : ℕ, ENNReal.ofReal (s ^ (((k : ℝ) + 1) / 2)) *
          planeNorm (A.slice 0 s) (k + 2) 2 (dslice φ 0 s) ≤ Cd k * (2 * c s) := by
        intro k
        have h3 := hd k S (X 0 0) Bf ψ c' s hext (hg.isFreqEnvelope hc').toIsEnvelope hs
        rw [hg.parNorm_eq hs] at h3
        have hexp : (-(1 / 2) + ((k + 2 : ℕ) : ℝ) / 2) = ((k : ℝ) + 1) / 2 := by
          push_cast
          ring
        unfold pathNorm at h3
        rw [hexp] at h3
        exact (le_add_self.trans h3).trans (mul_le_mul' le_rfl (hle s hs))
      have hsl : sl u 0 = iterCovD (A.slice 0 s) e (List.ofFn J) (dslice φ 0 s) := rfl
      have e0 : planeNorm (A.slice 0 s) 0 2 (sl u 0) ≤
          planeNorm (A.slice 0 s) (m + 2) 2 (dslice φ 0 s) := by
        have := strich_planeNorm_iterCovD (A.slice 0 s) (dslice φ 0 s) 2 0 J
        rwa [zero_add, ← hsl] at this
      have e1 : planeNorm (A.slice 0 s) 1 2 (sl u 0) ≤
          planeNorm (A.slice 0 s) (m + 1 + 2) 2 (dslice φ 0 s) := by
        have := strich_planeNorm_iterCovD (A.slice 0 s) (dslice φ 0 s) 2 1 J
        rwa [show 1 + (m + 2) = m + 1 + 2 by omega, ← hsl] at this
      rw [strich_scaledNormLe_one, mul_add, ← mul_assoc, ← hr, hvr]
      refine (add_le_add ((mul_le_mul' le_rfl e0).trans (hdy m))
        ((mul_le_mul' le_rfl e1).trans (hdy (m + 1)))).trans_eq ?_
      push_cast
      ring
    -- the source
    have hF : ∀ t ∈ Ioo 0 T,
        v * scaledNormLe (A.slice t s) s 1 (sl (paraOp (A.atS s) u) t) ≤
          ((C0 m + C1 m) * 2 : ℝ≥0) * c s * cSharp S X φ t s := by
      intro t ht
      have htI := Ioo_subset_Icc_self ht
      obtain ⟨c', hc', hle⟩ := henv lam T S A φ X t _ hlam hT hS h htI (hweak t htI)
      have b0 := h0 m T S A φ X c' t s hS h ht hs hc'
      have b1 := h1 m T S A φ X c' t s hS h ht hs hc'
      have x0 : (((0 : ℕ) : ℝ) + m + 1) / 2 = ((m : ℝ) + 1) / 2 := by
        push_cast
        ring
      have x1 : (((1 : ℕ) : ℝ) + m + 1) / 2 = (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
        push_cast
        ring
      rw [x0, ← hv] at b0
      rw [x1, ← hvr] at b1
      have hsingle : ∀ k : ℕ, planeNorm (A.slice t s) k 2 (sl (paraOp (A.atS s) u) t) ≤
          ∑ L : Fin (m + 2) → Fin 2, planeNorm (A.slice t s) k 2
            (sl (paraOp (A.atS s) (covPath A φ s (List.ofFn L))) t) := fun k =>
        Finset.single_le_sum (f := fun L : Fin (m + 2) → Fin 2 => planeNorm (A.slice t s) k 2
          (sl (paraOp (A.atS s) (covPath A φ s (List.ofFn L))) t)) (fun _ _ => zero_le)
          (Finset.mem_univ J)
      rw [strich_scaledNormLe_one, mul_add, ← mul_assoc, ← hr]
      refine (add_le_add ((mul_le_mul' le_rfl (hsingle 0)).trans b0)
        ((mul_le_mul' le_rfl (hsingle 1)).trans b1)).trans ?_
      refine (add_le_add (mul_le_mul' le_rfl (hle s hs))
        (mul_le_mul' le_rfl (hle s hs))).trans_eq ?_
      push_cast
      ring
    have hExle : ENNReal.ofReal (Real.exp (Cg * (∫⁻ t in Ioo 0 T, cSharp S X φ t s).toReal)) ≤
        (Ex : ℝ≥0∞) := by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      refine mul_le_of_le_one_right Cg.coe_nonneg ?_
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsm s hs)
    refine (strich_word measurableSet_Ioo ENNReal.ofReal_ne_top hc hmain hD hF (hsm s hs)
      hExle).trans_eq ?_
    push_cast
    ring
  unfold hessMixed
  rw [hweight, Finset.mul_sum]
  refine (Finset.sum_le_sum fun J _ => hword J).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [hB]
  push_cast
  ring

/-- **The covariant Strichartz estimate** (9.3): if `2c` is an envelope at all times and the
integral of the control parameter is at most `1`, then for admissible `(p, q)` the covariant
Hessian obeys `‖s^{1/p - 1/2} (s^{1/2}𝐃)^{(≤ n)} (s𝐃^{(2)}) φ(s)‖_{L^p_t L^q_x} ≤ C c(s)`. -/
theorem strichartz_of_envelope {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (K : ℝ≥0) (n : ℕ)
    {p q : ℝ≥0∞} (hpq : IsAdmissible p q) : ∃ C : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞), 0 < T → T ≤ 1 → IsSmoothDP lam T S A φ X →
    (∀ t ∈ Icc 0 T, IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) fun s => 2 * c s) →
    (∀ s ∈ Ioc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ 1) →
    ∀ s ∈ Ioc 0 S, ∑ m ∈ Finset.range (n + 1),
      hessMixed (Ioo 0 T) p q ((p⁻¹).toReal / 2 - 1 / 2) m A φ s ≤ C * c s := by
  obtain ⟨C, hC⟩ := strich_gauged hlam hS K n hpq
  refine ⟨C, fun T A φ X c hT hT1 h hweak hsm s hs => ?_⟩
  obtain ⟨θ, -, -, -, hχ, hct, hdiv, X', h'⟩ := exists_ctc hT hS h
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  set χ := ctcGauge S A θ
  have key := hC T (A.gaugeBox T S χ) (gaugeΦ χ φ) X' c hT hT1 h' hct hdiv
    (fun t ht => strich_weakEnvelope_gauge hT hS h h' hχ ht (hweak t ht))
    (fun r hr => by
      refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_) (hsm r hr)
      exact strich_cSharp_gauge hT hS h h' hχ (Ioc_subset_Icc_self hr) (Ioo_subset_Icc_self ht))
    s hs
  refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ => ?_) key
  unfold hessMixed
  exact congrArg _ (Finset.sum_congr rfl fun J _ =>
    (strich_mixedNorm_gauge hT hS h h' hχ hsI p q _).symm)

end Magnetic
