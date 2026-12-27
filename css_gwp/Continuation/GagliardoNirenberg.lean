module

public import css_gwp.Magnetic.Defs
public import css_gwp.Picard.Defs
import css_gwp.Continuation.GagliardoNirenberg.Step
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.MagneticJet.Tools
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Picard.PathHelmholtz.Slice
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The Gagliardo–Nirenberg inequality with an `L^∞` endpoint

For real `f ∈ H^∞(ℝ²)` and `1 ≤ j ≤ n`,
`‖∇^{(j)} f‖_{L^{2n/j}} ≤ C ‖f‖_{L^∞}^{1 - j/n} ‖∇^{(n)} f‖_{L²}^{j/n}`.
With `p_i = 2n/i` (`p_0 = ∞`) one integrates by parts to get
`‖∇^{(i+1)} f‖²_{p_{i+1}} ≤ C ‖∇^{(i)} f‖_{p_i} ‖∇^{(i+2)} f‖_{p_{i+2}}`, and concludes by the
discrete log-convexity.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A function of `H^∞(ℝ²)` is bounded. -/
theorem Hinf.memLp_top_real {f : Plane → ℝ} (hf : Hinf f) : MemLp f ⊤ volume := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  set Φ : Plane → ℂ := fun x => (f x : ℂ) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp hf.1
  have hD : ∀ J : List (Fin 2),
      eLpNorm (Magnetic.iterD e J Φ) 2 volume = eLpNorm (Magnetic.iterD e J f) 2 volume := by
    intro J
    have h : Magnetic.iterD e J Φ = fun x => ((Magnetic.iterD e J f x : ℝ) : ℂ) :=
      funext fun x => iterD_ofReal isOpen_univ hf.1.contDiffOn e J (mem_univ x)
    have hm := (hf.2 J).aestronglyMeasurable
    rw [h]
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
      (Eventually.of_forall fun x => Complex.norm_real _)
  have h0 : ∀ J : List (Fin 2),
      iterCovD (0 : Plane → Plane →L[ℝ] ℝ) e J Φ = Magnetic.iterD e J Φ :=
    fun J => iterCovD_zero e J Φ
  have hjet := isCovJet_of_contDiff (A := 0) (Φ := Φ) contDiff_const hΦ 2
  have hA : MemLpLoc (0 : Plane → Plane →L[ℝ] ℝ) 2 := fun K _ => by exact MemLp.zero
  have hfin : ∀ n ≤ 2, jetNorm (fun J => iterCovD (0 : Plane → Plane →L[ℝ] ℝ) e J Φ) n 2 < ⊤ := by
    intro n _
    refine ENNReal.sum_lt_top.2 fun J _ => ?_
    change eLpNorm (iterCovD 0 e (List.ofFn J) Φ) 2 volume < ⊤
    rw [h0, hD]
    exact (hf.2 _).eLpNorm_lt_top
  have hag := hC 0 Φ (fun J => iterCovD 0 e J Φ) hA ⟨hjet, hfin⟩
  have hΦ2 : eLpNorm Φ 2 volume < ⊤ := by
    have h1 : eLpNorm (Magnetic.iterD e [] Φ) 2 volume < ⊤ :=
      (hD []).trans_lt (hf.2 []).eLpNorm_lt_top
    exact h1
  have hΦt : eLpNorm Φ ⊤ volume < ⊤ :=
    hag.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hΦ2.ne))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hfin 2 le_rfl).ne))
  have hfm : AEStronglyMeasurable f volume := hf.1.continuous.aestronglyMeasurable
  have he : eLpNorm Φ ⊤ volume = eLpNorm f ⊤ volume :=
    eLpNorm_congr_norm_ae hΦ.continuous.aestronglyMeasurable hfm
      (Eventually.of_forall fun x => Complex.norm_real _)
  exact (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (he ▸ hΦt)

/-- The exponent with reciprocal `b`. -/
private noncomputable def gnExp (b : ℝ) : ℝ≥0∞ := (ENNReal.ofReal b)⁻¹

private lemma holderTriple_gnExp {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c = d) :
    ENNReal.HolderTriple (gnExp b) (gnExp c) (gnExp d) :=
  ⟨by simp only [gnExp, inv_inv, ← h, ENNReal.ofReal_add hb hc]⟩

private lemma gnExp_eq {b c : ℝ} (hb : 0 < b) (h : b⁻¹ = c) : gnExp b = ENNReal.ofReal c := by
  rw [gnExp, ← ENNReal.ofReal_inv_of_pos hb, h]

/-- Hölder's inequality for the three factors produced by the integration by parts. -/
private lemma gn_holder {g u v : Plane → ℝ} (hg : AEStronglyMeasurable g volume)
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume)
    {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hs : 0 < s)
    (habc : a + (s * b) + c = 1) :
    ∫⁻ x, ‖g x‖ₑ * ‖u x‖ₑ ^ s * ‖v x‖ₑ ≤
      eLpNorm g (gnExp a) volume * eLpNorm u (gnExp b) volume ^ s *
        eLpNorm v (gnExp c) volume := by
  set W : Plane → ℝ := fun x => ‖u x‖ ^ s with hW
  have hWm : AEStronglyMeasurable W volume :=
    (Real.continuous_rpow_const hs.le).comp_aestronglyMeasurable hu.norm
  have hsb : 0 ≤ s * b := mul_nonneg hs.le hb.le
  have h1 : ENNReal.HolderTriple (gnExp (s * b)) (gnExp c) (gnExp (s * b + c)) :=
    holderTriple_gnExp hsb hc rfl
  have h2 : ENNReal.HolderTriple (gnExp a) (gnExp (s * b + c)) 1 := by
    have h := holderTriple_gnExp (d := 1) ha (add_nonneg hsb hc) (by linarith)
    have e1 : gnExp 1 = 1 := by simp [gnExp]
    rwa [e1] at h
  have hWv : AEStronglyMeasurable (W • v) volume := hWm.smul hv
  have h3 := eLpNorm_smul_le_mul_eLpNorm (p := gnExp a) (q := gnExp (s * b + c)) (r := 1)
    (f := W • v) (φ := g) hg hWv
  have h4 := eLpNorm_smul_le_mul_eLpNorm (p := gnExp (s * b)) (q := gnExp c)
    (r := gnExp (s * b + c)) (f := v) (φ := W) hWm hv
  have hWn : eLpNorm W (gnExp (s * b)) volume = eLpNorm u (gnExp b) volume ^ s := by
    rw [hW, eLpNorm_norm_rpow u hu hs]
    congr 2
    rw [gnExp_eq (mul_pos hs hb) rfl, gnExp_eq hb rfl, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hgWv : AEStronglyMeasurable (g • W • v) volume := hg.smul hWv
  rw [eLpNorm_one_eq_lintegral_eNorm hgWv] at h3
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
    (h3.trans ((mul_le_mul_right (h4.trans_eq (by rw [hWn])) _).trans_eq (mul_assoc _ _ _).symm))
  have e : ‖W x‖ₑ = ‖u x‖ₑ ^ s := by
    rw [hW, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le, ofReal_norm]
  change _ = ‖g x * (W x * v x)‖ₑ
  rw [eNorm_mul, eNorm_mul, e, mul_assoc]

/-- The interpolation step: `‖∂_k g‖²_p ≤ (p - 1) ‖g‖_q ‖∂_k² g‖_r` with `2/p = 1/q + 1/r`. -/
private lemma gn_step {g : Plane → ℝ} (hg : Hinf g) (k : Fin 2) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hb2 : b < 1 / 2) (hc : 0 ≤ c) (habc : a + c = 2 * b) :
    eLpNorm (iterD e [k] g) (gnExp b) volume ^ 2 ≤
      ENNReal.ofReal (b⁻¹ - 1) * eLpNorm g (gnExp a) volume *
        eLpNorm (iterD e [k, k] g) (gnExp c) volume := by
  set u := iterD e [k] g with hu
  set v := iterD e [k, k] g with hv
  have hug : Hinf u := hg.iterD [k]
  have hvg : Hinf v := hg.iterD [k, k]
  set p : ℝ := b⁻¹ with hp
  have hp0 : 0 < p := inv_pos.2 hb
  have hp2 : 2 < p := by
    rw [hp, lt_inv_comm₀ two_pos hb]
    linarith
  set s : ℝ := p - 2 with hs
  have hs0 : 0 < s := by linarith
  have hps : s + 2 = p := by ring
  have hpb : gnExp b = ENNReal.ofReal p := gnExp_eq hb rfl
  have hum := (hug.2 []).aestronglyMeasurable
  have hvm := (hvg.2 []).aestronglyMeasurable
  change AEStronglyMeasurable u volume at hum
  change AEStronglyMeasurable v volume at hvm
  set X := eLpNorm u (gnExp b) volume with hX
  have hXtop : X ≠ ⊤ := by
    refine (memLp_of_memLp_two_of_top (hug.2 []) hug.memLp_top_real ?_).eLpNorm_ne_top
    rw [hpb, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hp2.le
  have hXp : X ^ (s + 2) = ∫⁻ x, ‖u x‖ₑ ^ (s + 2) := by
    rw [hX, hpb, hps, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hum,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have h1 := lintegral_rpow_le_of_byParts (g := g) (u := u) (v := v) (w := e k) hs0
    (hg.1.differentiable (by simp)) (hug.1.differentiable (by simp))
    (fun x => rfl) (fun x => rfl) (hg.2 []) (hug.2 []) (hvg.2 []) hug.memLp_top_real
  have h2 := gn_holder (g := g) (u := u) (v := v) (a := a) (b := b) (c := c) (s := s)
    (hg.2 []).aestronglyMeasurable hum hvm ha hb hc hs0 (by
      rw [hs, hp, sub_mul, inv_mul_cancel₀ hb.ne']
      linarith)
  have hs1 : s + 1 = p - 1 := by ring
  rw [← hXp, hs1] at h1
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← hX] at h3
  rcases eq_or_ne X 0 with h0 | h0
  · simp [h0]
  have e1 : X ^ (s + 2) = X ^ s * X ^ 2 := by
    rw [ENNReal.rpow_add_of_nonneg _ _ hs0.le zero_le_two, ENNReal.rpow_two]
  have hXs0 : X ^ s ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, h0, hXtop]
  have hXst : X ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le hXtop
  rw [← ENNReal.mul_le_mul_iff_right hXs0 hXst, ← e1]
  refine h3.trans_eq ?_
  ring

/-- The Gagliardo–Nirenberg inequality with an `L^∞` endpoint:
`‖∇^{(j)} f‖_{L^{2n/j}} ≤ C ‖f‖_{L^∞}^{1 - j/n} ‖∇^{(n)} f‖_{L²}^{j/n}` for `1 ≤ j ≤ n`. -/
theorem gagliardo_nirenberg_top {n j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) : ∃ C : ℝ≥0,
    ∀ f : Plane → ℝ, Hinf f → gradNorm j (ENNReal.ofReal (2 * n / j)) f ≤
      C * eLpNorm f ⊤ volume ^ (1 - (j : ℝ) / n) * gradNorm n 2 f ^ ((j : ℝ) / n) := by
  have hn : 1 ≤ n := hj1.trans hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  set θ : ℝ := (j : ℝ) / n with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set K : ℝ≥0 := 2 * n with hK
  have hK1 : (1 : ℝ≥0) ≤ K := by
    have : (1 : ℝ≥0) ≤ n := by exact_mod_cast hn
    exact this.trans (le_mul_of_one_le_left zero_le one_le_two)
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le one_pos hK1).ne'
  have hK1' : (1 : ℝ≥0∞) ≤ K := by exact_mod_cast hK1
  refine ⟨2 ^ j * K ^ ((n : ℝ) ^ 2 / 2 * θ), fun f hf => ?_⟩
  set P : ℕ → ℝ≥0∞ := fun i => gnExp ((i : ℝ) / (2 * n)) with hP
  set M : ℕ → ℝ≥0∞ := fun i => ⨆ J : Fin i → Fin 2, eLpNorm (iterD e (List.ofFn J) f) (P i) volume
    with hM
  have le_M : ∀ (L : List (Fin 2)) (i : ℕ), L.length = i → eLpNorm (iterD e L f) (P i) volume ≤
      M i := by
    intro L i h
    subst h
    have := le_iSup (fun J : Fin L.length → Fin 2 =>
      eLpNorm (iterD e (List.ofFn J) f) (P L.length) volume) L.get
    simpa only [List.ofFn_get] using this
  have hP0 : P 0 = ⊤ := by simp [hP, gnExp]
  have hPpos : ∀ i : ℕ, 1 ≤ i → P i = ENNReal.ofReal (2 * n / i) := by
    intro i hi
    have : (0 : ℝ) < i := by exact_mod_cast hi
    exact gnExp_eq (by positivity) (inv_div _ _)
  have hPn : P n = 2 := by
    rw [hPpos n hn, mul_div_cancel_right₀ _ hn0.ne', ENNReal.ofReal_ofNat]
  have hP2 : ∀ i ≤ n, 2 ≤ P i := by
    intro i hi
    have h1 : ENNReal.ofReal ((i : ℝ) / (2 * n)) ≤ 2⁻¹ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have hir : (i : ℝ) ≤ n := by exact_mod_cast hi
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ENNReal.le_inv_iff_le_inv.1 h1
  have hMtop : ∀ i ≤ n, M i < ⊤ := by
    intro i hi
    refine lt_of_le_of_lt (iSup_le fun J => Finset.single_le_sum
      (f := fun J : Fin i → Fin 2 => eLpNorm (iterD e (List.ofFn J) f) (P i) volume)
      (fun _ _ => zero_le) (Finset.mem_univ J)) (ENNReal.sum_lt_top.2 fun J _ => ?_)
    have hD := hf.iterD (List.ofFn J)
    exact (memLp_of_memLp_two_of_top (hD.2 []) hD.memLp_top_real (hP2 i hi)).eLpNorm_lt_top
  have hstep : ∀ i, i + 2 ≤ n → M (i + 1) ^ 2 ≤ K * (M i * M (i + 2)) := by
    intro i hi
    have hroot : M (i + 1) ≤ (K * (M i * M (i + 2))) ^ (1 / 2 : ℝ) := by
      refine iSup_le fun J => ?_
      rw [List.ofFn_succ]
      set k := J 0
      set L := List.ofFn fun i => J (Fin.succ i) with hLdef
      have hL : L.length = i := by simp [hLdef]
      have hg := hf.iterD L
      have hb : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) / (2 * n) := by positivity
      have hb2 : ((i + 1 : ℕ) : ℝ) / (2 * n) < 1 / 2 := by
        have : ((i + 1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : i + 1 < n)
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have h := gn_step hg k (a := (i : ℝ) / (2 * n)) (b := ((i + 1 : ℕ) : ℝ) / (2 * n))
        (c := ((i + 2 : ℕ) : ℝ) / (2 * n)) (by positivity) hb hb2 (by positivity)
        (by push_cast; ring)
      have hC : ENNReal.ofReal ((((i + 1 : ℕ) : ℝ) / (2 * n))⁻¹ - 1) ≤ K := by
        rw [← ENNReal.ofReal_coe_nnreal, hK]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
        have h2 : (2 * (n : ℝ)) / ((i + 1 : ℕ) : ℝ) ≤ 2 * n :=
          div_le_self (by positivity) h1
        rw [inv_div]
        push_cast at h2 ⊢
        linarith
      have h' : eLpNorm (iterD e (k :: L) f) (P (i + 1)) volume ^ 2 ≤ K * (M i * M (i + 2)) := by
        have e1 : iterD e (k :: L) f = iterD e [k] (iterD e L f) :=
          iterD_append e [k] L f
        have e2 : iterD e [k, k] (iterD e L f) = iterD e (k :: k :: L) f :=
          (iterD_append e [k, k] L f).symm
        rw [e1]
        refine h.trans ?_
        rw [e2, mul_assoc]
        exact mul_le_mul' hC (mul_le_mul' (le_M L i hL) (le_M _ _ (by simp [hL])))
      have h'' := ENNReal.rpow_le_rpow h' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h''
    refine (pow_le_pow_left' hroot 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  set a : ℕ → ℝ≥0∞ := fun i => (K : ℝ≥0∞) ^ ((i : ℝ) ^ 2 / 2) * M i with ha
  have hKpow : ∀ t : ℝ, 0 ≤ t → (K : ℝ≥0∞) ^ t ≠ ⊤ := fun t ht =>
    ENNReal.rpow_ne_top_of_nonneg ht ENNReal.coe_ne_top
  have hlc : a j ≤ a 0 ^ (1 - θ) * a n ^ θ := by
    refine le_of_logConvex hj (fun i hi => ?_) (fun i hi => ?_)
    · exact ENNReal.mul_lt_top (hKpow _ (by positivity)).lt_top (hMtop i hi)
    have e1 : a (i + 1) ^ 2 = (K : ℝ≥0∞) ^ (((i : ℝ) + 1) ^ 2) * M (i + 1) ^ 2 := by
      simp only [ha]
      rw [mul_pow, ← ENNReal.rpow_natCast ((K : ℝ≥0∞) ^ _), ← ENNReal.rpow_mul]
      congr 2
      push_cast
      ring
    have e2 : a i * a (i + 2) =
        (K : ℝ≥0∞) ^ (((i : ℝ) + 1) ^ 2) * (K * (M i * M (i + 2))) := by
      have e3 : (K : ℝ≥0∞) ^ ((i : ℝ) ^ 2 / 2) * (K : ℝ≥0∞) ^ (((i + 2 : ℕ) : ℝ) ^ 2 / 2) =
          (K : ℝ≥0∞) ^ (((i : ℝ) + 1) ^ 2) * K := by
        conv_rhs => arg 2; rw [← ENNReal.rpow_one (K : ℝ≥0∞)]
        rw [← ENNReal.rpow_add _ _ hK0 ENNReal.coe_ne_top,
          ← ENNReal.rpow_add _ _ hK0 ENNReal.coe_ne_top]
        congr 1
        push_cast
        ring
      simp only [ha]
      rw [← mul_assoc ((K : ℝ≥0∞) ^ (((i : ℝ) + 1) ^ 2)), ← e3]
      ring
    rw [e1, e2]
    exact mul_le_mul_right (hstep i hi) _
  have hMj : M j ≤ a j := by
    refine le_mul_of_one_le_left zero_le ?_
    exact ENNReal.one_le_rpow hK1' (by positivity)
  have ha0 : a 0 = eLpNorm f ⊤ volume := by
    have : M 0 = eLpNorm f ⊤ volume := by
      simp only [hM, List.ofFn_zero, hP0, ciSup_const]
      rfl
    simp [ha, this]
  have han : a n ≤ (K : ℝ≥0∞) ^ ((n : ℝ) ^ 2 / 2) * gradNorm n 2 f := by
    refine mul_le_mul_right (iSup_le fun J => ?_) _
    rw [hPn]
    exact Finset.single_le_sum
      (f := fun J : Fin n → Fin 2 => eLpNorm (iterD e (List.ofFn J) f) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ J)
  have hsum : gradNorm j (ENNReal.ofReal (2 * n / j)) f ≤ 2 ^ j * M j := by
    rw [← hPpos j hj1]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (M j) fun J _ =>
      le_M _ _ List.length_ofFn).trans_eq ?_
    simp [nsmul_eq_mul]
  refine hsum.trans ((mul_le_mul_right (hMj.trans (hlc.trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow han hθ0) _))) _).trans_eq ?_)
  have hC : ((2 ^ j * K ^ ((n : ℝ) ^ 2 / 2 * θ) : ℝ≥0) : ℝ≥0∞) =
      2 ^ j * ((K : ℝ≥0∞) ^ ((n : ℝ) ^ 2 / 2)) ^ θ := by
    rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.rpow_mul]
  rw [ha0, ENNReal.mul_rpow_of_nonneg _ _ hθ0, hC]
  ring

end Magnetic
