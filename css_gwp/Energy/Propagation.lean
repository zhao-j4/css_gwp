module

public import css_gwp.Energy.Defs
public import css_gwp.Tension.Main.Envelopes
import css_gwp.Energy.Fields
import css_gwp.Energy.Nonlinear
import css_gwp.Energy.Envelope
import css_gwp.Energy.Propagation.Abstract
import css_gwp.Strichartz.Energy
import css_gwp.Strichartz.Gronwall.Control
import css_gwp.Picard.Growth.Basic

/-!
# The covariant energy estimate

Section 9 of the paper, (9.2): if `∫_0^T 𝒞^♯(t, s) dt` is small for every `s`, then twice a weak
frequency envelope at time `0` is a weak envelope at all times `t ∈ [0, T]`.

Instead of a continuity argument in time, the envelope `c` is perturbed to
`c + δ (s/S)^{1/1000}`, for which an a priori bound `√e¹(t, s) ≤ Λ c(s)` holds with a large `Λ`.
The energy estimate for `𝐃_a𝐃_bφ` improves any such bound with `Λ ≥ 1` to the constant
`1 + Λ/2`, so that the bound holds with `Λ = 2`; finally `δ → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- `s^{1/2} ∑_{a,b} ‖𝐃_a𝐃_bφ(t, s)‖₂ ≤ √e¹(t, s)`, with the norms of the functions
`covPath`. -/
private theorem sum_covPath_le_pathProfile (s t : ℝ) :
    ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∑ L : Fin 2 → Fin 2,
        eLpNorm (sl (covPath A φ s (List.ofFn L)) t) 2 volume ≤
      pathProfile (X t 0) (A.slice t) (dslice φ t) s := by
  have h1 : pathNorm (A.slice t) (-(1 / 2)) 2 2 (dslice φ t) s =
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∑ L : Fin 2 → Fin 2,
        eLpNorm (sl (covPath A φ s (List.ofFn L)) t) 2 volume := by
    unfold pathNorm planeNorm
    rw [show (-(1 / 2) : ℝ) + ((2 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num]
    rfl
  rw [← h1]
  unfold pathProfile
  refine le_trans ?_ (ENNReal.rpow_le_rpow le_add_self (by norm_num))
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The bound of `√e¹(t, s)` from that of `√e¹(0, s)` and the growth of the norms of the second
derivatives. -/
private theorem pathProfile_le_add {s t : ℝ} {η : ℝ≥0∞}
    (hG : (X t 0).G =ᵐ[volume] (X 0 0).G)
    (h : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∑ L : Fin 2 → Fin 2,
          eLpNorm (sl (covPath A φ s (List.ofFn L)) t) 2 volume ≤
        ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * (∑ L : Fin 2 → Fin 2,
          eLpNorm (sl (covPath A φ s (List.ofFn L)) 0) 2 volume) + η) :
    pathProfile (X t 0) (A.slice t) (dslice φ t) s ≤
      pathProfile (X 0 0) (A.slice 0) (dslice φ 0) s + η := by
  have h1 : ∀ r, pathNorm (A.slice r) (-(1 / 2)) 2 2 (dslice φ r) s =
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∑ L : Fin 2 → Fin 2,
        eLpNorm (sl (covPath A φ s (List.ofFn L)) r) 2 volume := by
    intro r
    unfold pathNorm planeNorm
    rw [show (-(1 / 2) : ℝ) + ((2 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num]
    rfl
  have h2 : heat s (X t 0).G = heat s (X 0 0).G := by
    funext x
    unfold heat
    exact integral_congr_ae (hG.mono fun y hy => by simp only [hy])
  unfold pathProfile
  rw [h1, h1, h2]
  refine le_trans (ENNReal.rpow_le_rpow (add_le_add le_rfl
    (pow_le_pow_left₀ zero_le h 2)) (by norm_num)) ?_
  exact rpow_sq_add_sq_add_le _ _ _

/-- The differential inequality for `‖𝐃_a𝐃_bφ(t, s)‖₂²`, from Proposition 8.1 and the bound of
`P 𝐃_a𝐃_bφ`. -/
private theorem deriv_le_of_bounds {s t a b cs : ℝ} {C : ℝ≥0} {u v : HPlane → ℂ}
    {A' : Plane → Plane →L[ℝ] ℝ} {Q D : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcs : 0 ≤ cs)
    (hQ : Q = ENNReal.ofReal cs) (hu : eLpNorm (sl u t) 2 volume ≤ ENNReal.ofReal a)
    (hv : eLpNorm (sl v t) 2 volume ≤ ENNReal.ofReal (cs * b))
    (hD : D ≤ C * (scaledNorm A' s 0 (sl u t) * scaledNorm A' s 0 (sl v t) +
      Q * scaledNormLe A' s 0 (sl u t) ^ 2)) :
    D ≤ ENNReal.ofReal (C * (a * b + a ^ 2) * cs) := by
  have h0 : ∀ w : Plane → ℂ, scaledNorm A' s 0 w = eLpNorm w 2 volume := by
    intro w
    simp [scaledNorm, planeNorm]
  have h1 : scaledNormLe A' s 0 (sl u t) = eLpNorm (sl u t) 2 volume := by
    simp [scaledNormLe, h0]
  rw [h0, h0, h1, hQ] at hD
  refine hD.trans ?_
  refine (mul_le_mul_right (add_le_add (mul_le_mul' hu hv)
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hu 2) _)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul hcs,
    ← ENNReal.ofReal_add (mul_nonneg ha (mul_nonneg hcs hb)) (mul_nonneg hcs (sq_nonneg _)),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  congr 1
  ring

/-- One step of the iteration: if `λ c` is above the energy profile at all times, then so is
`(1 + λ/2) c`, at the heat-time `s`, provided `∫ 𝒞^♯(t, s) dt` is small. -/
private theorem profile_improve {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} {C Cw : ℝ≥0} {ε : ℝ} (hT : 0 < T) (hS : 0 < S)
    (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Ioc 0 S) (hε : 0 ≤ ε)
    (hεC : C * (Cw + 1) * ε ≤ 1 / 64)
    (hint : ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε)
    {d : ℝ≥0∞} (hd : d ≠ ⊤) (l : ℝ≥0)
    (h0 : pathProfile (X 0 0) (A.slice 0) (dslice φ 0) s ≤ d)
    (hprof : ∀ t ∈ Icc 0 T, pathProfile (X t 0) (A.slice t) (dslice φ t) s ≤ l * d)
    (hsource : ∀ t ∈ Ioo 0 T, ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∑ L : Fin 2 → Fin 2,
        eLpNorm (sl (paraOp (A.atS s) (covPath A φ s (List.ofFn L))) t) 2 volume ≤
      Cw * cSharp S X φ t s * (l * d))
    (henergy : ∀ (L : Fin 2 → Fin 2), ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (paraEnergy 0 A s (covPath A φ s (List.ofFn L))) t ∧
        ENNReal.ofReal |deriv (paraEnergy 0 A s (covPath A φ s (List.ofFn L))) t| ≤
          C * (scaledNorm (A.slice t s) s 0 (sl (covPath A φ s (List.ofFn L)) t) *
              scaledNorm (A.slice t s) s 0
                (sl (paraOp (A.atS s) (covPath A φ s (List.ofFn L))) t) +
            cSharp S X φ t s *
              scaledNormLe (A.slice t s) s 0 (sl (covPath A φ s (List.ofFn L)) t) ^ 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    pathProfile (X t 0) (A.slice t) (dslice φ t) s ≤ ((1 + l / 2 : ℝ≥0) : ℝ≥0∞) * d := by
  have hs0 : 0 < s := hs.1
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  set r : ℝ := s ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  set γ : ℝ := d.toReal with hγ
  have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg
  have hdγ : (l : ℝ≥0∞) * d = ENNReal.ofReal (l * γ) := by
    rw [ENNReal.ofReal_mul l.coe_nonneg, ENNReal.ofReal_coe_nnreal, hγ, ENNReal.ofReal_toReal hd]
  set a : ℝ := l * γ / r with ha
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg l.coe_nonneg hγ0) hr0.le
  -- a term of a sum with weight `r`
  have hterm : ∀ (f : (Fin 2 → Fin 2) → ℝ≥0∞) (m : ℝ), 0 ≤ m →
      ENNReal.ofReal r * ∑ L, f L ≤ ENNReal.ofReal m → ∀ L, f L ≤ ENNReal.ofReal (m / r) := by
    intro f m _ hf L
    have h1 : ENNReal.ofReal r * f L ≤ ENNReal.ofReal m :=
      (mul_le_mul_right (Finset.single_le_sum (f := f) (fun _ _ => zero_le)
        (Finset.mem_univ L)) _).trans hf
    rw [ENNReal.ofReal_div_of_pos hr0, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hr0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  have hu : ∀ q ∈ Icc 0 T, ∀ L : Fin 2 → Fin 2,
      eLpNorm (sl (covPath A φ s (List.ofFn L)) q) 2 volume ≤ ENNReal.ofReal a := by
    intro q hq
    refine hterm _ _ (mul_nonneg l.coe_nonneg hγ0) ?_
    rw [← hdγ]
    exact (sum_covPath_le_pathProfile (X := X) s q).trans (hprof q hq)
  obtain ⟨c, M, hcm, hc⟩ := h.exists_cSharp_majorant hT hS hsI
  have hK : (0 : ℝ) ≤ C * (Cw + 1) := by positivity
  set B : ℝ := C * (Cw + 1) * a ^ 2 with hB
  have hB0 : 0 ≤ B := mul_nonneg hK (sq_nonneg _)
  -- the growth of each norm
  have hgrow : ∀ L : Fin 2 → Fin 2,
      eLpNorm (sl (covPath A φ s (List.ofFn L)) t) 2 volume ≤
        eLpNorm (sl (covPath A φ s (List.ofFn L)) 0) 2 volume +
          ENNReal.ofReal (l * γ / (8 * r)) := by
    intro L
    set u := covPath A φ s (List.ofFn L) with huL
    have huH : HinfPath T u := h.hinfPath_covPath hT hS hsI
      (by rw [Ne, List.ofFn_eq_nil_iff]; norm_num)
    have hE : ∀ q ∈ Icc 0 T, paraEnergy 0 A s u q = l2N (fun x => u (q, x)) ^ 2 := by
      intro q hq
      rw [h.paraEnergy_eq hT hS hsI huH 0 hq, pow_zero, one_mul, Fintype.sum_unique,
        List.ofFn_zero]
      rfl
    have hcont : ContinuousOn (paraEnergy 0 A s u) (Icc 0 T) :=
      ((HinfPath.continuousOn_l2N hT huH).pow 2).congr hE
    have hder : ∀ q ∈ Ioo 0 T, DifferentiableAt ℝ (paraEnergy 0 A s u) q ∧
        |deriv (paraEnergy 0 A s u) q| ≤ B * (c q).toReal := by
      intro q hq
      obtain ⟨h1, h2⟩ := henergy L q hq
      refine ⟨h1, ?_⟩
      have hctop : c q ≠ ⊤ := ((hc q hq).2.trans_lt ENNReal.coe_lt_top).ne
      have hQ : cSharp S X φ q s = ENNReal.ofReal (c q).toReal := by
        rw [ENNReal.ofReal_toReal hctop, (hc q hq).1]
      set cs : ℝ := (c q).toReal with hcs
      have hcs0 : 0 ≤ cs := ENNReal.toReal_nonneg
      have hv : eLpNorm (sl (paraOp (A.atS s) u) q) 2 volume ≤
          ENNReal.ofReal (cs * (Cw * a)) := by
        have h3 := hsource q hq
        rw [hQ, hdγ, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cw.coe_nonneg,
          ← ENNReal.ofReal_mul (mul_nonneg Cw.coe_nonneg hcs0)] at h3
        have h4 := hterm _ _ (mul_nonneg (mul_nonneg Cw.coe_nonneg hcs0)
          (mul_nonneg l.coe_nonneg hγ0)) h3 L
        refine h4.trans_eq (congrArg _ ?_)
        rw [ha]
        ring
      have h5 := deriv_le_of_bounds (C := C) (A' := A.slice q s) (s := s) (b := Cw * a) ha0
        (mul_nonneg Cw.coe_nonneg ha0) hcs0 hQ (hu q (Ioo_subset_Icc_self hq) L) hv h2
      have h6 : C * (a * (Cw * a) + a ^ 2) * cs = B * cs := by
        rw [hB]
        ring
      rw [h6] at h5
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB0 hcs0)).1 h5
    have hle := le_add_of_deriv_le_control (M := M) hB0 hε hcont hcm (fun q hq => (hc q hq).2)
      ((setLIntegral_congr_fun measurableSet_Ioo fun q hq => (hc q hq).1).le.trans hint) hder ht
    rw [hE t ht, hE 0 ⟨le_rfl, hT.le⟩] at hle
    have hBε : B * ε ≤ (a / 8) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hεC (sq_nonneg a)
      have h2 : B * ε = C * (Cw + 1) * ε * a ^ 2 := by
        rw [hB]
        ring
      have h3 : (a / 8) ^ 2 = 1 / 64 * a ^ 2 := by ring
      rw [h2, h3]
      exact h1
    have hn : l2N (fun x => u (t, x)) ≤ l2N (fun x => u (0, x)) + a / 8 := by
      have h0n : 0 ≤ l2N (fun x => u (0, x)) := l2N_nonneg _
      refine (pow_le_pow_iff_left₀ (l2N_nonneg _)
        (add_nonneg h0n (div_nonneg ha0 (by norm_num))) two_ne_zero).1 ?_
      have h1 : 0 ≤ l2N (fun x => u (0, x)) * (a / 8) :=
        mul_nonneg h0n (div_nonneg ha0 (by norm_num))
      linear_combination hle + hBε + 2 * h1
    have hfin : ∀ q ∈ Icc 0 T, eLpNorm (sl u q) 2 volume =
        ENNReal.ofReal (l2N fun x => u (q, x)) := fun q hq =>
      (ENNReal.ofReal_toReal ((huH.slice hT q hq).2 []).eLpNorm_lt_top.ne).symm
    rw [hfin t ht, hfin 0 ⟨le_rfl, hT.le⟩]
    refine (ENNReal.ofReal_le_ofReal hn).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (le_of_eq ?_)))
    rw [ha]
    ring
  -- the sum over the four words
  have hsum : ENNReal.ofReal r * ∑ L : Fin 2 → Fin 2,
        eLpNorm (sl (covPath A φ s (List.ofFn L)) t) 2 volume ≤
      ENNReal.ofReal r * (∑ L : Fin 2 → Fin 2,
        eLpNorm (sl (covPath A φ s (List.ofFn L)) 0) 2 volume) +
        ENNReal.ofReal (l * γ / 2) := by
    refine (mul_le_mul_right (Finset.sum_le_sum fun L _ => hgrow L) _).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h4 : ((Finset.univ : Finset (Fin 2 → Fin 2)).card : ℝ≥0∞) = ENNReal.ofReal 4 := by
      norm_num
    rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hr0.le]
    congr 1
    field_simp
    ring
  refine (pathProfile_le_add (h.G_ae_eq hT hS ht) hsum).trans ?_
  have h7 : ENNReal.ofReal (l * γ / 2) = ((l / 2 : ℝ≥0) : ℝ≥0∞) * d := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hd, ← hγ,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h7, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  exact add_le_add h0 le_rfl

/-- The covariant energy estimate (9.2): if the integral of the control parameter is small, twice an
envelope at time `0` is an envelope at all times. -/
theorem envelope_propagates {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞),
    0 < T → 0 < S → IsSmoothDP lam T S A φ X →
    IsWeakEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c →
    (∀ s ∈ Ioc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε₀) →
    ∀ t ∈ Icc 0 T, IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) fun s => 2 * c s := by
  obtain ⟨K', hK'⟩ := IsWeakEnvelope.exists_isPathEnvelope K
  obtain ⟨Cw, hCw⟩ := word_source_bound hlam K' 0 0
  obtain ⟨C, hC⟩ := para_energy hlam 0
  set N : ℝ := 64 * (C * (Cw + 1) + 1) with hN
  have hN0 : 0 < N := by positivity
  refine ⟨N⁻¹, inv_pos.2 hN0, fun T S A φ X c hT hS h hc hint => ?_⟩
  have hεC : (C : ℝ) * (Cw + 1) * N⁻¹ ≤ 1 / 64 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hN0, hN]
    linarith only
  -- the perturbed envelope
  set w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((s / S) ^ (1 / 1000 : ℝ)) with hw
  have hmain : ∀ δ : ℝ≥0, 0 < δ → ∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 S,
      pathProfile (X t 0) (A.slice t) (dslice φ t) s ≤ 2 * (c s + δ * w s) := by
    intro δ hδ
    set cd : ℝ → ℝ≥0∞ := fun s => c s + δ * w s with hcd
    have hcdfin : ∀ s ∈ Ioc 0 S, cd s ≠ ⊤ := fun s hs =>
      ENNReal.add_ne_top.2 ⟨hc.finite s hs, ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.ofReal_ne_top⟩
    have hcdslow : SlowlyVarying S cd :=
      hc.slow.add_envelope ((slowlyVarying_weight hS).const_mul_envelope _)
    have hccd : ∀ s, c s ≤ cd s := fun s => le_self_add
    -- the a priori bound
    obtain ⟨M, hM⟩ := h.exists_pathProfile_le hlam hT hS
    set N₀ : ℝ≥0 := M * (S ^ (1 / 2 : ℝ)).toNNReal / δ with hN₀
    have hap : ∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 S,
        pathProfile (X t 0) (A.slice t) (dslice φ t) s ≤ N₀ * cd s := by
      intro t ht s hs
      have h1 : s ^ (1 / 2 : ℝ) ≤ S ^ (1 / 2 : ℝ) * (s / S) ^ (1 / 1000 : ℝ) := by
        have h2 : s / S ≤ 1 := (div_le_one hS).2 hs.2
        have h3 : (s / S) ^ (1 / 2 : ℝ) ≤ (s / S) ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos hs.1 hS) h2 (by norm_num)
        have h4 : s ^ (1 / 2 : ℝ) = S ^ (1 / 2 : ℝ) * (s / S) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow hS.le (div_nonneg hs.1.le hS.le), mul_div_cancel₀ _ hS.ne']
        rw [h4]
        exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hS.le _)
      have h5 : (N₀ : ℝ≥0∞) * (δ * w s) =
          M * ENNReal.ofReal (S ^ (1 / 2 : ℝ) * (s / S) ^ (1 / 1000 : ℝ)) := by
        have h6 : N₀ * δ = M * (S ^ (1 / 2 : ℝ)).toNNReal := div_mul_cancel₀ _ hδ.ne'
        rw [← mul_assoc, ← ENNReal.coe_mul, h6, ENNReal.coe_mul,
          ENNReal.ofReal_mul (Real.rpow_nonneg hS.le _), mul_assoc]
        rfl
      calc pathProfile (X t 0) (A.slice t) (dslice φ t) s
          ≤ M * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) := hM t ht s hs
        _ ≤ N₀ * (δ * w s) := h5 ▸ mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _
        _ ≤ N₀ * cd s := mul_le_mul_right le_add_self _
    -- the improvement
    have step : ∀ l : ℝ≥0, 1 ≤ l →
        (∀ p : Icc 0 T × Ioc 0 S, pathProfile (X p.1 0) (A.slice p.1) (dslice φ p.1) p.2 ≤
          l * cd p.2) →
        ∀ p : Icc 0 T × Ioc 0 S, pathProfile (X p.1 0) (A.slice p.1) (dslice φ p.1) p.2 ≤
          ((1 + l / 2 : ℝ≥0) : ℝ≥0∞) * cd p.2 := by
      intro l hl hbound p
      have hweak : ∀ t ∈ Icc 0 T, IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t)
          fun s => l * cd s := by
        intro t ht
        refine ⟨⟨fun s hs => ENNReal.mul_ne_top ENNReal.coe_ne_top (hcdfin s hs),
          hcdslow.const_mul_envelope _, fun s hs => hbound (⟨t, ht⟩, ⟨s, hs⟩)⟩, ?_⟩
        rw [h.higgsEnergy_eq hlam hT hS ht]
        refine hc.low_ge.trans (mul_le_mul_right ((hccd S).trans ?_) _)
        exact le_mul_of_one_le_left zero_le (ENNReal.one_le_coe_iff.2 hl)
      obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := p
      refine profile_improve (C := C) (Cw := Cw) (ε := N⁻¹) hT hS h hs
        (inv_nonneg.2 hN0.le) hεC (hint s hs) (hcdfin s hs) l
        ((hc.under s hs).trans (hccd s)) (fun q hq => hbound (⟨q, hq⟩, ⟨s, hs⟩)) ?_ ?_ ht
      · intro q hq
        obtain ⟨c', hc', hle⟩ := hK' lam T S A φ X q _ hlam hT hS h (Ioo_subset_Icc_self hq)
          (hweak q (Ioo_subset_Icc_self hq))
        have h1 := hCw T S A φ X c' q s hS h hq hs hc'
        rw [show (((0 : ℕ) : ℝ) + (0 : ℕ) + 1) / 2 = 1 / 2 by norm_num] at h1
        have h2 : ∀ u : Plane → ℂ, planeNorm (A.slice q s) 0 2 u = eLpNorm u 2 volume := by
          intro u
          simp [planeNorm]
        simp only [h2] at h1
        exact h1.trans (mul_le_mul_right (hle s hs) _)
      · intro L q hq
        exact hC T S A φ X _ q s hS h (h.hinfPath_covPath hT hS (Ioc_subset_Icc_self hs)
          (by rw [Ne, List.ofFn_eq_nil_iff]; norm_num)) hq hs
    intro t ht s hs
    exact le_two_mul_of_improve (ι := Icc 0 T × Ioc 0 S)
      (f := fun p => pathProfile (X p.1 0) (A.slice p.1) (dslice φ p.1) p.2)
      (g := fun p => cd p.2) N₀ (fun p => hap p.1 p.1.2 p.2 p.2.2) step (⟨t, ht⟩, ⟨s, hs⟩)
  intro t ht
  refine ⟨⟨fun s hs => ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hc.finite s hs),
    hc.slow.const_mul_envelope 2, fun s hs => ?_⟩, ?_⟩
  · exact le_two_mul_of_forall_pert (w := w s) ENNReal.ofReal_ne_top
      fun δ hδ => hmain δ hδ t ht s hs
  · rw [h.higgsEnergy_eq hlam hT hS ht]
    exact hc.low_ge.trans (mul_le_mul_right (le_mul_of_one_le_left zero_le one_le_two) _)

end Magnetic
