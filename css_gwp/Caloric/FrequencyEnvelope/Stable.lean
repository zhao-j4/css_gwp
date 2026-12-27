module

public import css_gwp.Caloric.FrequencyEnvelope.PhiDeriv
import css_gwp.Caloric.FrequencyEnvelope.Abstract
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.TraceMap
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Stability of the frequency envelope

The envelope of `FreqEnv` depends in a Lipschitz way on the data, in `L²_{ds/s}`
(`prop:env-stable`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open FreqEnv

/-- `ℓ²` norm of a perturbation, in the form used for the higher order parts. -/
private theorem sqrt_quad_le (a b a' b' x y : ℝ≥0∞) (ha : a ≤ a' + x) (hb : b ≤ b' + y) :
    (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) ≤ (a' ^ 2 + b' ^ 2) ^ (1 / 2 : ℝ) + (x + y) := by
  have h := sqrt_sum_sq_le (f := ![a, b]) (g := ![a', b']) (h := ![x, y]) fun i => by
    fin_cases i
    exacts [ha, hb]
  simpa [Fin.sum_univ_two] using h

/-- `|E^{1/2} - E'^{1/2}|`, one side. -/
private theorem higgs_sqrt_le (lam : ℝ) (X X' : FEConfig) :
    X.higgsEnergy lam ^ (1 / 2 : ℝ) ≤ X'.higgsEnergy lam ^ (1 / 2 : ℝ) +
      (distDφ X X' + eLpNorm (fun x => X.F x - X'.F x) 2 volume +
        ENNReal.ofReal (lam / 4) ^ (1 / 2 : ℝ) *
          eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖X'.φ x‖ ^ 2)) 2 volume) := by
  set w := ENNReal.ofReal (lam / 4) ^ (1 / 2 : ℝ) with hw
  set v : FEConfig → Fin 4 → ℝ≥0∞ := fun Y => ![eLpNorm (Y.Dφ 0) 2 volume,
    eLpNorm (Y.Dφ 1) 2 volume, eLpNorm Y.F 2 volume,
    w * eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume] with hv
  have hE : ∀ Y : FEConfig, Y.higgsEnergy lam ^ (1 / 2 : ℝ) =
      (∑ i, v Y i ^ 2) ^ (1 / 2 : ℝ) / 2 ^ (1 / 2 : ℝ) := by
    intro Y
    rw [FEConfig.higgsEnergy, ENNReal.div_rpow_of_nonneg _ _ (by norm_num)]
    congr 2
    simp only [hv, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val]
    rw [mul_pow, hw, rpow_half_sq]
  have htri : ∀ f g : Plane → ℝ, eLpNorm f 2 volume ≤
      eLpNorm g 2 volume + eLpNorm (fun x => f x - g x) 2 volume := by
    intro f g
    have h := eLpNorm_add_le (f := g) (g := fun x => f x - g x) (μ := volume) (p := 2) one_le_two
    have he : (g + fun x => f x - g x) = f := by
      funext x
      simp
    rwa [he] at h
  have htriC : ∀ f g : Plane → ℂ, eLpNorm f 2 volume ≤
      eLpNorm g 2 volume + eLpNorm (fun x => f x - g x) 2 volume := by
    intro f g
    have h := eLpNorm_add_le (f := g) (g := fun x => f x - g x) (μ := volume) (p := 2) one_le_two
    have he : (g + fun x => f x - g x) = f := by
      funext x
      simp
    rwa [he] at h
  set δ : Fin 4 → ℝ≥0∞ := ![eLpNorm (fun x => X.Dφ 0 x - X'.Dφ 0 x) 2 volume,
    eLpNorm (fun x => X.Dφ 1 x - X'.Dφ 1 x) 2 volume,
    eLpNorm (fun x => X.F x - X'.F x) 2 volume,
    w * eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖X'.φ x‖ ^ 2)) 2 volume] with hδ
  have h := sqrt_sum_sq_le (f := v X) (g := v X') (h := δ) fun i => by
    fin_cases i
    · exact htriC _ _
    · exact htriC _ _
    · exact htri _ _
    · refine (mul_le_mul' le_rfl (htri _ (fun x => 1 - ‖X'.φ x‖ ^ 2))).trans_eq ?_
      rw [mul_add]
      rfl
  have h2 : (1 : ℝ≥0∞) ≤ 2 ^ (1 / 2 : ℝ) := ENNReal.one_le_rpow one_le_two (by norm_num)
  rw [hE X, hE X']
  refine (ENNReal.div_le_div_right h _).trans ?_
  rw [ENNReal.add_div]
  refine add_le_add le_rfl ((ENNReal.div_le_div_left h2 _).trans ?_)
  rw [div_one]
  refine le_of_eq ?_
  simp only [hδ, Fin.sum_univ_four, distDφ, Fin.sum_univ_two, Matrix.cons_val]

/-- `log y ≤ 2 y^{1/2}` in the form `x log (1/x) ≤ 2 x^{1/2}`. -/
private theorem weight_log_le {S s : ℝ} (hs : 0 < s) (hsS : s ≤ S) :
    s / S * Real.log (S / s) ≤ 2 * (s / S) ^ (1 / 2 : ℝ) := by
  have hS : 0 < S := hs.trans_le hsS
  have hx : 0 < s / S := div_pos hs hS
  have hy : 0 < S / s := div_pos hS hs
  have h1 : Real.log (S / s) ≤ 2 * (S / s) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div hy.le (ε := 1 / 2) (by norm_num)
    linarith only [h]
  have h2 : s / S * (S / s) ^ (1 / 2 : ℝ) = (s / S) ^ (1 / 2 : ℝ) := by
    rw [show S / s = (s / S)⁻¹ by rw [inv_div], Real.inv_rpow hx.le]
    have h3 : (s / S) ^ (1 / 2 : ℝ) * (s / S) ^ (1 / 2 : ℝ) = s / S := by
      rw [← Real.rpow_add hx]
      norm_num
    have h4 : (s / S) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    rw [← div_eq_mul_inv, div_eq_iff h4, h3]
  refine (mul_le_mul_of_nonneg_left h1 hx.le).trans_eq ?_
  rw [← h2]
  ring

/-- `L²_{ds/s}` bounds for the differences of the components `s^{1/2} 𝐃_J φ`. -/
private theorem lintegral_pU_sub_le : ∃ M : ℝ≥0, ∀ (lam S : ℝ) (X X' : FEConfig)
    (A A' : HConn) (φ φ' : HPlane → ℂ) (R : ℝ≥0∞), 0 < lam →
    IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    eLpNorm (fun x => X.F x - X'.F x) 2 volume + jetDiff A A' 1 2 φ φ' S +
        ∑ m ∈ Finset.range 3,
          scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') ≤ R →
    ∀ J : Fin 2 → Fin 2, ∀ T, S < T → IsCaloricFlow T X A φ → IsCaloricFlow T X' A' φ' →
    ∫⁻ s in Ioo 0 S,
        (eLpNorm (fun x : Plane => pU A φ J (s, x) - pU A' φ' J (s, x)) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => s • fderiv ℝ (fun z => pU A φ J z - pU A' φ' J z) (s, x) es)
            2 volume ^ 2) * ENNReal.ofReal s⁻¹ ≤ M * R ^ 2 := by
  obtain ⟨K, hK⟩ := phi_smoothing
  obtain ⟨C, hC⟩ := covD_diff_log
  refine ⟨4 * (400 + 256 * C ^ 2 + 4 * 5184 * K ^ 2), fun lam S X X' A A' φ φ' R hlam h h' hR J
    T hT f f' => ?_⟩
  obtain ⟨hS, hS1, -, -, -⟩ := h.basic hlam
  obtain ⟨-, -, -, hD', -⟩ := h'.basic hlam
  obtain ⟨-, -, -, hD1'⟩ := hK lam S X' A' φ' hlam h'
  obtain ⟨hsup', -⟩ := hK lam S X' A' φ' hlam h'
  have hfl := h.toFlow
  have hfl' := h'.toFlow
  set dF := eLpNorm (fun x => X.F x - X'.F x) 2 volume with hdF
  set Jt := jetDiff A A' 1 2 φ φ' S with hJt
  set p2 := parNormDiff A A' (-(1 / 2)) 2 2 φ φ' with hp2
  set p4 := parNormDiff A A' (-(1 / 2)) 4 2 φ φ' with hp4
  set N3 := scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) 3 2 φ φ') with hN3
  have hsum : ∑ m ∈ Finset.range 3,
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') =
      scaleNorm (Ioo 0 S) 2 p2 + N3 + scaleNorm (Ioo 0 S) 2 p4 := by
    simp [Finset.sum_range_succ, hp2, hp4, hN3]
  rw [hsum] at hR
  have hdFR : dF ≤ R := (le_self_add.trans le_self_add).trans hR
  have hJN : Jt + dF + N3 ≤ R := by
    refine le_trans ?_ hR
    rw [add_comm Jt]
    exact add_le_add le_rfl (le_add_self.trans le_self_add)
  have hN2 : scaleNorm (Ioo 0 S) 2 p2 ≤ R :=
    (le_self_add.trans le_self_add).trans (le_add_self.trans hR)
  have hN4 : scaleNorm (Ioo 0 S) 2 p4 ≤ R := le_add_self.trans (le_add_self.trans hR)
  have hJ : List.ofFn J = [J 0, J 1] := by simp [List.ofFn_succ]
  have hIoo : ∀ s ∈ Ioo 0 S, s ∈ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans hT⟩
  have hv : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => pU A φ J (s, x) - pU A' φ' J (s, x)) 2 volume ≤ p2 s := by
    intro s hs
    have he : (fun x : Plane => pU A φ J (s, x) - pU A' φ' J (s, x)) =
        (s ^ (1 / 2 : ℝ)) • fun x : Plane => iterCovD A ex (List.ofFn J) φ (s, x) -
          iterCovD A' ex (List.ofFn J) φ' (s, x) := by
      funext x
      simp only [pU, wt, Pi.smul_apply, smul_sub]
    have h1 := word_diff_le_parNormDiff (A := A) (A' := A') (φ := φ) (φ' := φ') (n := 2)
      (List.ofFn J) (by simp) s
    have h2 : (-(1 / 2) + ((2 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
    rw [h2] at h1
    rw [he, eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    exact h1
  have hpt : ∀ s ∈ Ioo 0 S,
      (eLpNorm (fun x : Plane => pU A φ J (s, x) - pU A' φ' J (s, x)) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => s • fderiv ℝ (fun z => pU A φ J z - pU A' φ' J z) (s, x) es)
            2 volume ^ 2) * ENNReal.ofReal s⁻¹ ≤
        ((400 + 256 * C ^ 2 + 4 * 5184 * K ^ 2 : ℝ≥0) : ℝ≥0∞) *
          (p2 s ^ 2 * ENNReal.ofReal s⁻¹ + p4 s ^ 2 * ENNReal.ofReal s⁻¹ +
            R ^ 2 * (ENNReal.ofReal ((s / S) ^ (1 / 2 : ℝ)) * ENNReal.ofReal s⁻¹)) := by
    intro s hs
    have hsT := hIoo s hs
    have hx : 0 ≤ s / S := (div_pos hs.1 hS).le
    set v := ENNReal.ofReal ((s / S) ^ (1 / 2 : ℝ)) with hvdef
    have hv1 : v ≤ 1 := ENNReal.ofReal_le_one.2
      (Real.rpow_le_one hx ((div_le_one hS).2 hs.2.le) (by norm_num))
    have hv2 : v ^ 2 = ENNReal.ofReal (s / S) := by
      rw [hvdef, ← ENNReal.ofReal_pow (Real.rpow_nonneg hx _), ← Real.rpow_natCast,
        ← Real.rpow_mul hx]
      norm_num
    have hwF := weight_F_le hlam h hs.1
    have hQ' : ∑ l, eLpNorm (fun x : Plane => covD A' (ex l) φ' (s, x)) 2 volume ≤
        K * ∑ j, eLpNorm (X'.Dφ j) 2 volume := hD1' s hs
    have hword := sds_word_sub_le f f' hsT (J 0) (J 1) _ hQ'
    set Q := jetDiff A A' 1 2 φ φ' s with hQ
    -- the data difference of the magnetic field
    have hwdF : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (X.F - X'.F) 2 volume *
        ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) = 2 * v * dF := by
      have he : eLpNorm (X.F - X'.F) 2 volume = dF := rfl
      rw [he, mul_right_comm]
      congr 1
      rw [hvdef, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      rw [Real.rpow_neg hS.le, Real.div_rpow hs.1.le hS.le]
      ring
    have hp' : parNorm A' (-(1 / 2)) 2 2 φ' s ≤
        K * (4 * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ))) :=
      (hsup' s ⟨hs.1, hs.2.le⟩).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hD'))
    have hsrc : 8 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (X.F - X'.F) 2 volume) *
          parNorm A' (-(1 / 2)) 2 2 φ' s +
        4 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (X.F - X'.F) 2 volume) *
          (K * ∑ j, eLpNorm (X'.Dφ j) 2 volume) ≤ 72 * K * (v * dF) := by
      set w := ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (X.F - X'.F) 2 volume with hw
      set d := ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hd
      refine (add_le_add (mul_le_mul' le_rfl hp') (mul_le_mul' le_rfl
        (mul_le_mul' le_rfl hD'))).trans_eq ?_
      have e : 8 * w * (K * (4 * d)) + 4 * w * (K * d) = 36 * K * (w * d) := by ring
      rw [e, hwdF]
      ring
    have hX : eLpNorm (fun x : Plane => s • fderiv ℝ (fun z => pU A φ J z - pU A' φ' J z)
          (s, x) es) 2 volume ≤
        9 * p2 s + 2 * p4 s + 4 * (v * Q) + 72 * K * (v * dF) := by
      have hW := (contDiffOn_word f (List.ofFn J)).sub (contDiffOn_word f' (List.ofFn J))
      have he : (fun z => pU A φ J z - pU A' φ' J z) =
          wt (fun z => iterCovD A ex (List.ofFn J) φ z - iterCovD A' ex (List.ofFn J) φ' z) := by
        funext z
        simp only [pU, wt, smul_sub]
      rw [he]
      refine (eLpNorm_sds_wt_le hW hsT).trans ?_
      rw [← he]
      have h2 := hv s hs
      rw [hJ]
      refine (add_le_add h2 (hword.trans (add_le_add (add_le_add le_rfl (add_le_add
        (mul_le_mul' (mul_le_mul' le_rfl (hwF.trans hv1)) le_rfl)
        (mul_le_mul' (mul_le_mul' le_rfl hwF) le_rfl))) hsrc))).trans_eq ?_
      rw [← hp2, ← hp4]
      ring
    -- the lower order term
    have hvQ : (v * Q) ^ 2 ≤ 4 * C ^ 2 * (v * R ^ 2) := by
      set L := ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) with hL
      have hlog : 0 ≤ Real.log (S / s) := Real.log_nonneg ((one_le_div hs.1).2 hs.2.le)
      have hQle : Q ≤ C * ((Jt + dF) + L * N3) := by
        refine (hC lam S X X' A A' φ φ' s hlam h h' ⟨hs.1, hs.2.le⟩).trans ?_
        rw [add_right_comm (jetDiff A A' 1 2 φ φ' S), ← hJt, ← hdF]
        refine mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
        exact scaleNorm_mono_set (Ioo_subset_Ioo_left hs.1.le) _ _
      have hvL : (v * L) ^ 2 ≤ 2 * v := by
        have he : (v * L) ^ 2 = ENNReal.ofReal (s / S * Real.log (S / s)) := by
          rw [mul_pow, hv2, hL, ← ENNReal.ofReal_pow (Real.rpow_nonneg hlog _),
            ← Real.rpow_natCast, ← Real.rpow_mul hlog, ← ENNReal.ofReal_mul hx]
          norm_num
        rw [he, hvdef, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (weight_log_le hs.1 hs.2.le)
      have hvv : v ^ 2 ≤ v := by
        rw [sq]
        exact mul_le_of_le_one_left' hv1
      have h1 : (v * Q) ^ 2 ≤ (C : ℝ≥0∞) ^ 2 * (v * (Jt + dF) + v * L * N3) ^ 2 := by
        rw [← mul_pow]
        refine pow_le_pow_left' ((mul_le_mul' le_rfl hQle).trans_eq ?_) 2
        ring
      have h2 : (v * (Jt + dF) + v * L * N3) ^ 2 ≤ 4 * (v * R ^ 2) := by
        refine (sq_add_le _ _).trans ?_
        rw [mul_pow v, mul_pow (v * L)]
        refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' hvv le_rfl)
          (mul_le_mul' hvL le_rfl))).trans ?_
        have h34 : (Jt + dF) ^ 2 + N3 ^ 2 ≤ R ^ 2 := by
          refine le_trans ?_ (pow_le_pow_left' hJN 2)
          rw [add_sq (Jt + dF) N3]
          exact add_le_add le_self_add le_rfl
        have h5 : v * (Jt + dF) ^ 2 + 2 * v * N3 ^ 2 ≤ 2 * (v * R ^ 2) := by
          refine le_trans (b := 2 * v * ((Jt + dF) ^ 2 + N3 ^ 2)) ?_ ?_
          · rw [mul_add]
            exact add_le_add (mul_le_mul' (le_mul_of_one_le_left' one_le_two) le_rfl) le_rfl
          · rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h34)
        refine (mul_le_mul' le_rfl h5).trans_eq ?_
        ring
      refine h1.trans ((mul_le_mul' le_rfl h2).trans_eq ?_)
      ring
    have hvdF : (v * dF) ^ 2 ≤ v * R ^ 2 := by
      rw [mul_pow, sq v]
      exact mul_le_mul' (mul_le_of_le_one_left' hv1) (pow_le_pow_left' hdFR 2)
    have hsq : eLpNorm (fun x : Plane => pU A φ J (s, x) - pU A' φ' J (s, x)) 2 volume ^ 2 +
        eLpNorm (fun x : Plane => s • fderiv ℝ (fun z => pU A φ J z - pU A' φ' J z) (s, x) es)
          2 volume ^ 2 ≤
        ((400 + 256 * C ^ 2 + 4 * 5184 * K ^ 2 : ℝ≥0) : ℝ≥0∞) *
          (p2 s ^ 2 + p4 s ^ 2 + v * R ^ 2) := by
      have h4 : ∀ a b c d : ℝ≥0∞, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
        intro a b c d
        have h := sq_sum_le ![a, b, c, d]
        simpa [Fin.sum_univ_four] using h
      refine (add_le_add (pow_le_pow_left' (hv s hs) 2)
        ((pow_le_pow_left' hX 2).trans (h4 _ _ _ _))).trans ?_
      have e : p2 s ^ 2 + 4 * ((9 * p2 s) ^ 2 + (2 * p4 s) ^ 2 + (4 * (v * Q)) ^ 2 +
            (72 * K * (v * dF)) ^ 2) =
          325 * p2 s ^ 2 + 16 * p4 s ^ 2 + 64 * (v * Q) ^ 2 +
            4 * 5184 * K ^ 2 * (v * dF) ^ 2 := by ring
      rw [e]
      refine (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hvQ))
        (mul_le_mul' le_rfl hvdF)).trans ?_
      have e2 : 325 * p2 s ^ 2 + 16 * p4 s ^ 2 + 64 * (4 * C ^ 2 * (v * R ^ 2)) +
            4 * 5184 * K ^ 2 * (v * R ^ 2) =
          325 * p2 s ^ 2 + 16 * p4 s ^ 2 +
            (256 * C ^ 2 + 4 * 5184 * K ^ 2) * (v * R ^ 2) := by ring
      rw [e2]
      push_cast
      rw [mul_add, mul_add]
      refine add_le_add (add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' ?_ le_rfl))
        (mul_le_mul' ?_ le_rfl)
      · rw [add_assoc]
        exact le_trans (by norm_num) le_self_add
      · rw [add_assoc]
        exact le_trans (by norm_num) le_self_add
      · rw [add_assoc]
        exact le_add_self
    refine (mul_le_mul' hsq le_rfl).trans_eq ?_
    ring
  have hwm : AEMeasurable (fun s : ℝ => ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) :=
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable
  have hm2 : AEMeasurable p2 (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNormDiff hfl.ym.smooth hfl'.ym.smooth hfl.smooth hfl'.smooth _ _ _
  have hm4 : AEMeasurable p4 (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNormDiff hfl.ym.smooth hfl'.ym.smooth hfl.smooth hfl'.smooth _ _ _
  have hf2 : AEMeasurable (fun s => p2 s ^ 2 * ENNReal.ofReal s⁻¹)
      (volume.restrict (Ioo 0 S)) := (hm2.pow_const 2).mul hwm
  have hf4 : AEMeasurable (fun s => p4 s ^ 2 * ENNReal.ofReal s⁻¹)
      (volume.restrict (Ioo 0 S)) := (hm4.pow_const 2).mul hwm
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_add_left' (f := fun s => p2 s ^ 2 * ENNReal.ofReal s⁻¹ +
      p4 s ^ 2 * ENNReal.ofReal s⁻¹) (hf2.add hf4),
    lintegral_add_left' hf2,
    lintegral_const_mul'' _ (by fun_prop), lintegral_weight hS (by norm_num)]
  have i2 := lintegral_sq_le_of_scaleNorm hm2 hN2
  have i4 := lintegral_sq_le_of_scaleNorm hm4 hN4
  have h2 : ENNReal.ofReal (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [h2]
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add i2 i4) le_rfl)).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

/-- **Stability of the frequency envelope** (`prop:env-stable`). For finite `a, b`,
`(a - b) + (b - a)` is `|a - b|` in `[0, ∞]`. -/
theorem freqEnv_stable {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X X' : FEConfig)
    (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    scaleNorm (Ioo 0 S) 2 (fun s => (freqEnv lam S X A φ s - freqEnv lam S X' A' φ' s) +
        (freqEnv lam S X' A' φ' s - freqEnv lam S X A φ s)) ≤
      C * (eLpNorm (fun x => X.F x - X'.F x) 2 volume +
        eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖X'.φ x‖ ^ 2)) 2 volume + distDφ X X' +
        ∑ j, eLpNorm (fun x => X.dG j x - X'.dG j x) 2 volume + jetDiff A A' 1 2 φ φ' S +
        ∑ m ∈ Finset.range 3,
          scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ')) := by
  obtain ⟨M, hM⟩ := lintegral_pU_sub_le
  obtain ⟨K1, h1⟩ := gU_bounds
  obtain ⟨K3, h3⟩ := lintegral_maxEnv_sqrtSum_le
  set w : ℝ≥0 := (Real.toNNReal (lam / 4)) ^ (1 / 2 : ℝ) with hw
  set Ke : ℝ≥0 := 1 + w with hKe
  set Kt : ℝ≥0 := 18 * (K3 * (4 * K1 + 4 * M)) + 1000 * Ke ^ 2 with hKt
  refine ⟨Kt ^ (1 / 2 : ℝ), fun S X X' A A' φ φ' h h' => ?_⟩
  obtain ⟨hS, -⟩ := h.basic hlam
  set dF := eLpNorm (fun x => X.F x - X'.F x) 2 volume with hdF
  set dM := eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖X'.φ x‖ ^ 2)) 2 volume with hdM
  set dD := distDφ X X' with hdD
  set dG := ∑ j, eLpNorm (fun x => X.dG j x - X'.dG j x) 2 volume with hdG
  set Jt := jetDiff A A' 1 2 φ φ' S with hJt
  set N := ∑ m ∈ Finset.range 3,
    scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') with hN
  set R := dF + dM + dD + dG + Jt + N with hR
  have hFJN : dF + Jt + N ≤ R := by
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    exact (le_self_add.trans le_self_add).trans le_self_add
  have hdGR : dG ≤ R := (le_add_self.trans le_self_add).trans le_self_add
  have hdR : dD + dF + dM ≤ R := by
    have e : dD + dF + dM = dF + dM + dD := by ring
    rw [e]
    exact (le_self_add.trans le_self_add).trans le_self_add
  obtain ⟨T1, hT1, f1⟩ := h.flow
  obtain ⟨T2, hT2, f2⟩ := h'.flow
  set T := min T1 T2 with hTdef
  have hST : S < T := lt_min hT1 hT2
  have f := f1.mono (min_le_left T1 T2)
  have f' := f2.mono (min_le_right T1 T2)
  set u : (Fin 2 → Fin 2) ⊕ (Fin 2 → Fin 2) → HPlane → ℂ :=
    fun i z => fam X A φ i z - fam X' A' φ' i z with hu
  have huc : ∀ i, ContDiffOn ℝ ∞ (u i) (slab T) := fun i =>
    (contDiffOn_fam f i).sub (contDiffOn_fam f' i)
  set m := maxEnv S (vnorm u) with hm
  -- the integral of the envelope of the difference
  have hI : ∫⁻ s in Ioo 0 S, m s ^ 2 * ENNReal.ofReal s⁻¹ ≤
      (K3 * (4 * K1 + 4 * M) : ℝ≥0) * R ^ 2 := by
    refine (h3 S T hS hST u huc).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hg : ∀ J : Fin 2 → Fin 2, ∫⁻ s in Ioo 0 S,
        (eLpNorm (fun x : Plane => u (.inl J) (s, x)) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => s • fderiv ℝ (u (.inl J)) (s, x) es) 2 volume ^ 2) *
            ENNReal.ofReal s⁻¹ ≤ K1 * R ^ 2 := by
      intro J
      have hgm : MemLp (gd X (J 1) - gd X' (J 1)) 2 volume :=
        (memLp_gd X _).sub (memLp_gd X' _)
      have hn : eLpNorm (gd X (J 1) - gd X' (J 1)) 2 volume ≤ R := by
        have he : gd X (J 1) - gd X' (J 1) =
            fun x => ((X.dG (J 1) x - X'.dG (J 1) x : ℝ) : ℂ) := by
          funext x
          simp [gd]
        have he2 : eLpNorm (gd X (J 1) - gd X' (J 1)) 2 volume =
            eLpNorm (fun x => X.dG (J 1) x - X'.dG (J 1) x) 2 volume := by
          refine eLpNorm_congr_norm_ae hgm.aestronglyMeasurable
            ((X.memLp_dG _).sub (X'.memLp_dG _)).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [he]
          exact Complex.norm_real _
        rw [he2]
        refine le_trans ?_ hdGR
        exact Finset.single_le_sum (f := fun j => eLpNorm (fun x => X.dG j x - X'.dG j x)
          2 volume) (fun _ _ => zero_le) (Finset.mem_univ (J 1))
      have heq : ∀ s ∈ Ioo 0 S, ∀ x : Plane,
          u (.inl J) (s, x) = gU (gd X (J 1) - gd X' (J 1)) (J 0) (s, x) := by
        intro s hs x
        rw [gU_sub (memLp_gd X _) (memLp_gd X' _) (J 0) hs.1]
        rfl
      have hder : ∀ s ∈ Ioo 0 S, ∀ x : Plane, fderiv ℝ (u (.inl J)) (s, x) es =
          fderiv ℝ (gU (gd X (J 1) - gd X' (J 1)) (J 0)) (s, x) es := by
        intro s hs x
        have hev : u (.inl J) =ᶠ[𝓝 (s, x)] gU (gd X (J 1) - gd X' (J 1)) (J 0) := by
          filter_upwards [(isOpen_slab S).mem_nhds (mem_slab.2 hs)] with z hz
          exact heq z.1 (mem_slab.1 hz) z.2
        rw [hev.fderiv_eq]
      have hb := (h1 _ hgm (J 0) S).2
      refine le_trans (le_of_eq ?_) (hb.trans (mul_le_mul' le_rfl (pow_le_pow_left' hn 2)))
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp only [heq s hs, hder s hs]
    have hp : ∀ J : Fin 2 → Fin 2, ∫⁻ s in Ioo 0 S,
        (eLpNorm (fun x : Plane => u (.inr J) (s, x)) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => s • fderiv ℝ (u (.inr J)) (s, x) es) 2 volume ^ 2) *
            ENNReal.ofReal s⁻¹ ≤ M * R ^ 2 := fun J =>
      hM lam S X X' A A' φ φ' R hlam h h' hFJN J T hST f f'
    rw [Fintype.sum_sum_type]
    refine (add_le_add (Finset.sum_le_sum fun J _ => hg J)
      (Finset.sum_le_sum fun J _ => hp J)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  -- the difference of the higher order parts
  have hroot : ∀ (Y Y' : FEConfig) (B B' : HConn) (ψ ψ' : HPlane → ℂ),
      IsCaloricFlow T Y B ψ → IsCaloricFlow T Y' B' ψ' → ∀ r ∈ Ioc 0 S,
      (∀ i, eLpNorm (fun x : Plane => fam Y B ψ i (r, x)) 2 volume ≤
        eLpNorm (fun x : Plane => fam Y' B' ψ' i (r, x)) 2 volume +
          eLpNorm (fun x : Plane => u i (r, x)) 2 volume) →
      rootProfile Y B ψ r ≤ rootProfile Y' B' ψ' r + 3 * vnorm u r := by
    intro Y Y' B B' ψ ψ' _ _ r hr htri
    rw [rootProfile, rootProfile, energyProfile_eq Y B ψ hr.1, energyProfile_eq Y' B' ψ' hr.1]
    refine (sqrt_quad_le _ _ _ _ (∑ J, eLpNorm (fun x : Plane => u (.inl J) (r, x)) 2 volume)
      (∑ J, eLpNorm (fun x : Plane => u (.inr J) (r, x)) 2 volume) ?_ ?_).trans
      (add_le_add le_rfl ?_)
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun J _ => htri (.inl J)
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun J _ => htri (.inr J)
    · rw [← Fintype.sum_sum_type (fun i => eLpNorm (fun x : Plane => u i (r, x)) 2 volume)]
      set f := fun i => eLpNorm (fun x : Plane => u i (r, x)) 2 volume with hf
      have h2 : (∑ i, f i) ^ 2 ≤ 9 * ∑ i, f i ^ 2 := by
        refine (sq_sum_le f).trans (mul_le_mul' ?_ le_rfl)
        rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin]
        norm_num
      have h4 := ENNReal.rpow_le_rpow h2 (z := 1 / 2) (by norm_num)
      rw [sq_rpow_half, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        show (9 : ℝ≥0∞) = 3 ^ 2 by norm_num, sq_rpow_half] at h4
      exact h4
  have htri : ∀ r ∈ Ioc 0 S, ∀ i,
      eLpNorm (fun x : Plane => fam X A φ i (r, x)) 2 volume ≤
        eLpNorm (fun x : Plane => fam X' A' φ' i (r, x)) 2 volume +
          eLpNorm (fun x : Plane => u i (r, x)) 2 volume ∧
      eLpNorm (fun x : Plane => fam X' A' φ' i (r, x)) 2 volume ≤
        eLpNorm (fun x : Plane => fam X A φ i (r, x)) 2 volume +
          eLpNorm (fun x : Plane => u i (r, x)) 2 volume := by
    intro r hr i
    constructor
    · have h := eLpNorm_add_le (f := fun x : Plane => fam X' A' φ' i (r, x))
        (g := fun x : Plane => u i (r, x)) (μ := volume) (p := 2) one_le_two
      have he : ((fun x : Plane => fam X' A' φ' i (r, x)) + fun x : Plane => u i (r, x)) =
          fun x => fam X A φ i (r, x) := by
        funext x
        simp [hu]
      rwa [he] at h
    · have h := eLpNorm_sub_le (f := fun x : Plane => fam X A φ i (r, x))
        (g := fun x : Plane => u i (r, x)) (μ := volume) (p := 2) one_le_two
      have he : ((fun x : Plane => fam X A φ i (r, x)) - fun x : Plane => u i (r, x)) =
          fun x => fam X' A' φ' i (r, x) := by
        funext x
        simp [hu]
      rwa [he] at h
  set E := X.higgsEnergy lam ^ (1 / 2 : ℝ) with hE
  set E' := X'.higgsEnergy lam ^ (1 / 2 : ℝ) with hE'
  set e := (Ke : ℝ≥0∞) * R with he
  have hwe : ENNReal.ofReal (lam / 4) ^ (1 / 2 : ℝ) = (w : ℝ≥0∞) := by
    rw [hw, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    rfl
  have hee : ∀ a b : ℝ≥0∞, a ≤ b + (dD + dF + w * dM) → a ≤ b + e := by
    intro a b hab
    refine hab.trans (add_le_add le_rfl ?_)
    rw [he, hKe, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine add_le_add ((le_self_add).trans hdR) (mul_le_mul' le_rfl (le_add_self.trans hdR))
  have hEE : E ≤ E' + e := hee _ _ (by
    have h := higgs_sqrt_le lam X X'
    rwa [hwe] at h)
  have hE'E : E' ≤ E + e := hee _ _ (by
    have h := higgs_sqrt_le lam X' X
    rw [hwe] at h
    have s1 : distDφ X' X = dD := by
      rw [hdD]
      exact Finset.sum_congr rfl fun j _ => eLpNorm_sub_comm _ _ _ _
    have s2 : eLpNorm (fun x => X'.F x - X.F x) 2 volume = dF :=
      eLpNorm_sub_comm _ _ _ _
    have s3 : eLpNorm (fun x => (1 - ‖X'.φ x‖ ^ 2) - (1 - ‖X.φ x‖ ^ 2)) 2 volume = dM :=
      eLpNorm_sub_comm _ _ _ _
    rwa [s1, s2, s3] at h)
  set t : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((s / S) ^ (1 / 1000 : ℝ)) with ht
  have hside : ∀ (f g : ℝ → ℝ≥0∞) (a b : ℝ≥0∞) (s : ℝ),
      (∀ r ∈ Ioc 0 S, f r ≤ g r + 3 * vnorm u r) → a ≤ b + e →
      maxEnv S f s + t s * a ≤ maxEnv S g s + t s * b + (3 * m s + t s * e) := by
    intro f g a b s hfg hab
    refine (add_le_add (maxEnv_le_mul_add hfg) (mul_le_mul' le_rfl hab)).trans_eq ?_
    rw [← hm]
    ring
  have hd : ∀ s ∈ Ioo 0 S, (freqEnv lam S X A φ s - freqEnv lam S X' A' φ' s) +
      (freqEnv lam S X' A' φ' s - freqEnv lam S X A φ s) ≤ 3 * m s + t s * e := by
    intro s _
    have a1 : freqEnv lam S X A φ s ≤ freqEnv lam S X' A' φ' s + (3 * m s + t s * e) :=
      hside _ _ _ _ s (fun r hr => hroot X X' A A' φ φ' f f' r hr fun i => (htri r hr i).1) hEE
    have a2 : freqEnv lam S X' A' φ' s ≤ freqEnv lam S X A φ s + (3 * m s + t s * e) :=
      hside _ _ _ _ s (fun r hr => hroot X' X A' A φ' φ f' f r hr fun i => (htri r hr i).2) hE'E
    rcases le_total (freqEnv lam S X A φ s) (freqEnv lam S X' A' φ' s) with hle | hle
    · rw [tsub_eq_zero_of_le hle, zero_add]
      exact tsub_le_iff_left.2 a2
    · rw [tsub_eq_zero_of_le hle, add_zero]
      exact tsub_le_iff_left.2 a1
  have hfm : ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ),
      AEMeasurable (freqEnv lam S Y B ψ) (volume.restrict (Ioo 0 S)) := by
    intro Y B ψ
    have htm : Measurable fun s : ℝ => ENNReal.ofReal ((s / S) ^ (1 / 1000 : ℝ)) := by
      fun_prop
    exact (aemeasurable_maxEnv S _).add (htm.aemeasurable.mul_const _)
  have hdm : AEMeasurable (fun s => (freqEnv lam S X A φ s - freqEnv lam S X' A' φ' s) +
      (freqEnv lam S X' A' φ' s - freqEnv lam S X A φ s)) (volume.restrict (Ioo 0 S)) :=
    ((hfm X A φ).sub (hfm X' A' φ')).add ((hfm X' A' φ').sub (hfm X A φ))
  rw [scaleNorm_two_eq hdm]
  have hwm : AEMeasurable (fun s : ℝ => ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) :=
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable
  have hsq : ∫⁻ s in Ioo 0 S, ((freqEnv lam S X A φ s - freqEnv lam S X' A' φ' s) +
        (freqEnv lam S X' A' φ' s - freqEnv lam S X A φ s)) ^ 2 * ENNReal.ofReal s⁻¹ ≤
      Kt * R ^ 2 := by
    have hpt : ∀ s ∈ Ioo 0 S, ((freqEnv lam S X A φ s - freqEnv lam S X' A' φ' s) +
          (freqEnv lam S X' A' φ' s - freqEnv lam S X A φ s)) ^ 2 * ENNReal.ofReal s⁻¹ ≤
        18 * (m s ^ 2 * ENNReal.ofReal s⁻¹) +
          2 * e ^ 2 * (ENNReal.ofReal ((s / S) ^ (1 / 500 : ℝ)) * ENNReal.ofReal s⁻¹) := by
      intro s hs
      have hx : 0 ≤ s / S := (div_pos hs.1 hS).le
      have ht2 : t s ^ 2 = ENNReal.ofReal ((s / S) ^ (1 / 500 : ℝ)) := by
        rw [ht]
        dsimp only
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx _), ← Real.rpow_natCast,
          ← Real.rpow_mul hx]
        norm_num
      refine (mul_le_mul' (pow_le_pow_left' (hd s hs) 2) le_rfl).trans ?_
      refine (mul_le_mul' (sq_add_le _ _) le_rfl).trans_eq ?_
      rw [mul_pow (t s), ht2]
      ring
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
    have hmm : AEMeasurable (fun s => 18 * (m s ^ 2 * ENNReal.ofReal s⁻¹))
        (volume.restrict (Ioo 0 S)) :=
      (((aemeasurable_maxEnv S _).pow_const 2).mul hwm).const_mul _
    have hefin : e ^ 2 = (Ke : ℝ≥0∞) ^ 2 * R ^ 2 := by rw [he, mul_pow]
    rw [lintegral_add_left' hmm, lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul'' _ (by fun_prop), lintegral_weight hS (by norm_num)]
    have h500 : ENNReal.ofReal (1 / 500 : ℝ)⁻¹ = 500 := by norm_num
    rw [h500]
    refine (add_le_add (mul_le_mul' le_rfl hI) le_rfl).trans_eq ?_
    rw [hefin, hKt]
    push_cast
    ring
  refine (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half,
    ← ENNReal.coe_rpow_of_nonneg _ (by norm_num)]

end Magnetic
