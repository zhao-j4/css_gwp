module

public import css_gwp.Magnetic.Heat.Strichartz
public import css_gwp.Magnetic.Parabolic.Norms

/-!
# Smoothing and parabolic Strichartz estimates for `e^{sΔ}`

The two basic estimates for the linear heat propagator on `ℝ²`:

* `heat_smoothing`: `s^{1/q - 1/p + n/2} ‖∇^{(n)} e^{sΔ} u‖_p ≤ C ‖u‖_q` for `1 ≤ q ≤ p ≤ ∞`;
* `heat_strichartz`: `s ↦ s^{1/2 - 1/p + n/2} ‖∇^{(n)} e^{sΔ} u‖_p` belongs to `L²(ds/s)` with norm
  at most `C ‖u‖₂`, for `p ≥ 2` and `(p, n) ≠ (2, 0)`.

For `n ≥ 1` the second estimate follows from the dissipation estimate and smoothing over time
`s/2`; for `n = 0`, `p > 2` it follows from Hardy's inequality in `L²(ds/s)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- **Parabolic smoothing** for `e^{sΔ}`:
`s^{1/q - 1/p + n/2} ‖∇^{(n)} e^{sΔ} u₀‖_p ≤ C ‖u₀‖_q` for `1 ≤ q ≤ p ≤ ∞`. -/
theorem heat_smoothing (n : ℕ) : ∃ C : ℝ≥0, ∀ (p q : ℝ≥0∞) (u₀ : Plane → ℂ) (s : ℝ), 1 ≤ q → q ≤ p →
    MemLp u₀ q volume → 0 < s →
    ENNReal.ofReal (s ^ ((q⁻¹).toReal - (p⁻¹).toReal + n / 2)) * gradNorm n p (heat s u₀) ≤
      C * eLpNorm u₀ q volume := by
  obtain ⟨C, hC⟩ := Heat.eLpNorm_iterD_heat_le (F := ℂ) n
  refine ⟨2 ^ n * C, fun p q u s hq hqp hu hs => ?_⟩
  set b : ℝ := (q⁻¹).toReal - (p⁻¹).toReal + n / 2 with hb
  have h1 : ∀ J : Fin n → Fin 2, eLpNorm (iterD e (List.ofFn J) (heat s u)) p volume ≤
      C * ENNReal.ofReal (s ^ (-b)) * eLpNorm u q volume := by
    intro J
    have h := hC (List.ofFn J) List.length_ofFn p q u s hq hqp hu hs
    rwa [show -((q⁻¹).toReal - (p⁻¹).toReal) - (n : ℝ) / 2 = -b by rw [hb]; ring] at h
  have h2 : ENNReal.ofReal (s ^ b) * ENNReal.ofReal (s ^ (-b)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc ENNReal.ofReal (s ^ b) * gradNorm n p (heat s u)
      ≤ ENNReal.ofReal (s ^ b) * ∑ _J : Fin n → Fin 2,
          C * ENNReal.ofReal (s ^ (-b)) * eLpNorm u q volume := by
        unfold gradNorm; gcongr with J; exact h1 J
    _ = (ENNReal.ofReal (s ^ b) * ENNReal.ofReal (s ^ (-b))) *
          (2 ^ n * C * eLpNorm u q volume) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = _ := by rw [h2, one_mul]; push_cast; rfl

namespace Heat

/-- `Σ_j ‖∂_j e^{(s/2)Δ} u‖₂`, the quantity controlled by the dissipation estimate. -/
private noncomputable def dissip (u : Plane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∑ j : Fin 2, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume

/-- A function bounded by `C s^{1/2} Σ_j ‖∂_j e^{(s/2)Δ} u‖₂` belongs to `L²(ds/s)`. -/
private lemma lintegral_sq_le_of_le_dissip {u : Plane → ℂ} (hu : MemLp u 2 volume) (C : ℝ≥0)
    {g : ℝ → ℝ≥0∞}
    (h : ∀ s, 0 < s → g s ≤ C * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * dissip u s)) :
    ∫⁻ s in Ioi (0 : ℝ), g s ^ 2 * ENNReal.ofReal s⁻¹ ≤
      (C : ℝ≥0∞) ^ 2 * 4 * eLpNorm u 2 volume ^ 2 := by
  have h1 : ∀ s ∈ Ioi (0 : ℝ), g s ^ 2 * ENNReal.ofReal s⁻¹ ≤
      (C : ℝ≥0∞) ^ 2 * 2 * ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2 := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have h2 : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) ^ 2 * ENNReal.ofReal s⁻¹ = 1 := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.sqrt_eq_rpow, Real.sq_sqrt hs0.le, mul_inv_cancel₀ hs0.ne', ENNReal.ofReal_one]
    have h3 : dissip u s ^ 2 ≤
        2 * ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2 := by
      have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 2))
        (fun j => eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume) (p := 2) one_le_two
      norm_num at this
      rw [dissip, Fin.sum_univ_two, Fin.sum_univ_two]
      exact this
    calc g s ^ 2 * ENNReal.ofReal s⁻¹
        ≤ (C * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * dissip u s)) ^ 2 * ENNReal.ofReal s⁻¹ := by
          gcongr; exact h s hs0
      _ = (C : ℝ≥0∞) ^ 2 * dissip u s ^ 2 *
            (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) ^ 2 * ENNReal.ofReal s⁻¹) := by ring
      _ ≤ (C : ℝ≥0∞) ^ 2 *
            (2 * ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2) := by
          rw [h2, mul_one]; gcongr
      _ = _ := by ring
  calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), (C : ℝ≥0∞) ^ 2 * 2 *
        ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2 :=
        setLIntegral_mono' measurableSet_Ioi h1
    _ = (C : ℝ≥0∞) ^ 2 * 2 * ∫⁻ s in Ioi (0 : ℝ),
        ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2 :=
        lintegral_const_mul' _ _ (by finiteness)
    _ ≤ (C : ℝ≥0∞) ^ 2 * 2 * (2 * eLpNorm u 2 volume ^ 2) := by
        gcongr; exact lintegral_dissipation_le hu
    _ = _ := by ring

/-- `(s/2)^{-b} ≤ 2^m s^{-b}` for `b ≤ m`. -/
private lemma half_rpow_neg_le {s b : ℝ} (hs : 0 < s) {m : ℕ} (hb : b ≤ m) :
    (s / 2) ^ (-b) ≤ 2 ^ m * s ^ (-b) := by
  rw [Real.div_rpow hs.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm,
    ← Real.rpow_natCast]
  gcongr
  exact one_le_two

/-- Smoothing from `L²` over time `s/2` applied to `∂_j e^{(s/2)Δ} u`: the word `J ++ [j]` at time
`s` is bounded in `L^p` by `s^{-(1/2 - 1/p) - |J|/2} ‖∂_j e^{(s/2)Δ} u‖₂`. -/
private lemma eLpNorm_iterD_snoc_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = m →
    ∀ (j : Fin 2) (p : ℝ≥0∞) (u : Plane → ℂ) (s : ℝ), 2 ≤ p → MemLp u 2 volume → 0 < s →
    eLpNorm (iterD e (J ++ [j]) (heat s u)) p volume ≤
      C * ENNReal.ofReal (s ^ (-(2⁻¹ - (p⁻¹).toReal + m / 2))) * dissip u s := by
  obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := ℂ) m
  refine ⟨C * 2 ^ (m + 1), fun J hJ j p u s hp hu hs => ?_⟩
  have hs2 : 0 < s / 2 := by positivity
  set v := iterD e [j] (heat (s / 2) u) with hv
  have hvm : MemLp v 2 volume := memLp_iterD_heat [j] one_le_two le_rfl hu hs2
  have h1 : iterD e (J ++ [j]) (heat s u) = iterD e J (heat (s / 2) v) := by
    rw [iterD_append, hv, ← iterD_heat_add [j] one_le_two hu hs2 hs2, add_halves]
  set b : ℝ := 2⁻¹ - (p⁻¹).toReal + m / 2 with hb
  have h2 := hC J hJ p 2 v (s / 2) one_le_two hp hvm hs2
  rw [show -(((2 : ℝ≥0∞)⁻¹).toReal - (p⁻¹).toReal) - (m : ℝ) / 2 = -b by
    rw [hb, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring] at h2
  have h3 : (s / 2) ^ (-b) ≤ 2 ^ (m + 1) * s ^ (-b) := by
    refine half_rpow_neg_le hs ?_
    have h4 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
    have h5 : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    rw [hb]; linarith
  rw [h1]
  refine h2.trans ?_
  calc (C : ℝ≥0∞) * ENNReal.ofReal ((s / 2) ^ (-b)) * eLpNorm v 2 volume
      ≤ C * ENNReal.ofReal (2 ^ (m + 1) * s ^ (-b)) * dissip u s := by
        gcongr
        exact Finset.single_le_sum (f := fun i => eLpNorm (iterD e [i] (heat (s / 2) u)) 2 volume)
          (fun _ _ => zero_le) (Finset.mem_univ j)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat]
        push_cast
        ring

/-- The `L²(ds/s)` estimate for one word of length `n ≥ 1`. -/
private lemma lintegral_word_succ_le (m : ℕ) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = m + 1 → ∀ u : Plane → ℂ, MemLp u 2 volume →
      ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + (m + 1 : ℕ) / 2)) *
        eLpNorm (iterD e J (heat s u)) p volume) ^ 2 * ENNReal.ofReal s⁻¹ ≤
          C * eLpNorm u 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := eLpNorm_iterD_snoc_le m
  refine ⟨C ^ 2 * 4, fun J hJ u hu => ?_⟩
  obtain ⟨J', j, rfl⟩ : ∃ J' j, J = J' ++ [j] := by
    rcases J.eq_nil_or_concat with rfl | ⟨J', j, rfl⟩
    · simp at hJ
    · exact ⟨J', j, List.concat_eq_append ..⟩
  have hJ' : J'.length = m := by simpa using hJ
  refine (lintegral_sq_le_of_le_dissip hu C fun s hs => ?_).trans_eq (by push_cast; rfl)
  refine (mul_le_mul_right (hC J' hJ' j p u s hp hu hs) _).trans_eq ?_
  have h1 : ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + (m + 1 : ℕ) / 2)) *
      ENNReal.ofReal (s ^ (-(2⁻¹ - (p⁻¹).toReal + m / 2))) =
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs]
    congr 2; push_cast; ring
  rw [← h1]; ring

/-- The `L²(ds/s)` estimate without derivatives, for `p > 2`. -/
private lemma lintegral_word_zero_le {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ u : Plane → ℂ, MemLp u 2 volume →
      ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal)) *
        eLpNorm (heat s u) p volume) ^ 2 * ENNReal.ofReal s⁻¹ ≤ C * eLpNorm u 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := eLpNorm_iterD_snoc_le 1
  set a : ℝ := 1 / 2 - (p⁻¹).toReal with ha_def
  have ha : 0 < a := by
    have h1 : (p⁻¹).toReal < 2⁻¹ := by
      simpa using (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.2 (zero_lt_two.trans hp).ne')
        (by simp)).2 (ENNReal.inv_lt_inv.2 hp)
    rw [ha_def]; linarith
  refine ⟨(a⁻¹).toNNReal ^ 2 * ((C * 2) ^ 2 * 4), fun u hu => ?_⟩
  have hau := heatAdm_of_memLp one_le_two hu
  set G : ℝ → ℝ≥0∞ := fun t => ∑ j : Fin 2, eLpNorm (iterD e [j, j] (heat t u)) p volume with hG
  have hGm : AEMeasurable G (volume.restrict (Ioi 0)) :=
    Finset.aemeasurable_fun_sum _ fun j _ => aemeasurable_eLpNorm_iterD_heat hau [j, j] p
  have hA : ∀ s, 0 < s → eLpNorm (heat s u) p volume ≤ ∫⁻ t in Ioi s, G t := by
    intro s hs
    refine (eLpNorm_heat_le_lintegral hu hp.le hs).trans
      (setLIntegral_mono' measurableSet_Ioi fun t _ => ?_)
    have h1 : lapHeat u t = ∑ j, iterD e [j, j] (heat t u) := by
      funext x; simp [lapHeat]
    rw [h1]
    exact eLpNorm_sum_le (one_le_two.trans hp.le)
  refine (lintegral_hardy_le ha hGm hA).trans ?_
  have h2 : ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (t ^ (a + 1)) * G t) ^ 2 * ENNReal.ofReal t⁻¹ ≤
      ((C * 2 : ℝ≥0) : ℝ≥0∞) ^ 2 * 4 * eLpNorm u 2 volume ^ 2 := by
    refine lintegral_sq_le_of_le_dissip hu (C * 2) fun t ht => ?_
    have h3 : G t ≤ ∑ _j : Fin 2,
        C * ENNReal.ofReal (t ^ (-(a + 1 / 2))) * dissip u t := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := hC [j] rfl j p u t hp.le hu ht
      rwa [show (2 : ℝ)⁻¹ - (p⁻¹).toReal + ((1 : ℕ) : ℝ) / 2 = a + 1 / 2 by
        rw [ha_def]; push_cast; ring] at h
    have h4 : ENNReal.ofReal (t ^ (a + 1)) * ENNReal.ofReal (t ^ (-(a + 1 / 2))) =
        ENNReal.ofReal (t ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht]
      congr 2; ring
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← h4]
    push_cast
    ring
  have h5 : ENNReal.ofReal a⁻¹ = ((a⁻¹).toNNReal : ℝ≥0∞) := rfl
  rw [h5]
  refine (mul_le_mul_right h2 _).trans_eq ?_
  push_cast
  ring

/-- The `L²(ds/s)` estimate for one word, for `p ≥ 2` and `(p, |J|) ≠ (2, 0)`. -/
private lemma scaleNorm_word_le (n : ℕ) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpn : ¬(p = 2 ∧ n = 0)) :
    ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = n → ∀ u : Plane → ℂ, MemLp u 2 volume →
      scaleNorm (Ioi 0) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) *
        eLpNorm (iterD e J (heat s u)) p volume) ≤ C * eLpNorm u 2 volume := by
  have key : ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = n → ∀ u : Plane → ℂ, MemLp u 2 volume →
      ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) *
        eLpNorm (iterD e J (heat s u)) p volume) ^ 2 * ENNReal.ofReal s⁻¹ ≤
          C * eLpNorm u 2 volume ^ 2 := by
    cases n with
    | zero =>
      obtain ⟨C, hC⟩ := lintegral_word_zero_le (lt_of_le_of_ne hp fun h => hpn ⟨h.symm, rfl⟩)
      refine ⟨C, fun J hJ u hu => ?_⟩
      obtain rfl := List.length_eq_zero_iff.1 hJ
      simpa [iterD] using hC u hu
    | succ m => exact lintegral_word_succ_le m hp
  obtain ⟨C, hC⟩ := key
  refine ⟨C ^ (1 / 2 : ℝ), fun J hJ u hu => ?_⟩
  have hau := heatAdm_of_memLp one_le_two hu
  rw [scaleNorm_two_eq ((by fun_prop : AEMeasurable (fun s : ℝ =>
    ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2))) (volume.restrict (Ioi 0))).fun_mul
      (aemeasurable_eLpNorm_iterD_heat hau J p))]
  refine (ENNReal.rpow_le_rpow (hC J hJ u hu) (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.coe_rpow_of_nonneg _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end Heat

/-- **Parabolic "Strichartz" estimate** for `e^{sΔ}`: for `p ≥ 2` and `(p, n) ≠ (2, 0)`,
`‖s^{1/2 - 1/p} (s^{1/2} ∇)^{(n)} e^{sΔ} u₀‖_{L²_{ds/s} L^p_x} ≤ C ‖u₀‖₂`. -/
theorem heat_strichartz (n : ℕ) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpn : ¬(p = 2 ∧ n = 0)) :
    ∃ C : ℝ≥0, ∀ u₀ : Plane → ℂ, MemLp u₀ 2 volume →
    scaleNorm (Ioi 0) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 - (p⁻¹).toReal + n / 2)) *
      gradNorm n p (heat s u₀)) ≤ C * eLpNorm u₀ 2 volume := by
  obtain ⟨C, hC⟩ := Heat.scaleNorm_word_le n hp hpn
  refine ⟨2 ^ n * C, fun u hu => ?_⟩
  simp only [gradNorm, Finset.mul_sum]
  refine (scaleNorm_sum_le one_le_two _ _).trans ?_
  refine (Finset.sum_le_sum fun J _ => hC (List.ofFn J) List.length_ofFn u hu).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end Magnetic
