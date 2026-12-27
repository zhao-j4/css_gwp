module

public import css_gwp.Magnetic.Heat.HeatBounds

/-!
# Iterated derivatives of `e^{sΔ}`

For a word `J` the function `∂_J e^{sΔ} u` is `heatOp (kernWord J) u s`; in particular it is jointly
smooth in `(s, x)`. Derivatives commute with the propagator (`iterD_heat_add`), and
`‖∂_J e^{sΔ} u‖_p ≤ C s^{-(1/q - 1/p) - |J|/2} ‖u‖_q` for `1 ≤ q ≤ p ≤ ∞`, with `C` depending on the
length of `J` only (`eLpNorm_iterD_heat_le`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Heat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}

/-- The polynomial representing `∂_J`. -/
@[expose] noncomputable def kernWord : List (Fin 2) → MvPolynomial (Fin 3) ℝ
  | [] => 1
  | j :: J => kernDx j (kernWord J)

theorem fderiv_heatOp_apply [CompleteSpace F] (hf : HeatAdm f) (P : MvPolynomial (Fin 3) ℝ)
    {t : ℝ} (ht : 0 < t) (x : Plane) (j : Fin 2) :
    fderiv ℝ (heatOp P f t) x (e j) = heatOp (kernDx j P) f t x := by
  rw [(hasFDerivAt_heatOp_space hf P ht x).fderiv, _root_.sum_apply]
  have h : ∀ i : Fin 2, (e j : Plane) i = if i = j then 1 else 0 := fun i => by
    simp [e]
  simp [h]

/-- `∂_J e^{tΔ} f = heatOp (kernWord J) f t`. -/
theorem iterD_heat_eq [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t)
    (J : List (Fin 2)) : iterD e J (heat t f) = heatOp (kernWord J) f t := by
  induction J with
  | nil => exact funext fun x => (heatOp_one f t x).symm
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J (heat t f)) x (e j) = _
    rw [ih]
    exact fderiv_heatOp_apply hf _ ht x j

/-- `(s, x) ↦ ∂_J e^{sΔ} f(x)` is smooth on `s > 0`. -/
theorem contDiffOn_iterD_heat [CompleteSpace F] (hf : HeatAdm f) (J : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Plane => iterD e J (heat q.1 f) q.2) (Ioi 0 ×ˢ univ) :=
  (contDiffOn_heatOp hf (kernWord J)).congr fun q hq => congrFun (iterD_heat_eq hf hq.1 J) q.2

theorem contDiff_iterD_heat [CompleteSpace F] (hf : HeatAdm f) (J : List (Fin 2)) {t : ℝ}
    (ht : 0 < t) : ContDiff ℝ ∞ (iterD e J (heat t f)) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_iterD_heat hf J).comp (contDiff_prodMk_right t).contDiffOn
    fun x _ => ⟨ht, mem_univ x⟩

theorem iterD_append {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J J' : List (Fin 2)) (u : Plane → G) : iterD e (J ++ J') u = iterD e J (iterD e J' u) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e (J ++ J') u) x (e j) = fderiv ℝ (iterD e J (iterD e J' u)) x (e j)
    rw [ih]

/-- A continuous function is bounded pointwise by its `L^∞` norm. -/
theorem eNorm_le_eLpNorm_top {G : Type*} [NormedAddCommGroup G] {u : Plane → G}
    (hu : Continuous u) (x : Plane) : ‖u x‖ₑ ≤ eLpNorm u ⊤ volume := by
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
  by_contra! h
  have h1 : IsOpen {y | eLpNormEssSup u volume < ‖u y‖ₑ} :=
    isOpen_lt continuous_const hu.eNorm
  have h2 : volume {y | eLpNormEssSup u volume < ‖u y‖ₑ} = 0 := by
    have := ae_le_eLpNormEssSup (f := u) (μ := (volume : Measure Plane))
    simpa [ae_iff] using this
  exact (h1.measure_pos volume ⟨x, h⟩).ne' h2

theorem norm_fderiv_le_of_forall {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : Plane →L[ℝ] G) {K : ℝ} (h : ∀ j, ‖L (e j)‖ ≤ K) : ‖L‖ ≤ 2 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0)
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = ∑ j : Fin 2, v j • e j := by
    ext i
    fin_cases i <;> simp [e]
  have hvj : ∀ j, ‖v j‖ ≤ ‖v‖ := fun j => PiLp.norm_apply_le v j
  calc ‖L v‖ = ‖∑ j : Fin 2, v j • L (e j)‖ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
    _ ≤ ∑ j : Fin 2, ‖v j • L (e j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, ‖v‖ * K := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        exact mul_le_mul (hvj j) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = 2 * K * ‖v‖ := by simp; ring

/-- The induction step in the smoothing estimate: from order `n` to order `n + 1`. -/
private lemma smoothing_step {s a : ℝ} (hs : 0 < s) (ha1 : a ≤ 1) (n : ℕ)
    (C : ℝ≥0) (N : ℝ≥0∞) :
    ENNReal.ofReal (2 * (s / 2) ^ (-(1 / 2) - (0 : ℝ))) *
        (C * ENNReal.ofReal ((s / 2) ^ (-a - n / 2)) * N) ≤
      ((C * 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (s ^ (-a - (n + 1 : ℕ) / 2)) * N := by
  have h1 : (2 : ℝ) * (s / 2) ^ (-(1 / 2) - (0 : ℝ)) * (s / 2) ^ (-a - (n : ℝ) / 2) ≤
      2 ^ (n + 3) * s ^ (-a - ((n + 1 : ℕ) : ℝ) / 2) := by
    rw [mul_assoc, ← Real.rpow_add (by positivity), Real.div_rpow hs.le (by norm_num),
      show -(1 / 2) - (0 : ℝ) + (-a - (n : ℝ) / 2) = -a - ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring]
    have h2 : ((2 : ℝ) ^ (-a - ((n + 1 : ℕ) : ℝ) / 2))⁻¹ ≤ 2 ^ (n + 2) := by
      rw [← Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have h3 : 0 ≤ s ^ (-a - ((n + 1 : ℕ) : ℝ) / 2) := by positivity
    calc _ = 2 * (s ^ (-a - ((n + 1 : ℕ) : ℝ) / 2) *
          ((2 : ℝ) ^ (-a - ((n + 1 : ℕ) : ℝ) / 2))⁻¹) := by rw [div_eq_mul_inv]
      _ ≤ 2 * (s ^ (-a - ((n + 1 : ℕ) : ℝ) / 2) * 2 ^ (n + 2)) := by gcongr
      _ = _ := by ring
  calc _ = (C : ℝ≥0∞) * (ENNReal.ofReal (2 * (s / 2) ^ (-(1 / 2) - (0 : ℝ))) *
        ENNReal.ofReal ((s / 2) ^ (-a - (n : ℝ) / 2))) * N := by ring
    _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal (2 ^ (n + 3)) *
        ENNReal.ofReal (s ^ (-a - ((n + 1 : ℕ) : ℝ) / 2))) * N := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        push_cast
        simp only [ENNReal.ofReal_ofNat]
        ring

private lemma inv_sub_le_one {q p : ℝ≥0∞} (hq : 1 ≤ q) : (q⁻¹).toReal - (p⁻¹).toReal ≤ 1 := by
  have h1 : (q⁻¹).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hq)
  have h3 : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  linarith

/-- The two statements proved together by induction on the order of the derivative. -/
private theorem smoothing_aux [CompleteSpace F] (n : ℕ) :
    (∀ (J : List (Fin 2)), J.length = n → ∀ (q : ℝ≥0∞) (u : Plane → F), 1 ≤ q → MemLp u q volume →
      ∀ t s : ℝ, 0 < t → 0 < s → iterD e J (heat (t + s) u) = heat t (iterD e J (heat s u))) ∧
    ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = n → ∀ (p q : ℝ≥0∞) (u : Plane → F) (s : ℝ),
      1 ≤ q → q ≤ p → MemLp u q volume → 0 < s →
      eLpNorm (iterD e J (heat s u)) p volume ≤
        C * ENNReal.ofReal (s ^ (-((q⁻¹).toReal - (p⁻¹).toReal) - n / 2)) *
          eLpNorm u q volume := by
  induction n with
  | zero =>
    refine ⟨fun J hJ q u hq hu t s ht hs => ?_, 1, fun J hJ p q u s hq hqp hu hs => ?_⟩
    · obtain rfl := List.length_eq_zero_iff.1 hJ
      exact (heat_heat (heatAdm_of_memLp hq hu) ht hs).symm
    · obtain rfl := List.length_eq_zero_iff.1 hJ
      simpa [iterD] using eLpNorm_heat_le hu.aestronglyMeasurable hs hq hqp
  | succ n ih =>
    obtain ⟨hcomm, C, hC⟩ := ih
    have hbd : ∀ (J : List (Fin 2)), J.length = n + 1 → ∀ (p q : ℝ≥0∞) (u : Plane → F) (s : ℝ),
        1 ≤ q → q ≤ p → MemLp u q volume → 0 < s →
        eLpNorm (iterD e J (heat s u)) p volume ≤ ((C * 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (s ^ (-((q⁻¹).toReal - (p⁻¹).toReal) - (n + 1 : ℕ) / 2)) *
          eLpNorm u q volume := by
      intro J hJ p q u s hq hqp hu hs
      obtain ⟨j, J, rfl⟩ : ∃ j J', J = j :: J' := by
        cases J with
        | nil => simp at hJ
        | cons j J => exact ⟨j, J, rfl⟩
      have hJ' : J.length = n := by simpa using hJ
      have hs2 : 0 < s / 2 := by positivity
      have hadm := heatAdm_of_memLp hq hu
      have h1 : iterD e (j :: J) (heat s u) =
          fun x => fderiv ℝ (heat (s / 2) (iterD e J (heat (s / 2) u))) x (e j) := by
        rw [← hcomm J hJ' q u hq hu _ _ hs2 hs2, add_halves]
        rfl
      rw [h1]
      refine (eLpNorm_fderiv_heat_le (contDiff_iterD_heat hadm J hs2).continuous.aestronglyMeasurable
        hs2 (hq.trans hqp) le_rfl j).trans ?_
      rw [sub_self]
      refine (mul_le_mul_right (hC J hJ' p q u (s / 2) hq hqp hu hs2) _).trans ?_
      have h1 := inv_sub_le_one (q := q) (p := p) hq
      exact smoothing_step hs h1 n C _
    refine ⟨fun J hJ q u hq hu t s ht hs => ?_, _, hbd⟩
    obtain ⟨j, J, rfl⟩ : ∃ j J', J = j :: J' := by
      cases J with
      | nil => simp at hJ
      | cons j J => exact ⟨j, J, rfl⟩
    have hJ' : J.length = n := by simpa using hJ
    have hadm := heatAdm_of_memLp hq hu
    have hN : eLpNorm u q volume ≠ ⊤ := hu.eLpNorm_ne_top
    have hsm := contDiff_iterD_heat hadm J hs
    have hK : ∀ y, ‖iterD e J (heat s u) y‖ ≤
        (C * ENNReal.ofReal (s ^ (-((q⁻¹).toReal - ((⊤ : ℝ≥0∞)⁻¹).toReal) - n / 2)) *
          eLpNorm u q volume).toReal := by
      intro y
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono (by finiteness)
        ((eNorm_le_eLpNorm_top hsm.continuous y).trans (hC J hJ' ⊤ q u s hq le_top hu hs))
    have hK' : ∀ y, ‖fderiv ℝ (iterD e J (heat s u)) y‖ ≤
        2 * (((C * 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (s ^ (-((q⁻¹).toReal - ((⊤ : ℝ≥0∞)⁻¹).toReal) - (n + 1 : ℕ) / 2)) *
          eLpNorm u q volume).toReal := by
      refine fun y => norm_fderiv_le_of_forall _ fun i => ?_
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono (by finiteness)
        ((eNorm_le_eLpNorm_top (contDiff_iterD_heat hadm (i :: J) hs).continuous y).trans
          (hbd (i :: J) (by simp [hJ']) ⊤ q u s hq le_top hu hs))
    funext x
    change fderiv ℝ (iterD e J (heat (t + s) u)) x (e j) = _
    rw [hcomm J hJ' q u hq hu t s ht hs]
    exact fderiv_heat_of_contDiff (hsm.of_le (by simp)) hK hK' ht x j

/-- Derivatives commute with the heat propagator: `∂_J e^{(t+s)Δ} u = e^{tΔ} ∂_J e^{sΔ} u`. -/
theorem iterD_heat_add [CompleteSpace F] (J : List (Fin 2)) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : Plane → F} (hu : MemLp u q volume) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    iterD e J (heat (t + s) u) = heat t (iterD e J (heat s u)) :=
  (smoothing_aux J.length).1 J rfl q u hq hu t s ht hs

/-- **Parabolic smoothing for one word**: `‖∂_J e^{sΔ} u‖_p ≤ C s^{-(1/q - 1/p) - n/2} ‖u‖_q` for
`|J| = n` and `1 ≤ q ≤ p ≤ ∞`, with `C` depending on `n` only. -/
theorem eLpNorm_iterD_heat_le [CompleteSpace F] (n : ℕ) :
    ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = n → ∀ (p q : ℝ≥0∞) (u : Plane → F) (s : ℝ),
      1 ≤ q → q ≤ p → MemLp u q volume → 0 < s →
      eLpNorm (iterD e J (heat s u)) p volume ≤
        C * ENNReal.ofReal (s ^ (-((q⁻¹).toReal - (p⁻¹).toReal) - n / 2)) *
          eLpNorm u q volume :=
  (smoothing_aux n).2

theorem memLp_iterD_heat [CompleteSpace F] (J : List (Fin 2)) {p q : ℝ≥0∞} (hq : 1 ≤ q)
    (hqp : q ≤ p) {u : Plane → F} (hu : MemLp u q volume) {s : ℝ} (hs : 0 < s) :
    MemLp (iterD e J (heat s u)) p volume := by
  obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := F) J.length
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (hq.trans hqp)).ne']
  have hN : eLpNorm u q volume ≠ ⊤ := hu.eLpNorm_ne_top
  exact (hC J rfl p q u s hq hqp hu hs).trans_lt (by finiteness)

end Magnetic.Heat
