module

public import css_gwp.Configurations.HigherLipschitz.Bounds

/-!
# The core of the higher order Lipschitz estimate (Appendix B, Proposition B.9)

With `δ = a - b` and `|J| = n + 1`, the difference `W_J = 𝐃_{b,J}Φ - 𝐃_{a,J}Φ` satisfies
`W_{jJ} = i δ_j 𝐃_{a,J}Φ + 𝐃_{b,j} W_J`, and `δ_j 𝐃_{a,J}Φ ∈ H^{n-|J|}_b`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Change of connection at first order -/

/-- `𝐃_b f = 𝐃_a f + i (a_j - b_j) f`, weakly. -/
theorem HasWeakCovD.change_conn {a b : Fin 2 → Plane → ℝ} {j : Fin 2} {f g : Plane → ℂ}
    (h : HasWeakCovD univ (conn a) (e j) f g)
    (hδ : LocallyIntegrable (fun x => ((a j x - b j x : ℝ) : ℂ) * f x)) :
    HasWeakCovD univ (conn b) (e j) f
      (fun x => g x + Complex.I * (((a j x - b j x : ℝ) : ℂ) * f x)) := by
  refine ⟨?_, h.2.congr_right MeasurableSet.univ fun x _ => ?_⟩
  · refine (h.1.sub (locallyIntegrableOn_univ.2 hδ)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, conn_apply_basis, Complex.ofReal_sub]
    ring
  · simp only [conn_apply_basis, Complex.ofReal_sub]
    ring

/-- Weak covariant derivatives are unique a.e., and depend only on the a.e. class. -/
theorem HasWeakCovD.ae_eq_of_ae_eq {A : Plane → Plane →L[ℝ] ℝ} {v : Plane}
    {f f' g g' : Plane → ℂ} (h : HasWeakCovD univ A v f g) (h' : HasWeakCovD univ A v f' g')
    (hf : f =ᵐ[volume] f') : g =ᵐ[volume] g' := by
  have h1 : HasWeakDeriv univ v f (fun x => g' x + Complex.I * (A x v : ℂ) * f x) := by
    refine h'.2.congr_ae (by simpa only [Measure.restrict_univ] using hf.symm) ?_
    rw [Measure.restrict_univ]
    filter_upwards [hf] with x hx
    rw [hx]
  have h2 := HasWeakDeriv.ae_unique isOpen_univ h.2 h1
  rw [Measure.restrict_univ] at h2
  filter_upwards [h2] with x hx
  exact add_right_cancel hx

/-- The jet of order `1` for the connection `b`, from the one for `a`. -/
@[expose] def firstChange (a b : Fin 2 → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ) :
    List (Fin 2) → Plane → ℂ
  | [j] => fun x => U [j] x + Complex.I * (((a j x - b j x : ℝ) : ℂ) * U [] x)
  | L => U L

/-- `firstChange` is a covariant jet of order `1` for `b`. -/
theorem IsCovJet.firstChange {a b : Fin 2 → Plane → ℝ} {Y : Plane → ℂ}
    {U : List (Fin 2) → Plane → ℂ} (h : IsCovJet (conn a) 1 Y U)
    (hδ : ∀ j, LocallyIntegrable (fun x => ((a j x - b j x : ℝ) : ℂ) * U [] x)) :
    IsCovJet (conn b) 1 Y (Magnetic.firstChange a b U) := by
  refine ⟨h.nil, fun j J hJ => ?_⟩
  obtain rfl : J = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact (h.cons j [] hJ).change_conn (hδ j)

/-- The norm of `firstChange`. -/
theorem sobNorm_firstChange_le (a b : Fin 2 → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ) :
    sobNorm (firstChange a b U) 1 ≤
      sobNorm U 1 + ∑ j, eLpNorm (fun x => ((a j x - b j x : ℝ) : ℂ) * U [] x) 2 volume := by
  have h : ∀ V : List (Fin 2) → Plane → ℂ,
      sobNorm V 1 = eLpNorm (V []) 2 volume + ∑ j, eLpNorm (V [j]) 2 volume := by
    intro V
    rw [sobNorm_succ]
    simp [sobNorm, wordNorm_zero]
  rw [h, h, add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
  exact (eLpNorm_I_mul _ 2).le

/-- `sobNorm` of `U + i U'`. -/
theorem sobNorm_add_I_le (U U' : List (Fin 2) → Plane → ℂ) (N : ℕ) :
    sobNorm (fun J x => U J x + Complex.I * U' J x) N ≤ sobNorm U N + sobNorm U' N := by
  unfold sobNorm wordNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => (eLpNorm_add_le one_le_two).trans
    (add_le_add le_rfl (eLpNorm_I_mul _ 2).le)

/-- Shift of a covariant jet by a word. -/
theorem IsCovJet.shift_word {A : Plane → Plane →L[ℝ] ℝ} {N : ℕ} {Φ : Plane → ℂ}
    {U : List (Fin 2) → Plane → ℂ} (h : IsCovJet A N Φ U) (J : List (Fin 2)) :
    IsCovJet A (N - J.length) (U J) (fun q => U (q ++ J)) := by
  refine ⟨rfl, fun j q hq => h.cons j (q ++ J) ?_⟩
  rw [List.length_append]
  omega

/-! ### The products `∂^p δ · 𝐃^L Φ` -/

/-- `‖∂^p δ · 𝐃_L Φ‖₂ ≤ C_M ‖δ‖_{H^n}` for `|p| + |L| ≤ n`. -/
theorem exists_term_le (n : ℕ) : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (M : ℝ≥0) (δ : Plane → ℝ)
    (V : List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ) (S : ℝ≥0∞), S ≤ M →
    IsWeakJet n δ V → sobNorm V n ≤ S → CoreBound n M U →
    ∀ p L : List (Fin 2), p.length + L.length ≤ n →
      eLpNorm (fun x => (V p x : ℂ) * U L x) 2 volume ≤ C * (M + 1) * S := by
  obtain ⟨Cr, hr⟩ := exists_coefBound_of_sobNorm
  refine ⟨2 * Cr + 1, le_add_self, fun M δ V U S hSM hV hS hU p L hpL => ?_⟩
  have hSt : S < ⊤ := hSM.trans_lt ENNReal.coe_lt_top
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have hCS : (Cr : ℝ≥0∞) * S < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hSt
  have hB := hr n δ V S hSt hV hS
  have key : ∀ A B : ℝ≥0∞, A ≤ (2 * Cr + 1 : ℝ≥0) → B ≤ M + 1 →
      A * S * B ≤ (2 * Cr + 1 : ℝ≥0) * (M + 1) * S := fun A B hA hB' => by
    rw [mul_right_comm]
    exact mul_le_mul_left (mul_le_mul' hA hB') _
  have hCr : (Cr : ℝ≥0∞) ≤ (2 * Cr + 1 : ℝ≥0) := by
    refine ENNReal.coe_le_coe.2 ((?_ : Cr ≤ 2 * Cr).trans le_self_add)
    exact le_mul_of_one_le_left' one_le_two
  have h1 : (1 : ℝ≥0∞) ≤ (2 * Cr + 1 : ℝ≥0) := by exact_mod_cast le_add_self
  have hM1 : (M : ℝ≥0∞) ≤ M + 1 := le_self_add
  rcases L with _ | ⟨i, L'⟩
  · have hVp : eLpNorm (V p) 2 volume ≤ S :=
      (eLpNorm_le_sobNorm V (by simpa using hpL)).trans hS
    have h := eLpNorm_ofReal_mul_le (p := 2) (q := ⊤) (r := 2) two_ne_zero (by simp)
      hVp hU.top hSt hM
    refine h.trans ?_
    simpa only [one_mul] using key 1 M h1 hM1
  set L := i :: L' with hL
  have hL1 : 1 ≤ L.length := by simp [hL]
  by_cases hc : L.length + 1 ≤ n ∨ n = 1 ∧ L.length = 1
  · have hVp : eLpNorm (V p) 4 volume ≤ Cr * S := hB.four p (by omega)
    have h := eLpNorm_ofReal_mul_le (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num)
      hVp (hU.four L hL1 hc) hCS hM
    exact h.trans (key Cr M hCr hM1)
  · have hLn : L.length = n := by omega
    have hn : 2 ≤ n := by omega
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨g, hg2, hg4⟩ := exists_split_of_normSum_le hM (hU.mix hn L hLn)
    have hM1t : (M : ℝ≥0∞) + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨hM, ENNReal.one_lt_top⟩
    have h2 := eLpNorm_ofReal_mul_le (p := ⊤) (q := 2) (r := 2) (by simp) two_ne_zero
      (hB.top [] (by simpa using hn)) hg2 hCS hM1t
    have h4 := eLpNorm_ofReal_mul_le (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num)
      (hB.four [] (by simp; omega)) hg4 hCS hM1t
    have e : (fun x => (V [] x : ℂ) * U L x) =
        fun x => (V [] x : ℂ) * g x + (V [] x : ℂ) * (U L x - g x) := by
      funext x
      ring
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add h2 h4).trans ?_)
    have h := key (2 * Cr : ℝ≥0) (M + 1)
      (ENNReal.coe_le_coe.2 le_self_add) le_rfl
    refine le_trans (le_of_eq ?_) h
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring

/-! ### The product `δ_j 𝐃_J Φ` in `H^{n - |J|}_b` -/

/-- A constant for `covJet_change` of all orders `2 ≤ k ≤ n`. -/
private lemma exists_covJet_change_le (n : ℕ) : ∃ C : ℝ≥0, ∀ k, k ≤ n → 2 ≤ k →
    ∀ (a b : Fin 2 → Plane → ℝ) (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ)
      (V : Fin 2 → List (Fin 2) → Plane → ℝ), (∀ i, MemLpLoc (b i) 2) →
      IsCovJet (conn b) k Φ U → sobNorm U k < ⊤ →
      (∀ i, IsWeakJet (k - 1) (fun x => a i x - b i x) (V i)) → connNorm V (k - 1) < ⊤ →
      ∃ U' : List (Fin 2) → Plane → ℂ, IsCovJet (conn a) k Φ U' ∧
        sobNorm U' k ≤ C * (1 + connNorm V (k - 1) ^ k) * sobNorm U k := by
  have h : ∀ k : ℕ, ∃ C : ℝ≥0, 2 ≤ k →
      ∀ (a b : Fin 2 → Plane → ℝ) (Φ : Plane → ℂ) (U : List (Fin 2) → Plane → ℂ)
        (V : Fin 2 → List (Fin 2) → Plane → ℝ), (∀ i, MemLpLoc (b i) 2) →
        IsCovJet (conn b) k Φ U → sobNorm U k < ⊤ →
        (∀ i, IsWeakJet (k - 1) (fun x => a i x - b i x) (V i)) → connNorm V (k - 1) < ⊤ →
        ∃ U' : List (Fin 2) → Plane → ℂ, IsCovJet (conn a) k Φ U' ∧
          sobNorm U' k ≤ C * (1 + connNorm V (k - 1) ^ k) * sobNorm U k := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨C, hC⟩ := covJet_change hk
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose C hC using h
  refine ⟨∑ k ∈ Finset.range (n + 1), C k, fun k hkn hk a b Φ U V hb hU hS hV hd => ?_⟩
  obtain ⟨U', hU', hle⟩ := hC k hk a b Φ U V hb hU hS hV hd
  refine ⟨U', hU', hle.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _) _)⟩
  exact Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))

/-- `δ_j 𝐃_{a,J}Φ ∈ H^{n-|J|}_b`, with norm bounded by `‖δ_j‖_{H^n}`. -/
theorem exists_jet_delta_mul (n : ℕ) : ∃ K : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (a b : Fin 2 → Plane → ℝ) (V : Fin 2 → List (Fin 2) → Plane → ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ), (∀ i, MemLpLoc (a i) 2) → (∀ i, MemLpLoc (b i) 2) →
    (∀ i, IsWeakJet n (fun x => a i x - b i x) (V i)) → ∑ i, sobNorm (V i) n ≤ M →
    IsCovJet (conn a) (n + 1) Φ U → CoreBound n M U →
    ∀ (j : Fin 2) (J : List (Fin 2)), J.length ≤ n →
      ∃ T : List (Fin 2) → Plane → ℂ,
        IsCovJet (conn b) (n - J.length) (fun x => ((a j x - b j x : ℝ) : ℂ) * U J x) T ∧
          sobNorm T (n - J.length) ≤ K M * sobNorm (V j) n := by
  obtain ⟨Ct, hCt, ht⟩ := exists_term_le n
  obtain ⟨Cc, hc⟩ := exists_covJet_change_le n
  obtain ⟨Cn, hcn⟩ := exists_connNorm_le_sobNorm
  obtain ⟨Cr, hr⟩ := exists_coefBound_of_sobNorm
  set N : ℕ := (∑ i ∈ Finset.range (n + 1), 2 ^ i) * 2 ^ n with hN
  refine ⟨fun M => N * (Ct * (M + 1)) * (1 + Cr * Cr * M * M * 2 + Cr * M * 2 +
    Cc * (1 + (Cn * M) ^ n + (Cn * M) ^ 0 + (Cn * M) ^ 1 + ∑ k ∈ Finset.range (n + 1),
      (Cn * M) ^ k)), ?_⟩
  intro M a b V Φ U ha hb hV hS hU hcb j J hJ
  set S := sobNorm (V j) n with hSdef
  have hSj : ∀ i, sobNorm (V i) n ≤ M := fun i =>
    (Finset.single_le_sum (f := fun i => sobNorm (V i) n) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans hS
  have hSt : S < ⊤ := (hSj j).trans_lt ENNReal.coe_lt_top
  set B : ℝ≥0∞ := Ct * (M + 1) * S with hB
  have hBt : B < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.one_lt_top⟩)) hSt
  set k := n - J.length with hk
  set Us : List (Fin 2) → Plane → ℂ := fun q => U (q ++ J) with hUs
  have hterm : ∀ p q : List (Fin 2), p.length + q.length ≤ k →
      MemLp (fun x => (V j p x : ℂ) * Us q x) 2 volume ∧
        eLpNorm (fun x => (V j p x : ℂ) * Us q x) 2 volume ≤ B := by
    intro p q h
    have h' := ht M _ (V j) U S (hSj j) (hV j) le_rfl hcb p (q ++ J)
      (by rw [List.length_append]; omega)
    exact ⟨memLp_of_eLpNorm_lt_top' two_ne_zero (h'.trans_lt hBt), h'⟩
  have hshift : IsCovJet (conn a) k (U J) Us := (hU.shift_word J).mono_order (by omega)
  have hprod : ∀ p q : List (Fin 2), p.length + q.length ≤ k →
      MemLp (fun x => ‖V j p x‖ * ‖Us q x‖) 2 volume := fun p q h =>
    (hterm p q h).1.norm.ae_eq (Eventually.of_forall fun x => by
      simp only [norm_mul, Complex.norm_real])
  have hjet : IsCovJet (conn a) k (fun x => ((a j x - b j x : ℝ) : ℂ) * U J x)
      (leibJet (V j) Us) := by
    refine IsCovJet.leibniz ((hV j).mono_order (by omega)) hshift
      (fun p q h => (hprod p q h).locallyIntegrable one_le_two) fun i p q h => ?_
    refine locallyIntegrable_iff.2 fun K hK => ?_
    simp only [conn_apply_basis]
    exact (ha i K hK).norm.integrable_mul ((hprod p q h.le).restrict K)
  set T0 := leibJet (V j) Us with hT0
  have hsob : sobNorm T0 k ≤ (N : ℝ≥0∞) * B := by
    have hword : ∀ L : List (Fin 2), L.length ≤ k → eLpNorm (T0 L) 2 volume ≤ (2 ^ n : ℕ) * B := by
      intro L hL
      refine (eLpNorm_leibJet_le one_le_two (V j) Us L B fun q hq => ?_).trans ?_
      · have := length_of_mem_jetSplits q hq
        exact (hterm _ _ (by omega)).2
      · rw [Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _
    refine (sobNorm_le_of_forall _ hword).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) _
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  -- it remains to change the connection from `a` to `b`
  suffices h : ∃ T : List (Fin 2) → Plane → ℂ,
      IsCovJet (conn b) k (fun x => ((a j x - b j x : ℝ) : ℂ) * U J x) T ∧
        sobNorm T k ≤ ((1 + Cr * Cr * M * M * 2 + Cr * M * 2 +
          Cc * (1 + (Cn * M) ^ n + (Cn * M) ^ 0 + (Cn * M) ^ 1 + ∑ k ∈ Finset.range (n + 1),
            (Cn * M) ^ k) : ℝ≥0) : ℝ≥0∞) * ((N : ℝ≥0∞) * (Ct * (M + 1) * S)) by
    obtain ⟨T, hT, hle⟩ := h
    refine ⟨T, hT, hle.trans_eq ?_⟩
    simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_natCast]
    ring
  rw [← hB]
  set E : ℝ≥0 := Cc * (1 + (Cn * M) ^ n + (Cn * M) ^ 0 + (Cn * M) ^ 1 +
    ∑ k ∈ Finset.range (n + 1), (Cn * M) ^ k) with hE
  have hNB : B ≤ (N : ℝ≥0∞) * B := by
    refine le_mul_of_one_le_left' (Nat.one_le_cast.2 ?_)
    refine Nat.mul_pos ?_ (by positivity)
    exact Finset.sum_pos (fun i _ => by positivity) (by simp)
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h0 | h1 | h2
  · refine ⟨T0, ⟨hjet.nil, fun i L hL => by omega⟩, hsob.trans (le_mul_of_one_le_left' ?_)⟩
    exact_mod_cast (le_add_right (le_add_right le_self_add) : (1 : ℝ≥0) ≤
      1 + Cr * Cr * M * M * 2 + Cr * M * 2 + E)
  · have hn : 1 ≤ n := by omega
    have hJn : J.length = n - 1 := by omega
    have hmemd : ∀ i, eLpNorm (fun x => ((a i x - b i x : ℝ) : ℂ) * T0 [] x) 2 volume ≤
        ((Cr * Cr * M * M + Cr * M : ℝ≥0) : ℝ≥0∞) * ((N : ℝ≥0∞) * B) := by
      intro i
      have hCB := fun l => hr n _ (V l) (M : ℝ≥0∞) ENNReal.coe_lt_top (hV l) (hSj l)
      have hCM : (Cr : ℝ≥0∞) * M < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top
      have hT00 : eLpNorm (T0 []) 2 volume ≤ (N : ℝ≥0∞) * B :=
        (eLpNorm_le_sobNorm T0 (by simp)).trans hsob
      have hnil : (fun x => ((a i x - b i x : ℝ) : ℂ) * T0 [] x) =
          fun x => ((V i [] x : ℝ) : ℂ) * T0 [] x := by
        rw [(hV i).nil]
      rw [hnil]
      rcases (show n = 1 ∨ 2 ≤ n by omega) with hn1 | hn2
      · obtain rfl : J = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hCj := hr n _ (V j) S hSt (hV j) le_rfl
        have hCS : (Cr : ℝ≥0∞) * S < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hSt
        have h4 : eLpNorm (T0 []) 4 volume ≤ Cr * S * M := by
          have e0 : T0 [] = fun x => ((V j [] x : ℝ) : ℂ) * U [] x := by
            funext x
            rw [hT0, leibJet_nil, hUs]
            rfl
          rw [e0]
          exact eLpNorm_ofReal_mul_le (p := 4) (q := ⊤) (r := 4) (by norm_num) (by simp)
            ((hCj.four []) (by simp; omega)) hcb.top hCS ENNReal.coe_lt_top
        have h := eLpNorm_ofReal_mul_le (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num)
          ((hCB i).four [] (by simp; omega)) h4 hCM
          (ENNReal.mul_lt_top hCS ENNReal.coe_lt_top)
        refine h.trans ?_
        have hSB : S ≤ (N : ℝ≥0∞) * B := by
          refine le_trans ?_ hNB
          rw [hB]
          refine le_mul_of_one_le_left' (one_le_mul ?_ le_add_self)
          exact_mod_cast hCt
        · calc (Cr : ℝ≥0∞) * M * (Cr * S * M) = (Cr * Cr * M * M : ℝ≥0) * S := by
                simp only [ENNReal.coe_mul]; ring
            _ ≤ _ := mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) hSB
      · have h := eLpNorm_ofReal_mul_le (p := ⊤) (q := 2) (r := 2) (by simp) two_ne_zero
          ((hCB i).top [] (by simpa using hn2)) hT00 hCM
          (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hBt)
        refine h.trans (mul_le_mul_left ?_ _)
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 le_add_self
    refine ⟨firstChange a b T0, ?_, ?_⟩
    · rw [h1] at hjet ⊢
      refine hjet.firstChange fun i => ?_
      have hT0m : MemLp (T0 []) 2 volume := memLp_of_eLpNorm_lt_top' two_ne_zero
        (((eLpNorm_le_sobNorm T0 (by simp)).trans hsob).trans_lt
          (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hBt))
      refine locallyIntegrable_iff.2 fun K hK => ?_
      have hδ : MemLp (fun x => ((a i x - b i x : ℝ) : ℂ)) 2 (volume.restrict K) := by
        have h := ((ha i K hK).sub (hb i K hK)).ofReal (K := ℂ)
        exact h
      exact hδ.integrable_mul (hT0m.restrict K)
    · rw [h1] at hsob ⊢
      refine (sobNorm_firstChange_le a b T0).trans ?_
      refine (add_le_add hsob (Finset.sum_le_sum fun i _ => hmemd i)).trans ?_
      rw [Fin.sum_univ_two]
      have e2 : (N : ℝ≥0∞) * B + (((Cr * Cr * M * M + Cr * M : ℝ≥0) : ℝ≥0∞) * ((N : ℝ≥0∞) * B) +
          ((Cr * Cr * M * M + Cr * M : ℝ≥0) : ℝ≥0∞) * ((N : ℝ≥0∞) * B)) =
          ((1 + Cr * Cr * M * M * 2 + Cr * M * 2 : ℝ≥0) : ℝ≥0∞) * ((N : ℝ≥0∞) * B) := by
        simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one, ENNReal.coe_ofNat]
        ring
      rw [e2]
      exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _
  · have hV' : ∀ i, IsWeakJet (k - 1) (fun x => b i x - a i x) (fun L x => -V i L x) := by
      intro i
      have h := (hV i).mono_order (M := k - 1) (by omega)
      refine ⟨funext fun x => ?_, fun l L hL => (h.cons l L hL).neg⟩
      rw [h.nil, neg_sub]
    have hd : connNorm (fun i L x => -V i L x) (k - 1) ≤ (Cn * M : ℝ≥0) := by
      rw [connNorm_neg]
      have hm : ∀ i, sobNorm (V i) (k - 1) ≤ sobNorm (V i) n := fun i =>
        sobNorm_mono_order _ (by omega)
      refine (hcn (k - 1) _ V (by omega) (fun i => (hV i).mono_order (by omega))
        fun i => (hm i).trans_lt ((hSj i).trans_lt ENNReal.coe_lt_top)).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul_right ((Finset.sum_le_sum fun i _ => hm i).trans hS) _
    have hNBt : (N : ℝ≥0∞) * B < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hBt
    obtain ⟨T, hT, hle⟩ := hc k (by omega) h2 b a _ T0 (fun i L x => -V i L x) ha hjet
      (hsob.trans_lt hNBt) hV' (hd.trans_lt ENNReal.coe_lt_top)
    refine ⟨T, hT, hle.trans (mul_le_mul' ?_ hsob)⟩
    have hd' : (Cc : ℝ≥0∞) * (1 + connNorm (fun i L x => -V i L x) (k - 1) ^ k) ≤
        (Cc * (1 + (Cn * M) ^ k) : ℝ≥0) := by
      rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_pow (Cn * M)]
      exact mul_le_mul_right (add_le_add le_rfl (pow_le_pow_left' hd k)) _
    refine hd'.trans (ENNReal.coe_le_coe.2 (le_trans ?_ le_add_self))
    rw [hE]
    refine mul_le_mul_right ?_ _
    have hsum : (Cn * M) ^ k ≤ ∑ i ∈ Finset.range (n + 1), (Cn * M) ^ i :=
      Finset.single_le_sum (f := fun i => (Cn * M) ^ i) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
    refine add_le_add ?_ hsum
    exact le_add_right (le_add_right le_self_add)

/-! ### The difference of the two covariant jets of one field -/

/-- **Core estimate**: for two covariant jets `U` (for `a`) and `U'` (for `b`) of one field `Φ`,
`‖𝐃_{b,J}Φ - 𝐃_{a,J}Φ‖₂ ≤ C_M ‖a - b‖_{H^n}` for `|J| = n + 1`. -/
theorem exists_jet_diff_le (n : ℕ) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (a b : Fin 2 → Plane → ℝ) (V : Fin 2 → List (Fin 2) → Plane → ℝ) (Φ : Plane → ℂ)
    (U U' : List (Fin 2) → Plane → ℂ), (∀ i, MemLpLoc (a i) 2) → (∀ i, MemLpLoc (b i) 2) →
    (∀ i, IsWeakJet n (fun x => a i x - b i x) (V i)) → ∑ i, sobNorm (V i) n ≤ M →
    IsCovJet (conn a) (n + 1) Φ U → CoreBound n M U → IsCovJet (conn b) (n + 1) Φ U' →
    ∀ J : List (Fin 2), J.length = n + 1 →
      eLpNorm (fun x => U' J x - U J x) 2 volume ≤ C M * ∑ i, sobNorm (V i) n := by
  obtain ⟨K, hK⟩ := exists_jet_delta_mul n
  refine ⟨fun M => (n + 1 : ℕ) * K M, fun M a b V Φ U U' ha hb hV hS hU hcb hU' J hJ => ?_⟩
  set S := ∑ i, sobNorm (V i) n with hSdef
  have key : ∀ m ≤ n + 1, ∀ J : List (Fin 2), J.length = m →
      ∃ T : List (Fin 2) → Plane → ℂ, IsCovJet (conn b) (n + 1 - m) (T []) T ∧
        T [] =ᵐ[volume] (fun x => U' J x - U J x) ∧
        sobNorm T (n + 1 - m) ≤ (m : ℕ) * (K M * S) := by
    intro m
    induction m with
    | zero =>
      intro _ J hJ
      obtain rfl := List.eq_nil_of_length_eq_zero hJ
      refine ⟨fun _ _ => 0, ⟨rfl, fun _ _ _ => hasWeakCovD_zero⟩,
        Eventually.of_forall fun x => by simp [hU.nil, hU'.nil], ?_⟩
      simp [sobNorm, wordNorm]
    | succ m ih =>
      intro hm J hJ
      obtain ⟨j, J₀, rfl⟩ := List.exists_cons_of_length_eq_add_one hJ
      have hJ₀ : J₀.length = m := by simpa using hJ
      obtain ⟨T0, hT0, hae, hle⟩ := ih (by omega) J₀ hJ₀
      obtain ⟨TY, hTY, hleY⟩ := hK M a b V Φ U ha hb hV hS hU hcb j J₀ (by omega)
      have ho : n - J₀.length = n + 1 - (m + 1) := by omega
      have ho' : n + 1 - m - 1 = n + 1 - (m + 1) := by omega
      have hshift := hT0.shift j
      rw [ho'] at hshift
      rw [ho] at hTY hleY
      have hsum := hshift.add_const_mul hTY Complex.I
      -- the weak derivative of the previous difference
      have hUU : HasWeakCovD univ (conn b) (e j) (U J₀)
          (fun x => U (j :: J₀) x + Complex.I * (((a j x - b j x : ℝ) : ℂ) * U J₀ x)) := by
        have h := hU.cons j J₀ (by omega)
        refine h.change_conn ?_
        have h0 : LocallyIntegrable (fun x => ((a j x - b j x : ℝ) : ℂ) * U J₀ x) := by
          have hm2 : MemLp (TY []) 2 volume := by
            refine memLp_of_eLpNorm_lt_top' two_ne_zero
              (((eLpNorm_le_sobNorm TY (by simp)).trans hleY).trans_lt ?_)
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top
              (((Finset.single_le_sum (f := fun i => sobNorm (V i) n) (fun _ _ => zero_le)
                (Finset.mem_univ j)).trans hS).trans_lt ENNReal.coe_lt_top)
          rw [hTY.nil] at hm2
          exact hm2.locallyIntegrable one_le_two
        exact h0
      have hD := (hU'.cons j J₀ (by omega)).add_fun (hUU.const_mul_fun (-1))
      have hD0 : HasWeakCovD univ (conn b) (e j) (T0 []) (T0 [j]) :=
        hT0.cons j [] (show 0 < n + 1 - m by omega)
      have haeD := hD0.ae_eq_of_ae_eq hD (hae.trans (Eventually.of_forall fun x => by ring))
      refine ⟨_, ⟨rfl, hsum.cons⟩, ?_, ?_⟩
      · filter_upwards [haeD] with x hx
        have e1 : TY [] x = ((a j x - b j x : ℝ) : ℂ) * U J₀ x := congrFun hTY.nil x
        simp only [List.nil_append, hx, e1]
        ring
      · refine (sobNorm_add_I_le (fun L => T0 (L ++ [j])) TY _).trans ?_
        have h1 : sobNorm (fun L => T0 (L ++ [j])) (n + 1 - (m + 1)) ≤ (m : ℕ) * (K M * S) := by
          refine (sobNorm_shift_le T0 _ j).trans ?_
          rwa [show n + 1 - (m + 1) + 1 = n + 1 - m by omega]
        have h2 : sobNorm TY (n + 1 - (m + 1)) ≤ K M * S :=
          hleY.trans (mul_le_mul_right (Finset.single_le_sum (f := fun i => sobNorm (V i) n)
            (fun _ _ => zero_le) (Finset.mem_univ j)) _)
        refine (add_le_add h1 h2).trans_eq ?_
        rw [Nat.cast_succ, add_mul, one_mul]
  obtain ⟨T, _, hae, hle⟩ := key (n + 1) le_rfl J hJ
  rw [← eLpNorm_congr_ae hae]
  refine (eLpNorm_le_sobNorm T (by simp)).trans (hle.trans_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]

/-! ### The assembled estimate -/

/-- The covariant jet for `b` of a field `w ∈ H^{n+1}`, with `‖w‖_{H^{n+1}_b} ≤ C ‖w‖_{H^{n+1}}`. -/
private lemma exists_jet_of_sob (n : ℕ) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (b : Fin 2 → Plane → ℝ) (W : Fin 2 → List (Fin 2) → Plane → ℝ) (w : Plane → ℂ)
    (Z : List (Fin 2) → Plane → ℂ), (∀ k, IsWeakJet n (b k) (W k)) → connNorm W n ≤ M →
    IsWeakJet (n + 1) w Z → sobNorm Z (n + 1) < ⊤ →
    ∃ T : List (Fin 2) → Plane → ℂ, IsCovJet (conn b) (n + 1) w T ∧
      sobNorm T (n + 1) ≤ C M * sobNorm Z (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨C4, h4⟩ := exists_eLpNorm_four_le_real
    obtain ⟨C4', h4'⟩ := exists_eLpNorm_four_le_cov
    refine ⟨fun M => 1 + M * C4' * 2, fun M b W w Z hW hd hZ hS => ?_⟩
    have hZ0 : IsCovJet (conn fun _ _ => 0) 1 w Z := isCovJet_conn_zero_iff.2 hZ
    set S := sobNorm Z 1 with hSdef
    have hZL : ∀ L : List (Fin 2), L.length ≤ 1 → eLpNorm (Z L) 2 volume ≤ S := fun L hL =>
      eLpNorm_le_sobNorm Z hL
    have hw4 : eLpNorm (Z []) 4 volume ≤ C4' * S :=
      h4' (conn fun _ _ => 0) (Z []) (fun k => Z [k]) S hS
        (fun k => hZ0.cons k [] (by simp)) (hZL [] (by simp)) fun k => hZL [k] (by simp)
    have hCS : (C4' : ℝ≥0∞) * S < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hS
    have hb4 : ∀ k, eLpNorm (b k) 4 volume ≤ M := by
      intro k
      have h : eLpNorm (W k []) 4 volume ≤ M :=
        (le_self_add.trans (compNorm_le_connNorm W 0 k)).trans hd
      rwa [(hW k).nil] at h
    have hprod : ∀ k, eLpNorm (fun x => ((0 - b k x : ℝ) : ℂ) * Z [] x) 2 volume ≤
        M * (C4' * S) := by
      intro k
      refine eLpNorm_ofReal_mul_le (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num)
        ?_ hw4 ENNReal.coe_lt_top hCS
      have e : (fun x => 0 - b k x) = -b k := by
        funext x
        simp
      rw [e, eLpNorm_neg]
      exact hb4 k
    have hMS : (M : ℝ≥0∞) * (C4' * S) < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hCS
    refine ⟨firstChange (fun _ _ => 0) b Z, ?_, ?_⟩
    · refine hZ0.firstChange fun k => ?_
      exact (memLp_of_eLpNorm_lt_top' two_ne_zero
        ((hprod k).trans_lt hMS)).locallyIntegrable one_le_two
    · refine (sobNorm_firstChange_le _ b Z).trans ?_
      refine (add_le_add le_rfl (Finset.sum_le_sum fun k _ => hprod k)).trans_eq ?_
      rw [Fin.sum_univ_two]
      simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one, ENNReal.coe_ofNat,
        ← hSdef]
      ring
  · obtain ⟨C, hC⟩ := covJet_change (n := n + 1) (by omega)
    refine ⟨fun M => C * (1 + M ^ (n + 1)), fun M b W w Z hW hd hZ hS => ?_⟩
    obtain ⟨T, hT, hle⟩ := hC b (fun _ _ => 0) w Z W (fun _ _ _ => MemLp.zero)
      (isCovJet_conn_zero_iff.2 hZ) hS (fun k => by simp only [sub_zero]; exact hW k)
      (hd.trans_lt ENNReal.coe_lt_top)
    refine ⟨T, hT, hle.trans (mul_le_mul_left ?_ _)⟩
    rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_pow]
    exact mul_le_mul_right (add_le_add le_rfl (pow_le_pow_left' hd _)) _

/-- The Lipschitz estimate of order `n + 1` for jets in the class `CoreBound`. -/
theorem exists_jet_lipschitz (n : ℕ) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (a b : Fin 2 → Plane → ℝ) (Φ Ψ : Plane → ℂ) (UΦ UΨ Z : List (Fin 2) → Plane → ℂ)
    (W V : Fin 2 → List (Fin 2) → Plane → ℝ),
    IsCovJet (conn a) (n + 1) Φ UΦ → IsCovJet (conn b) (n + 1) Ψ UΨ →
    (∀ k, IsWeakJet n (b k) (W k)) → (∀ k, IsWeakJet n (fun x => a k x - b k x) (V k)) →
    IsWeakJet (n + 1) (fun x => Φ x - Ψ x) Z → connNorm W n ≤ M → ∑ k, sobNorm (V k) n ≤ M →
    CoreBound n M UΦ →
    ∑ J : Fin (n + 1) → Fin 2,
        eLpNorm (fun x => UΦ (List.ofFn J) x - UΨ (List.ofFn J) x) 2 volume ≤
      C M * (∑ k, sobNorm (V k) n + sobNorm Z (n + 1)) := by
  obtain ⟨Cd, hCd⟩ := exists_jet_diff_le n
  obtain ⟨Cw, hCw⟩ := exists_jet_of_sob n
  refine ⟨fun M => 2 ^ (n + 1) * (Cd M + Cw M) + 1,
    fun M a b Φ Ψ UΦ UΨ Z W V hΦ hΨ hW hV hZ hd hS hcb => ?_⟩
  set S := ∑ k, sobNorm (V k) n with hSdef
  by_cases hZt : sobNorm Z (n + 1) = ⊤
  · rw [hZt, add_top, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (by positivity))]
    exact le_top
  have hb4 : ∀ k, MemLp (b k) 4 volume := by
    intro k
    have h : eLpNorm (W k []) 4 volume ≤ M :=
      (le_self_add.trans (compNorm_le_connNorm W n k)).trans hd
    rw [(hW k).nil] at h
    exact memLp_of_eLpNorm_lt_top' (by norm_num) (h.trans_lt ENNReal.coe_lt_top)
  have hbl : ∀ k, MemLpLoc (b k) 2 := by
    intro k K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact ((hb4 k).restrict K).mono_exponent (by norm_num)
  have hal : ∀ k, MemLpLoc (a k) 2 := by
    intro k K hK
    have h : eLpNorm (V k []) 2 volume ≤ M :=
      ((eLpNorm_le_sobNorm (V k) (by simp)).trans (Finset.single_le_sum
        (f := fun k => sobNorm (V k) n) (fun _ _ => zero_le) (Finset.mem_univ k))).trans hS
    rw [(hV k).nil] at h
    have h2 := memLp_of_eLpNorm_lt_top' two_ne_zero (h.trans_lt ENNReal.coe_lt_top)
    refine ((h2.restrict K).add (hbl k K hK)).ae_eq (Eventually.of_forall fun x => ?_)
    simp
  obtain ⟨T, hT, hTle⟩ := hCw M b W _ Z hW hd hZ (lt_top_iff_ne_top.2 hZt)
  have hU' : IsCovJet (conn b) (n + 1) Φ (fun J x => UΨ J x + 1 * T J x) := by
    have h := hΨ.add_const_mul hT 1
    have e : (fun x => Ψ x + 1 * (Φ x - Ψ x)) = Φ := by
      funext x
      ring
    rwa [e] at h
  have hword : ∀ J : Fin (n + 1) → Fin 2,
      eLpNorm (fun x => UΦ (List.ofFn J) x - UΨ (List.ofFn J) x) 2 volume ≤
        ((Cd M + Cw M : ℝ≥0) : ℝ≥0∞) * (S + sobNorm Z (n + 1)) := by
    intro J
    have h1 := hCd M a b V Φ UΦ _ hal hbl hV hS hΦ hcb hU' (List.ofFn J) (List.length_ofFn)
    have h2 : eLpNorm (T (List.ofFn J)) 2 volume ≤ Cw M * sobNorm Z (n + 1) :=
      (eLpNorm_le_sobNorm T (by rw [List.length_ofFn])).trans hTle
    have e : (fun x => UΦ (List.ofFn J) x - UΨ (List.ofFn J) x) =
        fun x => T (List.ofFn J) x -
          (UΨ (List.ofFn J) x + 1 * T (List.ofFn J) x - UΦ (List.ofFn J) x) := by
      funext x
      ring
    rw [e, ENNReal.coe_add, add_mul]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [add_comm]
    exact add_le_add (h1.trans (mul_le_mul_right le_self_add _))
      (h2.trans (mul_le_mul_right le_add_self _))
  refine (Finset.sum_le_sum fun J _ => hword J).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h : ((2 ^ (n + 1) : ℕ) : ℝ≥0) * (Cd M + Cw M) ≤ 2 ^ (n + 1) * (Cd M + Cw M) + 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact le_self_add
  have h' := ENNReal.coe_le_coe.2 h
  rwa [ENNReal.coe_mul, ENNReal.coe_natCast] at h'

end Magnetic
