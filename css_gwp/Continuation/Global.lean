module

public import css_gwp.Continuation.Continuation
public import css_gwp.Picard.Iterates.Energy
public import css_gwp.Picard.Existence.Data
public import css_gwp.Caloric.Energy

/-!
# Global regularity of smooth solutions (Theorem 4.4)

Under the hypothesis that `∫ 𝓒 ≤ 2` on every time interval of length `T_*` (Proposition 4.3 of the
paper), a smooth solution with data `X` exists for all times: the energy `𝓔³` stays bounded on
bounded time intervals, so that the solution can be continued by steps of a fixed length. Solutions
on `[0, T]` agree with one another by uniqueness and patch to a global one, whose energies grow at
most exponentially by Gronwall's inequality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A smooth configuration in Coulomb gauge has smooth data `(aI, φI)` in `(Å, φ̊) + H^∞`, equal to
it almost everywhere. -/
theorem exists_affine_data {X : FEConfig} (hX : IsSmoothConfig X) (hC : X.IsCoulomb) :
    ∃ (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ), IsBackground X₀ ∧
      IsAffineDatum X₀ aI φI ∧ (∀ k, X.a k =ᵐ[volume] aI k) ∧ X.φ =ᵐ[volume] φI := by
  obtain ⟨X₀, hX₀, h⟩ := FiniteOrder.exists_background hX hC
  obtain ⟨U, hU, -⟩ := hX.scalar
  obtain ⟨V, hV, -⟩ := (h 3).G
  obtain ⟨aI, φI, hI, ha, hφ, -⟩ := FiniteOrder.exists_smooth_datum hX₀ h (E := ⊤)
    ⟨U, V, hU 3, hV, le_top⟩
  exact ⟨X₀, aI, φI, hX₀, hI, ha, hφ⟩

/-- The size `‖G‖_{L^∞ ∩ H¹}` of a finite-energy configuration is finite. -/
theorem gaussSize_ne_top (X : FEConfig) : gaussSize X ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨X.memLp_G.eLpNorm_ne_top,
    X.memLp_G_two.eLpNorm_ne_top⟩, ENNReal.sum_ne_top.2 fun j _ => (X.memLp_dG j).eLpNorm_ne_top⟩

/-- The abelian Higgs energy of a finite-energy configuration is finite. -/
theorem higgsEnergy_ne_top (lam : ℝ) (X : FEConfig) : X.higgsEnergy lam ≠ ⊤ := by
  refine ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩)
    two_ne_zero
  · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (X.memLp_Dφ j).eLpNorm_ne_top
  · exact ENNReal.pow_ne_top X.memLp_F.eLpNorm_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top X.memLp_charge.eLpNorm_ne_top)

/-- If the integral of `f` over every subinterval of `[0, R]` of length at most `τ` is at most `2`,
then `∫_0^t f ≤ 2 (1 + t / τ)`. -/
theorem lintegral_le_of_short_intervals (f : ℝ → ℝ≥0∞) {R τ : ℝ} (hτ : 0 < τ)
    (h : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc s R, t - s ≤ τ → ∫⁻ r in Ioo s t, f r ≤ 2) :
    ∀ t ∈ Icc 0 R, ∫⁻ r in Ioo 0 t, f r ≤ ENNReal.ofReal (2 * (1 + t / τ)) := by
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 R, t ≤ n * τ → ∫⁻ r in Ioo 0 t, f r ≤ 2 * n := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have h0 : t ≤ 0 := by simpa using htn
      rw [Ioo_eq_empty (not_lt.2 h0)]
      simp
    | succ n ih =>
      intro t ht htn
      rw [Nat.cast_succ, mul_add, mul_one]
      rcases le_or_gt t τ with htτ | htτ
      · exact (h 0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht (by linarith)).trans le_add_self
      set s := t - τ with hs
      have hs0 : 0 ≤ s := by linarith
      have hsR : s ∈ Icc 0 R := ⟨hs0, by linarith [ht.2]⟩
      have hsn : s ≤ n * τ := by
        push_cast at htn
        linarith
      calc ∫⁻ r in Ioo 0 t, f r
          ≤ ∫⁻ r in Ioc 0 s ∪ Ioo s t, f r := by
            refine lintegral_mono_set fun r hr => ?_
            rcases le_or_gt r s with hrs | hrs
            · exact Or.inl ⟨hr.1, hrs⟩
            · exact Or.inr ⟨hrs, hr.2⟩
        _ ≤ (∫⁻ r in Ioc 0 s, f r) + ∫⁻ r in Ioo s t, f r := lintegral_union_le _ _ _
        _ ≤ 2 * n + 2 := by
            refine add_le_add ?_ (h s hsR t ⟨by linarith, ht.2⟩ (by linarith))
            rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := s))]
            exact ih s hsR hsn
  intro t ht
  have h0 : 0 ≤ t / τ := div_nonneg ht.1 hτ.le
  have h1 : t ≤ (⌈t / τ⌉₊ : ℝ) * τ := (div_le_iff₀ hτ).1 (Nat.le_ceil _)
  refine (key _ t ht h1).trans ?_
  have h2 : (2 : ℝ≥0∞) * ⌈t / τ⌉₊ = ENNReal.ofReal (2 * ⌈t / τ⌉₊) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [h2]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [(Nat.ceil_lt_add_one h0).le]

/-- A smooth affine path only depends on the values of the fields on `[0, T] × ℝ²`. -/
theorem IsAffinePath.congr {T : ℝ} {X₀ : FEConfig} {a b : Pot} {φ ψ : HPlane → ℂ}
    (h : IsAffinePath T X₀ a φ) (ha : ∀ k, EqOn (b k) (a k) (Icc 0 T ×ˢ univ))
    (hφ : EqOn ψ φ (Icc 0 T ×ˢ univ)) : IsAffinePath T X₀ b ψ := by
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : HPlane → F},
      HinfPath T f → EqOn g f (Icc 0 T ×ˢ univ) → HinfPath T g := by
    intro F _ _ f g hf hg
    refine ⟨hf.1.congr hg, fun J => ?_⟩
    obtain ⟨M, hM, hfM⟩ := hf.2 J
    refine ⟨M, hM, fun t ht => ?_⟩
    have hsl : EqOn g f (slab T) := fun z hz => hg ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
    have he : (fun x : Plane => iterD etx J g (t, x)) = fun x => iterD etx J f (t, x) :=
      funext fun x => iterD_congr hopen hsl J ⟨ht, mem_univ x⟩
    rw [he]
    exact hfM t ht
  refine ⟨fun k => key (h.a k) fun z hz => ?_, key h.φ fun z hz => ?_⟩
  · exact congrArg (· - X₀.a k z.2) (ha k hz)
  · exact congrArg (· - X₀.φ z.2) (hφ hz)

/-- **Theorem 4.4**, global regularity of smooth solutions, under the hypothesis `hcontrol`, which
is Proposition 4.3 and is proved in Section 9 of the paper; the time `T_*` is uniform for data with
`‖G‖_{L^∞ ∩ H¹} ≤ M` and energy at most `E`. The paper assumes `lam > 0`; for `lam < 0` the
potential term is absent from `higgsEnergy lam`. The constant `K N` in the energy estimate (4.6) is
missing in the paper. -/
theorem global_regularity {lam : ℝ}
    (hcontrol : ∃ Ts : ℝ → ℝ → ℝ, (∀ M E, 0 < Ts M E) ∧
      ∀ (M E T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig),
        IsSmoothSolution lam T A φ X → gaussSize (X 0) ≤ ENNReal.ofReal M →
        (X 0).higgsEnergy lam ≤ ENNReal.ofReal E →
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, t - s ≤ Ts M E → ∫⁻ r in Ioo s t, controlAt A φ r ≤ 2) :
    ∃ (K : ℕ → ℝ) (κ : ℕ → ℝ → ℝ → ℝ), ∀ X : FEConfig, IsSmoothConfig X → X.IsCoulomb →
      ∃ (a : Pot) (φ : HPlane → ℂ) (Y : ℝ → FEConfig),
        (∀ T > 0, IsSmoothSolution lam T (dtConn a) φ Y) ∧ (Y 0).Equiv X ∧
        ∀ (N : ℕ) (M E : ℝ), 1 ≤ N → gaussSize X ≤ ENNReal.ofReal M →
          X.higgsEnergy lam ≤ ENNReal.ofReal E → ∀ t : ℝ, 0 ≤ t →
            energyAt N (dtConn a) φ t ≤
              K N * energyAt N (dtConn a) φ 0 * Real.exp (κ N M E * t) := by
  obtain ⟨Ts, hTs, hctl⟩ := hcontrol
  set C : ℕ → ℝ := fun N => if h : 1 ≤ N then (energy_gronwall lam N h).choose else 0 with hCd
  have hC : ∀ N, 1 ≤ N → 0 ≤ C N ∧
      ∀ (T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig), IsSmoothSolution lam T A φ X →
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, energyAt N A φ t ≤
          energyAt N A φ s * Real.exp (C N * (∫⁻ r in Ioo s t, controlAt A φ r).toReal) := by
    intro N hN
    simp only [hCd, dite_eq_left hN]
    exact (energy_gronwall lam N hN).choose_spec
  refine ⟨fun N => Real.exp (2 * C N), fun N M E => 2 * C N / Ts M E, fun X hX hXC => ?_⟩
  obtain ⟨X₀, aI, φI, hX₀, hI, haae, hφae⟩ := exists_affine_data hX hXC
  -- solutions on `[0, R]` with the data `(aI, φI)`
  set Good : ℝ → Prop := fun R => ∃ (a : Pot) (φ : HPlane → ℂ), IsAffinePath R X₀ a φ ∧
    (∀ z ∈ slab R, SolvesCSSDT lam a φ z) ∧ (∀ k x, a k (0, x) = aI k x) ∧
    ∀ x, φ (0, x) = φI x with hGood
  have hequiv : ∀ (R : ℝ) (a : Pot) (φ : HPlane → ℂ) (Y : ℝ → FEConfig), 0 ≤ R →
      IsSmoothSolution lam R (dtConn a) φ Y → (∀ k x, a k (0, x) = aI k x) →
      (∀ x, φ (0, x) = φI x) → (Y 0).Equiv X := by
    intro R a φ Y hR hY ha hφ
    have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
    refine ⟨fun k => ?_, ?_⟩
    · have h1 : (Y 0).a k = aI k := by
        rw [hY.slice_a 0 h0 k]
        funext x
        rw [dtConn_apply_ex, ha]
      rw [h1]
      exact (haae k).symm
    · have h1 : (Y 0).φ = φI := by
        rw [hY.slice_φ 0 h0]
        exact funext hφ
      rw [h1]
      exact hφae.symm
  -- the control parameter
  have hint : ∀ (M E R : ℝ) (a : Pot) (φ : HPlane → ℂ), gaussSize X ≤ ENNReal.ofReal M →
      X.higgsEnergy lam ≤ ENNReal.ofReal E → 0 < R → IsAffinePath R X₀ a φ →
      (∀ z ∈ slab R, SolvesCSSDT lam a φ z) → (∀ k x, a k (0, x) = aI k x) →
      (∀ x, φ (0, x) = φI x) → ∀ t ∈ Icc 0 R, ∫⁻ r in Ioo 0 t, controlAt (dtConn a) φ r ≤
        ENNReal.ofReal (2 * (1 + t / Ts M E)) := by
    intro M E R a φ hM hE hR hp heq ha hφ
    obtain ⟨Y, hY⟩ := isSmoothSolution_of_path hR hX₀ hp heq
    have hq := hequiv R a φ Y hR.le hY ha hφ
    refine lintegral_le_of_short_intervals _ (hTs M E) (hctl M E R _ φ Y hY ?_ ?_)
    · rwa [FEConfig.gaussSize_congr hq.1 hq.2]
    · rwa [FEConfig.higgsEnergy_congr lam hq.1 hq.2]
  -- existence for short times
  obtain ⟨T₀, hT₀, hsol⟩ := exists_smooth_solution lam
  set e : ℝ := (covEnergy 3 (conn aI) φI).toReal + 1 with he
  have he0 : 0 < e := by
    have : 0 ≤ (covEnergy 3 (conn aI) φI).toReal := ENNReal.toReal_nonneg
    rw [he]; linarith
  set T₁ : ℝ := T₀ e with hT₁d
  have hT₁ : 0 < T₁ := hT₀ e
  have hfirst : Good T₁ := by
    have hcov : covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal e := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (Iterates.covEnergy_lt_top hX₀ hI 3).ne]
      exact ENNReal.ofReal_le_ofReal (by rw [he]; linarith)
    obtain ⟨a, φ, hp, heq, ha, hφ, -⟩ := hsol e T₁ X₀ aI φI he0 hT₁ le_rfl hX₀ hI hcov
    exact ⟨a, φ, hp, heq, ha, hφ⟩
  -- existence on every bounded time interval
  have hmono : ∀ R R', R' ≤ R → Good R → Good R' := by
    rintro R R' hle ⟨a, φ, hp, heq, ha, hφ⟩
    exact ⟨a, φ, hp.mono hle, fun z hz => heq z ⟨⟨hz.1.1, hz.1.2.trans_le hle⟩, hz.2⟩, ha, hφ⟩
  have hall : ∀ L : ℝ, 0 < L → Good L := by
    intro L hL
    set M := (gaussSize X).toReal
    set E := (X.higgsEnergy lam).toReal
    have hM : gaussSize X ≤ ENNReal.ofReal M := (ENNReal.ofReal_toReal (gaussSize_ne_top X)).ge
    have hE : X.higgsEnergy lam ≤ ENNReal.ofReal E :=
      (ENNReal.ofReal_toReal (higgsEnergy_ne_top lam X)).ge
    obtain ⟨S₀, C₃, hS₀, hC₃, hext⟩ := exists_extension_of_control_le lam
    set B : ℝ := 2 * (1 + L / Ts M E) with hB
    have hB0 : 0 ≤ B := by
      have := div_nonneg hL.le (hTs M E).le
      rw [hB]; linarith
    set τ : ℝ := S₀ (8 * (energySq 3 (conn aI) φI * Real.exp (C₃ * B)) + 1) / 2 with hτd
    have hτ : 0 < τ := half_pos (hS₀ _)
    have hstep : ∀ R, 0 < R → R ≤ L → Good R → Good (R + τ) := by
      rintro R hR hRL ⟨a, φ, hp, heq, ha, hφ⟩
      have hbound : ∀ R' ∈ Ioo 0 R,
          ∫⁻ r in Ioo 0 R', controlAt (dtConn a) φ r ≤ ENNReal.ofReal B := by
        intro R' hR'
        refine (hint M E R a φ hM hE hR hp heq ha hφ R' ⟨hR'.1.le, hR'.2.le⟩).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have := div_le_div_of_nonneg_right (hR'.2.le.trans hRL) (hTs M E).le
        rw [hB]; linarith
      obtain ⟨a', φ', hp', heq', hag⟩ := hext X₀ a φ R B hX₀ hR
        (fun R' hR' => hp.mono hR'.2.le) heq hbound hB0
      rw [energyAt_dtConn_zero 3 ha hφ] at hp' heq'
      have h0 : (0 : ℝ) ∈ Ico 0 R := ⟨le_rfl, hR⟩
      exact ⟨a', φ', hp', heq', fun k x => ((hag 0 h0 x).1 k).trans (ha k x),
        fun x => (hag 0 h0 x).2.trans (hφ x)⟩
    have hind : ∀ n : ℕ, Good (min L (T₁ + n * τ)) := by
      intro n
      induction n with
      | zero => exact hmono T₁ _ (by simp) hfirst
      | succ n ih =>
        have h0 : 0 < min L (T₁ + n * τ) := lt_min hL (by positivity)
        refine hmono _ _ ?_ (hstep _ h0 (min_le_left _ _) ih)
        rw [← min_add_add_right]
        refine min_le_min (by linarith) (le_of_eq ?_)
        push_cast
        ring
    obtain ⟨n, hn⟩ := exists_nat_ge (L / τ)
    have h1 : L ≤ T₁ + n * τ := by
      have := (div_le_iff₀ hτ).1 hn
      linarith
    have h2 := hind n
    rwa [min_eq_left h1] at h2
  -- patching the solutions on `[0, n + 1]`
  choose aa φφ hp heq ha hφ using fun n : ℕ => hall (n + 1) (by positivity)
  have hagree : ∀ (m n : ℕ) (z : HPlane), z.1 ∈ Icc (0 : ℝ) (m + 1) →
      z.1 ∈ Icc (0 : ℝ) (n + 1) → (∀ k, aa m k z = aa n k z) ∧ φφ m z = φφ n z := by
    intro m n z hm hn
    set R : ℝ := min ((m : ℝ) + 1) ((n : ℝ) + 1) with hR
    have hR0 : 0 < R := lt_min (by positivity) (by positivity)
    have h1 : R ≤ (m : ℝ) + 1 := min_le_left _ _
    have h2 : R ≤ (n : ℝ) + 1 := min_le_right _ _
    exact IsAffinePath.unique hR0 hX₀ ((hp m).mono h1) ((hp n).mono h2)
      (fun w hw => heq m w ⟨⟨hw.1.1, hw.1.2.trans_le h1⟩, hw.2⟩)
      (fun w hw => heq n w ⟨⟨hw.1.1, hw.1.2.trans_le h2⟩, hw.2⟩)
      (fun k x => (ha m k x).trans (ha n k x).symm)
      (fun x => (hφ m x).trans (hφ n x).symm) z.1 ⟨hm.1, le_min hm.2 hn.2⟩ z.2
  set a : Pot := fun k z => aa ⌈z.1⌉₊ k z with had
  set φ : HPlane → ℂ := fun z => φφ ⌈z.1⌉₊ z with hφd
  have hceil : ∀ t : ℝ, 0 ≤ t → t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1) := fun t ht =>
    ⟨ht, (Nat.le_ceil t).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hpath : ∀ T > 0, IsAffinePath T X₀ a φ ∧ ∀ z ∈ slab T, SolvesCSSDT lam a φ z := by
    intro T hT
    set n := ⌈T⌉₊
    have hTn : T ≤ (n : ℝ) + 1 := (hceil T hT.le).2
    have hak : ∀ k, EqOn (a k) (aa n k) (Icc 0 T ×ˢ univ) := fun k z hz =>
      (hagree _ n z (hceil z.1 hz.1.1) ⟨hz.1.1, hz.1.2.trans hTn⟩).1 k
    have hφk : EqOn φ (φφ n) (Icc 0 T ×ˢ univ) := fun z hz =>
      (hagree _ n z (hceil z.1 hz.1.1) ⟨hz.1.1, hz.1.2.trans hTn⟩).2
    refine ⟨((hp n).mono hTn).congr hak hφk, fun z hz => ?_⟩
    have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
    have hsub : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self subset_rfl
    exact SolvesCSSDT.congr (heq n z ⟨⟨hz.1.1, hz.1.2.trans_le hTn⟩, hz.2⟩) hopen hz
      (fun k => (hak k).mono hsub) (hφk.mono hsub)
  have ha0 : ∀ k x, a k (0, x) = aI k x := fun k x => by
    simp only [had]
    exact ha _ k x
  have hφ0 : ∀ x, φ (0, x) = φI x := fun x => by
    simp only [hφd]
    exact hφ _ x
  -- the time slices
  have hsolT : ∀ T > 0, ∃ Z : ℝ → FEConfig, IsSmoothSolution lam T (dtConn a) φ Z := fun T hT =>
    isSmoothSolution_of_path hT hX₀ (hpath T hT).1 (hpath T hT).2
  choose Z hZ using fun n : ℕ => hsolT (n + 1) (by positivity)
  set Y : ℝ → FEConfig := fun t => Z ⌈t⌉₊ t with hYd
  have hY : ∀ T > 0, IsSmoothSolution lam T (dtConn a) φ Y := by
    intro T hT
    obtain ⟨W, hW⟩ := hsolT T hT
    refine hW.congr_slices (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · funext k
      rw [(hZ _).slice_a t (hceil t ht.1) k, hW.slice_a t ht k]
    · rw [(hZ _).slice_φ t (hceil t ht.1), hW.slice_φ t ht]
    · exact (hZ _).smooth_slice t (hceil t ht.1)
  have hY0 : (Y 0).Equiv X := hequiv 1 a φ Y zero_le_one (hY 1 one_pos) ha0 hφ0
  refine ⟨a, φ, Y, hY, hY0, fun N M E hN hM hE t ht => ?_⟩
  -- the energy estimate
  obtain ⟨hCN, hgr⟩ := hC N hN
  have hT : (0 : ℝ) < t + 1 := by linarith
  have htm : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht, by linarith⟩
  have h1 := hgr (t + 1) _ φ Y (hY _ hT) 0 ⟨le_rfl, hT.le⟩ t htm
  have h2 := hint M E (t + 1) a φ hM hE hT (hpath _ hT).1 (hpath _ hT).2 ha0 hφ0 t htm
  have h3 : (∫⁻ r in Ioo 0 t, controlAt (dtConn a) φ r).toReal ≤ 2 * (1 + t / Ts M E) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg zero_le_two (add_nonneg zero_le_one (div_nonneg ht (hTs M E).le))) h2
  refine h1.trans ?_
  have h4 : Real.exp (2 * C N) * energyAt N (dtConn a) φ 0 * Real.exp (2 * C N / Ts M E * t) =
      energyAt N (dtConn a) φ 0 * Real.exp (C N * (2 * (1 + t / Ts M E))) := by
    rw [mul_comm (Real.exp (2 * C N)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 hCN))
    (energyAt_nonneg _ _ _ _)

end Magnetic
