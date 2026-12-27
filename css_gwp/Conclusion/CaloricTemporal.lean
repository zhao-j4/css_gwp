module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Approximation
import css_gwp.Conclusion.Smooth
import css_gwp.Conclusion.Strong
import css_gwp.Conclusion.Limit
import css_gwp.Energy.Shift
import css_gwp.Energy.Envelope
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Introduction.Conservation

/-!
# Section 11: limits of smooth solutions in caloric-temporal gauge

Limits of smooth solutions in caloric-temporal gauge (`IsLimitCT`): existence (`exists_limitCT`),
uniqueness (`IsLimitCT.unique`), continuity in the data (`limitCT_continuous`) and the conservation
laws (`IsLimitCT.conserved`). Theorem 11.1 for finite-energy solutions, in the sense of
distributions, is in `css_gwp.Conclusion.Distributional.Solutions`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

theorem IsSmoothCT.mono_time {lam T T' S : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothCT lam T S A φ X) (hT' : 0 < T') (hTT : T' ≤ T) :
    IsSmoothCT lam T' S A φ X :=
  ⟨h.dp.mono_time hT' hTT,
    ⟨fun z hz => h.gauge.caloric z ⟨hz.1, ⟨hz.2.1.1, hz.2.1.2.trans hTT⟩, hz.2.2⟩,
      fun t ht => h.gauge.temporal t ⟨ht.1, ht.2.trans hTT⟩⟩, h.coulomb⟩

/-- A smooth solution in caloric-temporal gauge is a continuous path in `𝔈`. -/
theorem IsSmoothCT.continuousOn {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothCT lam T S A φ X) :
    ContinuousOn (fun t => X t 0) (Icc 0 T) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  refine (h.dp.continuous t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have e : (fun x => (X r 0).G x - (X t 0).G x) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h.dp.G_ae_eq hT hS hr, h.dp.G_ae_eq hT hS ht] with x h1 h2
    rw [h1, h2, sub_self]
  rw [FEConfig.edist_def, eLpNorm_congr_ae e]
  simp

/-- Two sequences of smooth solutions whose data have the same limit stay close. -/
theorem ct_smooth_stable {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A A' : ℕ → DConn} {φ φ' : ℕ → DSpace → ℂ} {X X' : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) (h' : IsSmoothCTSeq lam T S Γ A' φ' X' X₀) :
    Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (X n t 0) (X' n t 0)) atTop (𝓝 0) := by
  have hs : IsSmoothCTSeq lam T S Γ (fun n => if Even n then A (n / 2) else A' (n / 2))
      (fun n => if Even n then φ (n / 2) else φ' (n / 2))
      (fun n => if Even n then X (n / 2) else X' (n / 2)) X₀ :=
    ⟨fun n => by split_ifs; exacts [h.sol _, h'.sol _],
      fun n => by split_ifs; exacts [h.gauss _, h'.gauss _],
      (tendsto_mix h.conv h'.conv).congr fun n => by split_ifs <;> rfl⟩
  refine ((ct_energy_cauchy hlam hT hS hs).comp tendsto_two_mul_pair).congr fun n => ?_
  have h1 : ¬Even (2 * n + 1) := by simp
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [Function.comp_apply, even_two_mul, ite_true, h1, ite_false, h2,
    Nat.mul_div_cancel_left n two_pos]

/-- `IsLimitCT` on a shorter time interval. -/
theorem IsLimitCT.mono_time {lam T T' S : ℝ} {X : ℝ → FEConfig} (h : IsLimitCT lam T S X)
    (hT' : 0 < T') (hTT : T' ≤ T) : IsLimitCT lam T' S X := by
  obtain ⟨Γ, A, φ, Y, h1, h2, h3⟩ := h
  refine ⟨Γ, A, φ, Y, fun n => (h1 n).mono_time hT' hTT, h2, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => biSup_mono fun t ht => ⟨ht.1, ht.2.trans hTT⟩

/-- The rough solutions inherit continuity and the conservation laws. -/
theorem IsLimitCT.conserved {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsLimitCT lam T S X) : ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧ (X t).degree = (X 0).degree ∧
        (X t).G =ᵐ[volume] (X 0).G := by
  obtain ⟨Γ, A, φ, Y, h1, h2, h3⟩ := h
  obtain ⟨hcont, hG⟩ := continuousOn_of_distE_limit (Z := fun n t => Y n t 0)
    (fun n => (h1 n).continuousOn hT hS) (fun n s hs t ht =>
      ((h1 n).dp.G_ae_eq hT hS hs).trans ((h1 n).dp.G_ae_eq hT hS ht).symm) h3
  refine ⟨hcont, fun t ht => ?_⟩
  obtain ⟨hE, hN⟩ := conservation_of_limit hlam.le
    (fun n => (h1 n).dp.isSmoothSolution_zero hT hS) (fun t ht => tendsto_at h3 ht) t ht
  exact ⟨hE, hN, hG t ht 0 (left_mem_Icc.2 hT.le)⟩

theorem IsLimitCT.isCoulomb {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {X : ℝ → FEConfig}
    (h : IsLimitCT lam T S X) : (X 0).IsCoulomb := by
  obtain ⟨Γ, A, φ, Y, h1, -, h3⟩ := h
  exact isCoulomb_of_tendsto (fun n => (h1 n).isCoulomb hT hS)
    (tendsto_at (Z := fun n t => Y n t 0) h3 (left_mem_Icc.2 hT.le))

/-- Uniqueness of limits of smooth solutions in caloric-temporal gauge with given data. For all
finite-energy solutions see `solutionCT_unique`. -/
theorem IsLimitCT.unique {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X X' : ℝ → FEConfig} (h : IsLimitCT lam T S X) (h' : IsLimitCT lam T S X')
    (h0 : (X 0).Equiv (X' 0)) : ∀ t ∈ Icc 0 T, (X t).Equiv (X' t) := by
  intro t ht
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  obtain ⟨Γ, A, φ, Y, h1, h2, h3⟩ := h
  obtain ⟨Γ', A', φ', Y', h1', h2', h3'⟩ := h'
  have hs : IsSmoothCTSeq lam T S (max Γ Γ') A φ Y (X 0) :=
    ⟨h1, fun n => (h2 n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      tendsto_at (Z := fun n t => Y n t 0) h3 h00⟩
  have hs' : IsSmoothCTSeq lam T S (max Γ Γ') A' φ' Y' (X 0) :=
    ⟨h1', fun n => (h2' n).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
      (tendsto_at (Z := fun n t => Y' n t 0) h3' h00).congr fun n => distE_congr_right _ h0.symm⟩
  have e1 := tendsto_at (Z := fun n t => Y n t 0) h3 ht
  have e2 := tendsto_at (Z := fun n t => Y' n t 0) h3' ht
  have e3 : Tendsto (fun n => distE (Y n t 0) (Y' n t 0)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ct_smooth_stable hlam hT hS hs hs') (fun _ => zero_le)
      fun n => le_iSup₂ (f := fun t _ => distE (Y n t 0) (Y' n t 0)) t ht
  refine equiv_of_tendsto e1 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using e3.add e2) (fun _ => zero_le) fun n => distE_triangle _ (Y' n t 0) _)

/-- The solutions with index at least `⌈T⌉` are defined on `[0, T]`. -/
theorem ct_growing_shift {lam S : ℝ} {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ}
    {Y : ℕ → ℝ → ℝ → FEConfig} (h : ∀ n : ℕ, IsSmoothCT lam (n + 1) S (A n) (φ n) (Y n)) {T : ℝ}
    (hT : 0 < T) (n : ℕ) :
    IsSmoothCT lam T S (A (n + ⌈T⌉₊)) (φ (n + ⌈T⌉₊)) (Y (n + ⌈T⌉₊)) := by
  refine (h (n + ⌈T⌉₊)).mono_time hT ?_
  have := Nat.le_ceil T
  push_cast
  linarith [n.cast_nonneg (α := ℝ)]

/-- Smooth solutions on growing time intervals whose data converge are Cauchy on `[0, T]`. -/
theorem ct_growing_cauchy {lam S Γ : ℝ} (hlam : 0 < lam) (hS : 0 < S) {X₀ : FEConfig}
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {Y : ℕ → ℝ → ℝ → FEConfig}
    (h : ∀ n : ℕ, IsSmoothCT lam (n + 1) S (A n) (φ n) (Y n))
    (hG : ∀ n, eLpNorm (Y n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (Y n 0 0) X₀) atTop (𝓝 0)) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T, distE (Y p.1 t 0) (Y p.2 t 0)) atTop (𝓝 0) := by
  have hsh := ct_growing_shift h hT
  generalize ⌈T⌉₊ = m at hsh
  have hs : IsSmoothCTSeq lam T S Γ (fun n => A (n + m)) (fun n => φ (n + m))
      (fun n => Y (n + m)) X₀ :=
    ⟨hsh, fun n => hG _,
      (tendsto_add_atTop_iff_nat (f := fun n => distE (Y n 0 0) X₀) m).2 h0⟩
  have key := ct_energy_cauchy hlam hT hS hs
  exact tendsto_pair_of_shift (F := fun n k => ⨆ t ∈ Icc 0 T, distE (Y n t 0) (Y k t 0)) m key

/-- `exists_distE_limit`, when the bound for the Gauss tension field holds from an index on. -/
theorem exists_distE_limit_shift {Z : ℕ → FEConfig} {Γ : ℝ} (m : ℕ)
    (hg : ∀ n, eLpNorm (Z (n + m)).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (hc : Tendsto (fun p : ℕ × ℕ => distE (Z p.1) (Z p.2)) atTop (𝓝 0)) :
    ∃ Y : FEConfig, Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0) := by
  have hc' := tendsto_pair_shift (F := fun n k => distE (Z n) (Z k)) m hc
  obtain ⟨Y, hY, -⟩ := exists_distE_limit (Z := fun n => Z (n + m)) hg hc'
  exact ⟨Y, (tendsto_add_atTop_iff_nat (f := fun n => distE (Z n) Y) m).1 hY⟩

/-- The Gauss tension fields are bounded at time `t`, from an index on. -/
theorem ct_growing_gauss {lam S Γ : ℝ} (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {Y : ℕ → ℝ → ℝ → FEConfig}
    (h : ∀ n : ℕ, IsSmoothCT lam (n + 1) S (A n) (φ n) (Y n))
    (hG : ∀ n, eLpNorm (Y n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : ℕ, ∀ n, eLpNorm (Y (n + m) t 0).G ⊤ volume ≤ ENNReal.ofReal Γ := by
  obtain ⟨m, hm⟩ := exists_nat_ge t
  refine ⟨m, fun n => ?_⟩
  have h1 : t ∈ Icc (0 : ℝ) (((n + m : ℕ) : ℝ) + 1) := by
    refine ⟨ht, ?_⟩
    push_cast
    linarith [n.cast_nonneg (α := ℝ)]
  rw [eLpNorm_congr_ae ((h (n + m)).dp.G_ae_eq (by positivity) hS h1)]
  exact hG _

/-- The pointwise limit of smooth solutions on growing time intervals. -/
theorem ct_growing_limit {lam S Γ : ℝ} (hlam : 0 < lam) (hS : 0 < S) {X₀ : FEConfig}
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {Y : ℕ → ℝ → ℝ → FEConfig}
    (h : ∀ n : ℕ, IsSmoothCT lam (n + 1) S (A n) (φ n) (Y n))
    (hG : ∀ n, eLpNorm (Y n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (Y n 0 0) X₀) atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Z : FEConfig, Tendsto (fun n => distE (Y n t 0) Z) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := ct_growing_gauss hS h hG ht
  refine exists_distE_limit_shift (Z := fun n => Y n t 0) m hm ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ct_growing_cauchy hlam hS h hG h0 (show 0 < t + 1 by linarith)) (fun _ => zero_le) fun p =>
    le_iSup₂ (f := fun r _ => distE (Y p.1 r 0) (Y p.2 r 0)) t ⟨ht, by linarith⟩

/-- Smooth solutions on growing time intervals whose data converge have a limit. -/
theorem exists_limitCT_of_smooth {lam S Γ : ℝ} (hlam : 0 < lam) (hS : 0 < S) {X₀ : FEConfig}
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {Y : ℕ → ℝ → ℝ → FEConfig}
    (h : ∀ n : ℕ, IsSmoothCT lam (n + 1) S (A n) (φ n) (Y n))
    (hG : ∀ n, eLpNorm (Y n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (Y n 0 0) X₀) atTop (𝓝 0)) :
    ∃ X : ℝ → FEConfig, (X 0).Equiv X₀ ∧ (∀ T > 0, IsLimitCT lam T S X) ∧
      ∀ T > 0, Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t 0) (X t)) atTop (𝓝 0) := by
  have hpt : ∀ t, ∃ Z : FEConfig, 0 ≤ t →
      Tendsto (fun n => distE (Y n t 0) Z) atTop (𝓝 0) := fun t => by
    by_cases ht : 0 ≤ t
    · obtain ⟨Z, hZ⟩ := ct_growing_limit hlam hS h hG h0 ht
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨X₀, fun h => absurd h ht⟩
  choose X hX using hpt
  have hunif : ∀ T > 0, Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t 0) (X t)) atTop (𝓝 0) :=
    fun T hT => tendsto_iSup_distE_of_cauchy (Z := fun n t => Y n t 0)
      (ct_growing_cauchy hlam hS h hG h0 hT) fun t ht => hX t ht.1
  refine ⟨X, equiv_of_tendsto (hX 0 le_rfl) h0, fun T hT => ?_, hunif⟩
  exact ⟨Γ, fun n => A (n + ⌈T⌉₊), fun n => φ (n + ⌈T⌉₊), fun n => Y (n + ⌈T⌉₊),
    ct_growing_shift h hT, fun n => hG _,
    (tendsto_add_atTop_iff_nat (f := fun n => ⨆ t ∈ Icc 0 T, distE (Y n t 0) (X t)) ⌈T⌉₊).2
      (hunif T hT)⟩

/-- A smooth solution with data close to `X₀`. -/
theorem exists_smooth_ct_near {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X₀ : FEConfig} (hc : X₀.IsCoulomb) (hm : MemE (1 / 2) lam S X₀) (hΓ : 0 ≤ Γ)
    (hG : eLpNorm X₀.G ⊤ volume ≤ ENNReal.ofReal Γ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig), IsSmoothCT lam T S A φ X ∧
      eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal (Γ + 1) ∧ distE (X 0 0) X₀ < ε := by
  obtain ⟨Z, hs, hcZ, hmZ, hGZ, hd⟩ := exists_smooth_near hlam hc hm hΓ hG hε
  obtain ⟨A, φ, X, h1, h2⟩ := exists_smooth_ct hlam hT hS hs hcZ hmZ
  refine ⟨A, φ, X, h1, ?_, ?_⟩
  · rwa [eLpNorm_congr_ae h2.G_ae_eq]
  · rwa [distE_congr_left h2]

/-- **Theorem 11.1** (`thm:cts`) in caloric-temporal gauge, construction of rough solutions: they
are the limit of one sequence of smooth solutions, uniformly on every compact time interval. The
`n`-th smooth solution is defined on `[0, n + 1]`. -/
theorem exists_limitCT {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {X₀ : FEConfig}
    (hc : X₀.IsCoulomb) (hm : MemE (1 / 2) lam S X₀) :
    ∃ X : ℝ → FEConfig, ContinuousOn X (Ici 0) ∧ (X 0).Equiv X₀ ∧ (∀ T > 0, IsLimitCT lam T S X) ∧
      ∃ (Γ : ℝ) (A : ℕ → DConn) (φ : ℕ → DSpace → ℂ) (Y : ℕ → ℝ → ℝ → FEConfig),
        (∀ n : ℕ, IsSmoothCT lam (n + 1) S (A n) (φ n) (Y n)) ∧
        (∀ n, eLpNorm (Y n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ) ∧
        ∀ T > 0, Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t 0) (X t)) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ, hG⟩ := X₀.exists_gauss_bound
  choose A φ Y h1 h2 h3 using fun n : ℕ =>
    exists_smooth_ct_near (T := (n : ℝ) + 1) hlam (by positivity) hS hc hm hΓ hG (inv_succ_pos n)
  obtain ⟨X, hX0, hX, hlim⟩ := exists_limitCT_of_smooth hlam hS h1 h2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_succ
      (fun _ => zero_le) fun n => (h3 n).le)
  refine ⟨X, fun t ht => ?_, hX0, hX, Γ + 1, A, φ, Y, h1, h2, hlim⟩
  have ht0 : (0 : ℝ) ≤ t := ht
  refine (((hX (t + 1) (by linarith)).conserved hlam (by linarith) hS).1 t
    ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show t < t + 1 by linarith))] with r h1 h2 using ⟨h1, h2.le⟩

/-- A smooth solution which is close to a given finite-energy solution on `[0, T]`. -/
theorem IsLimitCT.exists_smooth_near {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsLimitCT lam T S X) (hm : MemE (1 / 2) lam S (X 0)) (hΓ : 0 ≤ Γ)
    (hG : eLpNorm (X 0).G ⊤ volume ≤ ENNReal.ofReal Γ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (A : DConn) (φ : DSpace → ℂ) (Y : ℝ → ℝ → FEConfig), IsSmoothCT lam T S A φ Y ∧
      eLpNorm (Y 0 0).G ⊤ volume ≤ ENNReal.ofReal (Γ + 1) ∧
      ⨆ t ∈ Icc 0 T, distE (Y t 0) (X t) ≤ ε := by
  choose A φ Y h1 h2 h3 using fun n : ℕ => exists_smooth_ct_near (T := (n : ℝ) + 1) hlam
    (by positivity) hS (h.isCoulomb hT hS) hm hΓ hG (inv_succ_pos n)
  obtain ⟨Z, hZ0, hZ, hlim⟩ := exists_limitCT_of_smooth hlam hS h1 h2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_succ
      (fun _ => zero_le) fun n => (h3 n).le)
  have hu := (hZ T hT).unique hlam hT hS h hZ0
  obtain ⟨n, hn, hnT⟩ := ((ENNReal.tendsto_nhds_zero.1 (hlim T hT) ε hε).and
    (eventually_ge_atTop ⌈T⌉₊)).exists
  have hTn : T ≤ (n : ℝ) + 1 := by
    have h4 : (⌈T⌉₊ : ℝ) ≤ n := by exact_mod_cast hnT
    linarith [Nat.le_ceil T]
  refine ⟨A n, φ n, Y n, (h1 n).mono_time hT hTn, h2 n, iSup₂_le fun t ht => ?_⟩
  rw [← distE_congr_right _ (hu t ht)]
  exact (le_iSup₂ (f := fun t _ => distE (Y n t 0) (Z t)) t ht).trans hn

/-- Stability in the metric `dist_𝔈` in caloric-temporal gauge. -/
theorem limitCT_stable {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S) (hΓ : 0 ≤ Γ)
    {X : ℕ → ℝ → FEConfig} {Y : ℝ → FEConfig} (h : ∀ n, IsLimitCT lam T S (X n))
    (h' : IsLimitCT lam T S Y) (hm : ∀ n, MemE (1 / 2) lam S (X n 0))
    (hm' : MemE (1 / 2) lam S (Y 0))
    (hG : ∀ n, eLpNorm (X n 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (hG' : eLpNorm (Y 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (X n 0) (Y 0)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (X n t) (Y t)) atTop (𝓝 0) := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  choose A φ Z z1 z2 z3 using fun n : ℕ =>
    (h n).exists_smooth_near hlam hT hS (hm n) hΓ (hG n) (inv_succ_pos n)
  choose A' φ' Z' w1 w2 w3 using fun n : ℕ =>
    h'.exists_smooth_near hlam hT hS hm' hΓ hG' (inv_succ_pos n)
  have hz0 : Tendsto (fun n => distE (Z n 0 0) (Y 0)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_inv_succ.add h0) (fun _ => zero_le) fun n =>
      (distE_triangle _ (X n 0) _).trans (add_le_add_left
        ((le_iSup₂ (f := fun t _ => distE (Z n t 0) (X n t)) 0 h00).trans (z3 n)) _)
  have hw0 : Tendsto (fun n => distE (Z' n 0 0) (Y 0)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_succ
      (fun _ => zero_le) fun n =>
        (le_iSup₂ (f := fun t _ => distE (Z' n t 0) (Y t)) 0 h00).trans (w3 n)
  have hs := ct_smooth_stable hlam hT hS ⟨z1, z2, hz0⟩ ⟨w1, w2, hw0⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_inv_succ.add hs).add tendsto_inv_succ) (fun _ => zero_le)
    fun n => iSup₂_le fun t ht => ?_
  refine (distE_triangle _ (Z' n t 0) _).trans (add_le_add
    ((distE_triangle _ (Z n t 0) _).trans (add_le_add ?_ ?_)) ?_)
  · rw [distE_symm]
    exact (le_iSup₂ (f := fun t _ => distE (Z n t 0) (X n t)) t ht).trans (z3 n)
  · exact le_iSup₂ (f := fun t _ => distE (Z n t 0) (Z' n t 0)) t ht
  · exact (le_iSup₂ (f := fun t _ => distE (Z' n t 0) (Y t)) t ht).trans (w3 n)

/-- Continuity of the data-to-solution map in caloric-temporal gauge, for limits of smooth
solutions. -/
theorem limitCT_continuous {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    (Φ : FEConfig → ℝ → FEConfig)
    (hΦ : ∀ X₀ : FEConfig, X₀.IsCoulomb → MemE (1 / 2) lam S X₀ →
      IsLimitCT lam T S (Φ X₀) ∧ (Φ X₀ 0).Equiv X₀)
    {X₀ : FEConfig} (hc : X₀.IsCoulomb) (hm : MemE (1 / 2) lam S X₀) :
    TendstoUniformlyOn Φ (Φ X₀) (𝓝[{Y | Y.IsCoulomb}] X₀) (Icc 0 T) := by
  rw [tendstoUniformlyOn_iff_seq_tendstoUniformlyOn]
  intro u hu
  obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
  have hd : Tendsto (fun n => distE (u n) X₀) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 hu1) (fun _ => zero_le) fun _ => distE_le_edist _ _
  obtain ⟨Γ, hΓ, hG', hev⟩ := exists_gauss_bound_of_tendsto hu1
  obtain ⟨m, hall⟩ := eventually_atTop.1 (hu2.and (hev.and (eventually_memE hm hd)))
  have hn : ∀ n, m ≤ n + m := fun n => Nat.le_add_left _ _
  have hΦn := fun n => hΦ (u (n + m)) (hall _ (hn n)).1 (hall _ (hn n)).2.2
  have hΦ0 := hΦ X₀ hc hm
  have key : TendstoUniformlyOn (fun n => Φ (u (n + m))) (Φ X₀) atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_of_distE
      (fun n t ht => (((hΦn n).1.conserved hlam hT hS).2 t ht).2.2)
      (fun t ht => ((hΦ0.1.conserved hlam hT hS).2 t ht).2.2) ?_ ?_
    · rw [tendsto_iff_edist_tendsto_0]
      exact (((tendsto_add_atTop_iff_nat m).2 (tendsto_iff_edist_tendsto_0.1 hu1))).congr fun n =>
        (edist_congr_equiv (hΦn n).2 hΦ0.2).symm
    · refine limitCT_stable hlam hT hS hΓ (fun n => (hΦn n).1) hΦ0.1
        (fun n => (hΦn n).2.symm.memE (hall _ (hn n)).2.2) (hΦ0.2.symm.memE hm) (fun n => ?_) ?_
        (((tendsto_add_atTop_iff_nat m).2 hd).congr fun n => ?_)
      · rw [eLpNorm_congr_ae (hΦn n).2.G_ae_eq]
        exact (hall _ (hn n)).2.1
      · rwa [eLpNorm_congr_ae hΦ0.2.G_ae_eq]
      · rw [distE_congr_left (hΦn n).2, distE_congr_right _ hΦ0.2]
  rw [EMetric.tendstoUniformlyOn_iff] at key ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (key ε hε)
  filter_upwards [eventually_ge_atTop (N + m)] with n hn t ht
  have := hN (n - m) (by omega) t ht
  rwa [Nat.sub_add_cancel (by omega)] at this

end Magnetic
