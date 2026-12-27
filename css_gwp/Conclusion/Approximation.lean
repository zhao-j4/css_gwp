module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.Basic
import css_gwp.Caloric.GeneralRegularisation.Approximation
import css_gwp.Conservation.Continuity
import css_gwp.Picard.ApproxData.Limits
import css_gwp.Continuation.Continuation.Config

/-!
# Section 11: tools for the limits

* `exists_smooth_near`: smooth approximation of data in Coulomb gauge.
* `tendsto_mix`, `tendsto_two_mul_pair`: two sequences as one, to compare solutions with the same
  limit of the data.
* `tendstoUniformlyOn_of_distE`: convergence in `dist_𝔈` is convergence in the topology of `𝔈` when
  the Gauss tension fields do not depend on time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- Smooth approximation of data in Coulomb gauge. -/
theorem exists_smooth_near {lam S Γ : ℝ} (hlam : 0 < lam) {X₀ : FEConfig} (hc : X₀.IsCoulomb)
    (hm : MemE (1 / 2) lam S X₀) (hΓ : 0 ≤ Γ) (hG : eLpNorm X₀.G ⊤ volume ≤ ENNReal.ofReal Γ)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : FEConfig, IsSmoothConfig Y ∧ Y.IsCoulomb ∧
      MemE (1 / 2) lam S Y ∧ eLpNorm Y.G ⊤ volume ≤ ENNReal.ofReal (Γ + 1) ∧ distE Y X₀ < ε := by
  obtain ⟨Y, hs, hY, hlim, hd, hcoul⟩ := exists_smooth_config_approx hlam hm
  have h1 : ∀ᶠ n in atTop, eLpNorm (Y n).G ⊤ volume < ENNReal.ofReal (Γ + 1) :=
    eventually_lt_of_limsup_lt (hlim.trans_lt (hG.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))))
  obtain ⟨n, h2, h3⟩ := (h1.and (hd.eventually_lt_const hε)).exists
  exact ⟨Y n, hs n, hcoul hc n, hY n, h2.le, h3⟩

theorem edist_congr_equiv {X X' Y Y' : FEConfig} (h : X.Equiv X') (h' : Y.Equiv Y') :
    edist X Y = edist X' Y' := by
  have e1 := (FEConfig.edist_eq_zero_iff _ _).2 h
  have e2 := (FEConfig.edist_eq_zero_iff _ _).2 h'
  refine le_antisymm ?_ ?_
  · refine (edist_triangle4 _ X' Y' _).trans ?_
    rw [edist_comm Y', e1, e2, zero_add, add_zero]
  · refine (edist_triangle4 _ X Y _).trans ?_
    rw [edist_comm X', e1, e2, zero_add, add_zero]

theorem tendsto_mix {α : Type*} {l : Filter α} {u v : ℕ → α} (hu : Tendsto u atTop l)
    (hv : Tendsto v atTop l) :
    Tendsto (fun n => if Even n then u (n / 2) else v (n / 2)) atTop l :=
  (hu.comp (Nat.tendsto_div_const_atTop two_ne_zero)).if'
    (hv.comp (Nat.tendsto_div_const_atTop two_ne_zero))

theorem tendsto_two_mul_pair :
    Tendsto (fun n : ℕ => ((2 * n, 2 * n + 1) : ℕ × ℕ)) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  refine Tendsto.prodMk ?_ ?_
  · exact tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id
  · exact tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id

/-- The converse of `tendsto_pair_of_shift`. -/
theorem tendsto_pair_shift {F : ℕ → ℕ → ℝ≥0∞} (m : ℕ)
    (h : Tendsto (fun p : ℕ × ℕ => F p.1 p.2) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => F (p.1 + m) (p.2 + m)) atTop (𝓝 0) := by
  have hs : Tendsto (fun p : ℕ × ℕ => ((p.1 + m, p.2 + m) : ℕ × ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun p => Prod.mk_le_mk.2 ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩)
      tendsto_id
  exact h.comp hs

/-- Finitely many terms of a sequence do not matter for the Cauchy property. -/
theorem tendsto_pair_of_shift {F : ℕ → ℕ → ℝ≥0∞} (m : ℕ)
    (h : Tendsto (fun p : ℕ × ℕ => F (p.1 + m) (p.2 + m)) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => F p.1 p.2) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro ε hε
  obtain ⟨⟨N, M⟩, hN⟩ := eventually_atTop.1 (h ε hε)
  refine eventually_atTop.2 ⟨(N + m, M + m), fun p hp => ?_⟩
  have hp1 : N + m ≤ p.1 := hp.1
  have hp2 : M + m ≤ p.2 := hp.2
  have h1 := hN (p.1 - m, p.2 - m) ⟨by dsimp only; omega, by dsimp only; omega⟩
  dsimp only at h1
  rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h1

/-- The error `1 / (n + 1)`. -/
theorem tendsto_inv_succ : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
  have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using h1

theorem inv_succ_pos (n : ℕ) : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
  ENNReal.inv_pos.2 (by finiteness)

theorem tendsto_at {I : Set ℝ} {Z : ℕ → ℝ → FEConfig} {Y : ℝ → FEConfig}
    (h : Tendsto (fun n => ⨆ t ∈ I, distE (Z n t) (Y t)) atTop (𝓝 0)) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun n => distE (Z n t) (Y t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => le_iSup₂ (f := fun t _ => distE (Z n t) (Y t)) t ht

theorem equiv_of_tendsto {Z : ℕ → FEConfig} {Y Y' : FEConfig}
    (h : Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0))
    (h' : Tendsto (fun n => distE (Z n) Y') atTop (𝓝 0)) : Y.Equiv Y' := by
  rw [← distE_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto' (by simpa using h.add h') fun n => ?_) zero_le
  exact (distE_triangle _ (Z n) _).trans (by rw [distE_symm Y])

/-- A bound for the Gauss tension field of a finite-energy configuration. -/
theorem FEConfig.exists_gauss_bound (X : FEConfig) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ eLpNorm X.G ⊤ volume ≤ ENNReal.ofReal Γ :=
  ⟨(eLpNorm X.G ⊤ volume).toReal, ENNReal.toReal_nonneg,
    (ENNReal.ofReal_toReal X.memLp_G.eLpNorm_ne_top).ge⟩

/-- Data which converge in `𝔈` have bounded Gauss tension fields. -/
theorem exists_gauss_bound_of_tendsto {X : ℕ → FEConfig} {Y : FEConfig}
    (h : Tendsto X atTop (𝓝 Y)) : ∃ Γ : ℝ, 0 ≤ Γ ∧ eLpNorm Y.G ⊤ volume ≤ ENNReal.ofReal Γ ∧
      ∀ᶠ n in atTop, eLpNorm (X n).G ⊤ volume ≤ ENNReal.ofReal Γ := by
  obtain ⟨Γ, hΓ, hG⟩ := Y.exists_gauss_bound
  refine ⟨Γ + 1, by linarith, hG.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩
  filter_upwards [(tendsto_iff_edist_tendsto_0.1 h).eventually_lt_const
    (zero_lt_one (α := ℝ≥0∞))] with n hn
  rw [FEConfig.edist_def] at hn
  have e : (X n).G = (fun x => (X n).G x - Y.G x) + Y.G := by funext x; simp
  rw [e]
  refine (eLpNorm_add_le le_top).trans ?_
  rw [ENNReal.ofReal_add hΓ zero_le_one, add_comm, ENNReal.ofReal_one]
  exact add_le_add hG (le_add_self.trans hn.le)

/-- Uniform convergence in the topology of `𝔈`, for paths with constant Gauss tension fields. -/
theorem tendstoUniformlyOn_of_distE {T : ℝ} {X : ℕ → ℝ → FEConfig}
    {Y : ℝ → FEConfig} (hX : ∀ n, ∀ t ∈ Icc 0 T, (X n t).G =ᵐ[volume] (X n 0).G)
    (hY : ∀ t ∈ Icc 0 T, (Y t).G =ᵐ[volume] (Y 0).G)
    (h0 : Tendsto (fun n => X n 0) atTop (𝓝 (Y 0)))
    (h : Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (X n t) (Y t)) atTop (𝓝 0)) :
    TendstoUniformlyOn X Y atTop (Icc 0 T) := by
  rw [EMetric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 := (h.add (tendsto_iff_edist_tendsto_0.1 h0)).eventually_lt_const (u := ε) (by simpa)
  filter_upwards [h1] with n hn t ht
  refine lt_of_le_of_lt ?_ hn
  rw [edist_comm, FEConfig.edist_def]
  refine add_le_add (le_iSup₂ (f := fun t _ => distE (X n t) (Y t)) t ht) ?_
  have e : (fun x => (X n t).G x - (Y t).G x) =ᵐ[volume] fun x => (X n 0).G x - (Y 0).G x := by
    filter_upwards [hX n t ht, hY t ht] with x h1 h2 using by rw [h1, h2]
  rw [eLpNorm_congr_ae e, FEConfig.edist_def]
  exact le_add_self

/-- Convergence in `dist_𝔈` preserves the condition `𝔈(S)`. -/
theorem eventually_memE {lam S : ℝ} {X : ℕ → FEConfig} {Y : FEConfig}
    (hY : MemE (1 / 2) lam S Y) (h : Tendsto (fun n => distE (X n) Y) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemE (1 / 2) lam S (X n) := by
  have h1 : ∀ j, Tendsto (fun n => eLpNorm ((X n).dG j) 2 volume) atTop
      (𝓝 (eLpNorm (Y.dG j) 2 volume)) := fun j => by
    refine FiniteOrder.tendsto_eLpNorm_of_sub (Y.memLp_dG j).eLpNorm_ne_top ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    unfold distE distG
    refine le_trans ?_ (le_self_add.trans' (le_self_add.trans' le_add_self))
    exact (Finset.single_le_sum (f := fun j => eLpNorm (fun x => (X n).dG j x - Y.dG j x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self
  have h2 : Tendsto (fun n => 1 + (X n).higgsEnergy lam +
      ∑ j, eLpNorm ((X n).dG j) 2 volume ^ 2) atTop
      (𝓝 (1 + Y.higgsEnergy lam + ∑ j, eLpNorm (Y.dG j) 2 volume ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_higgsEnergy lam h)).add
      (tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.pow (h1 j))
  exact h2.eventually_lt_const hY

/-- The limit of data in Coulomb gauge is in Coulomb gauge. -/
theorem isCoulomb_of_tendsto {Z : ℕ → FEConfig} {Y : FEConfig} (hc : ∀ n, (Z n).IsCoulomb)
    (h : Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0)) : Y.IsCoulomb := by
  have hda : ∀ n (j k : Fin 2), eLpNorm (fun x => (Z n).da j k x - Y.da j k x) 2 volume ≤
      distE (Z n) Y := fun n j k => by
    unfold distE distA
    refine le_trans ?_ (le_self_add.trans' (le_add_self.trans' le_add_self))
    exact (Finset.single_le_sum
      (f := fun k => eLpNorm (fun x => (Z n).da j k x - Y.da j k x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans (Finset.single_le_sum
      (f := fun j => ∑ k, eLpNorm (fun x => (Z n).da j k x - Y.da j k x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j))
  have h1 : ∀ n, eLpNorm (fun x => Y.da 0 0 x + Y.da 1 1 x) 2 volume ≤
      distE (Z n) Y + distE (Z n) Y := fun n => by
    have e : (fun x => Y.da 0 0 x + Y.da 1 1 x) =ᵐ[volume]
        (fun x => -((Z n).da 0 0 x - Y.da 0 0 x)) + fun x => -((Z n).da 1 1 x - Y.da 1 1 x) := by
      filter_upwards [hc n] with x hx
      simp only [Pi.add_apply]
      linarith
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_neg (fun x => (Z n).da 0 0 x - Y.da 0 0 x) 2 volume).le.trans (hda n 0 0)
    · exact (eLpNorm_neg (fun x => (Z n).da 1 1 x - Y.da 1 1 x) 2 volume).le.trans (hda n 1 1)
  have h2 : eLpNorm (fun x => Y.da 0 0 x + Y.da 1 1 x) 2 volume = 0 :=
    le_antisymm (ge_of_tendsto' (by simpa using h.add h) h1) zero_le
  exact (eLpNorm_eq_zero_iff two_ne_zero).1 h2

end Magnetic
