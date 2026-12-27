module

public import css_gwp.Continuation.Translate
public import css_gwp.Picard.FixedPoint
public import css_gwp.Picard.Contraction
public import css_gwp.Picard.SmoothClass
import css_gwp.Picard.Growth

/-!
# Uniqueness for smooth affine solutions

Two smooth affine solutions of (CSS-DT) with the same data are fixed points of the iteration map
of Appendix C, which is a contraction on short time intervals. Restarting finitely many times gives
uniqueness on the whole interval.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {X₀ : FEConfig} {a b : Pot} {φ ψ : HPlane → ℂ}

private theorem un_conn_apply_e (c : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn c x (e j) = c j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

private theorem un_sliceA_dtConn (a : Pot) (t : ℝ) : sliceA (dtConn a) t = conn (a.at t) := by
  funext x
  ext v
  simp only [sliceA, dtConn, spConn, conn, Pot.at, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst', smul_zero, zero_add,
    ContinuousLinearMap.coe_snd']

/-- The covariant energies of order `3` of a smooth affine solution are bounded on `[0, T]`, and
so are the magnetic energies. -/
private theorem un_energy_bound (hT : 0 < T) (hX₀ : IsBackground X₀)
    (h : IsAffinePath T X₀ a φ) (heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Icc 0 T,
      covEnergy 3 (conn (a.at t)) (sl φ t) ≤ M ∧ magEnergy 3 (a.at t) (sl φ t) ≤ M := by
  obtain ⟨Y, hY⟩ := isSmoothSolution_of_path hT hX₀ h heq
  obtain ⟨M, hM, hb⟩ := hY.energy 3
  refine ⟨M, hM, fun t ht => ?_⟩
  have h1 := hb t ht
  rw [un_sliceA_dtConn] at h1
  have hc : Continuous (sl φ t) :=
    (contDiff_slice_closed (h.contDiffOn_φ_closed hX₀) ht).continuous
  exact ⟨h1, (Growth.magEnergy_le_covEnergy 3 (a.at t) hc).trans h1⟩

/-- The `L²` distance of two affine paths and of their covariant derivatives at time `t`. -/
private noncomputable def unDist (a b : Pot) (φ ψ : HPlane → ℂ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => sl φ t x - sl ψ t x) 2 volume +
    ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (t, x) -
      covD (spConn b) (ex j) ψ (t, x)) 2 volume

/-- The distance of two affine paths is bounded on `(0, T)`. -/
private theorem un_dist_bound (hT : 0 < T) (hX₀ : IsBackground X₀)
    (h : IsAffinePath T X₀ a φ) (h' : IsAffinePath T X₀ b ψ) :
    ∃ M : ℝ≥0, ∀ t ∈ Ioo 0 T, unDist a b φ ψ t ≤ M := by
  have hd : ∀ j, ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T, eLpNorm (fun x : Plane =>
      (sderiv j φ (t, x) - Complex.I * (a j (t, x) : ℂ) * φ (t, x)) -
        (sderiv j ψ (t, x) - Complex.I * (b j (t, x) : ℂ) * ψ (t, x))) 2 volume ≤ M := fun j =>
    (((h.fields hT hX₀).2.2.2.2.2.1 j).sub
      ((h'.fields hT hX₀).2.2.2.2.2.1 j)).eLpNorm_slice_le hT
  choose M hM using hd
  obtain ⟨N, hN⟩ := (h.φ.sub h'.φ).eLpNorm_slice_le hT
  refine ⟨N + ∑ j, M j, fun t ht => ?_⟩
  have htc := Ioo_subset_Icc_self ht
  unfold unDist
  push_cast
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_))
      (hN t htc)
    simp only [sl]
    ring
  · have hcd : ∀ (c : Pot) (χ : HPlane → ℂ), IsAffinePath T X₀ c χ → ∀ x : Plane,
        covD (spConn c) (ex j) χ (t, x) =
          sderiv j χ (t, x) - Complex.I * (c j (t, x) : ℂ) * χ (t, x) := fun c χ hc x => by
      rw [covD, spConn_ex, sderiv_eq (hc.contDiffOn_φ_closed hX₀) j (t, x) ⟨ht, mem_univ x⟩]
    refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_))
      (hM j t htc)
    rw [hcd a φ h x, hcd b ψ h' x]

/-- Uniqueness on a short time interval. -/
private theorem un_short (lam : ℝ) : ∃ τ₀ : ℝ → ℝ, (∀ E, 0 < τ₀ E) ∧
    ∀ (E τ : ℝ) (X₀ : FEConfig) (a b : Pot) (φ ψ : HPlane → ℂ), 0 < E → 0 < τ → τ ≤ τ₀ E →
      IsBackground X₀ → IsAffinePath τ X₀ a φ → IsAffinePath τ X₀ b ψ →
      (∀ z ∈ slab τ, SolvesCSSDT lam a φ z) → (∀ z ∈ slab τ, SolvesCSSDT lam b ψ z) →
      (∀ k x, a k (0, x) = b k (0, x)) → (∀ x, φ (0, x) = ψ (0, x)) →
      (∀ t ∈ Icc 0 τ, covEnergy 3 (conn (a.at t)) (sl φ t) ≤ ENNReal.ofReal E ∧
        magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal E) →
      (∀ t ∈ Icc 0 τ, magEnergy 3 (b.at t) (sl ψ t) ≤ ENNReal.ofReal E) →
      ∀ t ∈ Icc 0 τ, ∀ x, (∀ k, a k (t, x) = b k (t, x)) ∧ φ (t, x) = ψ (t, x) := by
  obtain ⟨T₀, hT₀, C, hC⟩ := Contraction.slice_estimate lam
  refine ⟨fun E => min (T₀ E) (1 / (2 * (C E : ℝ) + 1)),
    fun E => lt_min (hT₀ E) (by positivity), ?_⟩
  intro E τ X₀ a b φ ψ hE hτ hττ hX₀ h h' heq heq' ha0 hφ0 hEa hEb
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have hI : IsAffineDatum X₀ (a.at 0) (sl φ 0) := h.isAffineDatum hτ h0
  obtain ⟨adf, acf, hsplit, hstep, hprev⟩ :=
    (fixed_point_iff hτ hX₀ hI h).2 ⟨heq, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨bdf, bcf, hsplit', hstep', hprev'⟩ :=
    (fixed_point_iff hτ hX₀ hI h').2
      ⟨heq', fun k x => (ha0 k x).symm, fun x => (hφ0 x).symm⟩
  have ehat : hat adf acf = a := by
    funext k z
    exact (hsplit k z).symm
  have ehat' : hat bdf bcf = b := by
    funext k z
    exact (hsplit' k z).symm
  set D : ℝ≥0∞ := ⨆ t ∈ Ioo 0 τ, unDist a b φ ψ t with hD
  have hDtop : D ≠ ⊤ := by
    obtain ⟨M, hM⟩ := un_dist_bound hτ hX₀ h h'
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup₂_le hM)
  have hle : ∀ t ∈ Ioo 0 τ, unDist a b φ ψ t ≤ D := fun t ht =>
    le_iSup₂ (f := fun t (_ : t ∈ Ioo 0 τ) => unDist a b φ ψ t) t ht
  have hz : ∀ f : Plane → ℂ, eLpNorm (fun x => f x - f x) 2 volume = 0 := fun f => by
    simp only [sub_self]
    exact eLpNorm_zero
  have hz' : ∀ (N : ℕ) (f : Plane → ℝ), hNorm N (fun x => f x - f x) = 0 := fun N f => by
    simp only [sub_self]
    exact Contraction.hNorm_zero_fun N
  have hzr : ∀ f : Plane → ℝ, eLpNorm (fun x => f x - f x) 2 volume = 0 := fun f => by
    simp only [sub_self]
    exact eLpNorm_zero
  have hEE : ENNReal.ofReal E ≤ ENNReal.ofReal (2 * E) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have key := hC E τ D 0 X₀ (a.at 0) (a.at 0) (sl φ 0) (sl φ 0) a adf acf b bdf bcf φ φ ψ ψ
    hE hτ (hττ.trans (min_le_left _ _)) hstep hstep' hprev hprev' (hEa 0 h0).1 (hEa 0 h0).1
    (fun t ht => (hEa t ht).2.trans hEE) (fun t ht => (hEb t ht).trans hEE)
    (by simp only [hz', Finset.sum_const_zero, zero_le])
    (by simp only [hz, hzr, hz', Finset.sum_const_zero, add_zero, le_refl]) hle
  simp only [ehat, ehat', zero_add] at key
  have hcov : ∀ t ∈ Ioo 0 τ, unDist a b φ ψ t ≤
      eLpNorm (fun x => sl φ t x - sl ψ t x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn (a.at t)) (e j) (sl φ t) x -
          covD (conn (b.at t)) (e j) (sl ψ t) x) 2 volume := by
    intro t ht
    have hcd : ∀ (c : Pot) (χ : HPlane → ℂ), IsAffinePath τ X₀ c χ → ∀ (j : Fin 2) (x : Plane),
        covD (spConn c) (ex j) χ (t, x) = covD (conn (c.at t)) (e j) (sl χ t) x := by
      intro c χ hc j x
      rw [covD, covD, spConn_ex, un_conn_apply_e,
        ← sderiv_eq (hc.contDiffOn_φ_closed hX₀) j (t, x) ⟨ht, mem_univ x⟩]
      rfl
    simp only [unDist, hcd a φ h, hcd b ψ h', le_refl]
  have hDle : D ≤ C E * (ENNReal.ofReal τ * D) := by
    refine iSup₂_le fun t ht => (hcov t ht).trans ?_
    refine le_trans ?_ (key t (Ioo_subset_Icc_self ht))
    exact add_le_add le_add_self le_rfl
  have hhalf : (C E : ℝ≥0∞) * ENNReal.ofReal τ ≤ 2⁻¹ := by
    have h1 : (C E : ℝ) * τ ≤ 2⁻¹ := by
      have h2 := (le_div_iff₀ (by positivity)).1 (hττ.trans (min_le_right _ _))
      nlinarith [h2, hτ.le, (C E).coe_nonneg]
    have h3 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul (C E).coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h3
    exact h3
  have hD0 : D = 0 := by
    by_contra hne
    have h1 : D ≤ D / 2 := by
      refine hDle.trans ?_
      rw [← mul_assoc, ENNReal.div_eq_inv_mul]
      exact mul_le_mul_left hhalf D
    exact absurd h1 (not_le.2 (ENNReal.half_lt_self hne hDtop))
  intro t ht x
  have hkey := key t ht
  rw [hD0, mul_zero, mul_zero, nonpos_iff_eq_zero, add_eq_zero, add_eq_zero] at hkey
  have hca : ∀ (c : Pot) (χ : HPlane → ℂ), IsAffinePath τ X₀ c χ →
      (∀ k, Continuous (c.at t k)) ∧ Continuous (sl χ t) := fun c χ hc =>
    ⟨fun k => (contDiff_slice_closed (hc.contDiffOn_a_closed hX₀ k) ht).continuous,
      (contDiff_slice_closed (hc.contDiffOn_φ_closed hX₀) ht).continuous⟩
  refine ⟨fun k => ?_, ?_⟩
  · have hc := ((hca a φ h).1 k).sub ((hca b ψ h').1 k)
    have h1 := Finset.sum_eq_zero_iff.1 hkey.1.1 k (Finset.mem_univ k)
    rw [eLpNorm_eq_zero_iff two_ne_zero] at h1
    have h2 := congrFun ((hc.ae_eq_iff_eq volume continuous_zero).1 h1) x
    exact sub_eq_zero.1 h2
  · have hc := (hca a φ h).2.sub (hca b ψ h').2
    have h1 := hkey.1.2
    rw [eLpNorm_eq_zero_iff two_ne_zero] at h1
    have h2 := congrFun ((hc.ae_eq_iff_eq volume continuous_zero).1 h1) x
    exact sub_eq_zero.1 h2

/-- **Uniqueness for smooth affine solutions** (Section 4): two smooth affine solutions of (CSS-DT)
on `[0, T]` with the same background and the same data agree. -/
theorem IsAffinePath.unique {lam T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    {a b : Pot} {φ ψ : HPlane → ℂ} (h : IsAffinePath T X₀ a φ) (h' : IsAffinePath T X₀ b ψ)
    (heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z) (heq' : ∀ z ∈ slab T, SolvesCSSDT lam b ψ z)
    (ha : ∀ k x, a k (0, x) = b k (0, x)) (hφ : ∀ x, φ (0, x) = ψ (0, x)) :
    ∀ t ∈ Icc 0 T, ∀ x, (∀ k, a k (t, x) = b k (t, x)) ∧ φ (t, x) = ψ (t, x) := by
  obtain ⟨M, hM, hMb⟩ := un_energy_bound hT hX₀ h heq
  obtain ⟨N, hN, hNb⟩ := un_energy_bound hT hX₀ h' heq'
  set E : ℝ := M.toReal + N.toReal + 1 with hEdef
  have hE : 0 < E := by positivity
  have hME : M ≤ ENNReal.ofReal E := by
    refine ENNReal.le_ofReal_iff_toReal_le hM hE.le |>.2 ?_
    have := ENNReal.toReal_nonneg (a := N)
    linarith
  have hNE : N ≤ ENNReal.ofReal E := by
    refine ENNReal.le_ofReal_iff_toReal_le hN hE.le |>.2 ?_
    have := ENNReal.toReal_nonneg (a := M)
    linarith
  obtain ⟨τ₀, hτ₀, hshort⟩ := un_short lam
  set δ := τ₀ E with hδ
  have hδ0 : 0 < δ := hτ₀ E
  have main : ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ n * δ → ∀ x,
      (∀ k, a k (t, x) = b k (t, x)) ∧ φ (t, x) = ψ (t, x) := by
    intro n
    induction n with
    | zero =>
      intro t ht htn x
      have : t = 0 := le_antisymm (by simpa using htn) ht.1
      subst this
      exact ⟨fun k => ha k x, hφ x⟩
    | succ n ih =>
      intro t ht htn x
      set s : ℝ := n * δ with hs
      have hs0 : 0 ≤ s := by positivity
      by_cases hts : t ≤ s
      · exact ih t ht hts x
      have hsT : s < T := (not_le.1 hts).trans_le ht.2
      have hsI : s ∈ Icc 0 T := ⟨hs0, hsT.le⟩
      set τ : ℝ := min δ (T - s) with hτ
      have hτ0 : 0 < τ := lt_min hδ0 (by linarith)
      have hτT : τ ≤ T - s := min_le_right _ _
      have hmem : ∀ r ∈ Icc 0 τ, r + s ∈ Icc 0 T := fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hsub : slab τ ⊆ slab (T - s) := prod_mono (Ioo_subset_Ioo_right hτT) Subset.rfl
      have htr : t - s ∈ Icc 0 τ := by
        refine ⟨by linarith [not_le.1 hts], le_min ?_ (by linarith [ht.2])⟩
        push_cast at htn
        linarith
      have key := hshort E τ X₀ (fun k z => a k (z.1 + s, z.2)) (fun k z => b k (z.1 + s, z.2))
        (fun z => φ (z.1 + s, z.2)) (fun z => ψ (z.1 + s, z.2)) hE hτ0 (min_le_left _ _) hX₀
        ((h.translate hs0).mono hτT) ((h'.translate hs0).mono hτT)
        (fun z hz => SolvesCSSDT.translate_slab hs0 heq z (hsub hz))
        (fun z hz => SolvesCSSDT.translate_slab hs0 heq' z (hsub hz))
        (fun k x => by simpa only [zero_add] using (ih s hsI le_rfl x).1 k)
        (fun x => by simpa only [zero_add] using (ih s hsI le_rfl x).2)
        (fun r hr => ⟨(hMb _ (hmem r hr)).1.trans hME, (hMb _ (hmem r hr)).2.trans hME⟩)
        (fun r hr => (hNb _ (hmem r hr)).2.trans hNE) (t - s) htr x
      simpa only [sub_add_cancel] using key
  intro t ht x
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  exact main n t ht (ht.2.trans ((div_le_iff₀ hδ0).1 hn)) x

end Magnetic
