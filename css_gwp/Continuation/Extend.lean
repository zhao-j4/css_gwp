module

public import css_gwp.Continuation.Unique

/-!
# Gluing smooth affine solutions

A smooth affine solution on `[0, T)` is continued by a solution which starts at a time `S < T` from
the values at the time `S`. By uniqueness the two solutions agree on `[S, T)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Two paths, one on `[0, m]` and one starting at the time `S < m`, which agree on the overlap,
form a path on `[0, S + τ]`. -/
private theorem ex_hinfPath_glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f₁ f₂ : HPlane → F} {S m τ : ℝ} (hSm : S < m)
    (h₁ : HinfPath m f₁) (h₂ : HinfPath τ f₂)
    (e₁ : ∀ z : HPlane, z.1 ∈ Icc 0 m → f z = f₁ z)
    (e₂ : ∀ z : HPlane, z.1 ∈ Icc S (S + τ) → f z = f₂ (z.1 - S, z.2)) :
    HinfPath (S + τ) f := by
  have hshift : ContDiffOn ℝ ∞ (fun z : HPlane => f₂ (z.1 - S, z.2))
      (Icc S (S + τ) ×ˢ univ) := by
    refine h₂.1.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      fun z hz => ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change 0 ≤ z.1 - S
      linarith [hz.1.1]
    · change z.1 - S ≤ τ
      linarith [hz.1.2]
  have h1c : ContDiffOn ℝ ∞ f (Icc 0 m ×ˢ univ) :=
    h₁.1.congr fun z hz => e₁ z hz.1
  have h2c : ContDiffOn ℝ ∞ f (Icc S (S + τ) ×ˢ univ) :=
    hshift.congr fun z hz => e₂ z hz.1
  refine ⟨fun z hz => ?_, fun J => ?_⟩
  · have hfst : Continuous fun w : HPlane => w.1 := continuous_fst
    by_cases hzm : z.1 < m
    · have hmem : z ∈ Icc 0 m ×ˢ (univ : Set Plane) := ⟨⟨hz.1.1, hzm.le⟩, mem_univ _⟩
      refine (h1c z hmem).mono_of_mem_nhdsWithin ?_
      have hU : {w : HPlane | w.1 < m} ∈ 𝓝 z := (isOpen_Iio.preimage hfst).mem_nhds hzm
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with w hw hw'
      exact ⟨⟨hw.1.1, le_of_lt hw'⟩, mem_univ _⟩
    · have hzS : S < z.1 := hSm.trans_le (not_lt.1 hzm)
      have hmem : z ∈ Icc S (S + τ) ×ˢ (univ : Set Plane) := ⟨⟨hzS.le, hz.1.2⟩, mem_univ _⟩
      refine (h2c z hmem).mono_of_mem_nhdsWithin ?_
      have hU : {w : HPlane | S < w.1} ∈ 𝓝 z := (isOpen_Ioi.preimage hfst).mem_nhds hzS
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with w hw hw'
      exact ⟨⟨le_of_lt hw', hw.1.2⟩, mem_univ _⟩
  · obtain ⟨M₁, hM₁, hb₁⟩ := h₁.2 J
    obtain ⟨M₂, hM₂, hb₂⟩ := h₂.2 J
    refine ⟨max M₁ M₂, (max_lt hM₁.lt_top hM₂.lt_top).ne, fun t ht => ?_⟩
    by_cases htm : t < m
    · have e : (fun x : Plane => iterD etx J f (t, x)) = fun x => iterD etx J f₁ (t, x) := by
        funext x
        exact iterD_congr (isOpen_slab_path m) (fun z hz => e₁ z (Ioo_subset_Icc_self hz.1)) J
          ⟨⟨ht.1, htm⟩, mem_univ x⟩
      rw [e]
      exact (hb₁ t ⟨ht.1, htm⟩).trans (le_max_left _ _)
    · have htS : S < t := hSm.trans_le (not_lt.1 htm)
      have htI : t - S ∈ Ioo 0 τ := ⟨by linarith, by linarith [ht.2]⟩
      have hsh : (fun z : HPlane => f₂ (z.1 - S, z.2)) = fun z => f₂ (z + (-S, 0)) := by
        funext z
        refine congrArg f₂ (Prod.ext ?_ ?_)
        · simp [sub_eq_add_neg]
        · simp
      have e : (fun x : Plane => iterD etx J f (t, x)) =
          fun x => iterD etx J f₂ (t - S, x) := by
        funext x
        have hΩ : IsOpen (Ioo S (S + τ) ×ˢ (univ : Set Plane)) := isOpen_Ioo.prod isOpen_univ
        have h3 := iterD_congr (d := etx) hΩ (f := f) (g := fun z => f₂ (z + (-S, 0)))
          (fun z hz => by
            rw [e₂ z (Ioo_subset_Icc_self hz.1)]
            exact congrFun hsh z) J (x := (t, x)) ⟨⟨htS, ht.2⟩, mem_univ x⟩
        rw [h3, iterD_comp_add]
        simp [sub_eq_add_neg]
      rw [e]
      exact (hb₂ _ htI).trans (le_max_right _ _)

/-- Continuation of a smooth affine solution on `[0, T)` by a solution which starts at a time
`S < T` from the values at the time `S` and exists for a time `τ > T - S`. -/
theorem IsAffinePath.extend {lam S T τ : ℝ} (hS : S ∈ Ioo 0 T) (hτ : T < S + τ) {X₀ : FEConfig}
    (hX₀ : IsBackground X₀) {a b : Pot} {φ ψ : HPlane → ℂ}
    (h : ∀ R ∈ Ioo 0 T, IsAffinePath R X₀ a φ) (h' : IsAffinePath τ X₀ b ψ)
    (heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z) (heq' : ∀ z ∈ slab τ, SolvesCSSDT lam b ψ z)
    (ha : ∀ k x, b k (0, x) = a k (S, x)) (hφ : ∀ x, ψ (0, x) = φ (S, x)) :
    ∃ (a' : Pot) (φ' : HPlane → ℂ), IsAffinePath (S + τ) X₀ a' φ' ∧
      (∀ z ∈ slab (S + τ), SolvesCSSDT lam a' φ' z) ∧
      ∀ t ∈ Ico 0 T, ∀ x, (∀ k, a' k (t, x) = a k (t, x)) ∧ φ' (t, x) = φ (t, x) := by
  obtain ⟨hS0, hST⟩ := hS
  -- uniqueness on the overlap
  have hover : ∀ t ∈ Ico S T, ∀ x, (∀ k, a k (t, x) = b k (t - S, x)) ∧
      φ (t, x) = ψ (t - S, x) := by
    intro t ht x
    set R := (t + T) / 2 with hR
    have htR : t < R := by rw [hR]; linarith [ht.2]
    have hRT : R < T := by rw [hR]; linarith [ht.2]
    have hSR : S < R := ht.1.trans_lt htR
    have hRS : 0 < R - S := by linarith
    have hpa := (h R ⟨hS0.trans hSR, hRT⟩).translate hS0.le
    have hsub : slab (R - S) ⊆ slab (T - S) :=
      prod_mono (Ioo_subset_Ioo_right (by linarith)) Subset.rfl
    have hsub' : slab (R - S) ⊆ slab τ :=
      prod_mono (Ioo_subset_Ioo_right (by linarith)) Subset.rfl
    have key := IsAffinePath.unique hRS hX₀ hpa (h'.mono (by linarith))
      (fun z hz => SolvesCSSDT.translate_slab hS0.le heq z (hsub hz))
      (fun z hz => heq' z (hsub' hz))
      (fun k x => by simpa only [zero_add] using (ha k x).symm)
      (fun x => by simpa only [zero_add] using (hφ x).symm)
      (t - S) ⟨by linarith [ht.1], by linarith⟩ x
    simpa only [sub_add_cancel] using key
  set m := (S + T) / 2 with hm
  have hSm : S < m := by rw [hm]; linarith
  have hmT : m < T := by rw [hm]; linarith
  set a' : Pot := fun k z => if z.1 < m then a k z else b k (z.1 - S, z.2) with ha'
  set φ' : HPlane → ℂ := fun z => if z.1 < m then φ z else ψ (z.1 - S, z.2) with hφ'
  have hA : ∀ z : HPlane, z.1 < T → (∀ k, a' k z = a k z) ∧ φ' z = φ z := by
    intro z hz
    by_cases hzm : z.1 < m
    · simp only [ha', hφ', ite_eq_left hzm, implies_true, and_self]
    · have h1 := hover z.1 ⟨hSm.le.trans (not_lt.1 hzm), hz⟩ z.2
      simp only [ha', hφ', ite_eq_right hzm]
      exact ⟨fun k => (h1.1 k).symm, h1.2.symm⟩
  have hB : ∀ z : HPlane, S ≤ z.1 →
      (∀ k, a' k z = b k (z.1 - S, z.2)) ∧ φ' z = ψ (z.1 - S, z.2) := by
    intro z hz
    by_cases hzm : z.1 < m
    · have h1 := hover z.1 ⟨hz, hzm.trans hmT⟩ z.2
      simp only [ha', hφ', ite_eq_left hzm]
      exact h1
    · simp only [ha', hφ', ite_eq_right hzm, implies_true, and_self]
  have hpm := h m ⟨hS0.trans hSm, hmT⟩
  refine ⟨a', φ', ⟨fun k => ?_, ?_⟩, fun z hz => ?_, fun t ht x => hA (t, x) ht.2⟩
  · refine ex_hinfPath_glue hSm (hpm.a k) (h'.a k) (fun z hz => ?_)
      fun z hz => ?_
    · rw [(hA z (hz.2.trans_lt hmT)).1 k]
    · rw [(hB z hz.1).1 k]
  · refine ex_hinfPath_glue hSm hpm.φ h'.φ (fun z hz => ?_)
      fun z hz => ?_
    · rw [(hA z (hz.2.trans_lt hmT)).2]
    · rw [(hB z hz.1).2]
  · have hfst : Continuous fun w : HPlane => w.1 := continuous_fst
    by_cases hzm : z.1 < m
    · have hzΩ : z ∈ {w : HPlane | w.1 < m} := hzm
      exact SolvesCSSDT.congr (heq z ⟨⟨hz.1.1, hzm.trans hmT⟩, mem_univ _⟩)
        (isOpen_Iio.preimage hfst) hzΩ (fun k w hw => (hA w (lt_trans hw hmT)).1 k)
        fun w hw => (hA w (lt_trans hw hmT)).2
    · have hzS : S < z.1 := hSm.trans_le (not_lt.1 hzm)
      have hzΩ : z ∈ {w : HPlane | S < w.1} := hzS
      have hz' : z.1 + -S ∈ Ioo 0 τ := ⟨by linarith, by linarith [hz.1.2]⟩
      have hsol : SolvesCSSDT lam (fun k w => b k (w.1 + -S, w.2))
          (fun w => ψ (w.1 + -S, w.2)) z :=
        SolvesCSSDT.translate (heq' _ ⟨hz', mem_univ _⟩)
      refine SolvesCSSDT.congr hsol (isOpen_Ioi.preimage hfst) hzΩ (fun k w hw => ?_)
        fun w hw => ?_
      · simpa only [sub_eq_add_neg] using (hB w (le_of_lt hw)).1 k
      · simpa only [sub_eq_add_neg] using (hB w (le_of_lt hw)).2

end Magnetic
