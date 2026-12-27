module

public import css_gwp.Strichartz.Strichartz.Partition

/-!
# Section 8: summing the short time Strichartz estimates

The second part (`eq:paralinear-str`) of Proposition 8.1, with the short time estimate (Lemma 8.4),
the integrated energy estimate and the integrability of `𝒞^♯` as hypotheses.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- **Proposition 8.1, (8.2)** reduced to the short time estimate (with constant `K₁`), the
integrated energy estimate at order one (with constant `Cg`) and the finiteness of `∫ 𝒞^♯`. -/
theorem paralin_strichartz_of {lam : ℝ} (Cg : ℝ≥0)
    (hgron : ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ)
      (t s : ℝ), 0 < T → 0 < S → IsSmoothDP lam T S A φ X → HinfPath T u → t ∈ Icc 0 T →
      s ∈ Ioc 0 S →
      scaledNormLe (A.slice t s) s 1 (sl u t) ≤
        Cg * (scaledNormLe (A.slice 0 s) s 1 (sl u 0) +
            ∫⁻ r in Ioo 0 t, scaledNormLe (A.slice r s) s 1 (sl (paraOp (A.atS s) u) r)) *
          ENNReal.ofReal (Real.exp (Cg * (∫⁻ r in Ioo 0 t, cSharp S X φ r s).toReal)))
    (hfin : ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (s : ℝ), 0 < T →
      0 < S → IsSmoothDP lam T S A φ X → s ∈ Ioc 0 S → ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≠ ⊤)
    {S T₀ : ℝ} (hS : 0 < S) {p q : ℝ≥0∞} (hpq : IsAdmissible p q) (K₁ : ℝ≥0)
    (hshort : ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ)
      (s a b : ℝ), 0 < T → T ≤ T₀ → IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A →
      (∀ x, A.divX 0 S x = 0) → HinfPath T u → s ∈ Ioc 0 S → 0 ≤ a → a ≤ b → b ≤ T →
      b - a ≤ s ^ (1 / 2 : ℝ) →
      mixedNorm (Ioo a b) p q u ≤
        K₁ * ((⨆ t ∈ Icc a b, scaledNormLe (A.slice t s) s 1 (sl u t)) +
          ∫⁻ t in Ioo a b, eLpNorm (sl (paraOp (A.atS s) u) t) 2 volume)) :
    ∃ K : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ) (s : ℝ), 0 < T → T ≤ T₀ →
    IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    HinfPath T u → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ ((p⁻¹).toReal / 2)) * mixedNorm (Ioo 0 T) p q u ≤
      K * (scaledNormLe (A.slice 0 s) s 1 (sl u 0) +
          ∫⁻ t in Ioo 0 T, scaledNormLe (A.slice t s) s 1 (sl (paraOp (A.atS s) u) t)) *
        ENNReal.ofReal (Real.exp (Cg * (∫⁻ t in Ioo 0 T, cSharp S X φ t s).toReal)) := by
  set W : ℝ := 1 + |T₀| + S ^ (1 / 2 : ℝ) with hW
  have hW1 : 1 ≤ W := by
    have := Real.rpow_nonneg hS.le (1 / 2)
    have := abs_nonneg T₀
    linarith
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  refine ⟨W.toNNReal * (K₁ * (Cg + 1)), ?_⟩
  intro T A φ X u s hT hTT hsol hcal hdiv hu hs
  have hs0 : 0 < s := hs.1
  set r := s ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  set I : ℝ≥0∞ :=
    ∫⁻ t in Ioo 0 T, scaledNormLe (A.slice t s) s 1 (sl (paraOp (A.atS s) u) t) with hI
  set Z0 := scaledNormLe (A.slice 0 s) s 1 (sl u 0) with hZ0
  set E := ENNReal.ofReal (Real.exp (Cg * (∫⁻ t in Ioo 0 T, cSharp S X φ t s).toReal)) with hE
  have hE1 : 1 ≤ E := by
    rw [hE, ENNReal.one_le_ofReal]
    exact Real.one_le_exp (mul_nonneg Cg.coe_nonneg ENNReal.toReal_nonneg)
  set D := (Z0 + I) * E with hD
  have hID : I ≤ D := le_add_self.trans (le_mul_of_one_le_right' hE1)
  -- the energy bound at all times
  have hsup : ∀ t ∈ Icc 0 T, scaledNormLe (A.slice t s) s 1 (sl u t) ≤ Cg * D := by
    intro t ht
    refine (hgron T S A φ X u t s hT hS hsol hu ht hs).trans ?_
    rw [hD, ← mul_assoc]
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    refine mul_le_mul' (mul_le_mul_right (add_le_add le_rfl (lintegral_mono_set hsub)) _) ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ Cg.coe_nonneg))
    exact ENNReal.toReal_mono (hfin T S A φ X s hT hS hsol hs) (lintegral_mono_set hsub)
  -- the subdivision
  set N : ℕ := ⌈T / r⌉₊ with hN
  have hN0 : 0 < N := Nat.ceil_pos.2 (div_pos hT hr0)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set h : ℝ := T / N with hh
  have hh0 : 0 ≤ h := div_nonneg hT.le hNr.le
  have hhr : h ≤ r := by
    have h1 : T / r ≤ N := Nat.le_ceil _
    rw [div_le_iff₀ hr0] at h1
    rw [hh, div_le_iff₀ hNr, mul_comm]
    exact h1
  have hNT : (N : ℝ) * h = T := mul_div_cancel₀ _ hNr.ne'
  have hint : ∀ k : Fin N,
      mixedNorm (Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h)) p q u ≤ K₁ * (Cg + 1) * D := by
    intro k
    have ha : 0 ≤ (k : ℝ) * h := by positivity
    have hab : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h := by linarith
    have hbT : ((k : ℝ) + 1) * h ≤ T := by
      rw [← hNT]
      have hk : ((k : ℝ) + 1) ≤ N := by exact_mod_cast k.isLt
      exact mul_le_mul_of_nonneg_right hk hh0
    have hlen : ((k : ℝ) + 1) * h - (k : ℝ) * h ≤ s ^ (1 / 2 : ℝ) := by
      rw [← hr]
      linarith
    refine (hshort T A φ X u s _ _ hT hTT hsol hcal hdiv hu hs ha hab hbT hlen).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [add_mul (Cg : ℝ≥0∞), one_mul]
    refine add_le_add (iSup₂_le fun t (ht : t ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h)) =>
      hsup t ⟨ha.trans ht.1, ht.2.trans hbT⟩) ?_
    refine le_trans ?_ hID
    refine (lintegral_mono fun t => ?_).trans
      (lintegral_mono_set (Ioo_subset_Ioo ha hbT))
    have h2 : scaledNorm (A.slice t s) s 0 (sl (paraOp (A.atS s) u) t) =
        eLpNorm (sl (paraOp (A.atS s) u) t) 2 volume := by
      simp [scaledNorm, planeNorm]
    rw [← h2]
    exact Finset.single_le_sum
      (f := fun m => scaledNorm (A.slice t s) s m (sl (paraOp (A.atS s) u) t))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by norm_num : 0 < 2))
  have hp2 := hpq.two_le_left
  have hp0 : p ≠ 0 := (lt_of_lt_of_le two_pos hp2).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le two_pos hpq.two_le_right).ne'
  have hsum := paralin_eLpNorm_le_of_partition hT.le
    (paralin_aemeasurable_eLpNorm_slice hT.le hu.1.continuousOn hq0) hp0 hN0 hint
  -- the powers of `s`
  set e := (p⁻¹).toReal with he
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have he1 : e ≤ 1 := by
    have h1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (one_le_two.trans hp2)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hNW : (N : ℝ) * r ≤ W := by
    have h1 : (N : ℝ) < T / r + 1 := Nat.ceil_lt_add_one (div_nonneg hT.le hr0.le)
    have h2 : (N : ℝ) * r ≤ (T / r + 1) * r := mul_le_mul_of_nonneg_right h1.le hr0.le
    rw [add_mul, div_mul_cancel₀ _ hr0.ne', one_mul] at h2
    have h3 : r ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hs0.le hs.2 (by norm_num)
    have h4 := le_abs_self T₀
    linarith
  have hfac : ENNReal.ofReal (s ^ (e / 2)) * (N : ℝ≥0∞) ^ e ≤ ENNReal.ofReal W := by
    have h1 : s ^ (e / 2) = r ^ e := by
      rw [hr, ← Real.rpow_mul hs0.le]
      ring_nf
    rw [h1, ← ENNReal.ofReal_natCast N, ENNReal.ofReal_rpow_of_nonneg hNr.le he0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← Real.mul_rpow hr0.le hNr.le, mul_comm r]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow (by positivity) hNW he0).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hW1 he1).trans_eq (Real.rpow_one W)
  calc ENNReal.ofReal (s ^ (e / 2)) * mixedNorm (Ioo 0 T) p q u
      ≤ ENNReal.ofReal (s ^ (e / 2)) * ((N : ℝ≥0∞) ^ e * (K₁ * (Cg + 1) * D)) :=
        mul_le_mul_right hsum _
    _ ≤ ENNReal.ofReal W * (K₁ * (Cg + 1) * D) := by
        rw [← mul_assoc]
        exact mul_le_mul_left hfac _
    _ = ((W.toNNReal * (K₁ * (Cg + 1)) : ℝ≥0) : ℝ≥0∞) * (Z0 + I) * E := by
        have e1 : ENNReal.ofReal W = (W.toNNReal : ℝ≥0∞) := rfl
        rw [e1, hD]
        push_cast
        ring

end Magnetic
