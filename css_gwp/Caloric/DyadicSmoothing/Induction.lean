module

public import css_gwp.Caloric.DyadicSmoothing.Sources

/-!
# Dyadic smoothing: the induction on the order

The bounds `‖𝐃^{(m)}φ(t)‖₂ ≤ C_m t^{-(m-1)/2} c(t)` and
`∫_{t/2}^t ‖𝐃^{(k+1)}φ‖₂² ≤ (C_k c(t))² t^{1-k}`, by induction on the order: the smoothing estimate
`parabolic_smoothing`, translated to the heat times `(t/2, t)`, is applied to `𝐃_J φ`. No smallness
is used: the top order term `F₁₂ 𝐃^{(k+1)} φ` of the source is controlled by the `L²` bound of the
previous step.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open HigherEnergyAux

namespace DyadicAux

/-- The bound `∫_{t/2}^t ‖𝐃^{(k+1)}φ‖₂² ≤ (C c(t))² t^{1-k}`. -/
@[expose] def High (S : ℝ) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (C : ℝ≥0) (k : ℕ) : Prop :=
  ∀ t ∈ Ioc 0 S, ∫⁻ r in Ioo (t / 2) t, wn A φ (k + 1) r ^ 2 ≤
    (C * c t) ^ 2 * P t (1 - (k : ℝ))

theorem sum_words_append (n k : ℕ) (f : List (Fin 2) → ℝ≥0∞) :
    ∑ J : Fin k → Fin 2, ∑ K : Fin n → Fin 2, f (List.ofFn K ++ List.ofFn J) =
      ∑ L : Fin (n + k) → Fin 2, f (List.ofFn L) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.appendEquiv n k)
    (fun L => f (List.ofFn L))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show Fin.appendEquiv n k p = Fin.append p.1 p.2 from rfl, List.ofFn_fin_append]

theorem setLIntegral_shift (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    ∫⁻ σ in Ioo a b, f (σ + c) = ∫⁻ r in Ioo (a + c) (b + c), f r := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding f (Ioo (a + c) (b + c))
  rwa [preimage_add_const_Ioo, add_sub_cancel_right, add_sub_cancel_right] at h

theorem aemeasurable_wn {S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (hf : IsCaloricFlow S X A φ) (m : ℕ) : AEMeasurable (wn A φ m) (volume.restrict (Ioo 0 S)) := by
  rw [wn_eq_parNorm]
  exact aemeasurable_parNorm hf.ym.smooth hf.smooth _ m 2

/-- Cauchy–Schwarz on an interval. -/
theorem lintegral_le_sqrt {I : Set ℝ} {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict I))
    {a b : ℝ≥0∞} (hI : volume I ≤ a ^ 2) (h : ∫⁻ r in I, g r ^ 2 ≤ b ^ 2) :
    ∫⁻ r in I, g r ≤ a * b := by
  have hroot : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) (p := 2) (q := 2)
    ⟨by norm_num, by norm_num, by norm_num⟩ (f := fun _ => 1) (g := g) aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_const] at h1
  refine h1.trans (mul_le_mul' ?_ ?_)
  · exact (ENNReal.rpow_le_rpow hI (by norm_num)).trans_eq (hroot a)
  · simp only [ENNReal.rpow_two]
    exact (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq (hroot b)

theorem parNorm_shift_time (A : HConn) (α : ℝ) (m : ℕ) (V : HPlane → ℂ) (d σ : ℝ) :
    parNorm (fun z => A (z + (d, 0))) α m 2 (fun z => V (z + (d, 0))) σ =
      P σ (α + (m : ℝ) / 2) * ∑ K : Fin m → Fin 2,
        eLpNorm (fun x => iterCovD A ex (List.ofFn K) V (σ + d, x)) 2 volume := by
  rw [parNorm]
  simp only [iterCovD_comp_add_right, Prod.mk_add_mk, add_zero]

/-- The source terms of the smoothing estimate on `(t/2, t)`. -/
theorem source_integral {lam : ℝ} (hlam : 0 < lam) (C0 C1 : ℝ≥0) (J : List (Fin 2)) (k : ℕ)
    (hJ : J.length = k) (hk : 2 ≤ k) (m : ℕ) (hm : m ≤ 1) : ∃ K : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 k → (m = 1 → High S A φ c C1 k) → ∀ t ∈ Ioc 0 S,
    scaleNorm (Ioo 0 (t / 2)) 1 (parNorm (fun z => A (z + (t / 2, 0))) 1 m 2
        (fun z => parOp A (iterCovD A ex J φ) (z + (t / 2, 0)))) ≤
      K * (P t (-(((k : ℝ) - 1) / 2)) * c t) := by
  obtain ⟨K0, hK0⟩ := source_zero hlam C0 J k hJ hk
  obtain ⟨K1, hK1⟩ := source_one hlam C0 J k hJ hk
  set Kk : ℝ≥0 := (C0 * ((4 : ℝ) ^ |(-(((k : ℝ) - 1) / 2))|).toNNReal * 2 : ℝ≥0) with hKk
  refine ⟨K0 * (1 + Kk) + K1 * (1 + C1),
    fun S S' X A φ c h hlow hhigh t ht => ?_⟩
  have ht0 := ht.1
  set d := t / 2 with hd
  have hd0 : 0 < d := by positivity
  have hdd : d + d = t := by rw [hd]; ring
  have htS' : t < S' := ht.2.trans_lt h.lt
  have hf := h.ext'.toFlow
  set N := parOp A (iterCovD A ex J φ) with hN
  have hNs : ContDiffOn ℝ ∞ N (slab S') :=
    contDiffOn_parOp (isOpen_slab S') hf.ym.smooth
      (contDiffOn_iterCovD (isOpen_slab S') hf.ym.smooth hf.smooth ex J)
  have hcS : d + d ≤ S' := by rw [hdd]; exact htS'.le
  set g : ℝ → ℝ≥0∞ := fun r => ∑ K : Fin m → Fin 2,
    eLpNorm (fun x => iterCovD A ex (List.ofFn K) N (r, x)) 2 volume with hg
  set F := parNorm (fun z => A (z + (d, 0))) 1 m 2 (fun z => N (z + (d, 0))) with hF
  have hFm : AEMeasurable F (volume.restrict (Ioo 0 d)) :=
    aemeasurable_parNorm (hf.ym.translate hd0 hcS).smooth (contDiffOn_translate hd0 hcS hNs) 1 m 2
  -- reduction to an integral of `g` over `(t/2, t)`
  have hred : scaleNorm (Ioo 0 d) 1 F ≤ P t ((m : ℝ) / 2) * ∫⁻ r in Ioo d t, g r := by
    rw [scaleNorm_one_eq hFm]
    have h1 : ∫⁻ σ in Ioo 0 d, F σ * ENNReal.ofReal σ⁻¹ ≤
        ∫⁻ σ in Ioo 0 d, P t ((m : ℝ) / 2) * g (σ + d) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ => ?_)
      have hσ0 : 0 < σ := hσ.1
      have hF' : F σ = P σ (1 + (m : ℝ) / 2) * g (σ + d) := parNorm_shift_time A 1 m N d σ
      have he : P σ (1 + (m : ℝ) / 2) * ENNReal.ofReal σ⁻¹ = P σ ((m : ℝ) / 2) := by
        rw [← Real.rpow_neg_one, P_mul hσ0]
        refine congrArg (P σ) ?_
        ring
      rw [hF', mul_right_comm, he]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow hσ0.le ?_ (by positivity))) le_rfl
      linarith [hσ.2]
    refine h1.trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_shift, zero_add, hdd]
  have hvol : volume (Ioo d t) ≤ P t 1 := by
    rw [Real.volume_Ioo]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one]
    linarith
  have h4 : ∀ r ∈ Ioo d t, t / 4 ≤ r := fun r hr => le_trans (by rw [hd]; linarith) hr.1.le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · have hb : ∀ r ∈ Ioo d t, g r ≤
        (K0 * (1 + Kk) : ℝ≥0) * (P t (-(((k : ℝ) + 1) / 2)) * c t) := by
      intro r hr
      have hg0 : g r = eLpNorm (fun x => N (r, x)) 2 volume := by
        rw [hg]
        exact (Fintype.sum_unique _).trans rfl
      rw [hg0]
      refine (hK0 S S' X A φ c h (hlow.mono (max_le (by omega) hk)) t ht r (h4 r hr) hr.2).trans ?_
      have hw := hlow.at h.env hk le_rfl ht (h4 r hr) hr.2.le
      rw [← hKk] at hw
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
      refine add_le_add le_rfl ?_
      refine (mul_le_mul' le_rfl hw).trans_eq ?_
      have he : P t (-(((k : ℝ) + 1) / 2)) = P t (-1) * P t (-(((k : ℝ) - 1) / 2)) := by
        rw [P_mul ht0]
        refine congrArg (P t) ?_
        ring
      rw [he]
      ring
    have hint : ∫⁻ r in Ioo d t, g r ≤
        (K0 * (1 + Kk) : ℝ≥0) * (P t (-(((k : ℝ) + 1) / 2)) * c t) * P t 1 := by
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hb)).trans ?_
      rw [setLIntegral_const]
      exact mul_le_mul' le_rfl hvol
    refine hred.trans ((mul_le_mul' le_rfl hint).trans ?_)
    have he : P t (-(((k : ℝ) - 1) / 2)) =
        P t (((0 : ℕ) : ℝ) / 2) * P t (-(((k : ℝ) + 1) / 2)) * P t 1 := by
      rw [P_mul ht0, P_mul ht0]
      refine congrArg (P t) ?_
      push_cast; ring
    rw [he, ENNReal.coe_add (K0 * (1 + Kk))]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_self_add le_rfl)
    ring
  · have hgs : ∀ r, g r = ∑ j, eLpNorm (fun x => covD A (ex j) N (r, x)) 2 volume := by
      intro r
      rw [hg]
      dsimp only
      rw [sum_words_snoc 0 (fun L => eLpNorm (fun x => iterCovD A ex L N (r, x)) 2 volume)]
      exact Finset.sum_congr rfl fun j _ => (Fintype.sum_unique _).trans rfl
    set a : ℝ≥0∞ := P t (-(((k : ℝ) + 2) / 2)) * c t with ha
    have hb : ∀ r ∈ Ioo d t, g r ≤ (K1 : ℝ≥0∞) * a + K1 * P t (-1) * wn A φ (k + 1) r := by
      intro r hr
      rw [hgs]
      refine (hK1 S S' X A φ c h hlow t ht r (h4 r hr) hr.2).trans_eq ?_
      rw [ha]; ring
    have hwm : AEMeasurable (wn A φ (k + 1)) (volume.restrict (Ioo d t)) :=
      (aemeasurable_wn hf (k + 1)).mono_set (Ioo_subset_Ioo hd0.le htS'.le)
    have hW : ∫⁻ r in Ioo d t, wn A φ (k + 1) r ≤
        P t (1 / 2) * (C1 * c t * P t ((1 - (k : ℝ)) / 2)) := by
      have hsq : ∀ α : ℝ, P t α ^ 2 = P t (2 * α) := by
        intro α
        rw [sq, P_mul ht0]
        refine congrArg (P t) ?_
        ring
      refine lintegral_le_sqrt hwm (hvol.trans_eq ?_) ?_
      · rw [hsq]
        refine congrArg (P t) ?_
        ring
      refine (hhigh rfl t ht).trans_eq ?_
      rw [mul_pow (C1 * c t), hsq]
      refine congrArg (fun y => (C1 * c t : ℝ≥0∞) ^ 2 * P t y) ?_
      ring
    have hint : ∫⁻ r in Ioo d t, g r ≤
        K1 * a * P t 1 + K1 * P t (-1) *
          (P t (1 / 2) * (C1 * c t * P t ((1 - (k : ℝ)) / 2))) := by
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hb)).trans ?_
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)]
      exact add_le_add (mul_le_mul' le_rfl hvol) (mul_le_mul' le_rfl hW)
    refine hred.trans ((mul_le_mul' le_rfl hint).trans ?_)
    have e1 : P t (((1 : ℕ) : ℝ) / 2) * (P t (-(((k : ℝ) + 2) / 2)) * P t 1) =
        P t (-(((k : ℝ) - 1) / 2)) := by
      rw [P_mul ht0, P_mul ht0]
      refine congrArg (P t) ?_
      push_cast; ring
    have e2 : P t (((1 : ℕ) : ℝ) / 2) * (P t (-1) * (P t (1 / 2) * P t ((1 - (k : ℝ)) / 2))) =
        P t (-(((k : ℝ) - 1) / 2)) := by
      rw [P_mul ht0, P_mul ht0, P_mul ht0]
      refine congrArg (P t) ?_
      push_cast; ring
    have htot : P t (((1 : ℕ) : ℝ) / 2) * (K1 * a * P t 1 + K1 * P t (-1) *
          (P t (1 / 2) * (C1 * c t * P t ((1 - (k : ℝ)) / 2)))) =
        (K1 * (1 + C1) : ℝ≥0) * (P t (-(((k : ℝ) - 1) / 2)) * c t) := by
      have f1 : P t (((1 : ℕ) : ℝ) / 2) * (K1 * a * P t 1) =
          K1 * (P t (-(((k : ℝ) - 1) / 2)) * c t) := by
        rw [← e1, ha]; ring
      have f2 : P t (((1 : ℕ) : ℝ) / 2) * (K1 * P t (-1) *
          (P t (1 / 2) * (C1 * c t * P t ((1 - (k : ℝ)) / 2)))) =
          K1 * C1 * (P t (-(((k : ℝ) - 1) / 2)) * c t) := by
        rw [← e2]; ring
      rw [mul_add, f1, f2]
      push_cast; ring
    rw [htot, ENNReal.coe_add (K0 * (1 + Kk))]
    exact mul_le_mul' le_add_self le_rfl

/-- The smoothing estimate of order `n ≤ 1` for `𝐃_J φ`, `|J| = k`, on the heat times
`(t/2, t)`. -/
theorem window {lam : ℝ} (hlam : 0 < lam) (C0 C1 : ℝ≥0) (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (hn : n ≤ 1) : ∃ K : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 k → (n = 1 → High S A φ c C1 k) → ∀ t ∈ Ioc 0 S,
    ∀ J : Fin k → Fin 2,
    supNorm (Ioo 0 (t / 2)) (parNorm (fun z => A (z + (t / 2, 0))) 0 n 2
          (fun z => iterCovD A ex (List.ofFn J) φ (z + (t / 2, 0)))) +
        scaleNorm (Ioo 0 (t / 2)) 2 (parNorm (fun z => A (z + (t / 2, 0))) 0 (n + 1) 2
          (fun z => iterCovD A ex (List.ofFn J) φ (z + (t / 2, 0)))) ≤
      K * (P t (-(((k : ℝ) - 1) / 2)) * c t) := by
  obtain ⟨Cs, hCs⟩ := parabolic_smoothing n
  have hsrc := fun (J : Fin k → Fin 2) (m : Fin (n + 1)) =>
    source_integral hlam C0 C1 (List.ofFn J) k List.length_ofFn hk m.1
      (le_trans (Nat.le_of_lt_succ m.2) hn)
  choose Km hKm using hsrc
  set Kd : ℝ≥0 := (C0 * ((4 : ℝ) ^ |(-(((k : ℝ) - 1) / 2))|).toNNReal * 2 : ℝ≥0) with hKd
  refine ⟨Cs * (Kd + ∑ J, ∑ m, Km J m), fun S S' X A φ c h hlow hhigh t ht J => ?_⟩
  have ht0 := ht.1
  set d := t / 2 with hd
  have hd0 : 0 < d := by positivity
  have hdd : d + d = t := by rw [hd]; ring
  have htS' : t < S' := ht.2.trans_lt h.lt
  have hcS : d + d ≤ S' := by rw [hdd]; exact htS'.le
  have hf := h.ext'.toFlow
  have hdS' : d ∈ Ioo 0 S' := ⟨hd0, by linarith⟩
  set U := iterCovD A ex (List.ofFn J) φ with hU
  have hUs : ContDiffOn ℝ ∞ U (slab S') :=
    contDiffOn_iterCovD (isOpen_slab S') hf.ym.smooth hf.smooth ex _
  set N := parOp A U with hN
  -- the magnetic data at time `t/2`
  have hF := (h.ext'.basic h.lam_pos).2.2.1
  have hF₀m : MemLp X.F 2 volume := X.memLp_F
  set F₁ : Plane → ℝ := fun x => magField A (d, x) with hF₁
  have hF₁le : eLpNorm F₁ 2 volume ≤ ENNReal.ofReal (d ^ (-(1 / 2) : ℝ)) := by
    have he : F₁ = heat d X.F := funext fun x => magField_eq_heat hf.ym hf.mag hF₀m hdS' x
    rw [he]
    refine (Heat.eLpNorm_heat_le_self hF₀m.aestronglyMeasurable hd0 one_le_two).trans
      (hF.trans (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow_of_nonpos hd0 hdS'.2.le (by norm_num)
  have hsub : Ioo d (d + d) ×ˢ (univ : Set Plane) ⊆ slab S' :=
    prod_mono (Ioo_subset_Ioo hd0.le hcS) Subset.rfl
  have hF' : HasMagneticData d (fun z => A (z + (d, 0))) F₁ := by
    refine ⟨?_, ?_⟩
    · rw [magField_comp_add_right]
      exact memLp_slab_translate (hf.mag.memLp.mono_measure (Measure.restrict_mono hsub le_rfl))
    · rw [magField_comp_add_right]
      exact hasTrace_translate hdS'
        (contDiffOn_magField (isOpen_slab S') hf.ym.smooth).continuousOn 2
  -- `L²` bounds of `U` on `[t/2, t)`
  have hUb : ∀ r, d ≤ r → r < t → eLpNorm (fun x : Plane => U (r, x)) 2 volume ≤
      Kd * (P t (-(((k : ℝ) - 1) / 2)) * c t) := by
    intro r hr hrt
    have h4 : t / 4 ≤ r := le_trans (by rw [hd]; linarith) hr
    refine (le_wn (A := A) (φ := φ) (s := r) (L := List.ofFn J) (m := k)
      List.length_ofFn).trans ?_
    refine (hlow.at h.env hk le_rfl ht h4 hrt.le).trans_eq ?_
    rw [← hKd, mul_assoc]
  have hKdt : (Kd : ℝ≥0∞) * (P t (-(((k : ℝ) - 1) / 2)) * c t) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.env.finite t ht))
  have hmem : MemLp U 2 (volume.restrict (Ioo d (d + d) ×ˢ (univ : Set Plane))) := by
    have hmemt : MemLp (fun z => U (z + (d, 0))) 2 (volume.restrict (slab d)) :=
      memLp_two_slab (contDiffOn_translate hd0 hcS hUs).continuousOn hKdt fun σ hσ => by
        have := hUb (σ + d) (by linarith [hσ.1]) (by linarith [hσ.2])
        simpa only [Prod.mk_add_mk, add_zero] using this
    have hmp : MeasurePreserving (fun z : HPlane => z + (-d, 0)) volume volume := by
      have h1 := (measurePreserving_add_right (volume : Measure ℝ) (-d)).prod
        (MeasurePreserving.id (volume : Measure Plane))
      have he : (fun z : HPlane => z + (-d, 0)) = Prod.map (fun t : ℝ => t + -d) id := by
        funext z
        ext <;> simp
      rw [he, Measure.volume_eq_prod]
      exact h1
    have hpre : (fun z : HPlane => z + (-d, 0)) ⁻¹' slab d = Ioo d (d + d) ×ˢ univ := by
      ext z
      simp only [mem_preimage, mem_slab, Prod.fst_add, mem_Ioo, mem_prod, mem_univ, and_true]
      constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
    have h2 := hmemt.comp_measurePreserving
      (hmp.restrict_preimage (measurableSet_slab d))
    rw [hpre] at h2
    refine (memLp_congr_ae (Eventually.of_forall fun z => ?_)).1 h2
    simp [Function.comp, add_assoc, Prod.mk_add_mk]
    exact congrArg U (add_zero z)
  have hsm := hCs d (fun z => A (z + (d, 0))) F₁ (fun z => U (z + (d, 0)))
    (fun z => N (z + (d, 0))) (fun x => U (d, x)) hd0 (hf.ym.translate hd0 hcS) hF' hF₁le
    (contDiffOn_translate hd0 hcS hUs)
    (fun z hz => by rw [parOp_comp_add_right])
    (memLp_slab_translate hmem) (hasTrace_translate hdS' hUs.continuousOn 2)
  refine hsm.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [ENNReal.coe_add, add_mul]
  refine add_le_add (hUb d le_rfl (by linarith)) ?_
  rw [← Fin.sum_univ_eq_sum_range (fun m => scaleNorm (Ioo 0 d) 1
    (parNorm (fun z => A (z + (d, 0))) 1 m 2 (fun z => N (z + (d, 0))))) (n + 1)]
  refine le_trans (Finset.sum_le_sum fun m _ => hKm J m S S' X A φ c h hlow
    (fun hm => hhigh (by have := m.2; omega)) t ht) ?_
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
  exact mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum
    (f := fun J => ∑ m, Km J m) (fun _ _ => zero_le) (Finset.mem_univ J))) le_rfl

/-- The `L²` in time bound on `(3t/4, t)` produced by the smoothing estimate of order `n`. -/
theorem window_high {lam : ℝ} (hlam : 0 < lam) (C0 C1 : ℝ≥0) (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (hn : n ≤ 1) : ∃ K : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 k → (n = 1 → High S A φ c C1 k) → ∀ t ∈ Ioc 0 S,
    ∫⁻ r in Ioo (3 * t / 4) t, wn A φ (n + k + 1) r ^ 2 ≤
      (K * c t) ^ 2 * P t (1 - ((n + k : ℕ) : ℝ)) := by
  obtain ⟨K, hK⟩ := window hlam C0 C1 k hk n hn
  refine ⟨(∑ _J : Fin k → Fin 2, K) * ((4 : ℝ) ^ n).toNNReal,
    fun S S' X A φ c h hlow hhigh t ht => ?_⟩
  have ht0 := ht.1
  set d := t / 2 with hd
  have hd0 : 0 < d := by positivity
  have hdd : d + d = t := by rw [hd]; ring
  have htS' : t < S' := ht.2.trans_lt h.lt
  have hcS : d + d ≤ S' := by rw [hdd]; exact htS'.le
  have hf := h.ext'.toFlow
  set Y : ℝ≥0∞ := P t (-(((k : ℝ) - 1) / 2)) * c t with hY
  set G : (Fin k → Fin 2) → ℝ → ℝ≥0∞ := fun J =>
    parNorm (fun z => A (z + (d, 0))) 0 (n + 1) 2
      (fun z => iterCovD A ex (List.ofFn J) φ (z + (d, 0))) with hG
  set g : ℝ → ℝ≥0∞ := fun σ => ∑ J, G J σ with hg
  have hGm : ∀ J, AEMeasurable (G J) (volume.restrict (Ioo 0 d)) := fun J =>
    aemeasurable_parNorm (hf.ym.translate hd0 hcS).smooth (contDiffOn_translate hd0 hcS
      (contDiffOn_iterCovD (isOpen_slab S') hf.ym.smooth hf.smooth ex _)) 0 (n + 1) 2
  have hgm : AEMeasurable g (volume.restrict (Ioo 0 d)) :=
    Finset.aemeasurable_fun_sum _ fun J _ => hGm J
  have hsc : scaleNorm (Ioo 0 d) 2 g ≤ (∑ _J : Fin k → Fin 2, K : ℝ≥0) * Y := by
    refine (scaleNorm_sum_le one_le_two _ G).trans ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    exact Finset.sum_le_sum fun J _ => le_add_self.trans (hK S S' X A φ c h hlow hhigh t ht J)
  rw [scaleNorm_two_eq hgm] at hsc
  have hint : ∫⁻ σ in Ioo 0 d, g σ ^ 2 * ENNReal.ofReal σ⁻¹ ≤
      ((∑ _J : Fin k → Fin 2, K : ℝ≥0) * Y) ^ 2 := by
    have h1 := ENNReal.rpow_le_rpow hsc (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_two] at h1
    exact h1
  have hgw : ∀ σ, g σ = P σ (((n : ℝ) + 1) / 2) * wn A φ (n + k + 1) (σ + d) := by
    intro σ
    rw [hg]
    dsimp only
    simp only [hG, parNorm_shift_time, zero_add]
    rw [← Finset.mul_sum, show n + k + 1 = (n + 1) + k by omega]
    refine congrArg₂ (· * ·) (congrArg (P σ) (by push_cast; ring)) ?_
    unfold wn
    rw [← sum_words_append (n + 1) k (fun L =>
      eLpNorm (fun x => iterCovD A ex L φ (σ + d, x)) 2 volume)]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
    rw [iterCovD_append]
  have hlow' : ∫⁻ σ in Ioo (d / 2) d, P t n * wn A φ (n + k + 1) (σ + d) ^ 2 ≤
      ((4 : ℝ) ^ n).toNNReal * ((∑ _J : Fin k → Fin 2, K : ℝ≥0) * Y) ^ 2 := by
    refine le_trans ?_ (mul_le_mul' le_rfl ((lintegral_mono_set
      (Ioo_subset_Ioo (by positivity : (0 : ℝ) ≤ d / 2) le_rfl)).trans hint))
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ => ?_)
    have hσ0 : 0 < σ := lt_trans (by positivity) hσ.1
    have h4 : t / 4 < σ := lt_of_eq_of_lt (by rw [hd]; ring) hσ.1
    have he : (P σ (((n : ℝ) + 1) / 2) * wn A φ (n + k + 1) (σ + d)) ^ 2 *
        ENNReal.ofReal σ⁻¹ = P σ n * wn A φ (n + k + 1) (σ + d) ^ 2 := by
      have : P σ n = P σ (((n : ℝ) + 1) / 2) * P σ (((n : ℝ) + 1) / 2) * ENNReal.ofReal σ⁻¹ := by
        rw [← Real.rpow_neg_one, P_mul hσ0, P_mul hσ0]
        refine congrArg (P σ) ?_
        ring
      rw [this]; ring
    rw [hgw, he, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    change _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal (t ^ (n : ℝ)) ≤ ENNReal.ofReal (4 ^ n * σ ^ (n : ℝ))
    rw [Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht0.le (by linarith) n)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_shift (fun r => wn A φ (n + k + 1) r ^ 2), hdd,
    show d / 2 + d = 3 * t / 4 by rw [hd]; ring] at hlow'
  have hcancel : P t (-(n : ℝ)) * P t n = 1 := by
    rw [P_mul ht0, neg_add_cancel]
    simp [P]
  change P t n * _ ≤ _ at hlow'
  have h1 := mul_le_mul' (le_refl (P t (-(n : ℝ)))) hlow'
  rw [← mul_assoc, hcancel, one_mul] at h1
  refine h1.trans ?_
  have hsq : Y ^ 2 = P t (1 - (k : ℝ)) * c t ^ 2 := by
    rw [hY, mul_pow, sq (P t _), P_mul ht0]
    refine congrArg (fun y => P t y * c t ^ 2) ?_
    ring
  have hpow : P t (1 - ((n + k : ℕ) : ℝ)) = P t (-(n : ℝ)) * P t (1 - (k : ℝ)) := by
    rw [P_mul ht0]
    refine congrArg (P t) ?_
    push_cast; ring
  have h4 : (((4 : ℝ) ^ n).toNNReal : ℝ≥0∞) ≤ (((4 : ℝ) ^ n).toNNReal : ℝ≥0∞) ^ 2 := by
    refine le_self_pow ?_ two_ne_zero
    rw [ENNReal.one_le_coe_iff]
    exact Real.one_le_toNNReal.2 (one_le_pow₀ (by norm_num))
  generalize (∑ _J : Fin k → Fin 2, K) = σ0
  rw [ENNReal.coe_mul, hpow, mul_pow (σ0 : ℝ≥0∞) Y, hsq]
  refine (mul_le_mul' le_rfl (mul_le_mul' h4 le_rfl)).trans (le_of_eq ?_)
  ring

/-- Bounds on the windows `(3t'/4, t')`, `t' = t, 5t/6, 2t/3`, give the bound on `(t/2, t)`. -/
theorem high_of_window {S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ} {c : ℝ → ℝ≥0∞}
    (hc : IsEnvelope S c (rootProfile X A φ)) (K : ℝ≥0) (k : ℕ)
    (h : ∀ t ∈ Ioc 0 S, ∫⁻ r in Ioo (3 * t / 4) t, wn A φ (k + 1) r ^ 2 ≤
      (K * c t) ^ 2 * P t (1 - (k : ℝ))) :
    High S A φ c (3 * (2 * K * ((4 : ℝ) ^ |1 - (k : ℝ)|).toNNReal)) k := by
  intro t ht
  have ht0 := ht.1
  set W : ℝ≥0 := ((4 : ℝ) ^ |1 - (k : ℝ)|).toNNReal with hW
  have hW1 : 1 ≤ W := Real.one_le_toNNReal.2 (Real.one_le_rpow (by norm_num) (abs_nonneg _))
  set B : ℝ≥0∞ := ((2 * K * W : ℝ≥0) * c t) ^ 2 * P t (1 - (k : ℝ)) with hB
  have hpiece : ∀ t', 2 * t / 3 ≤ t' → t' ≤ t →
      ∫⁻ r in Ioo (3 * t' / 4) t', wn A φ (k + 1) r ^ 2 ≤ B := by
    intro t' h1 h2
    have ht'0 : 0 < t' := lt_of_lt_of_le (by positivity) h1
    have h4 : t / 4 ≤ t' := le_trans (by linarith) h1
    refine (h t' ⟨ht'0, h2.trans ht.2⟩).trans ?_
    have hc' := hc.le_two_mul ht0 h4 h2 ht.2
    have hp := P_window (α := 1 - (k : ℝ)) ht0 h4 h2
    rw [← hW] at hp
    refine (mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl hc') 2) hp).trans ?_
    have hWW : (W : ℝ≥0∞) ≤ (W : ℝ≥0∞) ^ 2 :=
      le_self_pow (by exact_mod_cast hW1) two_ne_zero
    rw [hB]
    refine le_trans (mul_le_mul' le_rfl (mul_le_mul' hWW le_rfl)) (le_of_eq ?_)
    push_cast
    ring
  have hsub : Ioo (t / 2) t ⊆ Ioo (3 * (2 * t / 3) / 4) (2 * t / 3) ∪
      Ioo (3 * (5 * t / 6) / 4) (5 * t / 6) ∪ Ico (3 * t / 4) t := by
    intro r hr
    rcases lt_or_ge r (2 * t / 3) with h1 | h1
    · exact Or.inl (Or.inl ⟨by linarith [hr.1], h1⟩)
    rcases lt_or_ge r (3 * t / 4) with h2 | h2
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr ⟨h2, hr.2⟩
  refine (lintegral_mono_set hsub).trans ?_
  refine (lintegral_union_le _ _ _).trans ?_
  refine (add_le_add (lintegral_union_le _ _ _) (le_of_eq (setLIntegral_congr Ioo_ae_eq_Ico.symm))).trans ?_
  refine (add_le_add (add_le_add (hpiece _ le_rfl (by linarith)) (hpiece _ (by linarith)
    (by linarith))) (hpiece t (by linarith) le_rfl)).trans ?_
  have h3 : B + B + B = 3 * B := by ring
  rw [h3, hB, ENNReal.coe_mul 3]
  have h9 : (3 : ℝ≥0∞) ≤ 3 ^ 2 := le_self_pow (by norm_num) two_ne_zero
  refine (mul_le_mul' h9 le_rfl).trans (le_of_eq ?_)
  push_cast
  ring

/-- The pointwise bound of order `k + 1`, from the bounds of order `≤ k`. -/
theorem low_step {lam : ℝ} (hlam : 0 < lam) (C0 C1 : ℝ≥0) (k : ℕ) (hk : 2 ≤ k) : ∃ K : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 k → High S A φ c C1 k → ∀ t ∈ Ioc 0 S,
    wn A φ (k + 1) t ≤ K * P t (-((((k + 1 : ℕ) : ℝ) - 1) / 2)) * c t := by
  obtain ⟨K, hK⟩ := window hlam C0 C1 k hk 1 le_rfl
  set W : ℝ≥0 := ((4 : ℝ) ^ |(-(1 / 2) : ℝ)|).toNNReal with hW
  refine ⟨W * ∑ _J : Fin k → Fin 2, K, fun S S' X A φ c h hlow hhigh t ht => ?_⟩
  have ht0 := ht.1
  set d := t / 2 with hd
  have htS' : t < S' := ht.2.trans_lt h.lt
  have hf := h.ext'.toFlow
  set Y : ℝ≥0∞ := P t (-(((k : ℝ) - 1) / 2)) * c t with hY
  set R : ℝ≥0∞ := (W * ∑ _J : Fin k → Fin 2, K : ℝ≥0) *
    P t (-((((k + 1 : ℕ) : ℝ) - 1) / 2)) * c t with hR
  have hpt : ∀ r, 3 * t / 4 < r → r < t → wn A φ (1 + k) r ≤ R := by
    intro r h3 hrt
    set σ := r - d with hσ
    have hσ0 : 0 < σ := by rw [hσ, hd]; linarith
    have hσd : σ ∈ Ioo 0 d := ⟨hσ0, by rw [hσ, hd]; linarith⟩
    have h4 : t / 4 ≤ σ := by rw [hσ, hd]; linarith
    have hsum : P σ (1 / 2) * wn A φ (1 + k) r ≤ (∑ _J : Fin k → Fin 2, K : ℝ≥0) * Y := by
      have he : P σ (1 / 2) * wn A φ (1 + k) r = ∑ J : Fin k → Fin 2,
          parNorm (fun z => A (z + (d, 0))) 0 1 2
            (fun z => iterCovD A ex (List.ofFn J) φ (z + (d, 0))) σ := by
        simp only [parNorm_shift_time, zero_add]
        rw [← Finset.mul_sum, show σ + d = r by rw [hσ]; ring]
        refine congrArg₂ (· * ·) (congrArg (P σ) (by norm_num)) ?_
        unfold wn
        rw [← sum_words_append 1 k (fun L =>
          eLpNorm (fun x => iterCovD A ex L φ (r, x)) 2 volume)]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
        rw [iterCovD_append]
      rw [he, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun J _ => (le_supNorm hσd).trans
        (le_self_add.trans (hK S S' X A φ c h hlow (fun _ => hhigh) t ht J))
    have h1 := le_of_P_mul ht0 h4 (hσd.2.le.trans (by rw [hd]; linarith)) hsum
    rw [← hW] at h1
    refine h1.trans_eq ?_
    have hexp : P t (-((((k + 1 : ℕ) : ℝ) - 1) / 2)) =
        P t (-(1 / 2)) * P t (-(((k : ℝ) - 1) / 2)) := by
      rw [P_mul ht0]
      refine congrArg (P t) ?_
      push_cast; ring
    rw [hR, hexp, hY, ENNReal.coe_mul]
    ring
  have htI : t ∈ Ioo 0 S' := ⟨ht0, htS'⟩
  set u : ℕ → ℝ := fun j => t - t / (j + 8) with hu
  have huI : ∀ j, 3 * t / 4 < u j ∧ u j < t := by
    intro j
    have h8 : t / (j + 8) ≤ t / 8 := by
      refine div_le_div_of_nonneg_left ht0.le (by norm_num) ?_
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      linarith
    have h0 : 0 < t / (j + 8) := by positivity
    exact ⟨by simp only [hu]; linarith, by simp only [hu]; linarith⟩
  have hut : Tendsto u atTop (𝓝 t) := by
    have h1 : Tendsto (fun j : ℕ => t / ((j : ℝ) + 8)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.const_sub t
  have hlim := sum_eLpNorm_le_liminf (S := S') (t := t) (u := u)
    (f := fun J : Fin (1 + k) → Fin 2 => iterCovD A ex (List.ofFn J) φ)
    (fun J => (contDiffOn_iterCovD (isOpen_slab S') hf.ym.smooth hf.smooth ex _).continuousOn)
    htI (fun j => ⟨by linarith [(huI j).1], (huI j).2.trans htS'⟩) hut
  rw [show k + 1 = 1 + k by omega]
  refine hlim.trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun j => hpt _ (huI j).1 (huI j).2)

/-- The bounds of all orders. -/
theorem bounds {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hk : 2 ≤ k) : ∃ C0 C1 : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 k ∧ High S A φ c C1 k := by
  induction k, hk using Nat.le_induction with
  | base =>
    set C0 : ℝ≥0 := 1 with hC0
    obtain ⟨K, hK⟩ := window_high hlam C0 0 2 le_rfl 0 zero_le_one
    refine ⟨C0, 3 * (2 * K * ((4 : ℝ) ^ |1 - ((2 : ℕ) : ℝ)|).toNNReal),
      fun S S' X A φ c h => ?_⟩
    have hlow : Low S A φ c C0 2 := by
      intro m hm hm2 t ht
      obtain rfl : m = 2 := le_antisymm hm2 hm
      have h3 := wn_le_parNorm A φ 0 ht.1
      rw [hC0, ENNReal.coe_one, one_mul,
        show (-((((2 : ℕ) : ℝ) - 1) / 2) : ℝ) = -((((0 : ℕ) : ℝ) + 1) / 2) by norm_num]
      exact h3.trans (mul_le_mul' le_rfl
        ((parNorm_two_le_rootProfile X A φ t).trans (h.env.under t ht)))
    refine ⟨hlow, high_of_window h.env K 2 fun t ht => ?_⟩
    have := hK S S' X A φ c h hlow (fun h0 => absurd h0 zero_ne_one) t ht
    rwa [zero_add] at this
  | succ k hk ih =>
    obtain ⟨C0, C1, hC⟩ := ih
    obtain ⟨K, hK⟩ := low_step hlam C0 C1 k hk
    obtain ⟨K', hK'⟩ := window_high hlam C0 C1 k hk 1 le_rfl
    refine ⟨max C0 K, 3 * (2 * K' * ((4 : ℝ) ^ |1 - ((k + 1 : ℕ) : ℝ)|).toNNReal),
      fun S S' X A φ c h => ?_⟩
    obtain ⟨hlow, hhigh⟩ := hC S S' X A φ c h
    refine ⟨fun m hm hmk t ht => ?_, high_of_window h.env K' (k + 1) fun t ht => ?_⟩
    · rcases Nat.lt_or_ge k m with h1 | h1
      · obtain rfl : m = k + 1 := by omega
        refine (hK S S' X A φ c h hlow hhigh t ht).trans ?_
        exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) le_rfl) le_rfl
      · refine (hlow m hm h1 t ht).trans ?_
        exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl) le_rfl
    · have := hK' S S' X A φ c h hlow (fun _ => hhigh) t ht
      rwa [add_comm 1 k] at this

end DyadicAux

end Magnetic
