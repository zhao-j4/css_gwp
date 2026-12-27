module

public import css_gwp.Picard.LinearEvolution.Limit
import css_gwp.Magnetic.Covariant.IterD
import css_gwp.Magnetic.Covariant.IterD

/-!
# Smoothness and equation of the limit (auxiliary file for `LinearEvolution`)

The limit has the time derivative given by the equation, and `hinfPath_of_family` shows that it
belongs to `C^∞([0, T]; H^∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LinEvo

namespace Data

variable (d : Data)

/-! ### The time derivative -/

/-- `∂_J (f + L(t) V(t))`, the limit of `∂_t ∂_J u_n`. -/
@[expose] noncomputable def W (J : List (Fin 2)) (z : HPlane) : ℂ :=
  dsw d.T J d.f z +
    iterD e J (Lop d.κ (d.bs z.1) (d.cs z.1) fun x => d.V [] (z.1, x)) z.2

/-- `∂_t ∂_J u_n`. -/
@[expose] noncomputable def F (n : ℕ) (J : List (Fin 2)) (z : HPlane) : ℂ :=
  dsw d.T J d.f z + mollify (mrho n) (iterD e J (d.Lv n z.1)) z.2

/-- `∂_t ∂_J u_n → ∂_J (f + L V)` uniformly on `[0, T] × ℝ²`. -/
lemma tendstoUniformlyOn_F (J : List (Fin 2)) :
    TendstoUniformlyOn (fun n => d.F n J) (d.W J) atTop (Icc 0 d.T ×ˢ univ) := by
  have hT := d.hT
  obtain ⟨CA, hCA, hA⟩ := exists_norm_le_wsum
  set k : ℕ := J.length + 2 with hk
  set m : ℕ := J.length + 3 + 2 with hm
  obtain ⟨M, hM⟩ := d.exists_opBound m
  have hM0 : 0 ≤ M := (hM 0 ⟨le_rfl, hT.le⟩).c.nonneg
  obtain ⟨β, hβ0, hβ⟩ := d.exists_wsum_diff_le (k + 2)
  set c1 : ℝ := (words k).card * (2 * ‖d.κ‖ + 5 * 2 ^ k * M) with hc1
  set c2 : ℝ := (words (J.length + 3)).card * (2 * ‖d.κ‖ + 5 * 2 ^ (J.length + 3) * M) with hc2
  set Vk : ℝ := ∑ I ∈ words (k + 3), d.S I.length with hVk
  set Vm : ℝ := ∑ I ∈ words (J.length + 3 + 2), d.S I.length with hVm
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  set w1 : ℝ := 2 * (words (k + 2)).card with hw1
  set w2 : ℝ := 2 * (words 2).card with hw2
  set Φ : ℝ → ℝ := fun ε => CA * (c1 * (β ε + ε * (w1 * Vk)) + ε * (w2 * (c2 * Vm)))
    with hΦ
  have hΦ0 : Tendsto (fun n : ℕ => Φ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have h1 := (hβ0.comp tendsto_eps)
    have h2 := ((h1.add (tendsto_eps.mul_const (w1 * Vk))).const_mul c1).add
      (tendsto_eps.mul_const (w2 * (c2 * Vm)))
    have h3 := h2.const_mul CA
    simpa using h3
  have hbound : ∀ n, ∀ z ∈ Icc 0 d.T ×ˢ (univ : Set Plane),
      ‖d.W J z - d.F n J z‖ ≤ Φ (((n : ℝ) + 1)⁻¹) := by
    rintro n ⟨t, x⟩ ⟨ht, -⟩
    set ε : ℝ := ((n : ℝ) + 1)⁻¹ with hε
    have hε0 : 0 ≤ ε := by positivity
    have hb := d.opBound_all ht
    set Vt : Plane → ℂ := fun x => d.V [] (t, x) with hVt
    have hV : Hinf Vt := d.hinf_V ht
    set LV : Plane → ℂ := Lop d.κ (d.bs t) (d.cs t) Vt with hLV
    have hLVi : Hinf LV := Lop_hinf hb hV
    have hLni := d.hinf_Lv n ht
    have hdiff : Hinf fun x => d.Lv n t x - LV x := hinf_sub hLni hLVi
    set z1 : Plane → ℂ := mollify (mrho n) (iterD e J fun x => d.Lv n t x - LV x) with hz1
    set z2 : Plane → ℂ := fun x => mollify (mrho n) (iterD e J LV) x - iterD e J LV x with hz2
    have h1i : Hinf z1 := hinf_conv_mol n (hinf_iterD hdiff J)
    have h2i : Hinf z2 := hinf_sub (hinf_conv_mol n (hinf_iterD hLVi J)) (hinf_iterD hLVi J)
    have hsplit : d.W J (t, x) - d.F n J (t, x) = -(z1 x + z2 x) := by
      have e1 : mollify (mrho n) (iterD e J (d.Lv n t)) x
          = z1 x + mollify (mrho n) (iterD e J LV) x := by
        have i1 := (kernel_mrho n).integrable_mul
          ((hinf_iterD hdiff J).1.continuous.locallyIntegrable (μ := volume)) x
        have i2 := (kernel_mrho n).integrable_mul
          ((hinf_iterD hLVi J).1.continuous.locallyIntegrable (μ := volume)) x
        rw [hz1]
        unfold mollify
        rw [← integral_add i1 i2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [← smul_add]
        rw [iterD_fun_sub hLni.1 hLVi.1, sub_add_cancel]
      simp only [W, F, ← hVt, ← hLV, e1, hz2]
      ring
    -- the first term
    have hv : Hinf (d.v n t) := d.hinf_v n ht
    have s1 : wsum 2 z1 ≤ c1 * (β ε + ε * (w1 * Vk)) := by
      have a1 : wsum 2 z1 ≤ wsum k fun x => d.Lv n t x - LV x :=
        (wsum_conv_le n 2 (hinf_iterD hdiff J)).trans
          ((wsum_iterD_le 2 J _).trans_eq (by rw [hk, add_comm]))
      have e2 : (fun x => d.Lv n t x - LV x)
          = Lop d.κ (d.bs t) (d.cs t) (fun x => d.v n t x - Vt x) :=
        (Lop_sub hv.1 hV.1).symm
      have a2 := wsum_Lop_le (κ := d.κ) hb (hinf_sub hv hV) (k := k)
        ((hM t ht).mono (by omega))
      rw [← e2, ← hc1] at a2
      have a3 : wsum (k + 2) (fun x => d.v n t x - Vt x) ≤ β ε + ε * (w1 * Vk) := by
        have hu := d.hinf_uJ_nil n ht
        have p1 := hinf_conv_mol n (hinf_sub hu hV)
        have p2 := hinf_sub (hinf_conv_mol n hV) hV
        have e3 : (fun x => d.v n t x - Vt x) = fun x =>
            mollify (mrho n) (fun x => d.uJ n [] (t, x) - Vt x) x
              + (mollify (mrho n) Vt x - Vt x) := by
          funext y
          have i1 := (kernel_mrho n).integrable_mul
            (hu.1.continuous.locallyIntegrable (μ := volume)) y
          have i2 := (kernel_mrho n).integrable_mul
            (hV.1.continuous.locallyIntegrable (μ := volume)) y
          have : mollify (mrho n) (fun x => d.uJ n [] (t, x) - Vt x) y
              = d.v n t y - mollify (mrho n) Vt y := by
            unfold v mollify
            rw [← integral_sub i1 i2]
            simp only [smul_sub]
          rw [this]
          ring
        rw [e3]
        refine (wsum_add_le p1 p2 _).trans (add_le_add ?_ ?_)
        · exact (wsum_conv_le n _ (hinf_sub hu hV)).trans (hβ n t ht)
        · refine (wsum_conv_sub_le n (k + 2) hV).trans (mul_le_mul_of_nonneg_left ?_ hε0)
          rw [hw1]
          exact mul_le_mul_of_nonneg_left (d.wsum_V_le (k + 3) ht) (by positivity)
      exact a1.trans (a2.trans (mul_le_mul_of_nonneg_left a3 hc10))
    have s2 : wsum 2 z2 ≤ ε * (w2 * (c2 * Vm)) := by
      refine (wsum_conv_sub_le n 2 (hinf_iterD hLVi J)).trans
        (mul_le_mul_of_nonneg_left ?_ hε0)
      rw [hw2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a1 : wsum (2 + 1) (iterD e J LV) ≤ wsum (J.length + 3) LV :=
        (wsum_iterD_le _ J _).trans_eq (by rw [add_comm])
      have a2 := wsum_Lop_le (κ := d.κ) hb hV (k := J.length + 3) ((hM t ht).mono (by omega))
      rw [← hc2] at a2
      exact a1.trans (a2.trans (mul_le_mul_of_nonneg_left (d.wsum_V_le _ ht) hc20))
    rw [hsplit, norm_neg]
    refine (hA _ (hinf_add h1i h2i) x).trans (mul_le_mul_of_nonneg_left ?_ hCA)
    exact (wsum_add_le h1i h2i 2).trans (add_le_add s1 s2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hΦ0.eventually (gt_mem_nhds hδ)] with n hn z hz
  rw [dist_eq_norm]
  exact (hbound n z hz).trans_lt hn

/-- `∂_t ∂_J u_n` is continuous in time. -/
lemma continuousOn_F_time (n : ℕ) (J : List (Fin 2)) (x : Plane) :
    ContinuousOn (fun s => d.F n J (s, x)) (Icc 0 d.T) := by
  obtain ⟨L, hL⟩ := exists_evalCLM ((kernel_mrho n).wk J) x
  have hU : ContinuousOn (d.U n) (Icc 0 d.T) :=
    (continuousOn_sl2 d.hT d.hinfPath_g).add
      ((Kop n []).continuous.comp_continuousOn (d.continuousOn_h n))
  have hAU : ContinuousOn (fun s => d.A n s (d.U n s)) (Icc 0 d.T) :=
    (d.continuous_A n).continuousOn.clm_apply hU
  refine (d.continuousOn_time (hinfPath_dsw d.hT d.hf J).1.continuousOn x).add
    ((L.continuous.comp_continuousOn hAU).congr fun s hs => ?_)
  change _ = L (d.A n s (d.U n s))
  rw [hL, ← d.kf_AU n hs]
  rfl

/-- `∂_t V_J = ∂_J (f + L V)`, up to the boundary. -/
lemma hasDerivWithinAt_V (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : Plane) :
    HasDerivWithinAt (fun r => d.V J (r, x)) (d.W J (t, x)) (Icc 0 d.T) t := by
  have hT := d.hT
  have h0 : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, hT.le⟩
  have hFu : TendstoUniformlyOn (fun n s => d.F n J (s, x)) (fun s => d.W J (s, x)) atTop
      (Icc 0 d.T) := by
    refine ((d.tendstoUniformlyOn_F J).comp fun s : ℝ => (s, x)).mono fun s hs => ?_
    exact ⟨hs, mem_univ x⟩
  have hWc : ContinuousOn (fun s => d.W J (s, x)) (Icc 0 d.T) :=
    hFu.continuousOn (Eventually.of_forall fun n => d.continuousOn_F_time n J x).frequently
  have hint : ∀ u ∈ Icc 0 d.T, d.V J (u, x) = d.V J (0, x) + ∫ s in (0 : ℝ)..u, d.W J (s, x) := by
    intro u hu
    have hsub : uIcc 0 u ⊆ Icc 0 d.T := uIcc_subset_Icc h0 hu
    have hn : ∀ n, d.uJ n J (u, x) = d.uJ n J (0, x) + ∫ s in (0 : ℝ)..u, d.F n J (s, x) := by
      intro n
      have hsub' : Icc 0 u ⊆ Icc 0 d.T := Icc_subset_Icc le_rfl hu.2
      have hd : ∀ s ∈ Icc 0 d.T, HasDerivWithinAt (fun r => d.uJ n J (r, x)) (d.F n J (s, x))
          (Icc 0 d.T) s := fun s hs => d.hasDerivWithinAt_uJ n J hs x
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun r => d.uJ n J (r, x)) (f' := fun s => d.F n J (s, x)) hu.1
        (fun s hs => (hd s (hsub' hs)).continuousWithinAt.mono hsub')
        (fun s hs => (hd s (hsub' (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le hu.2)))
        (((d.continuousOn_F_time n J x).mono hsub).intervalIntegrable)
      rw [h]
      abel
    have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..u, d.F n J (s, x)) atTop
        (𝓝 (∫ s in (0 : ℝ)..u, d.W J (s, x))) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hη : 0 < δ / (d.T + 1) := div_pos hδ (by linarith)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hFu _ hη] with n hn'
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (((d.continuousOn_F_time n J x).mono hsub).intervalIntegrable)
        ((hWc.mono hsub).intervalIntegrable)]
      have hb : ∀ s ∈ uIoc 0 u, ‖d.F n J (s, x) - d.W J (s, x)‖ ≤ δ / (d.T + 1) := fun s hs => by
        have := hn' s (hsub (uIoc_subset_uIcc hs))
        rw [dist_comm, dist_eq_norm] at this
        exact this.le
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_lt ?_
      rw [sub_zero, abs_of_nonneg hu.1]
      refine (mul_le_mul_of_nonneg_left hu.2 hη.le).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      linarith
    have h1 := d.tendsto_uJ J hu x
    have h2 := (d.tendsto_uJ J h0 x).add hI
    exact tendsto_nhds_unique (h1.congr hn) h2
  have : Fact (t ∈ Icc 0 d.T) := ⟨ht⟩
  have hI : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, d.W J (s, x)) (d.W J (t, x))
      (Icc 0 d.T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hWc.mono (uIcc_subset_Icc h0 ht)).intervalIntegrable)
      (hWc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hWc t ht)
  exact (hI.const_add (d.V J (0, x))).congr (fun u hu => hint u hu) (hint t ht)

/-! ### Smoothness in `(t, x)` -/

/-- The family of functions built from the derivatives of the limit, closed under `∂_t`, `∂_j`. -/
inductive Fam : (HPlane → ℂ) → Prop
  | self (K : List (Fin 2)) : Fam (d.V K)
  | coef (a : HPlane → ℂ) (ha : CbPath d.T a) (K : List (Fin 2)) : Fam fun z => a z * d.V K z
  | src (h : HPlane → ℂ) (hh : HinfPath d.T h) : Fam h
  | add (f g : HPlane → ℂ) : Fam f → Fam g → Fam fun z => f z + g z

/-- `C_b^∞` is stable under products. -/
lemma cbPath_mul {a a' : HPlane → ℂ} (ha : CbPath d.T a) (ha' : CbPath d.T a') :
    CbPath d.T fun z => a z * a' z :=
  CbPath.bilin (ContinuousLinearMap.mul ℝ ℂ) ha ha'

/-- The family is stable under multiplication by `C_b^∞` coefficients. -/
lemma fam_mul {a g : HPlane → ℂ} (ha : CbPath d.T a) (hg : d.Fam g) :
    d.Fam fun z => a z * g z := by
  induction hg with
  | self K => exact .coef a ha K
  | coef a' ha' K =>
    have h := Fam.coef (d := d) (fun z => a z * a' z) (d.cbPath_mul ha ha') K
    simpa only [mul_assoc] using h
  | src h hh => exact .src _ (CbPath.bilin_hinf (ContinuousLinearMap.mul ℝ ℂ) ha hh)
  | add f g _ _ hf hg =>
    have h := Fam.add _ _ hf hg
    simpa only [mul_add] using h

/-- The members of the family are continuous. -/
lemma continuousOn_fam {g : HPlane → ℂ} (hg : d.Fam g) : ContinuousOn g (Icc 0 d.T ×ˢ univ) := by
  induction hg with
  | self K => exact d.continuousOn_V K
  | coef a ha K => exact ha.1.continuousOn.mul (d.continuousOn_V K)
  | src h hh => exact hh.1.continuousOn
  | add f g _ _ hf hg => exact hf.add hg

/-- The members of the family are bounded in `L²`, uniformly in time. -/
lemma bound_fam {g : HPlane → ℂ} (hg : d.Fam g) : ∃ M : ℝ≥0, ∀ t ∈ Ioo 0 d.T,
    eLpNorm (fun x : Plane => g (t, x)) 2 volume ≤ M := by
  induction hg with
  | self K =>
    refine ⟨(d.S K.length).toNNReal, fun t ht => ?_⟩
    exact d.eLpNorm_V_le K (Ioo_subset_Icc_self ht)
  | coef a ha K =>
    obtain ⟨M, hM0, hM⟩ := exists_norm_le_closed d.hT ha
    refine ⟨(M * d.S K.length).toNNReal, fun t ht => ?_⟩
    have ht' := Ioo_subset_Icc_self ht
    have h := nrm_mul_le (M := M) (a := fun x => a (t, x))
      (contDiff_slice_closed ha.1 ht').continuous (hM t ht') (d.memLp_V K ht')
    change _ ≤ ENNReal.ofReal (M * d.S K.length)
    rw [← ENNReal.ofReal_toReal h.1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (h.2.trans
      (mul_le_mul_of_nonneg_left (d.nrm_V_le K ht') hM0))
  | src h hh =>
    obtain ⟨M, hM⟩ := HinfPath.eLpNorm_slice_le d.hT hh
    exact ⟨M, fun t ht => hM t (Ioo_subset_Icc_self ht)⟩
  | add f g hfm hgm hf hg =>
    obtain ⟨M, hM⟩ := hf
    obtain ⟨N, hN⟩ := hg
    refine ⟨M + N, fun t ht => ?_⟩
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [ENNReal.coe_add]
    exact add_le_add (hM t ht) (hN t ht)

/-- The spatial derivative of a coefficient. -/
lemma hasDerivAt_slice {a : HPlane → ℂ} (ha : ContDiffOn ℝ ∞ a (Icc 0 d.T ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc 0 d.T) (x : Plane) (j : Fin 2) :
    HasDerivAt (fun r : ℝ => a (t, x + r • e j)) (dSlab d.T (some j) a (t, x)) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
  have h2 := (contDiff_slice_closed ha ht).differentiable (by simp) (x + (0 : ℝ) • e j)
  have h3 := h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  simp only [zero_smul, add_zero] at h3
  rw [← sderiv_eqOn_closed ha j (show (t, x) ∈ Icc 0 d.T ×ˢ (univ : Set Plane) from
    ⟨ht, mem_univ x⟩)]
  exact h3

/-- `∂_j V_K = V_{jK}`. -/
lemma hasDerivAt_V (K : List (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : Plane) (j : Fin 2) :
    HasDerivAt (fun r : ℝ => d.V K (t, x + r • e j)) (d.V (j :: K) (t, x)) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
  have h2 := d.hasFDerivAt_V K ht (x + (0 : ℝ) • e j)
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  simp only [zero_smul, add_zero] at h3
  refine h3.congr_deriv ?_
  fin_cases j <;> simp [grad, e]

/-- The family is closed under `∂_j`. -/
lemma fam_dx {g : HPlane → ℂ} (hg : d.Fam g) (j : Fin 2) :
    ∃ g', d.Fam g' ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => g (t, x + r • e j)) (g' (t, x)) 0 := by
  induction hg with
  | self K => exact ⟨_, .self (j :: K), fun t ht x => d.hasDerivAt_V K ht x j⟩
  | coef a ha K =>
    refine ⟨_, .add _ _ (.coef _ (CbPath.dSlab d.hT ha (some j)) K) (.coef a ha (j :: K)),
      fun t ht x => ?_⟩
    have h := (d.hasDerivAt_slice ha.1 ht x j).mul (d.hasDerivAt_V K ht x j)
    simp only [zero_smul, add_zero] at h
    exact h
  | src h hh =>
    exact ⟨_, .src _ (HinfPath.dSlab d.hT hh (some j)), fun t ht x =>
      d.hasDerivAt_slice hh.1 ht x j⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', hf', df⟩ := hf
    obtain ⟨g', hg', dg⟩ := hg
    exact ⟨_, .add _ _ hf' hg', fun t ht x => (df t ht x).add (dg t ht x)⟩

/-- `∂_K (a V_m)` belongs to the family. -/
lemma fam_iterD_mul (K : List (Fin 2)) {a : HPlane → ℂ} (ha : CbPath d.T a) (m : List (Fin 2)) :
    ∃ g, d.Fam g ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
      g (t, x) = iterD e K (fun y => a (t, y) * d.V m (t, y)) x := by
  induction K using List.reverseRecOn generalizing a m with
  | nil => exact ⟨_, .coef a ha m, fun _ _ _ => rfl⟩
  | append_singleton K j ih =>
    obtain ⟨g1, hg1, e1⟩ := ih (CbPath.dSlab d.hT ha (some j)) m
    obtain ⟨g2, hg2, e2⟩ := ih ha (j :: m)
    refine ⟨_, .add _ _ hg1 hg2, fun t ht x => ?_⟩
    have sa : ContDiff ℝ ∞ fun y => a (t, y) := contDiff_slice_closed ha.1 ht
    have sV : ∀ I, ContDiff ℝ ∞ fun y => d.V I (t, y) := fun I => d.contDiff_V ht I
    have sa' : ContDiff ℝ ∞ fun y => dSlab d.T (some j) a (t, y) :=
      contDiff_slice_closed (contDiffOn_dSlab d.hT ha.1 (some j)) ht
    have p1 : pd j (fun y => a (t, y)) = fun y => dSlab d.T (some j) a (t, y) :=
      funext fun y => sderiv_eqOn_closed ha.1 j
        (show (t, y) ∈ Icc 0 d.T ×ˢ (univ : Set Plane) from ⟨ht, mem_univ y⟩)
    have p2 : pd j (fun y => d.V m (t, y)) = fun y => d.V (j :: m) (t, y) := by
      rw [← d.iterD_V ht m]
      exact d.iterD_V ht (j :: m)
    have s1 : ContDiff ℝ ∞ fun y => dSlab d.T (some j) a (t, y) * d.V m (t, y) :=
      sa'.mul (sV m)
    have s2 : ContDiff ℝ ∞ fun y => a (t, y) * d.V (j :: m) (t, y) := sa.mul (sV _)
    rw [iterD_snoc, pd_mul sa (sV m), p1, p2, iterD_fun_add s1 s2, e1 t ht, e2 t ht]

/-- `∂_K (f + L V)` belongs to the family. -/
lemma fam_W (K : List (Fin 2)) :
    ∃ g, d.Fam g ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane, g (t, x) = d.W K (t, x) := by
  have hlap : ∀ j, ∃ g, d.Fam g ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
      g (t, x) = d.κ * d.V (K ++ [j, j]) (t, x) := fun j =>
    ⟨_, d.fam_mul (a := fun _ => d.κ)
      (cbPath_space (g := fun _ : Plane => d.κ) contDiff_const fun n => by
        unfold gradNorm
        refine ENNReal.sum_lt_top.2 fun J _ => ?_
        have : ∀ I : List (Fin 2), ∃ z : ℂ, iterD e I (fun _ : Plane => d.κ) = fun _ => z := by
          intro I
          induction I with
          | nil => exact ⟨d.κ, rfl⟩
          | cons i I ih =>
            obtain ⟨z, hz⟩ := ih
            refine ⟨0, funext fun x => ?_⟩
            change fderiv ℝ (iterD e I fun _ : Plane => d.κ) x (e i) = 0
            rw [hz, fderiv_fun_const]
            rfl
        obtain ⟨z, hz⟩ := this (List.ofFn J)
        rw [hz]
        exact (memLp_top_const z).eLpNorm_lt_top) (.self (K ++ [j, j])), fun _ _ _ => rfl⟩
  obtain ⟨g0, hg0, e0⟩ := hlap 0
  obtain ⟨g1, hg1, e1⟩ := hlap 1
  obtain ⟨g2, hg2, e2⟩ := d.fam_iterD_mul K (d.cbPath_b2 0) [0]
  obtain ⟨g3, hg3, e3⟩ := d.fam_iterD_mul K (d.cbPath_b2 1) [1]
  obtain ⟨g4, hg4, e4⟩ := d.fam_iterD_mul K d.hc []
  refine ⟨_, .add _ _ (.src _ (hinfPath_dsw d.hT d.hf K))
    (.add _ _ (.add _ _ (.add _ _ hg0 hg1) (.add _ _ hg2 hg3)) hg4), fun t ht x => ?_⟩
  have hV := d.hinf_V ht
  have sV : ∀ I, Hinf fun y => d.V I (t, y) := fun I => by
    rw [← d.iterD_V ht I]; exact hinf_iterD hV I
  have s0 : ∀ j, ContDiff ℝ ∞ fun y => d.b2 j (t, y) * d.V [j] (t, y) := fun j =>
    (contDiff_slice_closed (d.cbPath_b2 j).1 ht).mul (sV [j]).1
  have sc : ContDiff ℝ ∞ fun y => d.c (t, y) * d.V [] (t, y) :=
    (contDiff_slice_closed d.hc.1 ht).mul (sV []).1
  have sl : ∀ j, ContDiff ℝ ∞ fun y => d.κ * d.V [j, j] (t, y) := fun j =>
    contDiff_const.mul (sV [j, j]).1
  have p : ∀ j, pd j (fun y => d.V [] (t, y)) = fun y => d.V [j] (t, y) := fun j =>
    d.iterD_V ht [j]
  have q : ∀ j, pd j (fun y => d.V [j] (t, y)) = fun y => d.V [j, j] (t, y) := fun j => by
    rw [← p]; exact d.iterD_V ht [j, j]
  have eL : Lop d.κ (d.bs t) (d.cs t) (fun y => d.V [] (t, y)) = fun y =>
      (d.κ * d.V [0, 0] (t, y) + d.κ * d.V [1, 1] (t, y))
        + (d.b2 0 (t, y) * d.V [0] (t, y) + d.b2 1 (t, y) * d.V [1] (t, y))
        + d.c (t, y) * d.V [] (t, y) := by
    funext y
    simp only [Lop, p, q, b2, bs, cs]
    ring
  have l : ∀ j, iterD e K (fun y => d.κ * d.V [j, j] (t, y))
      = fun y => d.κ * d.V (K ++ [j, j]) (t, y) := fun j => by
    have h1 : (fun y => d.V [j, j] (t, y)) = iterD e [j, j] (fun y => d.V [] (t, y)) :=
      (d.iterD_V ht [j, j]).symm
    rw [iterD_fun_const_mul, h1, ← iterD_append, d.iterD_V ht]
  have hW : d.W K (t, x) = dsw d.T K d.f (t, x) +
      (((d.κ * d.V (K ++ [0, 0]) (t, x) + d.κ * d.V (K ++ [1, 1]) (t, x))
        + (iterD e K (fun y => d.b2 0 (t, y) * d.V [0] (t, y)) x
          + iterD e K (fun y => d.b2 1 (t, y) * d.V [1] (t, y)) x))
        + iterD e K (fun y => d.c (t, y) * d.V [] (t, y)) x) := by
    have a1 : ContDiff ℝ ∞ fun y => d.κ * d.V [0, 0] (t, y) + d.κ * d.V [1, 1] (t, y) :=
      (sl 0).add (sl 1)
    have a2 : ContDiff ℝ ∞ fun y =>
        d.b2 0 (t, y) * d.V [0] (t, y) + d.b2 1 (t, y) * d.V [1] (t, y) := (s0 0).add (s0 1)
    have a3 : ContDiff ℝ ∞ fun y => (d.κ * d.V [0, 0] (t, y) + d.κ * d.V [1, 1] (t, y))
        + (d.b2 0 (t, y) * d.V [0] (t, y) + d.b2 1 (t, y) * d.V [1] (t, y)) := a1.add a2
    unfold W
    rw [eL, iterD_fun_add a3 sc, iterD_fun_add a1 a2, iterD_fun_add (sl 0) (sl 1),
      iterD_fun_add (s0 0) (s0 1), l, l]
  rw [hW]
  simp only [e0 t ht, e1 t ht, e2 t ht, e3 t ht, e4 t ht]

/-- The family is closed under `∂_t`. -/
lemma fam_dt {g : HPlane → ℂ} (hg : d.Fam g) :
    ∃ g', d.Fam g' ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => g (r, x)) (g' (t, x)) (Icc 0 d.T) t := by
  have hself : ∀ K, ∃ g', d.Fam g' ∧ ∀ t ∈ Icc 0 d.T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => d.V K (r, x)) (g' (t, x)) (Icc 0 d.T) t := fun K => by
    obtain ⟨g', hg', e'⟩ := d.fam_W K
    exact ⟨g', hg', fun t ht x => (d.hasDerivWithinAt_V K ht x).congr_deriv (e' t ht x).symm⟩
  induction hg with
  | self K => exact hself K
  | coef a ha K =>
    obtain ⟨g', hg', e'⟩ := hself K
    refine ⟨_, .add _ _ (.coef _ (CbPath.dSlab d.hT ha none) K) (d.fam_mul ha hg'),
      fun t ht x => ?_⟩
    exact (hasDerivWithinAt_dSlab d.hT ha.1 ht x).mul (e' t ht x)
  | src h hh =>
    exact ⟨_, .src _ (HinfPath.dSlab d.hT hh none), fun t ht x =>
      hasDerivWithinAt_dSlab d.hT hh.1 ht x⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', hf', df⟩ := hf
    obtain ⟨g', hg', dg⟩ := hg
    exact ⟨_, .add _ _ hf' hg', fun t ht x => (df t ht x).add (dg t ht x)⟩

/-- The limit belongs to `C^∞([0, T]; H^∞)`. -/
lemma hinfPath_V : HinfPath d.T (d.V []) :=
  hinfPath_of_family d.hT {g | d.Fam g} (fun _ hg => d.continuousOn_fam hg)
    (fun _ hg => d.bound_fam hg) (fun _ hg j => d.fam_dx hg j) (fun _ hg => d.fam_dt hg)
    _ (Fam.self [])

/-- The limit takes the initial value `u₀`. -/
lemma V_zero (x : Plane) : d.V [] (0, x) = d.u₀ x := by
  have h := d.tendsto_uJ [] (show (0 : ℝ) ∈ Icc 0 d.T from ⟨le_rfl, d.hT.le⟩) x
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (d.uJ_zero n x).symm)

/-- The limit solves the equation. -/
lemma V_eq {z : HPlane} (hz : z ∈ slab d.T) :
    fderiv ℝ (d.V []) z es = d.κ * lap ex (d.V []) z +
      ∑ k, 2 * (d.b k z : ℂ) * fderiv ℝ (d.V []) z (ex k) + d.c z * d.V [] z + d.f z := by
  obtain ⟨t, x⟩ := z
  have htI : t ∈ Ioo 0 d.T := hz.1
  have ht := Ioo_subset_Icc_self htI
  have hu := d.hinfPath_V
  have hsm : ContDiffOn ℝ ∞ (d.V []) (slab d.T) := hu.1.mono (slab_subset_closed _)
  have htime : fderiv ℝ (d.V []) (t, x) es = d.W [] (t, x) := by
    rw [← tderiv_eq hu.1 (t, x) hz]
    exact (d.hasDerivWithinAt_V [] ht x).derivWithin (uniqueDiffOn_Icc d.hT t ht)
  have hsp : ∀ J : List (Fin 2), iterD ex J (d.V []) (t, x) = d.V J (t, x) := fun J => by
    rw [iterD_slice hsm htI J x, d.iterD_V ht]
  have hlap : lap ex (d.V []) (t, x) = d.V [0, 0] (t, x) + d.V [1, 1] (t, x) := by
    rw [← hsp, ← hsp]
    exact Fin.sum_univ_two _
  have hgrad : ∀ k, fderiv ℝ (d.V []) (t, x) (ex k) = d.V [k] (t, x) := fun k => hsp [k]
  have p : ∀ j, pd j (fun y => d.V [] (t, y)) = fun y => d.V [j] (t, y) := fun j =>
    d.iterD_V ht [j]
  have q : ∀ j, pd j (fun y => d.V [j] (t, y)) = fun y => d.V [j, j] (t, y) := fun j => by
    rw [← p]; exact d.iterD_V ht [j, j]
  rw [htime, hlap, Fin.sum_univ_two, hgrad, hgrad]
  change d.f (t, x) + Lop d.κ (d.bs t) (d.cs t) (fun y => d.V [] (t, y)) x = _
  simp only [Lop, p, q, bs, cs]
  ring

end Data

end Magnetic.LinEvo
