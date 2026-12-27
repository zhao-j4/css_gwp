module

public import css_gwp.Picard.ConnBounds.Fields

/-!
# The two parts of the potential of one step of the iteration

The fields `w = Â^df - Å` and `Â^cf` on the closed slab: their divergence and curl, the data at
`t = 0`, the energy estimates of the heat equation for `∂_L Â^cf` (Lemma C.5, (C.14)) and the time
derivatives of `w` and of the charge density.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.AffineBounds

/-- `w = Â^df - Å`, written so that it is visibly a path. -/
@[expose] def wPart (X₀ : FEConfig) (adf acf : Pot) (k : Fin 2) (z : HPlane) : ℝ :=
  (hat adf acf k z - X₀.a k z.2) - acf k z

/-- The curl of the background potential. -/
@[expose] noncomputable def bgCurl (X₀ : FEConfig) (x : Plane) : ℝ :=
  fderiv ℝ (X₀.a 1) x (e 0) - fderiv ℝ (X₀.a 0) x (e 1)

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- `w = Â^df - Å`. -/
theorem wPart_eq (k : Fin 2) (z : HPlane) :
    wPart X₀ adf acf k z = adf k z - X₀.a k z.2 := by
  unfold wPart Magnetic.hat
  ring

variable (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
include h

/-- `w` is a path in `H^∞`. -/
theorem hinfPath_w (k : Fin 2) : HinfPath T (wPart X₀ adf acf k) :=
  (h.path_hat.a k).sub (h.path_cf k)

/-- The slices of `w` belong to `H^∞`. -/
theorem hinf_w (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 2) :
    Hinf fun x => wPart X₀ adf acf k (t, x) :=
  (hinfPath_w h k).slice hT t ht

/-- The slices of the curl free part belong to `H^∞`. -/
theorem hinf_c (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 2) :
    Hinf fun x => acf k (t, x) :=
  (h.path_cf k).slice hT t ht

/-- `∂_j w_k = ∂_j Â^df_k - ∂_j Å_k` on the open slab. -/
private theorem sderiv_wPart {z : HPlane} (hz : z ∈ slab T) (k j : Fin 2) :
    sderiv j (wPart X₀ adf acf k) z =
      fderiv ℝ (adf k) z (ex j) - fderiv ℝ (X₀.a k) z.2 (e j) := by
  rw [sderiv_eq (hinfPath_w h k).1 j z hz]
  have h1 : DifferentiableAt ℝ (adf k) z :=
    differentiableAt_of_isOpen (isOpen_slab_picard T) (h.contDiffOn_adf k) hz
  have h2 : DifferentiableAt ℝ (X₀.a k) z.2 := (h.back.smooth_a k).differentiable (by simp) _
  have h3 : DifferentiableAt ℝ (fun w : HPlane => X₀.a k w.2) z :=
    h2.comp z differentiableAt_snd
  have e1 : wPart X₀ adf acf k = fun w => adf k w - X₀.a k w.2 := funext (wPart_eq k)
  rw [e1, fderiv_fun_sub h1 h3, sub_apply, fderiv_comp_snd_ex h2]

/-- `div w = 0` on the closed slab. -/
theorem div_w (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    fderiv ℝ (fun y => wPart X₀ adf acf 0 (t, y)) x (e 0) +
      fderiv ℝ (fun y => wPart X₀ adf acf 1 (t, y)) x (e 1) = 0 := by
  have hw := fun k => hinfPath_w h k
  have hc : ContinuousOn (fun z => sderiv 0 (wPart X₀ adf acf 0) z +
      sderiv 1 (wPart X₀ adf acf 1) z) (Icc 0 T ×ˢ univ) :=
    ((hw 0).sderiv hT 0).1.continuousOn.add ((hw 1).sderiv hT 1).1.continuousOn
  have h0 := eqOn_closed hT hc (continuousOn_const (c := (0 : ℝ))) (fun z hz => by
    rw [sderiv_wPart h hz, sderiv_wPart h hz]
    have e1 := h.div_adf z hz
    have e2 := h.back.div_eq_zero z.2
    rw [Fin.sum_univ_two] at e2
    linear_combination e1 - e2)
  exact h0 (x := (t, x)) ⟨ht, mem_univ x⟩

/-- `curl Â^cf = 0` on the closed slab. -/
theorem curl_c (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    fderiv ℝ (fun y => acf 1 (t, y)) x (e 0) - fderiv ℝ (fun y => acf 0 (t, y)) x (e 1) = 0 := by
  have hc : ContinuousOn (fun z => sderiv 0 (acf 1) z - sderiv 1 (acf 0) z) (Icc 0 T ×ˢ univ) :=
    ((h.path_cf 1).sderiv hT 0).1.continuousOn.sub ((h.path_cf 0).sderiv hT 1).1.continuousOn
  have h0 := eqOn_closed hT hc (continuousOn_const (c := (0 : ℝ))) (fun z hz => by
    rw [sderiv_eq (h.path_cf 1).1 0 z hz, sderiv_eq (h.path_cf 0).1 1 z hz]
    exact h.curl_acf z hz)
  exact h0 (x := (t, x)) ⟨ht, mem_univ x⟩

/-- `curl w = ρ(φ) - G - curl Å` on the closed slab. -/
theorem curl_w (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
    fderiv ℝ (fun y => wPart X₀ adf acf 1 (t, y)) x (e 0) -
        fderiv ℝ (fun y => wPart X₀ adf acf 0 (t, y)) x (e 1) =
      chargeField φ (t, x) - gaussI aI φI x - bgCurl X₀ x := by
  have hw := fun k => hinfPath_w h k
  have hc : ContinuousOn (fun z => sderiv 0 (wPart X₀ adf acf 1) z -
      sderiv 1 (wPart X₀ adf acf 0) z) (Icc 0 T ×ˢ univ) :=
    ((hw 1).sderiv hT 0).1.continuousOn.sub ((hw 0).sderiv hT 1).1.continuousOn
  have hρ : HinfPath T (chargeField φ) := (IsAffinePath.fields hT h.back h.path).2.2.1
  have hb : Continuous (bgCurl X₀) :=
    ((contDiff_dirD (h.back.smooth_a 1) (e 0)).sub
      (contDiff_dirD (h.back.smooth_a 0) (e 1))).continuous
  have hr : ContinuousOn (fun z : HPlane => chargeField φ z - gaussI aI φI z.2 - bgCurl X₀ z.2)
      (Icc 0 T ×ˢ univ) :=
    (hρ.1.continuousOn.sub
      (h.contDiff_gaussI.continuous.comp continuous_snd).continuousOn).sub
      (hb.comp continuous_snd).continuousOn
  have h0 := eqOn_closed hT hc hr (fun z hz => by
    rw [sderiv_wPart h hz, sderiv_wPart h hz]
    have e1 := h.curl_adf z hz
    unfold bgCurl
    linear_combination e1)
  exact h0 (x := (t, x)) ⟨ht, mem_univ x⟩

/-- At `t = 0` the two parts add up to the data. -/
theorem init_sum (hT : 0 < T) (k : Fin 2) (x : Plane) :
    wPart X₀ adf acf k (0, x) + acf k (0, x) = aI k x - X₀.a k x := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have e1 : (fun x => wPart X₀ adf acf k (0, x) + acf k (0, x)) =
      fun x => aI k x - X₀.a k x := by
    have hc1 : Continuous fun x => wPart X₀ adf acf k (0, x) + acf k (0, x) :=
      (hinf_w h hT h0 k).1.continuous.add (hinf_c h hT h0 k).1.continuous
    have hc2 : Continuous fun x => aI k x - X₀.a k x := (h.datum.a k).1.continuous
    refine (hc1.ae_eq_iff_eq volume hc2).1 ?_
    filter_upwards [h.iterate.init_a.add k] with x hx
    rw [wPart_eq, hx]
    change adf k (0, x) - X₀.a k x + acf k (0, x) = adf k (0, x) + acf k (0, x) - X₀.a k x
    ring
  exact congrFun e1 x

/-- The divergence of the curl free part of the data. -/
theorem div_c_init (hT : 0 < T) (x : Plane) :
    fderiv ℝ (fun y => acf 0 (0, y)) x (e 0) + fderiv ℝ (fun y => acf 1 (0, y)) x (e 1) =
      fderiv ℝ (aI 0) x (e 0) + fderiv ℝ (aI 1) x (e 1) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hd : ∀ k j : Fin 2, fderiv ℝ (aI k) x (e j) =
      fderiv ℝ (fun y => wPart X₀ adf acf k (0, y)) x (e j) +
        fderiv ℝ (fun y => acf k (0, y)) x (e j) + fderiv ℝ (X₀.a k) x (e j) := by
    intro k j
    have e1 : aI k = fun y => wPart X₀ adf acf k (0, y) + acf k (0, y) + X₀.a k y := by
      funext y
      rw [init_sum h hT k y]
      ring
    have d1 : DifferentiableAt ℝ (fun y => wPart X₀ adf acf k (0, y)) x :=
      (hinf_w h hT h0 k).1.differentiable (by simp) x
    have d2 : DifferentiableAt ℝ (fun y => acf k (0, y)) x :=
      (hinf_c h hT h0 k).1.differentiable (by simp) x
    have d3 : DifferentiableAt ℝ (X₀.a k) x := (h.back.smooth_a k).differentiable (by simp) x
    conv_lhs => rw [e1]
    rw [fderiv_fun_add (d1.fun_add d2) d3, add_apply, fderiv_fun_add d1 d2, add_apply]
  have e1 := div_w h hT h0 x
  have e2 := h.back.div_eq_zero x
  rw [Fin.sum_univ_two] at e2
  rw [hd 0 0, hd 1 1]
  linear_combination -e1 - e2

/-! ### The time derivatives -/

/-- `‖∂_t w‖ ≤ ∑ ‖K_k‖`, hence `‖w(t) - w(0)‖ ≤ 2 B t`. -/
theorem w_sub_le (hT : 0 < T) {B : ℝ≥0∞}
    (hK : ∀ r ∈ Ioo 0 T, ∀ k, eLpNorm (fun x => fluxK a φ k (r, x)) 2 volume ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin 2) :
    eLpNorm (fun x => wPart X₀ adf acf j (t, x) - wPart X₀ adf acf j (0, x)) 2 volume ≤
      2 * B * ENNReal.ofReal t := by
  refine slice_sub_le hT (hinfPath_w h j) (fun r hr => ?_) ht
  have hΩ := isOpen_slab_picard T
  have hd : ∀ x : Plane, fderiv ℝ (wPart X₀ adf acf j) (r, x) es = fderiv ℝ (adf j) (r, x) es := by
    intro x
    have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
    have h1 : DifferentiableAt ℝ (adf j) (r, x) :=
      differentiableAt_of_isOpen hΩ (h.contDiffOn_adf j) hz
    have h2 : DifferentiableAt ℝ (X₀.a j) x := (h.back.smooth_a j).differentiable (by simp) _
    have h3 : DifferentiableAt ℝ (fun w : HPlane => X₀.a j w.2) (r, x) :=
      h2.comp (f := Prod.snd) (r, x) differentiableAt_snd
    have e1 : wPart X₀ adf acf j = fun w => adf j w - X₀.a j w.2 := funext (wPart_eq j)
    rw [e1, fderiv_fun_sub h1 h3, sub_apply,
      fderiv_comp_snd_es (z := (r, x)) h2, sub_zero]
  simp only [hd]
  rcases h.prev with ⟨hV, _⟩ | ⟨_, hφ⟩
  · obtain ⟨Kcf, hH⟩ := h.transport hV r hr
    refine (hH.eLpNorm_le j).1.trans ?_
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hK r hr 0) (hK r hr 1)
  · have h0 : (fun x : Plane => fderiv ℝ (adf j) (r, x) es) = fun _ => (0 : ℝ) :=
      funext fun x => iterate_transport_first h hφ (r, x) ⟨hr, mem_univ x⟩ j
    rw [h0]
    exact eLpNorm_zero.trans_le zero_le

/-- `‖∂_t ρ‖ ≤ 2 B` if `‖∇K‖ ≤ B`, hence `‖ρ(t) - ρ(0)‖ ≤ 2 B t`. -/
theorem charge_sub_le (hT : 0 < T) {B : ℝ≥0∞}
    (hK : ∀ r ∈ Ioo 0 T, ∀ k, gradNorm 1 2 (fun x => fluxK a φ k (r, x)) ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    eLpNorm (fun x => chargeField φ (t, x) - chargeField φ (0, x)) 2 volume ≤
      2 * B * ENNReal.ofReal t := by
  have hρ : HinfPath T (chargeField φ) := (IsAffinePath.fields hT h.back h.path).2.2.1
  rcases h.prev with ⟨⟨V, hV⟩, _⟩ | ⟨_, hφ⟩
  swap
  · have e1 : (fun x => chargeField φ (t, x) - chargeField φ (0, x)) = fun _ => (0 : ℝ) := by
      funext x
      simp [chargeField, hφ]
    rw [e1]
    exact eLpNorm_zero.trans_le zero_le
  refine slice_sub_le hT hρ (fun r hr => ?_) ht
  have hΩ := isOpen_slab_picard T
  have haS := h.path.contDiffOn_a h.back
  have hφS := h.path.contDiffOn_φ h.back
  have hKS : ∀ k, ContDiffOn ℝ ∞ (fluxK a φ k) (slab T) := fun k => h.contDiffOn_fluxK k
  have hsl : ∀ k, ContDiff ℝ ∞ fun x => fluxK a φ k (r, x) := fun k =>
    contDiff_slice_slab (hKS k) hr
  have e1 : (fun x : Plane => fderiv ℝ (chargeField φ) (r, x) es) =
      fun x => fderiv ℝ (fun y => fluxK a φ 1 (r, y)) x (e 0) -
        fderiv ℝ (fun y => fluxK a φ 0 (r, y)) x (e 1) := by
    funext x
    have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
    rw [charge_transport_of_real_potential hΩ haS hφS hV (r, x) hz,
      ← curl_fluxK hΩ haS hφS hz, fderiv_slice_slab (hKS 1) hr,
      fderiv_slice_slab (hKS 0) hr]
  rw [e1, two_mul]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (hK r hr 1)
    exact (gradNorm_fderiv_le 0 2 _ 0).trans' (gradNorm_zero_eq 2 _).ge
  · refine le_trans ?_ (hK r hr 0)
    exact (gradNorm_fderiv_le 0 2 _ 1).trans' (gradNorm_zero_eq 2 _).ge

/-! ### The heat equation for `∂_L Â^cf` -/

/-- The energy estimates for `∂_L Â^cf_j`, when the right side is bounded by `B` in `L²`. -/
theorem heat_bounds (hT : 0 < T) {B : ℝ≥0∞} (L : List (Fin 2)) (j : Fin 2)
    (hK : ∀ r ∈ Ioo 0 T,
      ∑ k, eLpNorm (iterD e L fun x => fluxK a φ k (r, x)) 2 volume +
        eLpNorm (iterD e (L ++ [j]) (gaussI aI φI)) 2 volume ≤ B) :
    ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e L fun x => acf j (t, x)) 2 volume ≤
          eLpNorm (iterD e L fun x => acf j (0, x)) 2 volume + B * ENNReal.ofReal T ∧
      ∀ l, eLpNorm (iterD e (l :: L) fun x => acf j (t, x)) 2 volume ≤
          eLpNorm (iterD e (l :: L) fun x => acf j (0, x)) 2 volume +
            B * ENNReal.ofReal T ^ (1 / 2 : ℝ) ∧
        ∀ m, tNorm T (fun r => eLpNorm (iterD e (m :: l :: L) fun x => acf j (r, x)) 2 volume) ≤
          eLpNorm (iterD e (l :: L) fun x => acf j (0, x)) 2 volume +
            B * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
  intro t ht
  have hΩ := isOpen_slab_picard T
  set u : HPlane → ℝ := iterSD L (acf j) with hu
  have huP : HinfPath T u := (h.path_cf j).iterSD hT L
  set g : HPlane → ℝ := fun z => tderiv T u z -
    (sderiv 0 (sderiv 0 u) z + sderiv 1 (sderiv 1 u) z) with hg
  have hgP : HinfPath T g := (huP.tderiv hT).sub
    (((huP.sderiv hT 0).sderiv hT 0).add ((huP.sderiv hT 1).sderiv hT 1))
  have hus : ∀ s : ℝ, (fun x => u (s, x)) = iterD e L fun x => acf j (s, x) := fun s =>
    (iterD_slice_eq_iterSD L (acf j) s).symm
  have hsd : ∀ i : Fin 2, ∀ z ∈ slab T, fderiv ℝ (fun w => fderiv ℝ u w (ex i)) z (ex i) =
      sderiv i (sderiv i u) z := by
    intro i z hz
    rw [sderiv_eq (huP.sderiv hT i).1 i z hz]
    have e1 : sderiv i u =ᶠ[𝓝 z] fun w => fderiv ℝ u w (ex i) :=
      eventually_of_mem (hΩ.mem_nhds hz) fun w hw => sderiv_eq huP.1 i w hw
    rw [e1.fderiv_eq]
  have heq : ∀ z ∈ slab T, fderiv ℝ u z es - lap ex u z = g z := by
    intro z hz
    unfold lap
    rw [Fin.sum_univ_two, hsd 0 z hz, hsd 1 z hz, hg]
    simp only [tderiv_eq huP.1 z hz]
  have hgn : ∀ r ∈ Ioo 0 T, eLpNorm (fun x => g (r, x)) 2 volume ≤ B := by
    intro r hr
    obtain ⟨Kdf, Kcf, hH, hheat⟩ := iterate_heat h L r hr
    have haS : ContDiffOn ℝ ∞ (acf j) (slab T) := h.contDiffOn_acf j
    have e1 : (fun x => g (r, x)) = fun x : Plane => fderiv ℝ (iterD ex L (acf j)) (r, x) es -
        lap ex (iterD ex L (acf j)) (r, x) := by
      funext x
      have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
      rw [← heq _ hz]
      have e2 : u =ᶠ[𝓝 (r, x)] iterD ex L (acf j) := by
        refine eventually_of_mem (hΩ.mem_nhds hz) fun w hw => ?_
        have h1 := congrFun (iterD_ex_slice haS hw.1 L) w.2
        have h2 := congrFun (hus w.1) w.2
        exact h2.trans h1.symm
      have e3 : slabHeat u (r, x) = slabHeat (iterD ex L (acf j)) (r, x) := by
        unfold slabHeat lap
        rw [e2.fderiv_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have e4 : (fun y => fderiv ℝ u y (ex i)) =ᶠ[𝓝 (r, x)]
            fun y => fderiv ℝ (iterD ex L (acf j)) y (ex i) :=
          e2.fderiv.mono fun y hy => congrArg (fun D : HPlane →L[ℝ] ℝ => D (ex i)) hy
        rw [e4.fderiv_eq]
      exact e3
    have hKS : ∀ k, ContDiffOn ℝ ∞ (fluxK a φ k) (slab T) := fun k => h.contDiffOn_fluxK k
    have hKn : eLpNorm (Kcf j) 2 volume ≤
        ∑ k, eLpNorm (iterD e L fun x => fluxK a φ k (r, x)) 2 volume := by
      refine (hH.eLpNorm_le j).2.trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
      rw [iterD_ex_slice (hKS k) hr L]
    have hG : (iterD e L fun y => fderiv ℝ (gaussI aI φI) y (e j)) =
        iterD e (L ++ [j]) (gaussI aI φI) := (iterD_concat _ _ _).symm
    rw [e1, eLpNorm_congr_ae (hheat j), hG]
    refine (eLpNorm_add_le one_le_two).trans ?_
    exact (add_le_add hKn le_rfl).trans (hK r hr)
  have hint : ∀ t ∈ Icc 0 T, ∫⁻ r in Ioo 0 t, eLpNorm (fun x => g (r, x)) 2 volume ≤
      B * ENNReal.ofReal T := by
    intro t ht
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr =>
      hgn r ⟨hr.1, hr.2.trans_le ht.2⟩).trans ?_
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ht.2)
  have hint2 : ∀ t ∈ Icc 0 T, ∫⁻ r in Ioo 0 t, eLpNorm (fun x => g (r, x)) 2 volume ^ 2 ≤
      (B * ENNReal.ofReal T ^ (1 / 2 : ℝ)) ^ 2 := by
    intro t ht
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr =>
      pow_le_pow_left' (hgn r ⟨hr.1, hr.2.trans_le ht.2⟩) 2).trans ?_
    have e1 : (ENNReal.ofReal T ^ (1 / 2 : ℝ)) ^ 2 = ENNReal.ofReal T := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_pow, e1]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ht.2)
  refine ⟨?_, fun l => ?_⟩
  · have h1 := (heat_energy hT huP hgP heq t ht).1
    rw [hus t, hus 0] at h1
    exact h1.trans (add_le_add le_rfl (hint t ht))
  set c := eLpNorm (iterD e (l :: L) fun x => acf j (0, x)) 2 volume with hc
  set d := B * ENNReal.ofReal T ^ (1 / 2 : ℝ) with hd
  have key : ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e (l :: L) fun x => acf j (t, x)) 2 volume ^ 2 +
        ∫⁻ r in Ioo 0 t, ∑ m, eLpNorm (fun x : Plane =>
          fderiv ℝ (fun y => fderiv ℝ u y (ex l)) (r, x) (ex m)) 2 volume ^ 2 ≤ (c + d) ^ 2 := by
    intro t ht
    have h3 := (heat_energy hT huP hgP heq t ht).2.2 l
    rw [hus t, hus 0] at h3
    refine h3.trans ((add_le_add le_rfl (hint2 t ht)).trans ?_)
    change c ^ 2 + d ^ 2 ≤ (c + d) ^ 2
    rw [add_sq]
    exact add_le_add le_self_add le_rfl
  refine ⟨le_of_sq_le_sq (le_self_add.trans (key t ht)), fun m => ?_⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have h4 : ∫⁻ r in Ioo 0 T,
      eLpNorm (iterD e (m :: l :: L) fun x => acf j (r, x)) 2 volume ^ 2 ≤ (c + d) ^ 2 := by
    refine le_trans ?_ (le_add_self.trans (key T hTT))
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    have e1 : (fun x : Plane => fderiv ℝ (fun y => fderiv ℝ u y (ex l)) (r, x) (ex m)) =
        iterD e (m :: l :: L) fun x => acf j (r, x) := by
      have hul : ContDiffOn ℝ ∞ (fun y => fderiv ℝ u y (ex l)) (slab T) :=
        contDiffOn_fderiv_apply hΩ (huP.1.mono (slab_subset_closed T)) (ex l)
      have e2 : (fun y : Plane => fderiv ℝ u (r, y) (ex l)) =
          iterD e (l :: L) fun x => acf j (r, x) := by
        funext y
        rw [iterD_cons, ← hus r]
        exact (fderiv_slice_slab (huP.1.mono (slab_subset_closed T)) hr y l).symm
      funext x
      rw [iterD_cons, ← e2]
      exact (fderiv_slice_slab hul hr x m).symm
    rw [← e1]
    exact Finset.single_le_sum (f := fun m => eLpNorm (fun x : Plane =>
      fderiv ℝ (fun y => fderiv ℝ u y (ex l)) (r, x) (ex m)) 2 volume ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ m)
  have h5 := ENNReal.rpow_le_rpow h4 (z := 1 / 2) (by norm_num)
  rwa [sq_rpow_half] at h5

end Magnetic.AffineBounds
