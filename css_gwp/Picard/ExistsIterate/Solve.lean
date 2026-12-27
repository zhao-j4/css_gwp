module

public import css_gwp.Picard.ExistsIterate.Potential
public import css_gwp.Picard.LinearEvolution

/-!
# The two linear equations of the iteration

The heat equation for the curl free part of the new potential and the magnetic Schrödinger equation
for the new scalar field, solved by `exists_linear_evolution`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A real heat equation `(∂_t - Δ) w = f` with data in `H^∞` has a solution in
`C^∞([0, T]; H^∞)`. -/
theorem exists_heat_solution {T : ℝ} (hT : 0 < T) {f : HPlane → ℝ} (hf : HinfPath T f)
    {u₀ : Plane → ℝ} (hu₀ : Hinf u₀) : ∃ w : HPlane → ℝ, HinfPath T w ∧ (∀ x, w (0, x) = u₀ x) ∧
      ∀ z ∈ slab T, fderiv ℝ w z es - lap ex w z = f z := by
  have h0 : CbPath T fun _ : HPlane => (0 : ℂ) := by
    refine cbPath_space (contDiff_const (c := (0 : ℂ))) fun n => ?_
    have : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : ℂ)) = fun _ => 0 := by
      intro J
      induction J with
      | nil => rfl
      | cons j J ih =>
        funext x
        change fderiv ℝ (iterD e J fun _ : Plane => (0 : ℂ)) x (e j) = 0
        rw [ih]
        simp
    unfold gradNorm
    refine ENNReal.sum_lt_top.2 fun J _ => ?_
    rw [this]
    simp
  have h0r : ∀ k : Fin 2, CbPath T ((fun _ _ => 0 : Pot) k) := fun _ => by
    simpa using h0.clm_comp Complex.reCLM
  have hfc : HinfPath T fun z => (f z : ℂ) := hf.clm Complex.ofRealCLM
  have hu₀c : Hinf fun x => (u₀ x : ℂ) := by
    have h1 : HinfPath 1 fun z : HPlane => ((u₀ z.2 : ℝ) : ℂ) :=
      (hinfPath_space hu₀).clm Complex.ofRealCLM
    exact h1.slice one_pos 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨u, hu, hi, heq⟩ := exists_linear_evolution hT (κ := 1) (by simp) (b := fun _ _ => 0)
    h0r (c := fun _ => 0) h0 hfc hu₀c
  have hw : HinfPath T fun z => (u z).re := hu.clm Complex.reCLM
  refine ⟨fun z => (u z).re, hw, fun x => by simp [hi], fun z hz => ?_⟩
  have hO := isOpen_slab_path T
  have hu' := contDiffOn_slab_of_closed hu.1
  have hre : ∀ (g : HPlane → ℂ), ContDiffOn ℝ ∞ g (slab T) → ∀ y ∈ slab T, ∀ v,
      fderiv ℝ (fun w => (g w).re) y v = (fderiv ℝ g y v).re := by
    intro g hg y hy v
    have h1 := Complex.reCLM.hasFDerivAt.comp y
      (differentiableAt_of_isOpen hO hg hy).hasFDerivAt
    rw [show (fun w => (g w).re) = Complex.reCLM ∘ g from rfl, h1.fderiv]
    rfl
  have hl : lap ex (fun z => (u z).re) z = (lap ex u z).re := by
    unfold lap
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun y => fderiv ℝ (fun w => (u w).re) y (ex j)) =ᶠ[𝓝 z]
        fun y => (fderiv ℝ u y (ex j)).re := by
      filter_upwards [hO.mem_nhds hz] with y hy using hre u hu' y hy _
    rw [h1.fderiv_eq]
    exact hre _ (contDiffOn_fderiv_apply hO hu' (ex j)) z hz _
  rw [hre u hu' z hz, hl, heq z hz]
  simp

/-- The equation `i ∂_t ψ + 𝐃^j 𝐃_j ψ + (div Â + V) ψ = 0` for `Â ∈ Å + C^∞_t H^∞_x` has a
solution `ψ ∈ φ̊ + C^∞_t H^∞_x` with data `φI`. -/
theorem exists_schrodinger_solution {T : ℝ} (hT : 0 < T) {X₀ : FEConfig}
    (hX₀ : IsBackground X₀) {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    (hI : IsAffineDatum X₀ aI φI) {A : Pot}
    (hA : ∀ k, HinfPath T fun z => A k z - X₀.a k z.2) {ρ : HPlane → ℝ} (hρ : HinfPath T ρ)
    (lam : ℝ) : ∃ u : HPlane → ℂ, HinfPath T u ∧ (∀ x, u (0, x) = φI x - X₀.φ x) ∧
      ∀ z ∈ slab T, schrOp A (fun w => lam * ρ w) (fun w => X₀.φ w.2 + u w) z = 0 := by
  have hO := isOpen_slab_path T
  obtain ⟨hbd1, -, hbd3, hdiv, -⟩ := hX₀.bounded
  set w : Pot := fun k z => A k z - X₀.a k z.2 with hwdef
  have hbg := IsAffinePath.background (T := T) hI
  obtain ⟨-, -, -, -, -, hD, -, hU⟩ := hbg.fields hT hX₀
  have hUU : ∀ j : Fin 2, ∃ U : HPlane → ℂ, HinfPath T U ∧ ∀ z ∈ slab T,
      iterCovD (spConn fun k z => X₀.a k z.2) ex [j, j] (fun z => X₀.φ z.2) z = U z := by
    intro j
    obtain ⟨U, h1, h2, -⟩ := hU [j, j] (by simp)
    exact ⟨U, h1, h2⟩
  choose U hUp hUe using hUU
  set D : Fin 2 → HPlane → ℂ := fun j z =>
    sderiv j (fun z => X₀.φ z.2) z - Complex.I * (X₀.a j z.2 : ℂ) * X₀.φ z.2 with hDdef
  set δ : HPlane → ℝ := fun z => sderiv 0 (w 0) z + sderiv 1 (w 1) z with hδdef
  have hδ : HinfPath T δ := (HinfPath.sderiv hT (hA 0) 0).add (HinfPath.sderiv hT (hA 1) 1)
  have hφ0 : CbPath T fun z : HPlane => X₀.φ z.2 := cbPath_space hX₀.smooth_φ hbd3
  have hAcb : ∀ k, CbPath T (A k) := by
    intro k
    have h1 : CbPath T fun z : HPlane => X₀.a k z.2 :=
      cbPath_space (hX₀.smooth_a k) fun n => hbd1 n k
    have h2 := h1.add (HinfPath.cb hT (hA k))
    simpa using h2
  have hwc : ∀ k, HinfPath T fun z => (w k z : ℂ) := fun k => (hA k).clm Complex.ofRealCLM
  have hwcb : ∀ k, CbPath T fun z => (w k z : ℂ) := fun k => HinfPath.cb hT (hwc k)
  have hδc : HinfPath T fun z => (δ z : ℂ) := hδ.clm Complex.ofRealCLM
  have hV : HinfPath T fun z => ((lam * ρ z : ℝ) : ℂ) := by
    have h1 := hρ.clm (Complex.ofRealCLM.comp (lam • ContinuousLinearMap.id ℝ ℝ))
    exact h1.congr fun z _ => by simp
  -- the coefficient of order zero
  set c : HPlane → ℂ := fun z => (δ z : ℂ) +
    Complex.I * ((δ z : ℂ) - ((A 0 z : ℂ) * (A 0 z : ℂ) + (A 1 z : ℂ) * (A 1 z : ℂ)) +
      ((lam * ρ z : ℝ) : ℂ)) with hcdef
  have hc : CbPath T c := by
    have hδcb := HinfPath.cb hT hδc
    have hsq : ∀ k, CbPath T fun z => (A k z : ℂ) * (A k z : ℂ) := fun k =>
      CbPath.bilin (ContinuousLinearMap.mul ℝ ℂ) ((hAcb k).clm_comp Complex.ofRealCLM)
        ((hAcb k).clm_comp Complex.ofRealCLM)
    have h1 := (hδcb.add (((hsq 0).add (hsq 1)).clm_comp (-ContinuousLinearMap.id ℝ ℂ))).add
      (HinfPath.cb hT hV)
    have h2 := hδcb.add (h1.clm_comp (ContinuousLinearMap.mul ℝ ℂ Complex.I))
    have e : c = fun z => (δ z : ℂ) + (ContinuousLinearMap.mul ℝ ℂ Complex.I)
        ((δ z : ℂ) + (-ContinuousLinearMap.id ℝ ℂ) ((A 0 z : ℂ) * (A 0 z : ℂ) +
          (A 1 z : ℂ) * (A 1 z : ℂ)) + ((lam * ρ z : ℝ) : ℂ)) := by
      funext z
      simp [hcdef, sub_eq_add_neg]
    rw [e]
    exact h2
  -- the forcing term
  set f : HPlane → ℂ := fun z => Complex.I * (U 0 z + U 1 z
      - 2 * Complex.I * ((w 0 z : ℂ) * D 0 z + (w 1 z : ℂ) * D 1 z)
      - Complex.I * ((δ z : ℂ) * X₀.φ z.2)
      - ((w 0 z : ℂ) * ((w 0 z : ℂ) * X₀.φ z.2) + (w 1 z : ℂ) * ((w 1 z : ℂ) * X₀.φ z.2))
      + (δ z : ℂ) * X₀.φ z.2 + ((lam * ρ z : ℝ) : ℂ) * X₀.φ z.2) with hfdef
  have hf : HinfPath T f := by
    have hmul : ∀ (κ : ℂ) {g : HPlane → ℂ}, HinfPath T g → HinfPath T fun z => κ * g z :=
      fun κ g hg => hg.clm (ContinuousLinearMap.mul ℝ ℂ κ)
    have hδφ : HinfPath T fun z => (δ z : ℂ) * X₀.φ z.2 :=
      (HinfPath.cb_mul hφ0 hδc).congr fun z _ => mul_comm _ _
    have hVφ : HinfPath T fun z => ((lam * ρ z : ℝ) : ℂ) * X₀.φ z.2 :=
      (HinfPath.cb_mul hφ0 hV).congr fun z _ => mul_comm _ _
    have hwD : ∀ k, HinfPath T fun z => (w k z : ℂ) * D k z := fun k =>
      HinfPath.cb_mul (hwcb k) (hD k)
    have hwwφ : ∀ k, HinfPath T fun z => (w k z : ℂ) * ((w k z : ℂ) * X₀.φ z.2) := fun k => by
      have h1 : HinfPath T fun z => (w k z : ℂ) * X₀.φ z.2 :=
        (HinfPath.cb_mul hφ0 (hwc k)).congr fun z _ => mul_comm _ _
      exact HinfPath.cb_mul (hwcb k) h1
    exact hmul Complex.I ((((((hUp 0).add (hUp 1)).sub (hmul (2 * Complex.I)
      ((hwD 0).add (hwD 1)))).sub (hmul Complex.I hδφ)).sub ((hwwφ 0).add (hwwφ 1))).add
      hδφ |>.add hVφ)
  obtain ⟨u, hu, hi, heq⟩ := exists_linear_evolution hT (κ := Complex.I) (by simp) (b := A)
    hAcb (c := c) hc hf hI.φ
  refine ⟨u, hu, hi, fun z hz => ?_⟩
  have hzc := slab_subset_closed T hz
  have hu' := contDiffOn_slab_of_closed hu.1
  have hA' : ∀ k, ContDiffOn ℝ ∞ (A k) (slab T) := fun k => by
    refine ((contDiffOn_slab_of_closed (hA k).1).add
      ((hX₀.smooth_a k).comp contDiff_snd).contDiffOn).congr fun y _ => ?_
    simp
  have hA0 : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun y : HPlane => X₀.a k y.2) (slab T) := fun k =>
    ((hX₀.smooth_a k).comp contDiff_snd).contDiffOn
  have hφ' : ContDiffOn ℝ ∞ (fun y : HPlane => X₀.φ y.2) (slab T) :=
    (hX₀.smooth_φ.comp contDiff_snd).contDiffOn
  have hsum : ContDiffOn ℝ ∞ (fun y => X₀.φ y.2 + u y) (slab T) := hφ'.add hu'
  -- derivatives of functions of `x`
  have hsnd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Plane → F),
      ContDiff ℝ ∞ g → ∀ (y : HPlane) (v : HPlane),
      fderiv ℝ (fun y : HPlane => g y.2) y v = fderiv ℝ g y.2 v.2 := by
    intro F _ _ g hg y v
    have h1 := (hg.differentiable (by simp) y.2).hasFDerivAt.comp y
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Plane) (p := y))
    rw [show (fun y : HPlane => g y.2) = g ∘ Prod.snd from rfl, h1.fderiv]
    rfl
  have ht : fderiv ℝ (fun y => X₀.φ y.2 + u y) z es = fderiv ℝ u z es := by
    rw [fderiv_fun_add (differentiableAt_of_isOpen hO hφ' hz)
      (differentiableAt_of_isOpen hO hu' hz), add_apply, hsnd _ hX₀.smooth_φ]
    simp [es]
  have hx : ∀ j, fderiv ℝ (fun y => X₀.φ y.2 + u y) z (ex j) =
      fderiv ℝ (fun y : HPlane => X₀.φ y.2) z (ex j) + fderiv ℝ u z (ex j) := fun j => by
    rw [fderiv_fun_add (differentiableAt_of_isOpen hO hφ' hz)
      (differentiableAt_of_isOpen hO hu' hz), add_apply]
  have hlap : lap ex (fun y => X₀.φ y.2 + u y) z =
      lap ex (fun y : HPlane => X₀.φ y.2) z + lap ex u z := by
    unfold lap
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun y => fderiv ℝ (fun y => X₀.φ y.2 + u y) y (ex j)) =ᶠ[𝓝 z]
        fun y => fderiv ℝ (fun y : HPlane => X₀.φ y.2) y (ex j) + fderiv ℝ u y (ex j) := by
      filter_upwards [hO.mem_nhds hz] with y hy
      rw [fderiv_fun_add (differentiableAt_of_isOpen hO hφ' hy)
        (differentiableAt_of_isOpen hO hu' hy), add_apply]
    rw [h1.fderiv_eq, fderiv_fun_add
      (differentiableAt_of_isOpen hO (contDiffOn_fderiv_apply hO hφ' (ex j)) hz)
      (differentiableAt_of_isOpen hO (contDiffOn_fderiv_apply hO hu' (ex j)) hz), add_apply]
  -- the derivatives of the potential
  have hdA : ∀ k : Fin 2, fderiv ℝ (A k) z (ex k) =
      sderiv k (w k) z + fderiv ℝ (X₀.a k) z.2 (e k) := by
    intro k
    have h1 : A k =ᶠ[𝓝 z] fun y => w k y + X₀.a k y.2 :=
      Eventually.of_forall fun y => by simp [hwdef]
    rw [h1.fderiv_eq, fderiv_fun_add
      (differentiableAt_of_isOpen hO (contDiffOn_slab_of_closed (hA k).1) hz)
      (differentiableAt_of_isOpen hO (hA0 k) hz), add_apply,
      ← sderiv_eq (hA k).1 k z hz, hsnd _ (hX₀.smooth_a k)]
    rfl
  have hdA0 : ∀ k : Fin 2, fderiv ℝ (fun y : HPlane => X₀.a k y.2) z (ex k) =
      fderiv ℝ (X₀.a k) z.2 (e k) := fun k => hsnd _ (hX₀.smooth_a k) _ _
  have hdiv0 : (fderiv ℝ (X₀.a 0) z.2 (e 0) : ℂ) + fderiv ℝ (X₀.a 1) z.2 (e 1) = 0 := by
    have h1 := hdiv z.2
    rw [Fin.sum_univ_two] at h1
    exact_mod_cast h1
  have hsdiv : sdiv A z = δ z := by
    have h1 : ∀ k : Fin 2, fderiv ℝ (fun y => A k (z.1, y)) z.2 (e k) =
        sderiv k (w k) z + fderiv ℝ (X₀.a k) z.2 (e k) := by
      intro k
      have h2 : (fun y => A k (z.1, y)) = fun y => w k (z.1, y) + X₀.a k y := by
        funext y
        simp [hwdef]
      rw [h2, fderiv_fun_add ((contDiff_slice_closed (hA k).1 hzc.1).differentiable (by simp) _)
        ((hX₀.smooth_a k).differentiable (by simp) _), add_apply]
      rfl
    have h3 := hdiv z.2
    rw [Fin.sum_univ_two] at h3
    simp only [sdiv, Fin.sum_univ_two, h1, hδdef]
    linarith
  -- `𝐃^j 𝐃_j φ̊` for the background potential
  have hUc : U 0 z + U 1 z = covLap (spConn fun k z => X₀.a k z.2) ex (fun z => X₀.φ z.2) z := by
    rw [← hUe 0 z hz, ← hUe 1 z hz, covLap, Fin.sum_univ_two]
    rfl
  have hDc : ∀ j, D j z = fderiv ℝ (fun y : HPlane => X₀.φ y.2) z (ex j) -
      Complex.I * (X₀.a j z.2 : ℂ) * X₀.φ z.2 := fun j => by
    rw [hsnd _ hX₀.smooth_φ]
    rfl
  have hw : ∀ k, (w k z : ℂ) = (A k z : ℂ) - (X₀.a k z.2 : ℂ) := fun k => by
    simp [hwdef]
  unfold schrOp
  rw [covLap_spConn_eq hO hA' hsum hz, ht, hlap, heq z hz, hsdiv]
  simp only [hfdef, hcdef]
  rw [hUc, covLap_spConn_eq hO hA0 hφ' hz]
  simp only [Fin.sum_univ_two, hx, hDc, hw, hdA, hdA0]
  have hδz : (δ z : ℂ) = ((sderiv 0 (w 0) z : ℝ) : ℂ) + ((sderiv 1 (w 1) z : ℝ) : ℂ) := by
    simp [hδdef]
  have hdiv1 : (fderiv ℝ (X₀.a 1) z.2 (e 1) : ℂ) = -(fderiv ℝ (X₀.a 0) z.2 (e 0) : ℂ) := by
    linear_combination hdiv0
  simp only [Complex.ofReal_add, hδz, hdiv1]
  push_cast
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

end Magnetic
