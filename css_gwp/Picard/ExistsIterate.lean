module

public import css_gwp.Picard.ExistsIterate.Solve

/-!
# Existence of the iterates (Proposition C.6)

For smooth data the linear system (C.5) which defines the iteration map has a solution on every time
interval. The curl free part solves a heat equation, the divergence free part is
`Å + ℙ^df (A^in - Å)` plus the time integral of `ℙ^df (φ · 𝐃φ)`, and the scalar field solves a
magnetic Schrödinger equation.

The supporting files are `css_gwp.Picard.ExistsIterate.Basic` (calculus),
`css_gwp.Picard.ExistsIterate.Potential` (the divergence free part) and
`css_gwp.Picard.ExistsIterate.Solve` (the two linear equations).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Proposition C.6, existence: the iteration map is defined for smooth data, on every interval. -/
theorem exists_iterate {lam T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} (hI : IsAffineDatum X₀ aI φI) {a : Pot}
    {φ : HPlane → ℂ} (h : IsAffinePath T X₀ a φ) (hp : IsPrev T aI φI a φ) :
    ∃ (adf acf : Pot) (ψ : HPlane → ℂ), IterationStep lam T X₀ aI φI a φ adf acf ψ := by
  have hO := isOpen_slab_path T
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨-, -, -, hdiv, -⟩ := hX₀.bounded
  have hφ0 : ∀ x, φ (0, x) = φI x := by
    rcases hp with ⟨-, h0⟩ | ⟨-, h0⟩
    · exact h0
    · exact fun x => h0 (0, x)
  obtain ⟨-, -, hρ, -, -, -, hK, -⟩ := h.fields hT hX₀
  choose K hKp hKe using hK
  obtain ⟨KD, KC, -, hKC, hKH, -⟩ := HinfPath.helmholtz hT hKp
  -- the decomposition of the data
  have hv : ∀ k, HinfPath T fun z : HPlane => aI k z.2 - X₀.a k z.2 := fun k =>
    hinfPath_space (hI.a k)
  obtain ⟨VB, VC, hVB, hVC, -, hVe⟩ :=
    HinfPath.helmholtz hT (w := fun k z => aI k z.2 - X₀.a k z.2) hv
  set Vd : Fin 2 → Plane → ℝ := fun k x => VB k (0, x) with hVddef
  set Vc : Fin 2 → Plane → ℝ := fun k x => VC k (0, x) with hVcdef
  have hVd : ∀ k, Hinf (Vd k) := fun k => (hVB k).slice hT 0 h0T
  have hVc : ∀ k, Hinf (Vc k) := fun k => (hVC k).slice hT 0 h0T
  have hVsum : ∀ k x, aI k x = X₀.a k x + Vd k x + Vc k x := by
    intro k x
    have h1 : aI k x - X₀.a k x = Vd k x + Vc k x := (hVe (0, x) ⟨h0T, mem_univ _⟩).1 k
    linarith
  have hVddiv : ∀ x, fderiv ℝ (Vd 0) x (e 0) + fderiv ℝ (Vd 1) x (e 1) = 0 := fun x =>
    (hVe (0, x) ⟨h0T, mem_univ _⟩).2.1
  have hVccurl : ∀ x, fderiv ℝ (Vc 1) x (e 0) - fderiv ℝ (Vc 0) x (e 1) = 0 := fun x =>
    (hVe (0, x) ⟨h0T, mem_univ _⟩).2.2
  -- the Gauss tension field of the data
  set G : HPlane → ℝ := fun z => gaussI aI φI z.2 with hGdef
  have hG : HinfPath T G := hinfPath_gaussI hT hX₀ hI
  have hGs : ContDiff ℝ ∞ (gaussI aI φI) := (hG.slice hT 0 h0T).1
  -- the curl free part
  have hsrc : ∀ j, HinfPath T fun z => KC j z + sderiv j G z := fun j =>
    (hKC j).add (HinfPath.sderiv hT hG j)
  have hW := fun j => exists_heat_solution hT (hsrc j) (hVc j)
  choose acf hacf hacf0 hacfe using hW
  -- the divergence free part
  obtain ⟨Im, hIm, hIm0, hImdiv, hImcurl⟩ := exists_potential_increment hT hX₀ hI h hp hφ0
  set B : Fin 2 → Plane → ℝ := fun k x => X₀.a k x + Vd k x with hBdef
  have hBs : ∀ k, ContDiff ℝ ∞ (B k) := fun k => (hX₀.smooth_a k).add (hVd k).1
  set adf : Pot := fun k z => B k z.2 + Im k z with hadfdef
  have hadf : ∀ k, ContDiffOn ℝ ∞ (adf k) (Icc 0 T ×ˢ univ) := fun k =>
    ((hBs k).comp contDiff_snd).contDiffOn.add (hIm k).1
  have hhat : ∀ k, HinfPath T fun z => hat adf acf k z - X₀.a k z.2 := by
    intro k
    refine (((hinfPath_space (hVd k)).add (hIm k)).add (hacf k)).congr fun z _ => ?_
    simp only [hat, hadfdef, hBdef]
    ring
  -- the scalar field
  obtain ⟨u, hu, hu0, hueq⟩ := exists_schrodinger_solution hT hX₀ hI hhat hρ lam
  set ψ : HPlane → ℂ := fun z => X₀.φ z.2 + u z with hψdef
  have hpath : IsAffinePath T X₀ (hat adf acf) ψ :=
    ⟨hhat, hu.congr fun z _ => by simp [hψdef]⟩
  -- divergence and curl of the divergence free part
  have hsd : ∀ (j k : Fin 2), ∀ z ∈ slab T, fderiv ℝ (adf k) z (ex j) =
      fderiv ℝ (B k) z.2 (e j) + sderiv j (Im k) z := by
    intro j k z hz
    have hzc := slab_subset_closed T hz
    rw [← sderiv_eq (hadf k) j z hz]
    unfold sderiv
    rw [show (fun y => adf k (z.1, y)) = fun y => B k y + Im k (z.1, y) from rfl,
      fderiv_fun_add ((hBs k).differentiable (by simp) _)
        ((contDiff_slice_closed (hIm k).1 hzc.1).differentiable (by simp) _), add_apply]
  have hBdiv : ∀ x, fderiv ℝ (B 0) x (e 0) + fderiv ℝ (B 1) x (e 1) = 0 := by
    intro x
    have h1 : ∀ k : Fin 2, fderiv ℝ (B k) x (e k) =
        fderiv ℝ (X₀.a k) x (e k) + fderiv ℝ (Vd k) x (e k) := fun k => by
      rw [hBdef, fderiv_fun_add ((hX₀.smooth_a k).differentiable (by simp) x)
        ((hVd k).1.differentiable (by simp) x), add_apply]
    have h2 := hdiv x
    rw [Fin.sum_univ_two] at h2
    rw [h1, h1]
    linarith [hVddiv x]
  have hBcurl : ∀ x, fderiv ℝ (B 1) x (e 0) - fderiv ℝ (B 0) x (e 1) =
      (1 - ‖φI x‖ ^ 2) / 2 - gaussI aI φI x := by
    intro x
    have h1 : ∀ k j : Fin 2, fderiv ℝ (aI k) x (e j) =
        fderiv ℝ (B k) x (e j) + fderiv ℝ (Vc k) x (e j) := fun k j => by
      have h2 : aI k = fun y => B k y + Vc k y := funext fun y => by rw [hVsum k y]
      rw [h2, fderiv_fun_add ((hBs k).differentiable (by simp) x)
        ((hVc k).1.differentiable (by simp) x), add_apply]
    simp only [gaussI, gaussTension, curv_conn_eq aI, h1]
    linarith [hVccurl x]
  have hadfdiv : ∀ z ∈ slab T,
      fderiv ℝ (adf 0) z (ex 0) + fderiv ℝ (adf 1) z (ex 1) = 0 := by
    intro z hz
    rw [hsd 0 0 z hz, hsd 1 1 z hz]
    linarith [hBdiv z.2, hImdiv z hz]
  have hadfcurl : ∀ z ∈ slab T, fderiv ℝ (adf 1) z (ex 0) - fderiv ℝ (adf 0) z (ex 1) =
      chargeField φ z - G z := by
    intro z hz
    rw [hsd 0 1 z hz, hsd 1 0 z hz]
    simp only [hGdef]
    linarith [hBcurl z.2, hImcurl z hz]
  refine ⟨adf, acf, ψ, hX₀, hI, h, hp, ?_, hpath, hacf⟩
  refine
    { schrodinger := fun z hz => ?_
      heat := fun t ht => ?_
      elliptic := fun z hz j => ?_
      div_free := fun z hz => ?_
      normal := fun t ht j => ?_
      init_a := ?_
      init_ψ := fun x => ?_ }
  · have hV : higgsV lam φ = fun w => lam * chargeField φ w := by
      funext w
      simp only [higgsV, chargeField]
      ring
    rw [hV]
    exact hueq z hz
  · have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    refine ⟨Pot.at KD t, Pot.at KC t, ?_, fun j => Eventually.of_forall fun x => ?_⟩
    · have e : (fun j x => fluxK a φ j (t, x)) = Pot.at K t := by
        funext j x
        exact hKe j (t, x) ⟨ht, mem_univ _⟩
      rw [e]
      exact hKH t htI
    · have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ _⟩
      change fderiv ℝ (acf j) (t, x) es - lap ex (acf j) (t, x) =
        KC j (t, x) + fderiv ℝ (gaussI aI φI) x (e j)
      exact hacfe j (t, x) hz
  · have hdivz : (fun y => fderiv ℝ (adf 0) y (ex 0) + fderiv ℝ (adf 1) y (ex 1)) =ᶠ[𝓝 z]
        fun _ => (0 : ℝ) := by
      filter_upwards [hO.mem_nhds hz] with y hy using hadfdiv y hy
    have hcz : (fun y => fderiv ℝ (adf 1) y (ex 0) - fderiv ℝ (adf 0) y (ex 1)) =ᶠ[𝓝 z]
        fun w => (1 - ‖φ w‖ ^ 2) / 2 - gaussI aI φI w.2 := by
      filter_upwards [hO.mem_nhds hz] with y hy using hadfcurl y hy
    rw [lap_eq_grad_div_add_rot_curl hO (fun k => contDiffOn_slab_of_closed (hadf k)) hz j,
      hdivz.fderiv_eq, hcz.fderiv_eq]
    simp
  · have h1 := hadfdiv z hz
    have h2 : ∀ k : Fin 2, fderiv ℝ (fun y => adf k (z.1, y)) z.2 (e k) =
        fderiv ℝ (adf k) z (ex k) := fun k => sderiv_eq (hadf k) k z hz
    simp only [sdiv, Fin.sum_univ_two, h2]
    exact h1
  · have h1 : (fun x : Plane => adf j (t, x) - adf j (0, x)) = fun x => Im j (t, x) := by
      funext x
      simp [hadfdef, hIm0]
    rw [h1]
    simpa using ((hIm j).slice hT t ht).2 []
  · have e1 : Pot.at adf 0 = B := by
      funext k x
      simp [Pot.at, hadfdef, hIm0]
    have e2 : Pot.at acf 0 = Vc := by
      funext k x
      exact hacf0 k x
    rw [e1, e2]
    refine
      { memLp_df := fun j => (X₀.memLp_a j).add (hVd j).memLp_four
        memLp_cf := fun j => (hVc j).memLp_four
        add := fun j => Eventually.of_forall fun x => hVsum j x
        div_free := fun ψ hψ hc => ?_
        curl_free := fun ψ hψ hc => ?_ }
    · simpa only [one_mul] using weak_of_classical (s := 1) (hBs 0) (hBs 1)
        (fun x => by simpa only [one_mul] using hBdiv x) hψ hc
    · simpa only [neg_one_mul, ← sub_eq_add_neg] using
        weak_of_classical (s := -1) (hVc 1).1 (hVc 0).1
          (fun x => by simpa only [neg_one_mul, ← sub_eq_add_neg] using hVccurl x) hψ hc
  · simp only [hψdef]
    rw [hu0]
    ring

end Magnetic
