module

public import css_gwp.Caloric.DyadicSmoothing.Tools
public import css_gwp.Magnetic.HeatPropagator
public import css_gwp.Magnetic.MagneticFieldSmoothing
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Caloric.HigherEnergy.Basic
public import css_gwp.Caloric.GaussTension.Source
public import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify
import css_gwp.Magnetic.Covariant.IterD

/-!
# The magnetic field envelope bound

`F₁₂(s) = e^{(s/2)Δ}(½(1 - |φ|²) - e^{(s/2)Δ}Ḡ - w)(s/2)` with `w` the Duhamel integral of
`|𝐃φ|²`; two derivatives fall on the three terms and the others on the heat kernel.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

open Heat HigherEnergyAux SobolevScalar

/-- The derivatives of the magnetic field at one heat-time, as derivatives on the plane. -/
theorem parNorm_magField_eq_sum {T r : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hr : r ∈ Ioo 0 T) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    parNorm 0 α n p (fun z => (magField A z : ℂ)) r = ENNReal.ofReal (r ^ (α + (n : ℝ) / 2)) *
      ∑ J : Fin n → Fin 2,
        eLpNorm (iterD e (List.ofFn J) (fun x : Plane => (magField A (r, x) : ℂ))) p volume := by
  have hF : ContDiffOn ℝ ∞ (fun z => (magField A z : ℂ)) (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField (isOpen_slab T) hA)
  rw [parNorm]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  funext x
  rw [iterCovD_zero]
  exact iterD_slice hF hr _ x

/-- Two derivatives commute with the heat propagator. -/
private lemma iterD_two_heat {f f₁ f₂ : Plane → ℂ} {a b : Fin 2} (hf : ContDiff ℝ ∞ f)
    (h1 : ∀ x, fderiv ℝ f x (e b) = f₁ x) (hf₁ : ContDiff ℝ ∞ f₁)
    (h2 : ∀ x, fderiv ℝ f₁ x (e a) = f₂ x) (hm : MemLp f 2 volume) (hm₁ : MemLp f₁ 2 volume)
    (hm₂ : MemLp f₂ 2 volume) {t : ℝ} (ht : 0 < t) :
    iterD e [a, b] (heat t f) = heat t f₂ := by
  have ha := heatAdm_of_memLp one_le_two hm
  have ha₁ := heatAdm_of_memLp one_le_two hm₁
  have ha₂ := heatAdm_of_memLp one_le_two hm₂
  have e1 : (fun x => fderiv ℝ (heat t f) x (e b)) = heat t f₁ :=
    funext fun x => fderiv_heat_of_hasWeakPartial ha ha₁ (hasWeakPartial_of_contDiff hf h1) ht x
  funext x
  simp only [iterD_cons, iterD_nil]
  rw [e1]
  exact fderiv_heat_of_hasWeakPartial ha₁ ha₂ (hasWeakPartial_of_contDiff hf₁ h2) ht x

/-! ### The steps -/

/-- `‖∇∇ (conj φ φ)‖₂` and `‖∇ (conj φ φ)‖₂` at one time, from `‖φ‖_∞ ≤ mt`, the `L²` bounds
`a`, `b` of `𝐃φ`, `𝐃𝐃φ` and the bound `M^{1/2}` of `‖𝐃φ‖₄`. -/
private theorem eLpNorm_iterD_modSq_le {S t : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (hf : IsCaloricFlow S X A φ) (htS : t ∈ Ioo 0 S) {mt a b M : ℝ≥0∞}
    (hmt : eLpNorm (fun x : Plane => φ (t, x)) ⊤ volume = mt) (hmtt : mt ≠ ⊤) (hat : a ≠ ⊤)
    (hDj : ∀ j : Fin 2, eLpNorm (fun x : Plane => iterCovD A ex [j] φ (t, x)) 2 volume ≤ a)
    (hDD : ∀ i j : Fin 2, eLpNorm (fun x : Plane => iterCovD A ex [i, j] φ (t, x)) 2 volume ≤ b)
    (h4 : ∀ j : Fin 2,
      eLpNorm (fun x : Plane => iterCovD A ex [j] φ (t, x)) 4 volume ≤ M ^ (1 / 2 : ℝ)) :
    (∀ j : Fin 2,
        eLpNorm (iterD e [j] (fun x : Plane => conj (φ (t, x)) * φ (t, x))) 2 volume < ⊤) ∧
      ∀ i j : Fin 2,
        eLpNorm (iterD e [i, j] (fun x : Plane => conj (φ (t, x)) * φ (t, x))) 2 volume ≤
          2 * (mt * b + M) := by
  set V : HPlane → ℂ := fun z => conj (φ z) * φ z with hVdef
  have hVs : ContDiffOn ℝ ∞ V (slab S) :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hf.smooth).mul hf.smooth
  set Vt : Plane → ℂ := fun x => V (t, x) with hVt
  change (∀ j : Fin 2, eLpNorm (iterD e [j] Vt) 2 volume < ⊤) ∧
    ∀ i j : Fin 2, eLpNorm (iterD e [i, j] Vt) 2 volume ≤ 2 * (mt * b + M)
  set W : List (Fin 2) → Plane → ℂ := fun L x => iterCovD A ex L φ (t, x) with hWdef
  have hWc : ∀ L, Continuous (W L) := fun L =>
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab S) hf.ym.smooth hf.smooth ex L).continuousOn htS
  have hVd : ∀ J x, iterD e J Vt x =
      ((wordSplits J).map fun ab => conj (W ab.1 x) * W ab.2 x).sum := by
    intro J x
    rw [← iterD_slice hVs htS]
    exact iterD_conj_mul hf.ym.smooth hf.smooth hf.smooth J (mem_slab.2 htS)
  have hW0 : W [] = fun x => φ (t, x) := rfl
  -- `L²` bounds for the pieces of the covariant jet
  have hcm : ∀ L L' : List (Fin 2), Continuous fun x => conj (W L x) * W L' x := fun L L' =>
    (Complex.continuous_conj.comp (hWc L)).mul (hWc L')
  have hφs : ContDiff ℝ ∞ (fun x => φ (t, x)) := contDiff_slice hf.smooth htS
  have hφinf : ∀ᵐ x : Plane, ‖φ (t, x)‖ₑ ≤ mt := by
    rw [← hmt, eLpNorm_exponent_top hφs.continuous.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup _ _
  have hφW : ∀ L, eLpNorm (fun x => conj (W [] x) * W L x) 2 volume ≤
      mt * eLpNorm (W L) 2 volume := by
    intro L
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (hcm [] L).aestronglyMeasurable ?_
    filter_upwards [hφinf] with x hx
    rw [eNorm_mul, RCLike.eNorm_conj]
    exact mul_le_mul_left hx _
  have hWφ : ∀ L, eLpNorm (fun x => conj (W L x) * W [] x) 2 volume ≤
      mt * eLpNorm (W L) 2 volume := by
    intro L
    refine le_of_eq_of_le ?_ (hφW L)
    refine eLpNorm_congr_norm_ae
      ((Complex.continuous_conj.comp (hWc L)).mul (hWc [])).aestronglyMeasurable
      ((Complex.continuous_conj.comp (hWc [])).mul (hWc L)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, RCLike.norm_conj, mul_comm]
  have hWW : ∀ i j : Fin 2, eLpNorm (fun x => conj (W [i] x) * W [j] x) 2 volume ≤ M := by
    intro i j
    have h1 : eLpNorm (fun x => conj (W [i] x) * W [j] x) 2 volume =
        eLpNorm (fun x => W [i] x * W [j] x) 2 volume := by
      refine eLpNorm_congr_norm_ae
        ((Complex.continuous_conj.comp (hWc _)).mul (hWc _)).aestronglyMeasurable
        ((hWc _).mul (hWc _)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp only [norm_mul, RCLike.norm_conj]
    rw [h1]
    refine (eLpNorm_mul_le_four (hWc _) (hWc _)).trans
      ((mul_le_mul' (h4 i) (h4 j)).trans_eq ?_)
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  refine ⟨fun j => ?_, fun i j => ?_⟩
  · have e1 : iterD e [j] Vt = (fun x => conj (W [] x) * W [j] x) +
        fun x => conj (W [j] x) * W [] x := by
      funext x
      rw [hVd]
      simp [wordSplits, add_comm]
    rw [e1]
    have hb : eLpNorm (W [j]) 2 volume < ⊤ := (hDj j).trans_lt hat.lt_top
    exact (eLpNorm_add_le one_le_two).trans_lt (ENNReal.add_lt_top.2
      ⟨(hφW [j]).trans_lt (ENNReal.mul_lt_top hmtt.lt_top hb),
        (hWφ [j]).trans_lt (ENNReal.mul_lt_top hmtt.lt_top hb)⟩)
  · have e1 : iterD e [i, j] Vt = ((fun x => conj (W [] x) * W [i, j] x) +
        fun x => conj (W [i, j] x) * W [] x) + ((fun x => conj (W [i] x) * W [j] x) +
        fun x => conj (W [j] x) * W [i] x) := by
      funext x
      rw [hVd]
      simp [wordSplits]
      ring
    have hab : eLpNorm (W [i, j]) 2 volume ≤ b := hDD i j
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add (eLpNorm_add_le one_le_two)
      (eLpNorm_add_le one_le_two)).trans ?_)
    refine (add_le_add (add_le_add ((hφW _).trans (mul_le_mul_right hab _))
      ((hWφ _).trans (mul_le_mul_right hab _))) (add_le_add (hWW i j) (hWW j i))).trans_eq ?_
    ring

/-- `‖-f/2‖₂ = ‖f‖₂ / 2`. -/
private theorem eLpNorm_neg_div_two (f : Plane → ℂ) :
    eLpNorm (fun y => -(f y) / 2) 2 volume = 2⁻¹ * eLpNorm f 2 volume := by
  have e1 : (fun y => -(f y) / 2) = (-(1 / 2) : ℂ) • f := by
    funext y; simp [div_eq_inv_mul]
  rw [e1, eLpNorm_const_smul]
  congr 1
  rw [eNorm_neg, one_div, eNorm_inv two_ne_zero, ← ofReal_norm, RCLike.norm_ofNat,
    ENNReal.ofReal_ofNat]

/-- Two derivatives of the heat flow of the charge density `(1 - V)/2` fall on `V`. -/
private theorem iterD_two_heat_charge {P Vt : Plane → ℂ} (hVts : ContDiff ℝ ∞ Vt)
    (hPV : P = fun x => (1 - Vt x) / 2) (hPm : MemLp P 2 volume)
    (hV1 : ∀ j : Fin 2, eLpNorm (iterD e [j] Vt) 2 volume < ⊤)
    (hV2 : ∀ i j : Fin 2, eLpNorm (iterD e [i, j] Vt) 2 volume < ⊤) (a b : Fin 2) {t : ℝ}
    (ht : 0 < t) :
    MemLp (fun y => -(iterD e [a, b] Vt y) / 2) 2 volume ∧
      iterD e [a, b] (heat t P) = heat t (fun y => -(iterD e [a, b] Vt y) / 2) := by
  have hPs : ContDiff ℝ ∞ P := by
    rw [hPV]
    exact (contDiff_const.sub hVts).div_const 2
  have hVis : ∀ J, ContDiff ℝ ∞ (iterD e J Vt) := fun J =>
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hVts.contDiffOn e J)
  have hD1 : ∀ x, fderiv ℝ P x (e b) = -(iterD e [b] Vt x) / 2 := by
    intro x
    have h1 : DifferentiableAt ℝ Vt x := (hVts.differentiable (by simp)) x
    have e1 : P = fun x => (1 - Vt x) * (1 / 2) := by
      rw [hPV]; funext y; ring
    rw [e1, fderiv_mul_const (h1.const_sub 1), fderiv_const_sub]
    simp only [iterD_cons, iterD_nil, smul_apply,
      neg_apply, smul_eq_mul]
    ring
  have hD2 : ∀ x, fderiv ℝ (fun y => -(iterD e [b] Vt y) / 2) x (e a) =
      -(iterD e [a, b] Vt x) / 2 := by
    intro x
    have h1 : DifferentiableAt ℝ (iterD e [b] Vt) x := ((hVis [b]).differentiable (by simp)) x
    have e1 : (fun y => -(iterD e [b] Vt y) / 2) = fun y => iterD e [b] Vt y * (-(1 / 2)) := by
      funext y; ring
    rw [e1, fderiv_mul_const h1]
    change -(1 / 2) * iterD e [a, b] Vt x = -(iterD e [a, b] Vt x) / 2
    ring
  have hm : ∀ f : Plane → ℂ, Continuous f → eLpNorm f 2 volume < ⊤ →
      MemLp (fun y => -(f y) / 2) 2 volume := by
    intro f hfc hf2
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [eLpNorm_neg_div_two]
    exact ENNReal.mul_lt_top (by simp) hf2
  have hP2m := hm _ (hVis [a, b]).continuous (hV2 a b)
  exact ⟨hP2m, iterD_two_heat hPs hD1 ((hVis [b]).neg.div_const 2) hD2 hPm
    (hm _ (hVis [b]).continuous (hV1 b)) hP2m ht⟩

/-- All derivatives of the heat flow of an `L²` function are in `L²`. -/
private theorem memLp_iterD_heat {f : Plane → ℂ} (hfm : MemLp f 2 volume) {t : ℝ} (ht0 : 0 < t)
    (L : List (Fin 2)) : MemLp (iterD e L (heat t f)) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  obtain ⟨Ck, hCk⟩ := heat_smoothing L.length
  have h1 := hCk 2 2 f t one_le_two le_rfl hfm ht0
  have h2 : eLpNorm (iterD e L (heat t f)) 2 volume ≤ gradNorm L.length 2 (heat t f) :=
    HigherEnergyAux.le_sum_word (fun M => eLpNorm (iterD e M (heat t f)) 2 volume) rfl
  have h3 := le_ofReal_rpow_mul ht0 h1
  exact h2.trans_lt (h3.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hfm.eLpNorm_lt_top)))

/-- `‖∇∇ e^{tΔ}Ḡ‖₂` is bounded by the first gradient norm of the real heat flow. -/
private theorem eLpNorm_iterD_two_heat_ofReal_le {G : Plane → ℝ} (hG : MemLp G 2 volume) {t : ℝ}
    (ht : 0 < t) {b : ℝ≥0∞} (h : gradNorm 2 2 (heat t G) ≤ b) (i j : Fin 2) :
    eLpNorm (iterD e [i, j] (heat t fun x => (G x : ℂ))) 2 volume ≤ b := by
  have h1 : ContDiff ℝ ∞ (heat t G) := contDiff_heat (heatAdm_of_memLp one_le_two hG) ht
  have hHr : (heat t fun x => (G x : ℂ)) = fun x => ((heat t G x : ℝ) : ℂ) := by
    funext x
    exact heat_clm (heatAdm_of_memLp one_le_two hG) Complex.ofRealCLM ht x
  have e1 : iterD e [i, j] (heat t fun x => (G x : ℂ)) =
      fun x => ((iterD e [i, j] (heat t G) x : ℝ) : ℂ) := by
    funext x
    rw [hHr]
    exact iterD_ofReal isOpen_univ h1.contDiffOn e [i, j] (mem_univ x)
  rw [e1, eLpNorm_two_ofReal]
  exact (HigherEnergyAux.le_sum_word (fun M => eLpNorm (iterD e M (heat t G)) 2 volume)
    (m := 2) (L := [i, j]) rfl).trans h

/-- The representation of the field at time `2t`:
`F₁₂(2t) = e^{tΔ}((1 - |φ|²)/2 - e^{tΔ}Ḡ - w)(t)`. -/
private theorem magField_eq_heat_pieces {S t s : ℝ} {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (hS : 0 < S) (hf : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (htS : t ∈ Ioo 0 S)
    (hsS : s ∈ Ioo 0 S) (hts : t + t = s) :
    (fun x : Plane => (magField A (s, x) : ℂ)) = heat t (fun y =>
      (chargeField φ (t, y) : ℂ) - heat t (fun x => (X.G x : ℂ)) y -
        duhamel (gaussSource A φ) (t, y)) := by
  set P : Plane → ℂ := fun x => (chargeField φ (t, x) : ℂ) with hPdef
  set H : Plane → ℂ := heat t (fun x => (X.G x : ℂ)) with hHdef
  set w : Plane → ℂ := fun x => duhamel (gaussSource A φ) (t, x) with hwdef
  have ht0 : 0 < t := htS.1
  set g : Plane → ℂ := fun y => P y - H y - w y with hgdef
  change _ = heat t g
  have hF₀ : MemLp X.F 2 volume := X.memLp_F
  have hmag : ∀ r ∈ Ioo 0 S, ∀ x, (magField A (r, x) : ℂ) =
      heat r (fun y => (X.F y : ℂ)) x := by
    intro r hr x
    rw [magField_eq_heat hf.ym hf.mag hF₀ hr x]
    exact (heat_clm (heatAdm_of_memLp one_le_two hF₀) Complex.ofRealCLM hr.1 x).symm
  have hgF : g = heat t (fun y => (X.F y : ℂ)) := by
    funext y
    rw [← hmag t htS y]
    have h1 := gaussField_eq_duhamel hS hf hF (z := (t, y)) (mem_slab.2 htS)
    have h2 : (gaussField A φ (t, y) : ℂ) = P y - (magField A (t, y) : ℂ) := by
      simp only [hPdef, gaussField, gaussTension, chargeField]
      push_cast
      ring
    have h3 : (gaussField A φ (t, y) : ℂ) = H y + w y := h1
    rw [hgdef]
    change P y - H y - w y = _
    linear_combination h3 - h2
  have hFc : MemLp (fun y => (X.F y : ℂ)) 2 volume := hF₀.ofReal (K := ℂ)
  rw [hgF, heat_heat (heatAdm_of_memLp one_le_two hFc) ht0 ht0]
  funext x
  rw [hts]
  exact hmag s hsS x

/-- If `∂_a∂_b g = u_{ab} - ∂_a∂_b v` then
`‖∇^{n+2} g‖₂ ≤ Σ_{a,b} ‖∇^n u_{ab}‖₂ + ‖∇^{n+2} v‖₂`. -/
private theorem sum_eLpNorm_iterD_le_of_two (n : ℕ) {g v : Plane → ℂ}
    {u : Fin 2 → Fin 2 → Plane → ℂ} (hu : ∀ a b, ContDiff ℝ ∞ (u a b)) (hv : ContDiff ℝ ∞ v)
    (h : ∀ a b : Fin 2, iterD e [a, b] g = fun x => u a b x - iterD e [a, b] v x) :
    ∑ L : Fin (n + 2) → Fin 2, eLpNorm (iterD e (List.ofFn L) g) 2 volume ≤
      (∑ b : Fin 2, ∑ a : Fin 2, gradNorm n 2 (u a b)) + gradNorm (n + 2) 2 v := by
  have hJ : ∀ (a b : Fin 2) (J : List (Fin 2)),
      eLpNorm (iterD e (J ++ [a] ++ [b]) g) 2 volume ≤
        eLpNorm (iterD e J (u a b)) 2 volume +
          eLpNorm (iterD e (J ++ [a] ++ [b]) v) 2 volume := by
    intro a b J
    have hsv : ContDiff ℝ ∞ (iterD e [a, b] v) :=
      contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hv.contDiffOn e [a, b])
    have e1 : ∀ f : Plane → ℂ, iterD e (J ++ [a] ++ [b]) f = iterD e J (iterD e [a, b] f) := by
      intro f
      rw [List.append_assoc]
      exact Magnetic.iterD_append e J [a, b] f
    rw [e1, e1, h, iterD_fun_sub (hu a b) hsv]
    exact eLpNorm_sub_le one_le_two
  have hsplit : ∀ F : List (Fin 2) → ℝ≥0∞, ∑ L : Fin (n + 2) → Fin 2, F (List.ofFn L) =
      ∑ b : Fin 2, ∑ a : Fin 2, ∑ K : Fin n → Fin 2, F (List.ofFn K ++ [a] ++ [b]) := by
    intro F
    rw [sum_words_snoc (n + 1) F]
    exact Finset.sum_congr rfl fun b _ => sum_words_snoc n fun K => F (K ++ [b])
  rw [gradNorm, hsplit (fun L => eLpNorm (iterD e L g) 2 volume),
    hsplit (fun L => eLpNorm (iterD e L v) 2 volume)]
  simp only [gradNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum fun K _ => hJ a b _

/-- The final arithmetic: the sum of the two contributions, using `mt ≤ m + cb D`. -/
private theorem four_mul_add_le_of_le_add {mt m D cn cm cg ci cb : ℝ≥0∞}
    (hmt : mt ≤ m + cb * D) :
    4 * cn * (mt + ci * D + 1) + cm * (cg * D) ≤
      (4 * cn * (1 + ci + cb) + cm * cg) * (1 + m + D) := by
  rw [← mul_assoc cm]
  have h1 : mt + ci * D + 1 ≤ (1 + ci + cb) * (1 + m + D) := by
    have hD1 : D ≤ 1 + m + D := le_add_self
    have hm1 : 1 + m ≤ 1 + m + D := le_self_add
    calc mt + ci * D + 1 ≤ m + cb * D + ci * D + 1 := by gcongr
      _ = (1 + m) + ci * D + cb * D := by ring
      _ ≤ (1 + m + D) + ci * (1 + m + D) + cb * (1 + m + D) := by gcongr
      _ = _ := by ring
  have h2 : D ≤ 1 + m + D := le_add_self
  calc 4 * cn * (mt + ci * D + 1) + cm * cg * D
      ≤ 4 * cn * ((1 + ci + cb) * (1 + m + D)) + cm * cg * (1 + m + D) := by gcongr
    _ = _ := by ring

/-- The second derivatives of the charge density `(1 - |φ|²)/2` at one time, from the `L^∞`
norm of `φ`, the data `D = ‖𝐃φ̄‖₂` and the covariant jet `‖𝐃𝐃φ‖₂ ≤ b`. -/
private theorem exists_iterD_charge_le : ∃ K : ℝ≥0, ∀ (S t : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (mt b : ℝ≥0∞), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → t ∈ Ioo 0 S →
    eLpNorm (fun x : Plane => φ (t, x)) ⊤ volume = mt → mt ≠ ⊤ → b ≠ ⊤ → wn A φ 2 t ≤ b →
    (∀ j : Fin 2,
        eLpNorm (iterD e [j] (fun x : Plane => conj (φ (t, x)) * φ (t, x))) 2 volume < ⊤) ∧
      ∀ i j : Fin 2,
        eLpNorm (fun y : Plane =>
            -(iterD e [i, j] (fun x : Plane => conj (φ (t, x)) * φ (t, x)) y) / 2) 2 volume ≤
          (mt + K * (∑ j, eLpNorm (X.Dφ j) 2 volume)) * b := by
  obtain ⟨CI, hCI⟩ := exists_eLpNorm_four_le
  obtain ⟨CD, hCD⟩ := covD_slice_le 2 le_rfl
  refine ⟨CI * CD, fun S t X A φ mt b hS hf hF htS hmt hmtt hbt hW2 => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hat : (CD : ℝ≥0∞) * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top X.dNorm_ne_top
  have hDj : ∀ j : Fin 2,
      eLpNorm (fun x : Plane => iterCovD A ex [j] φ (t, x)) 2 volume ≤ CD * D := by
    intro j
    have h1 := hCD S X A φ hS hf hF t htS j
    rwa [show (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = 0 by simp, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at h1
  have hDD : ∀ i j : Fin 2,
      eLpNorm (fun x : Plane => iterCovD A ex [i, j] φ (t, x)) 2 volume ≤ b := fun i j =>
    (le_wn (A := A) (φ := φ) (m := 2) (s := t) (L := [i, j]) rfl).trans hW2
  have h4 : ∀ j : Fin 2, eLpNorm (fun x : Plane => iterCovD A ex [j] φ (t, x)) 4 volume ≤
      (CI * ((CD * D) * b)) ^ (1 / 2 : ℝ) := fun j =>
    hCI S A _ t _ _ hf.ym.smooth (contDiffOn_covD_flow hf j) htS hat hbt (hDj j)
      fun k => hDD k j
  obtain ⟨hV1, hV2⟩ := eLpNorm_iterD_modSq_le hf htS hmt hmtt hat hDj hDD h4
  refine ⟨hV1, fun i j => ?_⟩
  rw [eLpNorm_neg_div_two]
  refine (mul_le_mul_right (hV2 i j) _).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  push_cast
  ring

/-- The charge density `(1 - |φ|²)/2` is in `L²` at every time. -/
private theorem memLp_chargeField_slice {lam S t : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) (htS : t ∈ Ioo 0 S) :
    MemLp (fun x : Plane => (chargeField φ (t, x) : ℂ)) 2 volume := by
  obtain ⟨hS, -⟩ := h.basic hlam
  have hf : IsCaloricFlow S X A φ := h.toFlow
  obtain ⟨Cc, hCc⟩ := charge_bound
  have h1 := hCc (1 / 2) lam S X A φ le_rfl hlam hS h.mem hf
  have h2 : eLpNorm (fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2) 2 volume < ⊤ :=
    ((le_supNorm (g := fun r => eLpNorm (fun x : Plane => 1 - ‖φ (r, x)‖ ^ 2) 2 volume)
      htS).trans h1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨X.memLp_charge.eLpNorm_lt_top, X.dNorm_ne_top.lt_top⟩))
  have h3 : MemLp (fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h2
  have h5 := (h3.const_mul (1 / 2)).ofReal (K := ℂ)
  refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).1 h5
  change (((1 / 2) * (1 - ‖φ (t, x)‖ ^ 2) : ℝ) : ℂ) = (((1 - ‖φ (t, x)‖ ^ 2) / 2 : ℝ) : ℂ)
  congr 1
  ring

/-- The Duhamel term is smooth at every time, being `G(t) - e^{tΔ}Ḡ`. -/
private theorem contDiff_duhamel_slice {S t : ℝ} (hS : 0 < S) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (hf : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (htS : t ∈ Ioo 0 S) :
    ContDiff ℝ ∞ (fun x : Plane => duhamel (gaussSource A φ) (t, x)) := by
  set H : Plane → ℂ := heat t (fun x => (X.G x : ℂ)) with hH
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_heat (heatAdm_of_memLp one_le_two (X.memLp_G_two.ofReal (K := ℂ))) htS.1
  have hGt : ContDiff ℝ ∞ (fun x => (gaussField A φ (t, x) : ℂ)) :=
    contDiff_slice (contDiffOn_gaussC hf) htS
  have e1 : (fun x : Plane => duhamel (gaussSource A φ) (t, x)) =
      fun x => (gaussField A φ (t, x) : ℂ) - H x := by
    funext x
    rw [gaussField_eq_duhamel hS hf hF (z := (t, x)) (mem_slab.2 htS)]
    exact (add_sub_cancel_left _ _).symm
  rw [e1]
  exact hGt.sub hHs

/-- `‖∇^{n+2} e^{tΔ}((1 - V)/2 - e^{tΔ}Ḡ - w)‖₂`: two derivatives fall on `V`, on `e^{tΔ}Ḡ`
and, for `w`, on the outer heat kernel. -/
private theorem exists_sum_iterD_heat_pieces_le (n : ℕ) : ∃ Cn Cm : ℝ≥0, ∀ (t : ℝ)
    (P Vt w : Plane → ℂ) (G : Plane → ℝ) (B β : ℝ≥0∞), 0 < t → ContDiff ℝ ∞ Vt →
    (P = fun x => (1 - Vt x) / 2) → MemLp P 2 volume →
    (∀ j : Fin 2, eLpNorm (iterD e [j] Vt) 2 volume < ⊤) → B ≠ ⊤ →
    (∀ i j : Fin 2, eLpNorm (fun y => -(iterD e [i, j] Vt y) / 2) 2 volume ≤ B) →
    MemLp G 2 volume → gradNorm 2 2 (heat t G) ≤ β → MemLp w 2 volume →
    ∑ L : Fin (n + 2) → Fin 2, eLpNorm (iterD e (List.ofFn L)
        (heat t fun y => P y - heat t (fun x => (G x : ℂ)) y - w y)) 2 volume ≤
      4 * (ENNReal.ofReal (t ^ (-((n : ℝ) / 2))) * (Cn * (B + β))) +
        ENNReal.ofReal (t ^ (-(((n : ℝ) + 2) / 2))) * (Cm * eLpNorm w 2 volume) := by
  obtain ⟨Cn, hCn⟩ := heat_smoothing n
  obtain ⟨Cm, hCm⟩ := heat_smoothing (n + 2)
  refine ⟨Cn, Cm, fun t P Vt w G B β ht0 hVts hPV hPm hV1 hBt hP2le hG hHg hwm => ?_⟩
  set Gc : Plane → ℂ := fun x => (G x : ℂ) with hGc
  set H : Plane → ℂ := heat t Gc with hHdef
  set g : Plane → ℂ := fun y => P y - H y - w y with hgdef
  have hGm : MemLp Gc 2 volume := hG.ofReal
  have hHs : ContDiff ℝ ∞ H := contDiff_heat (heatAdm_of_memLp one_le_two hGm) ht0
  have hV2 : ∀ i j : Fin 2, eLpNorm (iterD e [i, j] Vt) 2 volume < ⊤ := fun i j => by
    have h1 := (hP2le i j).trans_lt hBt.lt_top
    rw [eLpNorm_neg_div_two] at h1
    exact lt_top_iff_ne_top.2 fun h2 => by
      rw [h2, ENNReal.mul_top (by simp)] at h1
      exact lt_irrefl _ h1
  have hP := iterD_two_heat_charge hVts hPV hPm hV1 hV2
  have hHm : ∀ L, MemLp (iterD e L H) 2 volume := memLp_iterD_heat hGm ht0
  have hH2 : ∀ a b' : Fin 2, eLpNorm (iterD e [a, b'] H) 2 volume ≤ β :=
    eLpNorm_iterD_two_heat_ofReal_le hG ht0 hHg
  set Q : Fin 2 → Fin 2 → Plane → ℂ := fun a b x =>
    -(iterD e [a, b] Vt x) / 2 - iterD e [a, b] H x with hQdef
  have hQm : ∀ a b, MemLp (Q a b) 2 volume := fun a b => (hP a b ht0).1.sub (hHm [a, b])
  have hPa := heatAdm_of_memLp one_le_two hPm
  have hH0 : MemLp H 2 volume := hHm []
  have hHa := heatAdm_of_memLp one_le_two hH0
  have hwa := heatAdm_of_memLp one_le_two hwm
  have h2der : ∀ a b : Fin 2, iterD e [a, b] (heat t g) =
      fun x => heat t (Q a b) x - iterD e [a, b] (heat t w) x := by
    intro a b
    have hHab : ContDiff ℝ ∞ (iterD e [b] H) :=
      contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hHs.contDiffOn e [b])
    have eH := iterD_two_heat (a := a) (b := b) (f := H) (f₁ := iterD e [b] H)
      (f₂ := iterD e [a, b] H) hHs (fun _ => rfl) hHab (fun _ => rfl) hH0
      (hHm [b]) (hHm [a, b]) ht0
    have esub : heat t g = fun x => (heat t P x - heat t H x) - heat t w x := by
      funext x
      have h1 : g = (P - H) - w := rfl
      rw [h1, heat_sub (hPa.sub hHa) hwa ht0, heat_sub hPa hHa ht0]
    have s1 := contDiff_heat hPa ht0
    have s2 := contDiff_heat hHa ht0
    have s3 := contDiff_heat hwa ht0
    have eQ : heat t (Q a b) = fun x => heat t (fun y => -(iterD e [a, b] Vt y) / 2) x -
        heat t (iterD e [a, b] H) x := by
      funext x
      exact heat_sub (heatAdm_of_memLp one_le_two (hP a b ht0).1)
        (heatAdm_of_memLp one_le_two (hHm [a, b])) ht0 x
    rw [esub, iterD_fun_sub (s1.sub s2) s3, iterD_fun_sub s1 s2, (hP a b ht0).2, eH, eQ]
  have hsum : ∑ L : Fin (n + 2) → Fin 2, eLpNorm (iterD e (List.ofFn L) (heat t g)) 2 volume ≤
      (∑ b : Fin 2, ∑ a : Fin 2, gradNorm n 2 (heat t (Q a b))) +
        gradNorm (n + 2) 2 (heat t w) :=
    sum_eLpNorm_iterD_le_of_two n
      (fun a b => contDiff_heat (heatAdm_of_memLp one_le_two (hQm a b)) ht0)
      (contDiff_heat hwa ht0) h2der
  have hQn : ∀ a b : Fin 2, gradNorm n 2 (heat t (Q a b)) ≤
      ENNReal.ofReal (t ^ (-((n : ℝ) / 2))) * (Cn * (B + β)) := by
    intro a b
    have h1 := hCn 2 2 (Q a b) t one_le_two le_rfl (hQm a b) ht0
    rw [sub_self, zero_add] at h1
    refine (le_ofReal_rpow_mul ht0 h1).trans (mul_le_mul_right (mul_le_mul_right ?_ _) _)
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hP2le a b) (hH2 a b))
  have hwk : gradNorm (n + 2) 2 (heat t w) ≤
      ENNReal.ofReal (t ^ (-(((n : ℝ) + 2) / 2))) *
        (Cm * eLpNorm w 2 volume) := by
    have h1 := hCm 2 2 w t one_le_two le_rfl hwm ht0
    rw [sub_self, zero_add, Nat.cast_add, Nat.cast_ofNat] at h1
    exact le_ofReal_rpow_mul ht0 h1
  refine hsum.trans (add_le_add ((Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun a _ => hQn a b).trans_eq ?_) hwk)
  simp only [Fin.sum_univ_two]
  ring

/-- The powers of `t`: the two contributions both scale like `t^{-(n+1)/2}`. -/
private theorem rpow_pieces_le {t : ℝ} (ht0 : 0 < t) (n : ℕ) {w cn cm M q ct : ℝ≥0∞}
    (hw : w ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * (q * ct)) :
    4 * (ENNReal.ofReal (t ^ (-((n : ℝ) / 2))) * (cn *
          (M * (ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * ct) +
            ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * ct))) +
        ENNReal.ofReal (t ^ (-(((n : ℝ) + 2) / 2))) * (cm * w) ≤
      ENNReal.ofReal (t ^ (-(((n : ℝ) + 1) / 2))) * ((4 * cn * (M + 1) + cm * q) * ct) := by
  set E : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(((n : ℝ) + 1) / 2))) with hE
  have e1 : E = ENNReal.ofReal (t ^ (-((n : ℝ) / 2))) *
      ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) := by
    rw [hE, ofReal_rpow_mul_rpow ht0]
    congr 2
    ring
  have e2 : E = ENNReal.ofReal (t ^ (-(((n : ℝ) + 2) / 2))) *
      ENNReal.ofReal (t ^ (1 / 2 : ℝ)) := by
    rw [hE, ofReal_rpow_mul_rpow ht0]
    congr 2
    ring
  refine (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right hw _) _)).trans_eq ?_
  calc _ = 4 * cn * (M + 1) * ct * (ENNReal.ofReal (t ^ (-((n : ℝ) / 2))) *
          ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))) +
        cm * q * ct * (ENNReal.ofReal (t ^ (-(((n : ℝ) + 2) / 2))) *
          ENNReal.ofReal (t ^ (1 / 2 : ℝ))) := by ring
    _ = _ := by rw [← e1, ← e2]; ring

/-- `(2t)^{(n+1)/2} t^{-(n+1)/2} = 2^{(n+1)/2}`. -/
private theorem ofReal_rpow_two_mul_cancel {t : ℝ} (ht0 : 0 < t) (n : ℕ) :
    ENNReal.ofReal ((2 * t) ^ (-(1 / 2) + ((n + 2 : ℕ) : ℝ) / 2)) *
        ENNReal.ofReal (t ^ (-(((n : ℝ) + 1) / 2))) =
      ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)).toNNReal := by
  have e1 : (-(1 / 2) + ((n + 2 : ℕ) : ℝ) / 2) = ((n : ℝ) + 1) / 2 := by
    push_cast; ring
  rw [e1, Real.mul_rpow zero_le_two ht0.le, ENNReal.ofReal_mul (by positivity),
    mul_assoc, ofReal_rpow_mul_rpow ht0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one,
    mul_one]
  rfl

/-- **Magnetic field envelope bound** (paper: `eq:F12-env`). -/
theorem magField_envelope (n : ℕ) : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < lam → IsSmoothExt lam S X A φ →
    IsEnvelope S c (rootProfile X A φ) → s ∈ Ioc 0 S →
    parNorm 0 (-(1 / 2)) (n + 2) 2 (fun z => (magField A z : ℂ)) s ≤
      C * (1 + eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume + ∑ j, eLpNorm (X.Dφ j) 2 volume) *
        c s := by
  obtain ⟨CK, hCK⟩ := exists_iterD_charge_le
  obtain ⟨Cg, hCg⟩ := gauss_envelope
  obtain ⟨Cb, hCb⟩ := brezis_gallouet
  obtain ⟨Cn, Cm, hpieces⟩ := exists_sum_iterD_heat_pieces_le n
  set Lg : ℝ≥0 := (Real.log 2 ^ (1 / 2 : ℝ)).toNNReal with hLg
  set K0 : ℝ≥0 := 4 * Cn * (1 + CK + Cb * Lg) + Cm * Cg with hK0
  set P2 : ℝ≥0 := ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)).toNNReal with hP2
  refine ⟨P2 * K0 * 2, fun lam S X A φ c s hlam h hc hs => ?_⟩
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨hS', -, hF, -, -⟩ := h'.basic hlam
  have hf : IsCaloricFlow S' X A φ := h'.toFlow
  have hs0 : 0 < s := hs.1
  have hsS' : s ∈ Ioo 0 S' := ⟨hs0, hs.2.trans_lt hSS'⟩
  set t := s / 2 with htdef
  have ht0 : 0 < t := by positivity
  have hts : t ≤ s := by rw [htdef]; linarith
  have htS : t ∈ Ioc 0 S := ⟨ht0, hts.trans hs.2⟩
  have htS' : t ∈ Ioo 0 S' := ⟨ht0, hts.trans_lt hsS'.2⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDt : D ≠ ⊤ := X.dNorm_ne_top
  set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
  have hct : c t ≠ ⊤ := hc.finite t htS
  -- Step 1: the three pieces of the field at time `t = s / 2`
  set P : Plane → ℂ := fun x => (chargeField φ (t, x) : ℂ) with hPdef
  set w : Plane → ℂ := fun x => duhamel (gaussSource A φ) (t, x) with hwdef
  set Vt : Plane → ℂ := fun x => conj (φ (t, x)) * φ (t, x) with hVt
  have hφs : ContDiff ℝ ∞ (fun x => φ (t, x)) := contDiff_slice hf.smooth htS'
  have hVts : ContDiff ℝ ∞ Vt :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφs).mul hφs
  have hPV : P = fun x => (1 - Vt x) / 2 := by
    funext x
    simp only [hPdef, chargeField, hVt, Complex.conj_mul']
    push_cast
    ring
  have hPm : MemLp P 2 volume := memLp_chargeField_slice hlam h' htS'
  have hws : ContDiff ℝ ∞ w := contDiff_duhamel_slice hS' hf hF htS'
  -- Step 2: bounds at time `t` from the envelope
  have hW2 : wn A φ 2 t ≤ ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * c t := by
    have h3 := wn_le_parNorm A φ 0 ht0
    rw [show (-((((0 : ℕ) : ℝ) + 1) / 2) : ℝ) = -(1 / 2) by simp] at h3
    exact h3.trans (mul_le_mul_right ((parNorm_two_le_rootProfile X A φ t).trans
      (hc.under t htS)) _)
  have hHg : gradNorm 2 2 (heat t X.G) ≤ ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * c t :=
    le_ofReal_rpow_mul ht0 ((gradNorm_two_le_rootProfile X A φ t).trans (hc.under t htS))
  have hwn : eLpNorm w 2 volume ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * (Cg * D * c t) := by
    have h1 := hCg lam S X A φ c t hlam h hc htS
    have h2 := le_ofReal_rpow_mul ht0 h1
    rwa [neg_neg] at h2
  have hwfin : MemLp w 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hwn.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hDt.lt_top) hct.lt_top)))
  -- the `L^∞` norm of `φ(t)`
  set mt := eLpNorm (fun x : Plane => φ (t, x)) ⊤ volume with hmt
  have hmtle : mt ≤ m + (Cb * Lg : ℝ≥0) * D := by
    have h1 := hCb S' X A φ t s hS' hf hF ht0 hts hsS'.2
    rw [show s / t = 2 by rw [htdef]; field_simp] at h1
    exact h1
  have hmtt : mt ≠ ⊤ := by
    obtain ⟨Cs, hCs⟩ := scalar_Linfty hlam
    refine ne_top_of_le_ne_top ?_ (hCs (1 / 2) S' X A φ t le_rfl hS' h'.mem hf htS')
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  -- Step 3: the derivatives of the charge density
  set b2 : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * c t with hb2
  have hb2t : b2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hct
  obtain ⟨hV1, hP2le⟩ := hCK S' t X A φ mt b2 hS' hf hF htS' hmt.symm hmtt hb2t hW2
  have hBt : (mt + CK * D) * b2 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2
    ⟨hmtt, ENNReal.mul_ne_top ENNReal.coe_ne_top hDt⟩) hb2t
  -- Step 4: heat smoothing for each piece
  set g : Plane → ℂ := fun y => P y - heat t (fun x => (X.G x : ℂ)) y - w y with hgdef
  have htot : ∑ L : Fin (n + 2) → Fin 2, eLpNorm (iterD e (List.ofFn L) (heat t g)) 2 volume ≤
      ENNReal.ofReal (t ^ (-(((n : ℝ) + 1) / 2))) * ((K0 : ℝ≥0∞) * (1 + m + D) * c t) := by
    refine (hpieces t P Vt w X.G ((mt + CK * D) * b2) b2 ht0 hVts hPV hPm hV1 hBt hP2le
      X.memLp_G_two hHg hwfin).trans ?_
    rw [hb2]
    refine (rpow_pieces_le ht0 n (M := mt + CK * D) (q := Cg * D) hwn).trans
      (mul_le_mul_right (mul_le_mul_left ?_ _) _)
    refine (four_mul_add_le_of_le_add hmtle).trans_eq ?_
    rw [hK0]
    push_cast
    ring
  -- Step 5: conclusion at time `s = 2t`
  have hrep : (fun x : Plane => (magField A (s, x) : ℂ)) = heat t g :=
    magField_eq_heat_pieces hS' hf hF htS' hsS' (by rw [htdef]; ring)
  rw [parNorm_magField_eq_sum hf.ym.smooth hsS', hrep]
  refine (mul_le_mul_right htot _).trans ?_
  have hpow := ofReal_rpow_two_mul_cancel ht0 n
  rw [show 2 * t = s by rw [htdef]; ring] at hpow
  rw [← mul_assoc, hpow]
  have hcts : c t ≤ 2 * c s :=
    hc.le_two_mul hs0 (by rw [htdef]; linarith) hts hs.2
  refine (mul_le_mul_right (mul_le_mul_right hcts _) _).trans_eq ?_
  push_cast
  ring

end Magnetic
