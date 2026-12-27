module

public import css_gwp.Picard.SmoothSolution.Construction.Equations
import css_gwp.Picard.Algebra
import css_gwp.Picard.Path.Slices

/-!
# The limit of the Picard iterates (Appendix C)

`smooth_of_iterates`: if the Picard iterates have uniform affine bounds of every order, uniform
magnetic energy bounds and are Cauchy in the affine distance, then their limit is a smooth solution
of (CSS-DT) with the given data.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Iterates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-! ### Lower semicontinuity -/

private theorem le_liminf_add' {x y : ℝ≥0∞} {u v : ℕ → ℝ≥0∞} (hx : x ≤ liminf u atTop)
    (hy : y ≤ liminf v atTop) : x + y ≤ liminf (fun n => u n + v n) atTop := by
  refine (add_le_add hx hy).trans ?_
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat,
    ENNReal.iSup_add_iSup_of_monotone]
  · exact iSup_mono fun N => le_iInf₂ fun n hn => add_le_add (iInf₂_le n hn) (iInf₂_le n hn)
  · exact fun a b hab => le_iInf₂ fun n hn => iInf₂_le n (hab.trans hn)
  · exact fun a b hab => le_iInf₂ fun n hn => iInf₂_le n (hab.trans hn)

private theorem le_liminf_sum' {ι : Type*} (s : Finset ι) {x : ι → ℝ≥0∞} {u : ι → ℕ → ℝ≥0∞}
    (h : ∀ i ∈ s, x i ≤ liminf (u i) atTop) :
    ∑ i ∈ s, x i ≤ liminf (fun n => ∑ i ∈ s, u i n) atTop := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact le_liminf_add' (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem le_liminf_sq' {x : ℝ≥0∞} {u : ℕ → ℝ≥0∞} (h : x ≤ liminf u atTop) :
    x ^ 2 ≤ liminf (fun n => u n ^ 2) atTop := by
  have h1 : Monotone fun y : ℝ≥0∞ => y ^ 2 := fun a b hab => pow_le_pow_left' hab 2
  have h2 := h1.map_liminf_of_continuousAt (F := atTop) u
    (ENNReal.continuous_pow 2).continuousAt
  exact (h1 h).trans h2.le

/-! ### `L²` bounds and convergence of the iterates -/

variable {X₀ : FEConfig} {adf acf : ℕ → Pot} {φ : ℕ → HPlane → ℂ}

/-- Uniform `H^N` bounds of the iterates give uniform `L²` bounds of all derivatives of
`v_n = a_{n+1} - å`. -/
private theorem l2B0_vS
    (hbounds : ∀ N, ∃ M : ℝ≥0, ∀ n, ∀ t ∈ Icc 0 T,
      ∑ k, hNorm N (fun x => (hat (adf n) (acf n)).at t k x - X₀.a k x) +
        hNorm N (fun x => sl (φ n) t x - X₀.φ x) ≤ M) (k : Fin 2) :
    L2B0 T (vS X₀ adf acf k) := by
  intro J
  obtain ⟨M, hM⟩ := hbounds J.length
  refine ⟨M, fun n t ht => ?_⟩
  rw [← iterD_slice_eq_iterSD]
  refine le_trans ?_ (hM (n + 1) t ht)
  refine le_trans ?_ (le_trans (Finset.single_le_sum (f := fun k => hNorm J.length
    (fun x => (hat (adf (n + 1)) (acf (n + 1))).at t k x - X₀.a k x)) (fun _ _ => zero_le)
    (Finset.mem_univ k)) le_self_add)
  refine (le_gradNorm_of_length rfl 2 _).trans ?_
  exact Finset.single_le_sum (f := fun m => gradNorm m 2 (fun x => vS X₀ adf acf k n (t, x)))
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_self _))

/-- The same uniform `L²` bounds for `u_n = φ_{n+1} - φ̊`. -/
private theorem l2B0_uS
    (hbounds : ∀ N, ∃ M : ℝ≥0, ∀ n, ∀ t ∈ Icc 0 T,
      ∑ k, hNorm N (fun x => (hat (adf n) (acf n)).at t k x - X₀.a k x) +
        hNorm N (fun x => sl (φ n) t x - X₀.φ x) ≤ M) :
    L2B0 T (uS X₀ φ) := by
  intro J
  obtain ⟨M, hM⟩ := hbounds J.length
  refine ⟨M, fun n t ht => ?_⟩
  rw [← iterD_slice_eq_iterSD]
  refine le_trans ?_ (le_add_self.trans (hM (n + 1) t ht))
  refine (le_gradNorm_of_length rfl 2 _).trans ?_
  exact Finset.single_le_sum (f := fun m => gradNorm m 2 (fun x => uS X₀ φ n (t, x)))
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_self _))

/-- A quantity of pairs of iterates which is dominated by their affine distance tends to zero,
uniformly in time. -/
private theorem tendsto_iSup_of_le_affDist
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Icc 0 T,
      affDist (hat (adf n) (acf n)) (hat (adf m) (acf m)) (φ n) (φ m) t ≤ ε)
    (d : ℕ × ℕ → ℝ → ℝ≥0∞)
    (hd : ∀ n m, ∀ t ∈ Icc 0 T, d (n, m) t ≤ affDist (hat (adf (n + 1)) (acf (n + 1)))
      (hat (adf (m + 1)) (acf (m + 1))) (φ (n + 1)) (φ (m + 1)) t) :
    Tendsto (fun p => ⨆ t ∈ Icc 0 T, d p t) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) ≤ ε := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact ⟨r, ENNReal.coe_pos.1 hr0, hr.le⟩
  obtain ⟨n₀, h⟩ := hcauchy δ hδ0
  rw [eventually_atTop]
  refine ⟨(n₀, n₀), fun p hp => iSup₂_le fun t ht => ?_⟩
  have h1 : n₀ ≤ p.1 := hp.1
  have h2 : n₀ ≤ p.2 := hp.2
  exact ((hd p.1 p.2 t ht).trans (h _ (by omega) _ (by omega) t ht)).trans hδ

/-- The potentials `v_n` converge uniformly with all derivatives. -/
private theorem conv0_vS (hT : 0 < T) (hvp : ∀ k n, HinfPath T (vS X₀ adf acf k n))
    (hv2 : ∀ k, L2B0 T (vS X₀ adf acf k))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Icc 0 T,
      affDist (hat (adf n) (acf n)) (hat (adf m) (acf m)) (φ n) (φ m) t ≤ ε) (k : Fin 2) :
    Conv0 T (vS X₀ adf acf k) := by
  refine conv0_of_l2 hT (hvp k) (hv2 k)
    (tendsto_iSup_of_le_affDist hcauchy _ fun n m t _ => ?_)
  have e1 : (fun x => vS X₀ adf acf k n (t, x) - vS X₀ adf acf k m (t, x)) = fun x =>
      (hat (adf (n + 1)) (acf (n + 1))).at t k x -
        (hat (adf (m + 1)) (acf (m + 1))).at t k x := by
    funext x
    simp only [vS, Pot.at, sub_sub_sub_cancel_right]
  rw [e1]
  exact (Finset.single_le_sum (f := fun k => eLpNorm (fun x =>
    (hat (adf (n + 1)) (acf (n + 1))).at t k x -
      (hat (adf (m + 1)) (acf (m + 1))).at t k x) 2 volume) (fun _ _ => zero_le)
    (Finset.mem_univ k)).trans le_self_add

/-- The scalar fields `u_n` converge uniformly with all derivatives: apply the real criterion to
the real and imaginary parts. -/
private theorem conv0_uS (hT : 0 < T) (hup : ∀ n, HinfPath T (uS X₀ φ n)) (hu2 : L2B0 T (uS X₀ φ))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Icc 0 T,
      affDist (hat (adf n) (acf n)) (hat (adf m) (acf m)) (φ n) (φ m) t ≤ ε) :
    Conv0 T (uS X₀ φ) := by
  set u : ℕ → HPlane → ℂ := uS X₀ φ with huS
  have huRe : ∀ L : ℂ →L[ℝ] ℝ, (∀ w, ‖L w‖ ≤ ‖w‖) → Conv0 T fun n z => L (u n z) := by
    intro L hL
    refine conv0_of_l2 hT (fun n => (hup n).clm L)
      (L2B0.clm hT hu2 L fun n => (hup n).1)
      (tendsto_iSup_of_le_affDist hcauchy _ fun n m t ht => ?_)
    have c : Continuous fun x => u n (t, x) - u m (t, x) :=
      (((hup n).slice hT t ht).1.continuous).sub (((hup m).slice hT t ht).1.continuous)
    have h1 : eLpNorm (fun x => L (u n (t, x)) - L (u m (t, x))) 2 volume ≤
        eLpNorm (fun x => u n (t, x) - u m (t, x)) 2 volume := by
      refine eLpNorm_mono_ae (by
        simpa only [Function.comp_def, map_sub] using
          (L.continuous.comp c).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [← map_sub]
      exact hL _
    have e1 : (fun x => u n (t, x) - u m (t, x)) =
        fun x => sl (φ (n + 1)) t x - sl (φ (m + 1)) t x := by
      funext x
      simp only [huS, uS, sl, sub_sub_sub_cancel_right]
    refine h1.trans ?_
    rw [e1]
    refine le_trans ?_ le_add_self
    rw [hNorm]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => gradNorm k 2
      (fun x => sl (φ (n + 1)) t x - sl (φ (m + 1)) t x)) (fun _ _ => zero_le)
      (Finset.mem_range.2 Nat.two_pos))
    rw [AffineBounds.gradNorm_zero_eq]
  have h1 := huRe Complex.reCLM fun w => Complex.abs_re_le_norm w
  have h2 := huRe Complex.imCLM fun w => Complex.abs_im_le_norm w
  refine (Conv0.add hT (h1.clm hT Complex.ofRealCLM)
    (h2.clm hT (Complex.I • Complex.ofRealCLM))).congr fun n z _ => ?_
  simp only [smul_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-! ### Passage to the limit -/

variable {v : Fin 2 → ℕ → HPlane → ℝ} {u : ℕ → HPlane → ℂ} {a : Pot} {ψ : HPlane → ℂ}

/-- The limit `(a, ψ)` of the iterates `(Å + v_n, φ̊ + u_n)`, with the convergence of all the
quantities which occur in the equations. -/
private structure IsIterateLimit (T : ℝ) (X₀ : FEConfig) (v : Fin 2 → ℕ → HPlane → ℝ)
    (u : ℕ → HPlane → ℂ) (a : Pot) (ψ : HPlane → ℂ) : Prop where
  /-- the limit potential is smooth -/
  smooth_a : ∀ k, Smooth T (a k)
  /-- the limit field is smooth -/
  smooth_ψ : Smooth T ψ
  /-- the potentials converge -/
  tendsto_a : ∀ k, ∀ z ∈ cslab T, Tendsto (fun n => potS X₀ v k n z) atTop (𝓝 (a k z))
  /-- the fields converge -/
  tendsto_ψ : ∀ z ∈ cslab T, Tendsto (fun n => phiS X₀ u n z) atTop (𝓝 (ψ z))
  /-- the space derivatives of the potentials converge -/
  tendsto_sderiv_a : ∀ k l, ∀ z ∈ cslab T,
    Tendsto (fun n => sderiv l (potS X₀ v k n) z) atTop (𝓝 (sderiv l (a k) z))
  /-- the time derivatives of the potentials converge -/
  tendsto_dt_a : ∀ j, ∀ z ∈ slab T,
    Tendsto (fun n => tderiv T (v j n) z) atTop (𝓝 (fderiv ℝ (a j) z es))
  /-- the time derivative of the field converges -/
  tendsto_dt_ψ : ∀ z ∈ slab T,
    Tendsto (fun n => tderiv T (u n) z) atTop (𝓝 (fderiv ℝ ψ z es))
  /-- the Laplacians of the potentials converge -/
  tendsto_lap_a : ∀ j, ∀ z ∈ slab T,
    Tendsto (fun n => sderiv 0 (sderiv 0 (v j n)) z + sderiv 1 (sderiv 1 (v j n)) z +
      lap e (X₀.a j) z.2) atTop (𝓝 (lap ex (a j) z))

/-- The limits `Å + lim v_n`, `φ̊ + lim u_n` have all the convergence properties. -/
private theorem isIterateLimit (hT : 0 < T) (hX : IsBackground X₀) (gv : ∀ k m, Good T m (v k))
    (gu : ∀ m, Good T m u) :
    IsIterateLimit T X₀ v u (fun k z => X₀.a k z.2 + slim (v k) z)
      (fun z => X₀.φ z.2 + slim u z) := by
  have sA : ∀ k, Smooth T fun z : HPlane => X₀.a k z.2 := fun k => (hX.cbPath_a k).1
  have sΦ : Smooth T fun z : HPlane => X₀.φ z.2 := hX.cbPath_φ.1
  have pv : ∀ k, HinfPath T (slim (v k)) := fun k => hinfPath_slim hT (gv k)
  have pu : HinfPath T (slim u) := hinfPath_slim hT gu
  have hslab : slab T ⊆ cslab T := slab_subset_closed T
  refine ⟨fun k => (sA k).add (pv k).1, sΦ.add pu.1,
    fun k z hz => ((gv k 0).tendsto hz).const_add _,
    fun z hz => ((gu 0).tendsto hz).const_add _, fun k l z hz => ?_, fun j z hz => ?_,
    fun z hz => ?_, fun j z hz => ?_⟩
  · have e1 : ∀ n, sderiv l (potS X₀ v k n) z =
        sderiv l (fun w : HPlane => X₀.a k w.2) z + sderiv l (v k n) z :=
      fun n => sderiv_add (sA k) ((gv k 0).smooth n) l hz
    have e2 : sderiv l (fun w => X₀.a k w.2 + slim (v k) w) z =
        sderiv l (fun w : HPlane => X₀.a k w.2) z + sderiv l (slim (v k)) z :=
      sderiv_add (sA k) (pv k).1 l hz
    rw [e2, sderiv_slim hT (gv k) l hz]
    simp only [e1]
    exact (((gv k 0).sderiv hT l).tendsto hz).const_add _
  · rw [fderiv_space_add_es (hX.smooth_a j) (pv j).1 hz, tderiv_slim hT (gv j) (hslab hz)]
    exact ((gv j 1).dt).tendsto (hslab hz)
  · rw [fderiv_space_add_es hX.smooth_φ pu.1 hz, tderiv_slim hT gu (hslab hz)]
    exact ((gu 1).dt).tendsto (hslab hz)
  · have hz' := hslab hz
    have tss : ∀ l, Tendsto (fun n => sderiv l (sderiv l (v j n)) z) atTop
        (𝓝 (sderiv l (sderiv l (slim (v j))) z)) := by
      intro l
      have gs : ∀ m, Good T m fun n => sderiv l (v j n) := fun m => (gv j m).sderiv hT l
      rw [sderiv_congr (sderiv_slim hT (gv j) l) l hz', sderiv_slim hT gs l hz']
      exact ((gs 0).sderiv hT l).tendsto hz'
    rw [lap_ex_space_add hT (hX.smooth_a j) (pv j).1 hz]
    exact ((tss 0).add (tss 1)).add_const _

/-- The iterated covariant derivatives `D_J Φ_n`, `J ≠ ∅`, converge to `D_J ψ`, with all their
derivatives. -/
private theorem covW_limit (hT : 0 < T) (hX : IsBackground X₀) (gv : ∀ k m, Good T m (v k))
    (gu : ∀ m, Good T m u) (gDD : ∀ j m, Good T m (dPhiS X₀ v u j))
    (hlim : IsIterateLimit T X₀ v u a ψ)
    (eψ : ∀ z, ψ z = X₀.φ z.2 + slim u z) :
    ∀ J : List (Fin 2), J ≠ [] →
      (∀ m, Good T m fun n => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J) ∧
      EqOn (slim fun n => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J) (covW a ψ J)
        (cslab T) := by
  intro J
  induction J with
  | nil => exact fun h => absurd rfl h
  | cons j J ih =>
    intro _
    by_cases hJ : J = []
    · subst hJ
      refine ⟨fun m => gDD j m, fun z hz => ?_⟩
      refine tendsto_nhds_unique ((gDD j 0).tendsto hz) ?_
      have sΦ : Smooth T fun z : HPlane => X₀.φ z.2 := hX.cbPath_φ.1
      have h1 : Tendsto (fun n => sderiv j (phiS X₀ u n) z) atTop (𝓝 (sderiv j ψ z)) := by
        have e1 : ∀ n, sderiv j (phiS X₀ u n) z =
            sderiv j (fun w : HPlane => X₀.φ w.2) z + sderiv j (u n) z :=
          fun n => sderiv_add sΦ ((gu 0).smooth n) j hz
        rw [show ψ = fun w => X₀.φ w.2 + slim u w from funext eψ,
          sderiv_add sΦ (hinfPath_slim hT gu).1 j hz]
        beta_reduce
        rw [sderiv_slim hT gu j hz]
        simp only [e1]
        exact (((gu 0).sderiv hT j).tendsto hz).const_add _
      have h2 := (Complex.continuous_ofReal.tendsto _).comp (hlim.tendsto_a j z hz)
      exact h1.sub ((h2.const_mul Complex.I).mul (hlim.tendsto_ψ z hz))
    obtain ⟨g1, g2⟩ := ih hJ
    set f : ℕ → HPlane → ℂ := fun n => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J with hf
    have gf : ∀ m, Good T m fun n =>
        covW (fun k => potS X₀ v k n) (phiS X₀ u n) (j :: J) := by
      intro m
      have hA : Conv T m (potS X₀ v j) :=
        Conv.add hT (conv_const hT m (hX.cbPath_a j)) (gv j m).conv
      refine (Good.sub hT (Good.sderiv hT (g1 m) j) (Good.clm hT
        (Good.bilin' hT (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hA (g1 m))
        (ContinuousLinearMap.mul ℝ ℂ Complex.I))).congr fun n z _ => ?_
      change sderiv j (f n) z - Complex.I * (potS X₀ v j n z : ℂ) * f n z = _
      rw [mul_assoc]
      simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
        Complex.real_smul, hf]
    refine ⟨gf, fun z hz => ?_⟩
    refine tendsto_nhds_unique ((gf 0).tendsto hz) ?_
    have h1 : Tendsto (fun n => sderiv j (f n) z) atTop (𝓝 (sderiv j (covW a ψ J) z)) := by
      rw [← sderiv_congr g2 j hz, sderiv_slim hT g1 j hz]
      exact ((g1 0).sderiv hT j).tendsto hz
    have h2 : Tendsto (fun n => f n z) atTop (𝓝 (covW a ψ J z)) := by
      rw [← g2 hz]
      exact (g1 0).tendsto hz
    have h3 := (Complex.continuous_ofReal.tendsto _).comp (hlim.tendsto_a j z hz)
    exact h1.sub ((h3.const_mul Complex.I).mul h2)

/-- Shifting a convergent sequence. -/
private theorem tendsto_shift {α : Type*} [TopologicalSpace α] {f : ℕ → α} {x : α}
    (h : Tendsto f atTop (𝓝 x)) : Tendsto (fun n => f (n + 1)) atTop (𝓝 x) :=
  h.comp (tendsto_add_atTop_nat 1)

/-- The densities `½(1 - |Φ_n|²)` converge to `½(1 - |ψ|²)`. -/
private theorem tendsto_rhoS (hlim : IsIterateLimit T X₀ v u a ψ) {z : HPlane} (hz : z ∈ cslab T) :
    Tendsto (fun n => rhoS X₀ u n z) atTop (𝓝 (chargeField ψ z)) :=
  (tendsto_const_nhds.sub ((hlim.tendsto_ψ z hz).norm.pow 2)).div_const 2

/-- The Schrödinger equation of the limit. -/
private theorem limit_schrodinger (hT : 0 < T) (hlim : IsIterateLimit T X₀ v u a ψ) {lam : ℝ}
    (ediv : ∀ n, EqOn (sdiv fun k => potS X₀ v k n) (divS v n) (cslab T))
    (hD : ∀ j, ∀ z ∈ cslab T,
      Tendsto (fun n => dPhiS X₀ v u j n z) atTop (𝓝 (covW a ψ [j] z)))
    (hsD : ∀ j, ∀ z ∈ cslab T, Tendsto (fun n => sderiv j (dPhiS X₀ v u j n) z) atTop
      (𝓝 (sderiv j (covW a ψ [j]) z)))
    (schn : ∀ n, ∀ z ∈ slab T, tderiv T (u (n + 1)) z = rhsPhi X₀ lam v u n z)
    {z : HPlane} (hz : z ∈ slab T) : schrOp a (higgsV lam ψ) ψ z = 0 := by
  have hz' := slab_subset_closed T hz
  have hψs := hlim.smooth_ψ
  have h2 : ∀ l, covD (spConn a) (ex l) (covD (spConn a) (ex l) ψ) z =
      sderiv l (covW a ψ [l]) z - Complex.I * (a l z : ℂ) * covW a ψ [l] z := by
    intro l
    have h1 : covD (spConn a) (ex l) ψ =ᶠ[𝓝 z] covW a ψ [l] :=
      Filter.eventuallyEq_of_mem ((isOpen_slab_path T).mem_nhds hz) fun y hy =>
        covD_eq_covSD hψs l hy
    have sW : Smooth T (covW a ψ [l]) :=
      (smooth_sderiv hT hψs l).sub ((contDiffOn_const (c := Complex.I).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hlim.smooth_a l))).mul hψs)
    rw [covD, spConn_ex, h1.fderiv_eq, h1.eq_of_nhds, sderiv_eq sW l z hz]
  have tdv : Tendsto (fun n => divS v n z) atTop (𝓝 (sdiv a z)) := by
    have e1 : sdiv a z = sderiv 0 (a 0) z + sderiv 1 (a 1) z := by
      change ∑ j, sderiv j (a j) z = _
      rw [Fin.sum_univ_two]
    have e2 : ∀ n, divS v n z =
        sderiv 0 (potS X₀ v 0 n) z + sderiv 1 (potS X₀ v 1 n) z := by
      intro n
      rw [← ediv n hz']
      change ∑ j, sderiv j (potS X₀ v j n) z = _
      rw [Fin.sum_univ_two]
    rw [e1]
    simp only [e2]
    exact (hlim.tendsto_sderiv_a 0 0 z hz').add (hlim.tendsto_sderiv_a 1 1 z hz')
  have tL : ∀ l, Tendsto (fun n => sderiv l (dPhiS X₀ v u l n) z -
      Complex.I * ((potS X₀ v l n z : ℂ) * dPhiS X₀ v u l n z)) atTop
      (𝓝 (sderiv l (covW a ψ [l]) z - Complex.I * ((a l z : ℂ) * covW a ψ [l] z))) := fun l =>
    (hsD l z hz').sub ((((Complex.continuous_ofReal.tendsto _).comp
      (hlim.tendsto_a l z hz')).mul (hD l z hz')).const_mul Complex.I)
  have tRu : Tendsto (fun n => rhsPhi X₀ lam v u n z) atTop (𝓝 (Complex.I *
      (((sderiv 0 (covW a ψ [0]) z - Complex.I * ((a 0 z : ℂ) * covW a ψ [0] z)) +
        (sderiv 1 (covW a ψ [1]) z - Complex.I * ((a 1 z : ℂ) * covW a ψ [1] z))) +
      ((sdiv a z : ℂ) * ψ z + ((lam * chargeField ψ z : ℝ) : ℂ) * ψ z)))) := by
    refine (((tendsto_shift (tL 0)).add (tendsto_shift (tL 1))).add ?_).const_mul Complex.I
    have tψ := tendsto_shift (hlim.tendsto_ψ z hz')
    exact (((Complex.continuous_ofReal.tendsto _).comp (tendsto_shift tdv)).mul tψ).add
      (((Complex.continuous_ofReal.tendsto _).comp
        ((tendsto_rhoS hlim hz').const_mul lam)).mul tψ)
  have heq := tendsto_nhds_unique (tendsto_shift (hlim.tendsto_dt_ψ z hz))
    (tRu.congr fun n => (schn n z hz).symm)
  have hpot : higgsV lam ψ z = lam * chargeField ψ z := by
    simp only [higgsV, chargeField]
    ring
  simp only [schrOp, covLap, Fin.sum_univ_two, h2, heq, hpot]
  push_cast
  linear_combination (((sderiv 0 (covW a ψ [0]) z -
      Complex.I * ((a 0 z : ℂ) * covW a ψ [0] z)) +
    (sderiv 1 (covW a ψ [1]) z - Complex.I * ((a 1 z : ℂ) * covW a ψ [1] z))) +
    ((sdiv a z : ℂ) * ψ z + ((lam : ℂ) * (chargeField ψ z : ℂ)) * ψ z)) * Complex.I_mul_I

/-- The Gauss tension field of the limit is the given function `g`. -/
private theorem limit_gauss (hlim : IsIterateLimit T X₀ v u a ψ) {g : HPlane → ℝ}
    (curvn : ∀ n, ∀ z ∈ slab T, sderiv 0 (potS X₀ v 1 (n + 1)) z -
      sderiv 1 (potS X₀ v 0 (n + 1)) z = rhoS X₀ u n z - g z) :
    EqOn (gaussField (spConn a) ψ) g (slab T) := by
  intro z hz
  have hz' := slab_subset_closed T hz
  have hmag : magField (spConn a) z = chargeField ψ z - g z := by
    rw [magField_spConn_eq_sderiv hlim.smooth_a hz]
    refine tendsto_nhds_unique ((tendsto_shift (hlim.tendsto_sderiv_a 1 0 z hz')).sub
      (tendsto_shift (hlim.tendsto_sderiv_a 0 1 z hz'))) ?_
    simp only [curvn _ z hz]
    exact (tendsto_rhoS hlim hz').sub tendsto_const_nhds
  change chargeField ψ z - magField (spConn a) z = g z
  rw [hmag, sub_sub_cancel]

/-- The heat equations of the limit. -/
private theorem limit_heat (hlim : IsIterateLimit T X₀ v u a ψ) {g : HPlane → ℝ}
    (gg : Smooth T g)
    (hD : ∀ j, ∀ z ∈ cslab T,
      Tendsto (fun n => dPhiS X₀ v u j n z) atTop (𝓝 (covW a ψ [j] z)))
    (heatn : ∀ j n, ∀ z ∈ slab T, tderiv T (v j (n + 1)) z = rhsA X₀ v u g j n z)
    (hG : EqOn (gaussField (spConn a) ψ) g (slab T)) {z : HPlane} (hz : z ∈ slab T)
    (j : Fin 2) :
    fderiv ℝ (a j) z es - lap ex (a j) z = dtSource a ψ (gaussField (spConn a) ψ) j z := by
  have hz' := slab_subset_closed T hz
  have hcovD : ∀ l, covD (spConn a) (ex l) ψ z = covW a ψ [l] z := fun l =>
    covD_eq_covSD hlim.smooth_ψ l hz
  have tg : ∀ l, Tendsto (fun n => conj (phiS X₀ u n z) * dPhiS X₀ v u l n z) atTop
      (𝓝 (conj (ψ z) * covW a ψ [l] z)) := fun l =>
    ((Complex.continuous_conj.tendsto _).comp (hlim.tendsto_ψ z hz')).mul (hD l z hz')
  have tre : ∀ l, Tendsto (fun n => (conj (phiS X₀ u n z) * dPhiS X₀ v u l n z).re) atTop
      (𝓝 (conj (ψ z) * covW a ψ [l] z).re) := fun l =>
    (Complex.continuous_re.tendsto _).comp (tg l)
  have tim : ∀ l, Tendsto (fun n => (conj (phiS X₀ u n z) * dPhiS X₀ v u l n z).im) atTop
      (𝓝 (conj (ψ z) * covW a ψ [l] z).im) := fun l =>
    (Complex.continuous_im.tendsto _).comp (tg l)
  have tRv : Tendsto (fun n => rhsA X₀ v u g j n z) atTop (𝓝 (lap ex (a j) z +
      (-(eps j 0 * (conj (ψ z) * covW a ψ [0] z).im +
          eps j 1 * (conj (ψ z) * covW a ψ [1] z).im) +
        (conj (ψ z) * covW a ψ [j] z).re + sderiv j g z +
        (eps 0 j * ((conj (ψ z) * covW a ψ [0] z).re + sderiv 0 g z) +
          eps 1 j * ((conj (ψ z) * covW a ψ [1] z).re + sderiv 1 g z))))) := by
    refine (tendsto_shift (hlim.tendsto_lap_a j z hz)).add ?_
    refine (((((tim 0).const_mul _).add ((tim 1).const_mul _)).neg.add (tre j)).add_const _).add
      ?_
    exact (((tre 0).add_const _).const_mul _).add (((tre 1).add_const _).const_mul _)
  have heq := tendsto_nhds_unique (tendsto_shift (hlim.tendsto_dt_a j z hz))
    (tRv.congr fun n => (heatn j n z hz).symm)
  have hdg : ∀ l, fderiv ℝ (gaussField (spConn a) ψ) z (ex l) = sderiv l g z := by
    intro l
    rw [(hG.eventuallyEq_of_mem ((isOpen_slab_path T).mem_nhds hz)).fderiv_eq,
      sderiv_eq gg l z hz]
  rw [heq]
  simp only [dtSource, fluxK, current, moment, hcovD, hdg, Fin.sum_univ_two]
  ring

/-- The bound of the magnetic energy passes to the limit, by lower semicontinuity of the `L²`
norms. -/
private theorem magEnergy_le_liminf (hT : 0 < T) (hX : IsBackground X₀)
    (hup : ∀ n, HinfPath T (u n)) (hlim : IsIterateLimit T X₀ v u a ψ)
    (hcovW : ∀ J : List (Fin 2), J ≠ [] →
      (∀ m, Good T m fun n => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J) ∧
      EqOn (slim fun n => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J) (covW a ψ J)
        (cslab T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    magEnergy 3 (a.at t) (sl ψ t) ≤ liminf (fun n => magEnergy 3
      (fun k x => potS X₀ v k n (t, x)) (fun x => phiS X₀ u n (t, x))) atTop := by
  have hz : ∀ x : Plane, ((t, x) : HPlane) ∈ cslab T := fun x => ⟨ht, mem_univ _⟩
  have hΦs : ∀ n, Smooth T (phiS X₀ u n) := fun n => hX.cbPath_φ.1.add (hup n).1
  have hsm : ∀ n, AEStronglyMeasurable (fun x => (1 - ‖phiS X₀ u n (t, x)‖ ^ 2) / 2) volume :=
    fun n => ((continuous_const.sub ((contDiff_slice_closed (hΦs n) ht).continuous.norm.pow
      2)).div_const 2).aestronglyMeasurable
  have hρl : eLpNorm (fun x => (1 - ‖ψ (t, x)‖ ^ 2) / 2) 2 volume ≤
      liminf (fun n => eLpNorm (fun x => (1 - ‖phiS X₀ u n (t, x)‖ ^ 2) / 2) 2 volume) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm hsm _
      ((continuous_const.sub ((contDiff_slice_closed hlim.smooth_ψ ht).continuous.norm.pow
        2)).div_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => tendsto_rhoS hlim (hz x))
  have hJl : ∀ J : List (Fin 2), J ≠ [] →
      eLpNorm (fun x => covW a ψ J (t, x)) 2 volume ≤ liminf (fun n =>
        eLpNorm (fun x => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J (t, x)) 2 volume)
        atTop := by
    intro J hJ
    obtain ⟨g1, g2⟩ := hcovW J hJ
    have hsm' : ∀ n, AEStronglyMeasurable
        (fun x => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J (t, x)) volume := fun n =>
      (contDiff_slice_closed ((g1 0).smooth n) ht).continuous.aestronglyMeasurable
    have hl : ∀ x, Tendsto (fun n => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J (t, x)) atTop
        (𝓝 (covW a ψ J (t, x))) := fun x => by
      rw [← g2 (hz x)]
      exact (g1 0).tendsto (hz x)
    have hc : Continuous fun x => covW a ψ J (t, x) := by
      have e1 : (fun x => covW a ψ J (t, x)) = fun x =>
          slim (fun n => covW (fun k => potS X₀ v k n) (phiS X₀ u n) J) (t, x) :=
        funext fun x => (g2 (hz x)).symm
      rw [e1]
      exact (hinfPath_slim hT g1).1.continuousOn.comp_continuous (by fun_prop) hz
    exact Lp.eLpNorm_lim_le_liminf_eLpNorm hsm' _ hc.aestronglyMeasurable
      (Eventually.of_forall hl)
  simp only [magEnergy, jetNorm]
  refine le_liminf_add' (le_liminf_sq' hρl) (le_liminf_sum' _ fun m hm => le_liminf_sq'
    (le_liminf_sum' _ fun J _ => ?_))
  have hne : List.ofFn J ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at this
    have := (Finset.mem_Icc.1 hm).1
    omega
  have e1 : ∀ (c : Pot) (χ : HPlane → ℂ), iterCovD (conn (fun k x => c k (t, x))) e
      (List.ofFn J) (fun x => χ (t, x)) = fun x => covW c χ (List.ofFn J) (t, x) :=
    fun c χ => iterCovD_slice_eq_covW c χ t _
  have e2 : iterCovD (conn (a.at t)) e (List.ofFn J) (sl ψ t) =
      fun x => covW a ψ (List.ofFn J) (t, x) := e1 a ψ
  simp only [e2, e1 (fun k => potS X₀ v k _) (phiS X₀ u _)]
  exact hJl _ hne

/-! ### The limit -/

/-- The limit of Picard iterates which are bounded in every `H^N` and Cauchy in the affine distance
is a smooth solution of (CSS-DT). -/
theorem smooth_of_iterates {lam E : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX : IsBackground X₀)
    {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} (hI : IsAffineDatum X₀ aI φI)
    {adf acf : ℕ → Pot} {φ : ℕ → HPlane → ℂ}
    (hstep : ∀ n, IterationStep lam T X₀ aI φI (hat (adf n) (acf n)) (φ n) (adf (n + 1))
      (acf (n + 1)) (φ (n + 1)))
    (hen : ∀ n, ∀ t ∈ Icc 0 T,
      magEnergy 3 ((hat (adf n) (acf n)).at t) (sl (φ n) t) ≤ ENNReal.ofReal (2 * E))
    (hbounds : ∀ N, ∃ M : ℝ≥0, ∀ n, ∀ t ∈ Icc 0 T,
      ∑ k, hNorm N (fun x => (hat (adf n) (acf n)).at t k x - X₀.a k x) +
        hNorm N (fun x => sl (φ n) t x - X₀.φ x) ≤ M)
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ t ∈ Icc 0 T,
      affDist (hat (adf n) (acf n)) (hat (adf m) (acf m)) (φ n) (φ m) t ≤ ε) :
    ∃ (a : Pot) (ψ : HPlane → ℂ), IsAffinePath T X₀ a ψ ∧ (∀ z ∈ slab T, SolvesCSSDT lam a ψ z) ∧
      (∀ k x, a k (0, x) = aI k x) ∧ (∀ x, ψ (0, x) = φI x) ∧
      ∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl ψ t) ≤ ENNReal.ofReal (2 * E) := by
  have hvp : ∀ k n, HinfPath T (vS X₀ adf acf k n) := fun k n => (hstep n).path_hat.a k
  have hup : ∀ n, HinfPath T (uS X₀ φ n) := fun n => (hstep n).path_hat.φ
  -- Step 1: uniform `L²` bounds, and uniform convergence from the Cauchy property
  have hv2 := l2B0_vS (X₀ := X₀) hbounds
  have hu2 := l2B0_uS (X₀ := X₀) hbounds
  have gv0 : ∀ k, Good T 0 (vS X₀ adf acf k) := fun k =>
    ⟨conv0_vS hT hvp hv2 hcauchy k, hv2 k⟩
  have gu0 : Good T 0 (uS X₀ φ) := ⟨conv0_uS hT hup hu2 hcauchy, hu2⟩
  -- Step 2: the equations of the iterates, and the convergence of all derivatives
  obtain ⟨gv, gu, gDD, gρ, ediv, curvn, heatn, schn⟩ :=
    iterate_equations hT hX hI hstep gv0 gu0
  set v : Fin 2 → ℕ → HPlane → ℝ := vS X₀ adf acf with hvS
  set u : ℕ → HPlane → ℂ := uS X₀ φ with huS
  -- Step 3: the limit
  set a : Pot := fun k z => X₀.a k z.2 + slim (v k) z with ha
  set ψ : HPlane → ℂ := fun z => X₀.φ z.2 + slim u z with hψ
  have hlim : IsIterateLimit T X₀ v u a ψ := isIterateLimit hT hX gv gu
  have hcovW := covW_limit hT hX gv gu gDD hlim (fun _ => rfl)
  have tDD : ∀ j, ∀ z ∈ cslab T,
      Tendsto (fun n => dPhiS X₀ v u j n z) atTop (𝓝 (covW a ψ [j] z)) := by
    intro j z hz
    rw [← (hcovW [j] (by simp)).2 hz]
    exact (gDD j 0).tendsto hz
  have tsDD : ∀ j, ∀ z ∈ cslab T, Tendsto (fun n => sderiv j (dPhiS X₀ v u j n) z) atTop
      (𝓝 (sderiv j (covW a ψ [j]) z)) := by
    intro j z hz
    rw [← sderiv_congr (hcovW [j] (by simp)).2 j hz]
    change Tendsto _ atTop (𝓝 (sderiv j (slim (dPhiS X₀ v u j)) z))
    rw [sderiv_slim hT (gDD j) j hz]
    exact ((gDD j 0).sderiv hT j).tendsto hz
  -- Step 4: the equations of the limit
  have hG := limit_gauss (g := fun w => gaussI aI φI w.2) hlim curvn
  have gg : HinfPath T fun w => gaussI aI φI w.2 := hinfPath_space (hI.hinf_gaussI hX)
  refine ⟨a, ψ, ⟨fun k => (hinfPath_slim hT (gv k)).congr fun z _ => add_sub_cancel_left _ _,
      (hinfPath_slim hT gu).congr fun z _ => add_sub_cancel_left _ _⟩,
    fun z hz => ⟨limit_schrodinger hT hlim ediv tDD tsDD schn hz,
      limit_heat hlim gg.1 tDD heatn hG hz⟩, fun k x => ?_, fun x => ?_, fun t ht => ?_⟩
  -- Step 5: the initial data
  · have h0 : ((0, x) : HPlane) ∈ cslab T := ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩
    refine tendsto_nhds_unique (hlim.tendsto_a k _ h0) (tendsto_const_nhds.congr fun n => ?_)
    rw [hvS, potS_vS_eq]
    exact (((hstep n).init hT).1 k x).symm
  · have h0 : ((0, x) : HPlane) ∈ cslab T := ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩
    refine tendsto_nhds_unique (hlim.tendsto_ψ _ h0) (tendsto_const_nhds.congr fun n => ?_)
    rw [huS, phiS_uS_eq]
    exact (((hstep n).init hT).2 x).symm
  -- Step 6: the magnetic energy
  · refine (magEnergy_le_liminf hT hX hup hlim hcovW ht).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently)
    have e1 : (fun k x => potS X₀ v k n (t, x)) = (hat (adf (n + 1)) (acf (n + 1))).at t := by
      funext k x
      rw [hvS, potS_vS_eq]
      rfl
    have e2 : (fun x => phiS X₀ u n (t, x)) = sl (φ (n + 1)) t := by
      funext x
      rw [huS, phiS_uS_eq]
      rfl
    rw [e1, e2]
    exact hen (n + 1) t ht

end Magnetic.Iterates
