module

public import css_gwp.Picard.Growth.Basic
public import css_gwp.Picard.Fields.Step
import css_gwp.Picard.Growth.Terms
import css_gwp.Picard.Growth.Charge
import css_gwp.Picard.Fields
import css_gwp.Picard.Energy
import css_gwp.Picard.Commutator
import css_gwp.Picard.Algebra
import css_gwp.Picard.Path.Slices
import css_gwp.Picard.Path.Bounded

/-!
# Growth of the magnetic energy (Appendix C)

`magEnergy_growth`: the magnetic energy of order `N` of an iterate grows at most linearly in the
energies of order `N` of the iterate, of the previous iterate and of the data, with a constant which
depends only on the energies of order `3`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace Growth

/-- From `x² ≤ y` in `[0, ∞]` to `x ≤ √y`. -/
private theorem le_sqrt {x : ℝ≥0∞} {y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ ENNReal.ofReal y) :
    x ≤ ENNReal.ofReal (Real.sqrt y) := by
  have hx : x ≠ ⊤ := by
    intro hx
    rw [hx, ENNReal.top_pow two_ne_zero, top_le_iff] at h
    exact ENNReal.ofReal_ne_top h
  rw [← ENNReal.ofReal_toReal hx] at h ⊢
  rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff hy] at h
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le h)

private theorem yn_le_sqrt {a : Pot} {φ : HPlane → ℂ} {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    (t : ℝ) : yn a φ n t ≤ Real.sqrt (en a φ N t) := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (le_add_of_nonneg_left (sq_nonneg (rn φ t))))
  exact Finset.single_le_sum (f := fun n => yn a φ n t ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_Icc.2 ⟨hn, hnN⟩)

/-- The magnetic energy of the data is at most their covariant energy. -/
theorem magEnergy_le_covEnergy (N : ℕ) (a : Fin 2 → Plane → ℝ) {φ : Plane → ℂ}
    (hφ : Continuous φ) : magEnergy N a φ ≤ covEnergy N (conn a) φ := by
  rw [magEnergy, covEnergy]
  refine add_le_add (le_trans ?_ le_self_add) le_rfl
  refine pow_le_pow_left' (eLpNorm_mono_ae
    ((continuous_const.sub (hφ.norm.pow 2)).div_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)) 2
  rw [norm_div, Real.norm_ofNat]
  exact half_le_self (norm_nonneg _)

private theorem cbPath_higgsV {T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX : IsBackground X₀) {a : Pot}
    {φ : HPlane → ℂ} (hp : IsAffinePath T X₀ a φ) (lam : ℝ) : CbPath T (higgsV lam φ) := by
  have h := ((IsAffinePath.fields hT hX hp).2.2.1.clm
    (lam • ContinuousLinearMap.id ℝ ℝ)).congr (g := higgsV lam φ) fun z _ => by
      simp only [higgsV, chargeField, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
  exact h.cb hT

/-- `schrOp` only depends on the germ of the field. -/
private theorem schrOp_congr {a : Pot} {V : HPlane → ℝ} {f g : HPlane → ℂ} {z : HPlane}
    (h : f =ᶠ[𝓝 z] g) : schrOp a V f z = schrOp a V g z := by
  have h1 : ∀ v, covD (spConn a) v f =ᶠ[𝓝 z] covD (spConn a) v g := by
    intro v
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp only [covD, hy.fderiv_eq, hy.eq_of_nhds]
  have h2 : ∀ v, covD (spConn a) v (covD (spConn a) v f) z =
      covD (spConn a) v (covD (spConn a) v g) z := by
    intro v
    have hv := h1 v
    change fderiv ℝ (covD (spConn a) v f) z v -
        Complex.I * (spConn a z v : ℂ) * covD (spConn a) v f z =
      fderiv ℝ (covD (spConn a) v g) z v -
        Complex.I * (spConn a z v : ℂ) * covD (spConn a) v g z
    rw [hv.fderiv_eq, hv.eq_of_nhds]
  simp only [schrOp, covLap, h.fderiv_eq, h.eq_of_nhds, h2]

/-! ### The steps of the energy growth -/

/-- The equations for `𝐃_J ψ`, `|J| = n`, and the bounds of their terms. -/
private theorem commuted_equations (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (n : ℕ) (J : Fin n → Fin 2) :
    ∃ c : CTerm →₀ ℂ, ∃ D : CTerm → ℝ≥0,
      (∀ (lam T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
        (φ ψ : HPlane → ℂ), IterationStep lam T X₀ aI φI a φ adf acf ψ → ∀ z ∈ slab T,
        schrOp (Magnetic.hat adf acf) (higgsV lam φ)
            (iterCovD (spConn (Magnetic.hat adf acf)) ex (List.ofFn J) ψ) z =
          c.sum fun τ w => w * τ.eval (Magnetic.hat adf acf) (higgsV lam φ) ψ z) ∧
      (1 ≤ n → n ≤ N → ∀ τ ∈ c.support, ∀ (T r : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ)
        (φI : Plane → ℂ) (a adf acf : Pot) (φ ψ : HPlane → ℂ) (M : ℝ≥0) (Z : ℝ≥0∞),
        IterationStep lam T X₀ aI φI a φ adf acf ψ →
        TimeBounds N T r a φ (Magnetic.hat adf acf) ψ (gaussI aI φI) M Z →
        eLpNorm (fun x => τ.eval (Magnetic.hat adf acf) (higgsV lam φ) ψ (r, x)) 2 volume ≤
          (D τ * M ^ 2 * (1 + M) : ℝ≥0) * Z) := by
  obtain ⟨c, hc, hid⟩ := iterate_schrodinger (List.ofFn J)
  have hex : ∀ τ : CTerm, ∃ D : ℝ≥0, 1 ≤ n → n ≤ N → τ ∈ c.support →
      ∀ (T r : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
      (φ ψ : HPlane → ℂ) (M : ℝ≥0) (Z : ℝ≥0∞),
      IterationStep lam T X₀ aI φI a φ adf acf ψ →
      TimeBounds N T r a φ (Magnetic.hat adf acf) ψ (gaussI aI φI) M Z →
      eLpNorm (fun x => τ.eval (Magnetic.hat adf acf) (higgsV lam φ) ψ (r, x)) 2 volume ≤
        (D * M ^ 2 * (1 + M) : ℝ≥0) * Z := by
    intro τ
    by_cases hτ : 1 ≤ n ∧ n ≤ N ∧ τ ∈ c.support
    · have hadm := hc τ hτ.2.2
      rw [List.length_ofFn] at hadm
      obtain ⟨D, hD⟩ := term_le N hN lam τ n hτ.1 hτ.2.1 hadm
      exact ⟨D, fun _ _ _ => hD⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hτ⟩
  choose D hD using hex
  exact ⟨c, D, hid, fun h1 h2 τ hτ => hD τ h1 h2 hτ⟩

/-- `(√x + √y + √z)² ≤ 3 (x + y + z)`. -/
private theorem sq_sum_sqrt_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (Real.sqrt x + Real.sqrt y + Real.sqrt z) ^ 2 ≤ 3 * (x + y + z) := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 := Real.sq_sqrt hz
  nlinarith only [h1, h2, h3, sq_nonneg (Real.sqrt x - Real.sqrt y),
    sq_nonneg (Real.sqrt y - Real.sqrt z), sq_nonneg (Real.sqrt x - Real.sqrt z)]

/-- The bounds at an interior time `r` needed for the commutator terms: the low order norms are
bounded in terms of `E`, the high order ones by any `Z` above the square roots of the energies. -/
private theorem exists_time_bounds (N : ℕ) (lam : ℝ) : ∃ M : ℝ → ℝ≥0,
    ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
      (φ ψ : HPlane → ℂ), 0 < E → 0 < T → IterationStep lam T X₀ aI φI a φ adf acf ψ →
      covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, magEnergy 3 ((Magnetic.hat adf acf).at t) (sl ψ t) ≤
        ENNReal.ofReal (2 * E)) →
      ∀ c0 : ℝ, 0 ≤ c0 → covEnergy N (conn aI) φI ≤ ENNReal.ofReal c0 → ∀ r ∈ Ioo 0 T, ∀ Z : ℝ,
      Real.sqrt (en (Magnetic.hat adf acf) ψ N r) ≤ Z → Real.sqrt (en a φ N r) ≤ Z →
      Real.sqrt c0 ≤ Z →
      TimeBounds N T r a φ (Magnetic.hat adf acf) ψ (gaussI aI φI) (M E)
        (ENNReal.ofReal Z) := by
  obtain ⟨Cs, hCs⟩ := magEnergy_sup
  refine ⟨fun E => Cs (2 * E) + Real.toNNReal (Real.sqrt (2 * E)) +
      Real.toNNReal (Real.sqrt E) + 1,
    fun E T X₀ aI φI a adf acf φ ψ hE hT h hcov hlow_a hlow_b c0 hc0 hcovN r hr Z hZb hZa
      hZc => ?_⟩
  set b := Magnetic.hat adf acf with hbdef
  set M : ℝ≥0 := Cs (2 * E) + Real.toNNReal (Real.sqrt (2 * E)) +
    Real.toNNReal (Real.sqrt E) + 1 with hMdef
  have hpa : IsAffinePath T X₀ a φ := h.path
  have hpb : IsAffinePath T X₀ b ψ := h.path_hat
  have hrI : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
  have hslice : ∀ {a' : Pot} {φ' : HPlane → ℂ}, IsAffinePath T X₀ a' φ' →
      SliceData T r a' φ' := by
    intro a' φ' hp
    refine ⟨hr, hp.contDiffOn_a h.back, hp.contDiffOn_φ h.back, fun L x => ?_⟩
    rcases eq_or_ne L [] with rfl | hL
    · rfl
    obtain ⟨U, -, h1, h2⟩ := exists_jet hT h.back hp hL
    rw [h1 (r, x) ⟨hr, mem_univ x⟩, h2 r hrI]
  have hMe : (1 : ℝ≥0) ≤ M := le_add_self
  have hMs : Cs (2 * E) ≤ M := le_self_add.trans (le_self_add.trans le_self_add)
  have hM2 : ENNReal.ofReal (Real.sqrt (2 * E)) ≤ M :=
    ENNReal.coe_le_coe.2 (le_add_self.trans (le_self_add.trans le_self_add))
  have hM1 : ENNReal.ofReal (Real.sqrt E) ≤ M :=
    ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add)
  have low : ∀ {a' : Pot} {φ' : HPlane → ℂ}, IsAffinePath T X₀ a' φ' →
      magEnergy 3 (a'.at r) (sl φ' r) ≤ ENNReal.ofReal (2 * E) →
      ∀ k, 1 ≤ k → k ≤ 3 →
        jetNorm (fun J => iterCovD (conn (a'.at r)) e J (sl φ' r)) k 2 ≤ M := by
    intro a' φ' hp he k hk hk3
    rw [jetNorm_eq hT h.back hp hk hrI]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hM2
    rw [magEnergy_eq hT h.back hp 3 hrI, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
    exact (yn_le_sqrt hk hk3 r).trans (Real.sqrt_le_sqrt he)
  have high : ∀ {a' : Pot} {φ' : HPlane → ℂ}, IsAffinePath T X₀ a' φ' →
      Real.sqrt (en a' φ' N r) ≤ Z → ∀ k, 1 ≤ k → k ≤ N →
        jetNorm (fun J => iterCovD (conn (a'.at r)) e J (sl φ' r)) k 2 ≤
          ENNReal.ofReal (Z) := by
    intro a' φ' hp he k hk hkN
    rw [jetNorm_eq hT h.back hp hk hrI]
    exact ENNReal.ofReal_le_ofReal ((yn_le_sqrt hk hkN r).trans he)
  have hsup : ∀ {a' : Pot} {φ' : HPlane → ℂ}, IsAffinePath T X₀ a' φ' →
      magEnergy 3 (a'.at r) (sl φ' r) ≤ ENNReal.ofReal (2 * E) →
      eLpNorm (sl φ' r) ⊤ volume ≤ M := by
    intro a' φ' hp he
    have hs := hslice hp
    exact (hCs (2 * E) _ _ hs.contDiff_a hs.contDiff_φ he).1.trans (ENNReal.coe_le_coe.2 hMs)
  have hG : ∀ n k, k ≤ n → gradNorm k 2 (gaussI aI φI) ^ 2 ≤ covEnergy n (conn aI) φI := by
    intro n k hk
    refine le_trans ?_ (le_add_right (le_add_left le_rfl))
    exact Finset.single_le_sum (f := fun k => gradNorm k 2 (gaussI aI φI) ^ 2)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  exact
    { one_le := hMe
      ne_top := ENNReal.ofReal_ne_top
      old := hslice hpa
      new := hslice hpb
      old_sup := hsup hpa (hlow_a r hrI)
      old_low := low hpa (hlow_a r hrI)
      old_high := high hpa hZa
      new_sup := hsup hpb (hlow_b r hrI)
      new_low := low hpb (hlow_b r hrI) 1 le_rfl (by norm_num)
      new_high := high hpb hZb
      smooth_G := h.contDiff_gaussI
      low_G := fun k hk => (le_sqrt hE.le ((hG 3 k hk).trans hcov)).trans hM1
      high_G := fun k hk =>
        (le_sqrt hc0 ((hG N k hk).trans hcovN)).trans
          (ENNReal.ofReal_le_ofReal hZc) }

/-- The energy estimate for one commuted derivative: `‖𝐃_J ψ(u)‖ ≤ ‖𝐃_J ψ(s)‖ + A ∫_s^u Z`. -/
private theorem covD_l2N_le {n : ℕ} {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ} (hT : 0 < T)
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hn1 : 1 ≤ n) (J : Fin n → Fin 2)
    (c : CTerm →₀ ℂ) (D : CTerm → ℝ≥0) (M : ℝ≥0) {Z : ℝ → ℝ} (hZc : Continuous Z)
    (hZ0 : ∀ r, 0 ≤ Z r)
    (hid : ∀ z ∈ slab T, schrOp (Magnetic.hat adf acf) (higgsV lam φ)
          (iterCovD (spConn (Magnetic.hat adf acf)) ex (List.ofFn J) ψ) z =
        c.sum fun τ w => w * τ.eval (Magnetic.hat adf acf) (higgsV lam φ) ψ z)
    (hterm : ∀ r ∈ Ioo 0 T, ∀ τ ∈ c.support,
      eLpNorm (fun x => τ.eval (Magnetic.hat adf acf) (higgsV lam φ) ψ (r, x)) 2 volume ≤
        (D τ * M ^ 2 * (1 + M) : ℝ≥0) * ENNReal.ofReal (Z r))
    {s u : ℝ} (hsT : s ∈ Icc 0 T) (hu : u ∈ Icc s T) :
    l2N (iterCovD (conn ((Magnetic.hat adf acf).at u)) e (List.ofFn J) (sl ψ u)) ≤
      l2N (iterCovD (conn ((Magnetic.hat adf acf).at s)) e (List.ofFn J) (sl ψ s)) +
        ((∑ τ ∈ c.support, ‖c τ‖₊ * D τ : ℝ≥0) : ℝ) * ((M : ℝ) ^ 2 * (1 + (M : ℝ))) *
          ∫ r in s..u, Z r := by
  set b := Magnetic.hat adf acf with hbdef
  have hpa : IsAffinePath T X₀ a φ := h.path
  have hpb : IsAffinePath T X₀ b ψ := h.path_hat
  have huT' : u ∈ Icc 0 T := ⟨hsT.1.trans hu.1, hu.2⟩
  set A : ℝ≥0 := (∑ τ ∈ c.support, ‖c τ‖₊ * D τ) * (M ^ 2 * (1 + M))
    with hA
  have hne : List.ofFn J ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_ofFn, List.length_nil] at this
    omega
  obtain ⟨U, hU, hUs, hUt⟩ := exists_jet hT h.back hpb hne
  have hen := schrodinger_energy hT (IsAffinePath.fields hT h.back hpb).1 hU
    (cbPath_higgsV hT h.back hpa lam) (R := fun z => schrOp b (higgsV lam φ) U z)
    (fun _ _ => rfl) s hsT u hu
  have hR : ∀ r ∈ Ioo s u,
      eLpNorm (fun x : Plane => schrOp b (higgsV lam φ) U (r, x)) 2 volume ≤
        ENNReal.ofReal ((A : ℝ) * Z r) := by
    intro r hr
    have hrT : r ∈ Ioo 0 T := ⟨hsT.1.trans_lt hr.1, hr.2.trans_le hu.2⟩
    have hRx : (fun x : Plane => schrOp b (higgsV lam φ) U (r, x)) =
        ∑ τ ∈ c.support, fun x => c τ * τ.eval b (higgsV lam φ) ψ (r, x) := by
      funext x
      have hz : ((r, x) : HPlane) ∈ slab T := ⟨hrT, mem_univ x⟩
      have hev : U =ᶠ[𝓝 (r, x)] iterCovD (spConn b) ex (List.ofFn J) ψ := by
        filter_upwards [(isOpen_slab_picard T).mem_nhds hz] with w hw
        exact (hUs w hw).symm
      rw [schrOp_congr hev, hid (r, x) hz,
        Finset.sum_apply]
      rfl
    rw [hRx]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    have hτ : ∀ τ ∈ c.support,
        eLpNorm (fun x => c τ * τ.eval b (higgsV lam φ) ψ (r, x)) 2 volume ≤
          ((‖c τ‖₊ * D τ * (M ^ 2 * (1 + M)) : ℝ≥0) : ℝ≥0∞) *
            ENNReal.ofReal (Z r) := by
      intro τ hτ
      refine (eLpNorm_const_smul (c τ)
        (fun x => τ.eval b (higgsV lam φ) ψ (r, x)) 2 volume).le.trans ?_
      refine (mul_le_mul' le_rfl
        (hterm r hrT τ hτ)).trans (le_of_eq ?_)
      rw [eNorm_eq_nnNorm, ← mul_assoc, ← ENNReal.coe_mul]
      congr 2
      ring
    refine (Finset.sum_le_sum hτ).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, ← Finset.sum_mul, ← hA,
      ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hint : ∫⁻ r in Ioo s u,
      eLpNorm (fun x : Plane => schrOp b (higgsV lam φ) U (r, x)) 2 volume ≤
        ENNReal.ofReal ((A : ℝ) * ∫ r in s..u, Z r) := by
    refine (setLIntegral_mono' measurableSet_Ioo hR).trans (le_of_eq ?_)
    have hic : Continuous fun r => (A : ℝ) * Z r := continuous_const.mul hZc
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hu.1,
      integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        (hic.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun r => mul_nonneg A.coe_nonneg (hZ0 r))]
  have hmem : ∀ q ∈ Icc 0 T, MemLp (fun x => U (q, x)) 2 volume := fun q hq =>
    (hU.slice hT q hq).2 []
  have hfin := hen.trans (add_le_add le_rfl hint)
  have hI0 : 0 ≤ ∫ r in s..u, Z r :=
    intervalIntegral.integral_nonneg hu.1 fun r _ => hZ0 r
  have hAI : 0 ≤ (A : ℝ) * ∫ r in s..u, Z r := mul_nonneg A.coe_nonneg hI0
  rw [← ofReal_l2N (hmem u huT'), ← ofReal_l2N (hmem s hsT),
    ← ENNReal.ofReal_add (l2N_nonneg _) hAI,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (l2N_nonneg _) hAI)] at hfin
  rw [hUt u huT', hUt s hsT]
  refine hfin.trans (le_of_eq ?_)
  rw [hA]
  push_cast
  ring

/-- `‖𝐃^{(n)} ψ(t)‖² ≤ ‖𝐃^{(n)} ψ(0)‖² + ∫_0^t 6 H Q`, from the estimate of each derivative. -/
private theorem yn_sq_le {n : ℕ} {T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX : IsBackground X₀)
    {b : Pot} {ψ : HPlane → ℂ} (hpb : IsAffinePath T X₀ b ψ) (hn1 : 1 ≤ n) {Z Q : ℝ → ℝ}
    (hZc : Continuous Z) (hZ0 : ∀ r, 0 ≤ Z r) (hQc : Continuous Q)
    (hZQ : ∀ r ∈ Icc 0 T, Z r ^ 2 ≤ 3 * Q r) (hyZ : ∀ r ∈ Icc 0 T, yn b ψ n r ≤ Z r)
    (A : (Fin n → Fin 2) → ℝ) (H : ℝ≥0) (hA : ∑ J, A J = H)
    (hJ : ∀ (J : Fin n → Fin 2), ∀ s ∈ Icc 0 T, ∀ u ∈ Icc s T,
      l2N (iterCovD (conn (b.at u)) e (List.ofFn J) (sl ψ u)) ≤
        l2N (iterCovD (conn (b.at s)) e (List.ofFn J) (sl ψ s)) + A J * ∫ r in s..u, Z r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    yn b ψ n t ^ 2 ≤ yn b ψ n 0 ^ 2 + ∫ r in (0 : ℝ)..t, 6 * (H : ℝ) * Q r := by
  set π : ℝ → ℝ := fun r => (projIcc 0 T hT.le r : ℝ) with hπ
  have hπc : Continuous π := continuous_subtypeVal.comp continuous_projIcc
  have hπm : ∀ r, π r ∈ Icc 0 T := fun r => (projIcc 0 T hT.le r).2
  have hπe : ∀ r ∈ Icc 0 T, π r = r := fun r hr => by
    simp only [hπ, projIcc_of_mem hT.le hr]
  set y : ℝ → ℝ := fun r => yn b ψ n (π r) with hydef
  set k : ℝ → ℝ := fun r => (H : ℝ) * Z r with hk
  have hyc : Continuous y := (continuousOn_yn hT hX hpb hn1).comp_continuous hπc hπm
  have hkc : Continuous k := continuous_const.mul hZc
  have hk0 : ∀ r, 0 ≤ k r := fun r => mul_nonneg H.coe_nonneg (hZ0 r)
  have hstep : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc s t, y u ≤ y s + ∫ r in s..u, k r := by
    intro s hs u hu
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have huT : u ∈ Icc s T := ⟨hu.1, hu.2.trans ht.2⟩
    have huT' : u ∈ Icc 0 T := ⟨hs.1.trans hu.1, huT.2⟩
    have hsum := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) => hJ J s hsT u huT
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA] at hsum
    have e1 : y u = yn b ψ n u := by simp only [hydef, hπe u huT']
    have e2 : y s = yn b ψ n s := by simp only [hydef, hπe s hsT]
    rw [e1, e2, hk, intervalIntegral.integral_const_mul]
    exact hsum
  have hsq := sq_le_of_le_integral hyc hkc (fun r => yn_nonneg _ _ _ _) ht.1 hstep
  have e1 : y t = yn b ψ n t := by simp only [hydef, hπe t ht]
  have e2 : y 0 = yn b ψ n 0 := by simp only [hydef, hπe 0 ⟨le_rfl, hT.le⟩]
  rw [e1, e2] at hsq
  refine hsq.trans (add_le_add le_rfl ?_)
  refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun r hr => ?_
  · exact ((continuous_const.mul hyc).mul hkc).intervalIntegrable _ _
  · exact (continuous_const.mul hQc).intervalIntegrable _ _
  · have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hy : y r ≤ Z r := by
      have h0 := hyZ r hrT
      simp only [hydef, hπe r hrT]
      exact h0
    have h1 : 2 * y r * k r ≤ 2 * (H : ℝ) * Z r ^ 2 := by
      have := mul_le_mul_of_nonneg_right hy (hk0 r)
      simp only [hk] at this ⊢
      nlinarith only [this]
    have h2 := mul_le_mul_of_nonneg_left (hZQ r hrT) (mul_nonneg zero_le_two H.coe_nonneg)
    linarith only [h1, h2]

/-- `‖𝐃 ψ(r)‖²` is controlled by the energy of any positive order. -/
private theorem sum_l2N_sq_le_en {b : Pot} {ψ : HPlane → ℂ} {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    ∑ j : Fin 2, l2N (iterCovD (conn (b.at r)) e [j] (sl ψ r)) ^ 2 ≤ en b ψ N r := by
  have h1 : ∑ j : Fin 2, l2N (iterCovD (conn (b.at r)) e [j] (sl ψ r)) ^ 2 ≤
      yn b ψ 1 r ^ 2 := by
    have e1 : yn b ψ 1 r = ∑ j : Fin 2, l2N (iterCovD (conn (b.at r)) e [j] (sl ψ r)) := by
      rw [yn, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
      rfl
    rw [e1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => l2N_nonneg _
  refine h1.trans (le_trans ?_ (le_add_of_nonneg_left (sq_nonneg (rn ψ r))))
  exact Finset.single_le_sum (f := fun n => yn b ψ n r ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)

/-- At time `0` the magnetic energy of an iterate is at most the covariant energy of the data. -/
private theorem magEnergy_iterate_le (N : ℕ) {lam T : ℝ} {X₀ : FEConfig}
    {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ} (hT : 0 < T)
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    magEnergy N ((Magnetic.hat adf acf).at 0) (sl ψ 0) ≤ covEnergy N (conn aI) φI := by
  have hi := h.init hT
  have e1 : (Magnetic.hat adf acf).at 0 = aI := funext fun k => funext fun x => hi.1 k x
  have e2 : sl ψ 0 = φI := funext hi.2
  rw [e1, e2]
  exact magEnergy_le_covEnergy N aI (h.datum.contDiff_φ h.back).continuous

/-- A nonnegative time integral is bounded by a lower integral which dominates the integrand. -/
private theorem ofReal_integral_le_lintegral {t : ℝ} (ht : 0 ≤ t) {Q : ℝ → ℝ} (hQc : Continuous Q)
    (hQ0 : ∀ r, 0 ≤ Q r) {F : ℝ → ℝ≥0∞} (hF : ∀ s ∈ Ioo 0 t, ENNReal.ofReal (Q s) ≤ F s) :
    ENNReal.ofReal (∫ r in (0 : ℝ)..t, Q r) ≤ ∫⁻ s in Ioo 0 t, F s := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hQc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall hQ0)]
  exact setLIntegral_mono' measurableSet_Ioo hF

end Growth

open Growth

/-- **Growth of the magnetic energy** (Appendix C): for `N ≥ 3`, the magnetic energy of order `N`
of an iterate is at most the covariant energy of the data plus `C(E) ∫₀^t` of the energies of order
`N`, if the covariant energy of order `3` of the data is at most `E` and the magnetic energies of
order `3` of the two iterates are at most `2E`. -/
theorem magEnergy_growth (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : ∃ C : ℝ → ℝ≥0,
    ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
      (φ ψ : HPlane → ℂ), 0 < E → 0 < T → IterationStep lam T X₀ aI φI a φ adf acf ψ →
      covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, magEnergy 3 ((hat adf acf).at t) (sl ψ t) ≤ ENNReal.ofReal (2 * E)) →
      ∀ t ∈ Icc 0 T, magEnergy N ((hat adf acf).at t) (sl ψ t) ≤ covEnergy N (conn aI) φI +
        C E * ∫⁻ s in Ioo 0 t, (magEnergy N ((hat adf acf).at s) (sl ψ s) +
          magEnergy N (a.at s) (sl φ s) + covEnergy N (conn aI) φI) := by
  -- Step 1: the commuted equations and the bounds of their terms
  choose c D hid hterm using commuted_equations N hN lam
  set S : ℕ → ℝ≥0 := fun n => ∑ J : Fin n → Fin 2, ∑ τ ∈ (c n J).support, ‖c n J τ‖₊ * D n J τ
    with hSdef
  obtain ⟨M, hM⟩ := exists_time_bounds N lam
  set H : ℝ → ℕ → ℝ≥0 := fun E n => S n * (M E ^ 2 * (1 + M E)) with hHdef
  refine ⟨fun E => 2 * M E ^ 2 + ∑ n ∈ Finset.Icc 1 N, 6 * H E n,
    fun E T X₀ aI φI a adf acf φ ψ hE hT h hcov hlow_a hlow_b t ht => ?_⟩
  set b := Magnetic.hat adf acf with hbdef
  -- the case of infinite covariant energy of the data is trivial
  by_cases htop : covEnergy N (conn aI) φI = ⊤
  · rw [htop, top_add]
    exact le_top
  set c0 : ℝ := (covEnergy N (conn aI) φI).toReal with hc0def
  have hc0 : 0 ≤ c0 := ENNReal.toReal_nonneg
  have hcovN : covEnergy N (conn aI) φI = ENNReal.ofReal c0 := (ENNReal.ofReal_toReal htop).symm
  have hpa : IsAffinePath T X₀ a φ := h.path
  have hpb : IsAffinePath T X₀ b ψ := h.path_hat
  -- Step 2: continuous majorants in time of the energies
  set π : ℝ → ℝ := fun r => (projIcc 0 T hT.le r : ℝ) with hπ
  have hπc : Continuous π := continuous_subtypeVal.comp continuous_projIcc
  have hπm : ∀ r, π r ∈ Icc 0 T := fun r => (projIcc 0 T hT.le r).2
  have hπe : ∀ r ∈ Icc 0 T, π r = r := fun r hr => by
    simp only [hπ, projIcc_of_mem hT.le hr]
  have hext : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) → Continuous fun r => g (π r) :=
    fun hg => hg.comp_continuous hπc hπm
  set eb : ℝ → ℝ := fun r => en b ψ N (π r) with heb
  set ea : ℝ → ℝ := fun r => en a φ N (π r) with hea
  have hebc : Continuous eb := hext (continuousOn_en hT h.back hpb N)
  have heac : Continuous ea := hext (continuousOn_en hT h.back hpa N)
  set Q : ℝ → ℝ := fun r => eb r + ea r + c0 with hQ
  have hQc : Continuous Q := (hebc.add heac).add continuous_const
  have hQ0 : ∀ r, 0 ≤ Q r := fun r =>
    add_nonneg (add_nonneg (en_nonneg _ _ _ _) (en_nonneg _ _ _ _)) hc0
  set Zr : ℝ → ℝ := fun r => Real.sqrt (eb r) + Real.sqrt (ea r) + Real.sqrt c0 with hZr
  have hZc : Continuous Zr := (hebc.sqrt.add heac.sqrt).add continuous_const
  have hZ0 : ∀ r, 0 ≤ Zr r := fun r =>
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hZ2 : ∀ r, Zr r ^ 2 ≤ 3 * Q r := fun r =>
    sq_sum_sqrt_le (en_nonneg _ _ _ _) (en_nonneg _ _ _ _) hc0
  have hZb : ∀ r ∈ Icc 0 T, Real.sqrt (en b ψ N r) ≤ Zr r := fun r hr => by
    have e1 : Real.sqrt (en b ψ N r) = Real.sqrt (eb r) := by rw [heb]; simp only [hπe r hr]
    rw [e1]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hZa : ∀ r ∈ Icc 0 T, Real.sqrt (en a φ N r) ≤ Zr r := fun r hr => by
    have e1 : Real.sqrt (en a φ N r) = Real.sqrt (ea r) := by rw [hea]; simp only [hπe r hr]
    rw [e1]
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  -- Step 3: the bounds at an interior time
  have hbounds : ∀ r ∈ Ioo 0 T,
      TimeBounds N T r a φ b ψ (gaussI aI φI) (M E) (ENNReal.ofReal (Zr r)) := fun r hr =>
    hM E T X₀ aI φI a adf acf φ ψ hE hT h hcov hlow_a hlow_b c0 hc0 hcovN.le r hr (Zr r)
      (hZb r (Ioo_subset_Icc_self hr)) (hZa r (Ioo_subset_Icc_self hr))
      (le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  -- Step 4: the covariant derivatives
  have hy : ∀ n ∈ Finset.Icc 1 N, yn b ψ n t ^ 2 ≤
      yn b ψ n 0 ^ 2 + ∫ r in (0 : ℝ)..t, 6 * (H E n : ℝ) * Q r := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
    refine yn_sq_le hT h.back hpb hn1 hZc hZ0 hQc (fun r _ => hZ2 r)
      (fun r hr => (yn_le_sqrt hn1 hnN r).trans (hZb r hr))
      (fun J => ((∑ τ ∈ (c n J).support, ‖c n J τ‖₊ * D n J τ : ℝ≥0) : ℝ) *
        ((M E : ℝ) ^ 2 * (1 + (M E : ℝ)))) (H E n) ?_ (fun J s hs u hu => ?_) ht
    · rw [← Finset.sum_mul]
      simp only [hHdef, hSdef]
      push_cast
      ring
    · exact covD_l2N_le hT h hn1 J (c n J) (D n J) (M E) hZc hZ0
        (hid n J lam T X₀ aI φI a adf acf φ ψ h)
        (fun r hr τ hτ => hterm n J hn1 hnN τ hτ T r X₀ aI φI a adf acf φ ψ _ _ h (hbounds r hr))
        hs hu
  -- Step 5: the charge density
  have hρ : rn ψ t ^ 2 ≤ rn ψ 0 ^ 2 + ∫ r in (0 : ℝ)..t, 2 * (M E : ℝ) ^ 2 * Q r := by
    refine charge_growth h hT (M E) (Q := fun r => 2 * (M E : ℝ) ^ 2 * Q r)
      (continuous_const.mul hQc)
      (fun r hr => (hbounds r hr).new_sup) (fun r hr => ?_) ht
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrI : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have h2 : en b ψ N r = eb r := by simp only [heb, hπe r hrI]
    have h3 : 0 ≤ ea r := en_nonneg _ _ _ _
    refine (sum_l2N_sq_le_en (by omega) r).trans (h2.le.trans ?_)
    simp only [hQ]
    linarith only [h3, hc0]
  -- Step 6: the sum
  set K : ℝ≥0 := 2 * M E ^ 2 + ∑ n ∈ Finset.Icc 1 N, 6 * H E n with hK
  have hreal : en b ψ N t ≤ en b ψ N 0 + (K : ℝ) * ∫ r in (0 : ℝ)..t, Q r := by
    have h1 := add_le_add hρ (Finset.sum_le_sum hy)
    simp only [intervalIntegral.integral_const_mul] at h1
    rw [Finset.sum_add_distrib] at h1
    refine h1.trans (le_of_eq ?_)
    rw [en, hK]
    push_cast
    rw [add_mul, Finset.sum_mul]
    ring
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hinit := magEnergy_iterate_le N hT h
  have hint : ENNReal.ofReal (∫ r in (0 : ℝ)..t, Q r) ≤
      ∫⁻ s in Ioo 0 t, (magEnergy N (b.at s) (sl ψ s) + magEnergy N (a.at s) (sl φ s) +
        covEnergy N (conn aI) φI) := by
    refine ofReal_integral_le_lintegral ht.1 hQc hQ0 fun s hs => le_of_eq ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [magEnergy_eq hT h.back hpb N hsT, magEnergy_eq hT h.back hpa N hsT, hcovN,
      ← ENNReal.ofReal_add (en_nonneg _ _ _ _) (en_nonneg _ _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (en_nonneg _ _ _ _) (en_nonneg _ _ _ _)) hc0]
    simp only [hQ, heb, hea, hπe s hsT]
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..t, Q r := intervalIntegral.integral_nonneg ht.1 fun r _ => hQ0 r
  rw [magEnergy_eq hT h.back hpb N ht]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_add (en_nonneg _ _ _ _) (mul_nonneg K.coe_nonneg hI0),
    ← magEnergy_eq hT h.back hpb N h00, ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  exact add_le_add hinit (mul_le_mul' le_rfl hint)

end Magnetic
