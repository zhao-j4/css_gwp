module

public import css_gwp.Picard.ScalarBounds.Energy
public import css_gwp.Picard.Commutator
public import css_gwp.Picard.Energy
public import css_gwp.Picard.EnergyBound
import css_gwp.Magnetic.Covariant.IterD

/-!
# The affine bound for the scalar field on bounded time intervals

Proposition C.6, (C.19), for every time interval `[0, T]`, `T ≤ S`, on which the energies of the
previous iterate and of the new one are bounded: `scalar_affine_soft`.  Together with the energy
estimate of the iteration this gives (C.19): `iterate_scalar_affine`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open AffineBounds

/-! ### The quantities of the estimate

Throughout, `A = adf + acf` is the new potential, `u = ψ - φ̊` and `V` is the Higgs potential of
the previous iterate. -/

/-- The perturbation `u = ψ - φ̊` of the scalar field. -/
private def pert (X₀ : FEConfig) (ψ : HPlane → ℂ) : HPlane → ℂ := fun w => ψ w - X₀.φ w.2

/-- `X(r) = ∑_{n ≤ N} ‖𝐃^{(n)} u(r)‖_{L²}`. -/
private noncomputable def covSum (N : ℕ) (A : Pot) (u : HPlane → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn (A.at r)) e J (sl u r)) n 2

/-- `Y(r) = ∑_k ‖∂^{(N+1)} (A_k(r) - Å_k)‖_{L²}`. -/
private noncomputable def topNorm (N : ℕ) (X₀ : FEConfig) (A : Pot) (r : ℝ) : ℝ≥0∞ :=
  ∑ k, gradNorm (N + 1) 2 (fun x => A.at r k x - X₀.a k x)

private theorem jet_le_covSum {N n : ℕ} (hn : n ≤ N) (A : Pot) (u : HPlane → ℂ) (r : ℝ) :
    jetNorm (fun J => iterCovD (conn (A.at r)) e J (sl u r)) n 2 ≤ covSum N A u r :=
  Finset.single_le_sum
    (f := fun n => jetNorm (fun J => iterCovD (conn (A.at r)) e J (sl u r)) n 2)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

/-- The Higgs potential of an affine path is in `C^∞([0, T]; H^∞)`. -/
private theorem hinfPath_higgsV {lam T : ℝ} {X₀ : FEConfig} {a : Pot} {φ : HPlane → ℂ}
    (hT : 0 < T) (hb : IsBackground X₀) (hp : IsAffinePath T X₀ a φ) :
    HinfPath T (higgsV lam φ) := by
  have hρP : HinfPath T (chargeField φ) := (IsAffinePath.fields hT hb hp).2.2.1
  have eV : higgsV lam φ = fun z => lam * chargeField φ z := by
    funext z
    unfold higgsV chargeField
    ring
  rw [eV]
  exact hρP.clm (lam • ContinuousLinearMap.id ℝ ℝ)

/-! ### The commutator terms -/

/-- The Agmon estimate: `‖w‖_∞ ≤ C ∑_{n ≤ N} ‖𝐃^{(n)} w‖_{L²}`, `N ≥ 2`. -/
private theorem sup_le_jets : ∃ Ca : ℝ≥0, ∀ (b : Fin 2 → Plane → ℝ) (w : Plane → ℂ) (N : ℕ)
    (X : ℝ≥0∞), (∀ k, ContDiff ℝ ∞ (b k)) → ContDiff ℝ ∞ w → 2 ≤ N →
    (∀ n ≤ N, jetNorm (fun J => iterCovD (conn b) e J w) n 2 ≤ X) → X < ⊤ →
    eLpNorm w ⊤ volume ≤ Ca * X := by
  obtain ⟨Ca, hCa⟩ := magnetic_agmon
  refine ⟨Ca, fun b w N X hbs hw hN hjet hX => ?_⟩
  have hcj : IsCovJet (conn b) 2 w (fun J => iterCovD (conn b) e J w) :=
    isCovJet_of_contDiff (contDiff_conn_of hbs) hw 2
  have hloc : ∀ k, MemLpLoc (b k) 2 := fun k K hK => by
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hbs k).continuous.continuousOn
    exact MemLp.of_bound (hbs k).continuous.aestronglyMeasurable c
      (ae_restrict_of_forall_mem hK.measurableSet hc)
  have h1 := hCa (conn b) w _ (memLpLoc_conn hloc)
    ⟨hcj, fun m hm => (hjet m (by omega)).trans_lt hX⟩
  have h2 : eLpNorm w 2 volume ≤ X :=
    (term_le_jetNorm (fun J => iterCovD (conn b) e J w) []).trans (hjet 0 (by omega))
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h2 (by norm_num))
    (ENNReal.rpow_le_rpow (hjet 2 hN) (by norm_num))).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- One step of the iteration, with a bound `F` for the derivatives of order `≤ N` of the Gauss
tension field of the data, of the charge density and of the flux. -/
private structure FieldData (N : ℕ) (lam T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ)
    (φI : Plane → ℂ) (a adf acf : Pot) (φ ψ : HPlane → ℂ) (F : ℝ≥0) : Prop where
  pos : 0 < T
  step : IterationStep lam T X₀ aI φI a φ adf acf ψ
  gauss : ∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ F
  charge : ∀ t ∈ Icc 0 T, ∀ n ≤ N, gradNorm n 2 (fun x => chargeField φ (t, x)) ≤ F
  flux : ∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
    gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ F

/-- A term `∂_K f · 𝐃_L u` of the commutator of order `≤ N` is bounded linearly in `X`, by the
tame product estimate. -/
private theorem commutator_term_le (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : ∃ K1 : ℝ≥0 → ℝ≥0,
    ∀ (T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
      (φ ψ : HPlane → ℂ) (F : ℝ≥0), FieldData N lam T X₀ aI φI a adf acf φ ψ F →
      ∀ r ∈ Ioo 0 T, ∀ J : List (Fin 2), J.length ≤ N → ∀ τ : CTerm, τ.IsAdmissible J.length →
      covSum N (hat adf acf) (pert X₀ ψ) r < ⊤ →
      eLpNorm (fun x => τ.eval (hat adf acf) (higgsV lam φ) (pert X₀ ψ) (r, x)) 2 volume ≤
        K1 F * covSum N (hat adf acf) (pert X₀ ψ) r := by
  obtain ⟨Cs, hCs⟩ := sup_le_gradNorm
  obtain ⟨Ca, hCa⟩ := sup_le_jets
  choose Ct hCt using tame_product
  set F3 : ℝ≥0 → ℝ≥0 := fun F => (2 ^ N * 3 + ‖lam‖₊) * F with hF3
  set Ctt : ℝ≥0 := ∑ m ∈ Finset.range (N + 1), Ct m with hCtt
  refine ⟨fun F => Ctt * (2 * Cs * F3 F + F3 F + (Ca + 1) * F3 F),
    fun T X₀ aI φI a adf acf φ ψ F d r hr J hJ τ hadm hXr => ?_⟩
  obtain ⟨hT, h, hGn, hρn, hKn⟩ := d
  have hrI := Ioo_subset_Icc_self hr
  have hΩ := isOpen_slab_picard T
  set A := hat adf acf with hAdef
  set u : HPlane → ℂ := pert X₀ ψ with hudef
  set V := higgsV lam φ with hVdef
  have hu : HinfPath T u := h.path_hat.φ
  have hA : ∀ k, CbPath T (A k) := (IsAffinePath.fields hT h.back h.path_hat).1
  set b : Fin 2 → Plane → ℝ := A.at r with hb
  set w : Plane → ℂ := sl u r with hw
  have hwH : Hinf w := hu.slice hT r hrI
  have hbs : ∀ k, ContDiff ℝ ∞ (b k) := fun k => contDiff_slice_closed (hA k).1 hrI
  set X : ℝ≥0∞ := covSum N A u r with hX
  have hjet : ∀ n ≤ N, jetNorm (fun J => iterCovD (conn b) e J w) n 2 ≤ X := fun n hn =>
    jet_le_covSum hn A u r
  have hit : ∀ L : List (Fin 2), iterCovD (conn b) e L w = fun x => covP A u L (r, x) :=
    iterCovD_slice_covP A u r
  have hwjet : ∀ n ≤ N, jetNorm (fun J => iterCovD (conn b) e J w) n 2 < ⊤ :=
    fun n hn => (hjet n hn).trans_lt hXr
  have hwsup : eLpNorm w ⊤ volume ≤ Ca * X := hCa b w N X hbs hwH.1 (by omega) hjet hXr
  obtain ⟨⟨i, K⟩, L⟩ := τ
  obtain ⟨P, hPs, hPe, hP⟩ := commField_bounds (lam := lam) h hT hN hGn hρn hKn i
  obtain ⟨hPH, hPn⟩ := hP r hr
  set f : Plane → ℝ := fun x => P (r, x) with hf
  have hm : K.length + L.length + (if i = 1 ∨ i = 2 then 1 else 0) ≤ N := by
    unfold CTerm.IsAdmissible at hadm
    simp only at hadm
    fin_cases i <;> simp at hadm ⊢ <;> omega
  have hmN : K.length + L.length ≤ N := le_trans (Nat.le_add_right _ _) hm
  have hPm : ∀ n ≤ K.length + L.length, gradNorm n 2 f ≤ F3 F := fun n hn =>
    hPn n (le_trans (Nat.add_le_add_right hn _) hm)
  have hPlow : ∀ n ≤ 2, gradNorm n 2 f ≤ F3 F := fun n hn => hPn n (by
    split <;> omega)
  have e1 : (fun x => CTerm.eval A V u ((i, K), L) (r, x)) =
      fun x => ((iterD e K f x : ℝ) : ℂ) * iterCovD (conn b) e L w x := by
    funext x
    have hzm : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
    have h1 : iterD ex K (commField A V i) (r, x) = iterD e K f x := by
      rw [iterD_congr hΩ hPe K hzm]
      exact congrFun (iterD_ex_slice hPs hr K) x
    unfold CTerm.eval
    simp only
    rw [h1, hit L, iterCovD_eqOn_covP hT hA hu L hzm]
  rw [e1]
  have hfsup : eLpNorm f ⊤ volume + gradNorm 1 2 f ≤ ((2 * Cs * F3 F + F3 F : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    refine add_le_add ?_ (hPlow 1 (by omega))
    refine (hCs _ hPH).trans ?_
    rw [← gradNorm_zero_eq 2 f]
    refine (mul_le_mul' le_rfl (add_le_add (hPlow 0 (by omega))
      (hPlow 2 le_rfl))).trans_eq ?_
    push_cast; ring
  have hwB : eLpNorm w ⊤ volume + jetNorm (fun J => iterCovD (conn b) e J w) 1 2 ≤
      ((Ca + 1 : ℝ≥0) : ℝ≥0∞) * X := by
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    exact add_le_add hwsup (hjet 1 (by omega))
  refine (hCt (K.length + L.length) b f w K L rfl hbs hPH.1 hwH.1
    (fun n _ hn => (hPm n hn).trans_lt ENNReal.coe_lt_top)
    (fun n _ hn => hwjet n (hn.trans hmN))).trans ?_
  have hCtm : Ct (K.length + L.length) ≤ Ctt :=
    Finset.single_le_sum (f := Ct) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hmN))
  refine (mul_le_mul' (ENNReal.coe_le_coe.2 hCtm) (add_le_add
    (mul_le_mul' hfsup (hjet _ hmN)) (mul_le_mul' hwB
    (hPm (K.length + L.length) le_rfl)))).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_add]
  ring

/-! ### The forcing term -/

/-- On the time slice `r`, the forcing term of the equation for `𝐃_J u` is the covariant
derivative of `𝐃^j 𝐃_j φ̊ + (div v + V) φ̊`, where `v = A(r) - Å`. -/
private theorem forcing_slice {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    {a adf acf : Pot} {φ ψ : HPlane → ℂ} (hT : 0 < T)
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) {r : ℝ} (hr : r ∈ Ioo 0 T)
    (J : List (Fin 2)) :
    (fun x => iterCovD (spConn (hat adf acf)) ex J (fun q =>
        covLap (spConn (hat adf acf)) ex (fun q => X₀.φ q.2) q +
          ((sdiv (hat adf acf) q + higgsV lam φ q : ℝ) : ℂ) * X₀.φ q.2) (r, x)) =
      iterCovD (conn ((hat adf acf).at r)) e J fun x =>
        covLap (conn ((hat adf acf).at r)) e X₀.φ x +
          (((fderiv ℝ (fun y => (hat adf acf).at r 0 y - X₀.a 0 y) x (e 0) +
            fderiv ℝ (fun y => (hat adf acf).at r 1 y - X₀.a 1 y) x (e 1) +
            higgsV lam φ (r, x) : ℝ)) : ℂ) * X₀.φ x := by
  have hΩ := isOpen_slab_picard T
  have hrI := Ioo_subset_Icc_self hr
  set Φ := X₀.φ with hΦdef
  set A := hat adf acf with hAdef
  set V := higgsV lam φ with hVdef
  have hAs : ∀ k, ContDiffOn ℝ ∞ (A k) (slab T) := fun k =>
    ((IsAffinePath.fields hT h.back h.path_hat).1 k).1.mono (slab_subset_closed T)
  have hΦ' : ContDiffOn ℝ ∞ (fun w : HPlane => Φ w.2) (slab T) :=
    (h.back.smooth_φ.comp contDiff_snd).contDiffOn
  have hVs : ContDiffOn ℝ ∞ V (slab T) :=
    (hinfPath_higgsV hT h.back h.path).1.mono (slab_subset_closed T)
  set b : Fin 2 → Plane → ℝ := A.at r with hb
  set v : Fin 2 → Plane → ℝ := fun k x => A.at r k x - X₀.a k x with hv
  have hvH : ∀ k, Hinf (v k) := fun k => (h.path_hat.a k).slice hT r hrI
  set F : HPlane → ℂ := fun q => covLap (spConn A) ex (fun q => Φ q.2) q +
    ((sdiv A q + V q : ℝ) : ℂ) * Φ q.2 with hF
  have hFs : ContDiffOn ℝ ∞ F (slab T) := by
    have h1 : ∀ j : Fin 2, ContDiffOn ℝ ∞
        (iterCovD (spConn A) ex [j, j] fun q => Φ q.2) (slab T) := fun j =>
      contDiffOn_iterCovD hΩ (contDiffOn_spConn hAs) hΦ' ex _
    have h2 : ContDiffOn ℝ ∞ (sdiv A) (slab T) := contDiffOn_sdiv hΩ hAs le_rfl
    refine ContDiffOn.add ?_ ((Complex.ofRealCLM.contDiff.comp_contDiffOn (h2.add hVs)).mul hΦ')
    exact ContDiffOn.sum fun j _ => h1 j
  have eF : (fun x => F (r, x)) = fun x => covLap (conn b) e Φ x +
      (((fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) + V (r, x) : ℝ)) : ℂ) * Φ x := by
    funext x
    have h1 : covLap (spConn A) ex (fun q => Φ q.2) (r, x) = covLap (conn b) e Φ x := by
      change ∑ j, iterCovD (spConn A) ex [j, j] (fun q => Φ q.2) (r, x) =
        ∑ j, iterCovD (conn b) e [j, j] Φ x
      exact Finset.sum_congr rfl fun j _ =>
        congrFun (iterCovD_spConn_slice hAs hΦ' hr [j, j]) x
    have h2 : sdiv A (r, x) = fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1) := by
      have hd : ∀ k, fderiv ℝ (b k) x (e k) =
          fderiv ℝ (v k) x (e k) + fderiv ℝ (X₀.a k) x (e k) := by
        intro k
        have e2 : b k = fun y => v k y + X₀.a k y := by
          funext y
          simp only [hv, hb]
          ring
        rw [e2, fderiv_fun_add ((hvH k).1.differentiable (by simp) x)
          ((h.back.smooth_a k).differentiable (by simp) x), add_apply]
      have h3 := h.back.div_eq_zero x
      rw [Fin.sum_univ_two] at h3
      change ∑ k, fderiv ℝ (b k) x (e k) = _
      rw [Fin.sum_univ_two, hd 0, hd 1]
      linear_combination h3
    simp only [hF]
    rw [h1, h2]
  rw [iterCovD_spConn_slice hAs hFs hr J, eF]

/-- `‖𝐃_J F(r)‖ ≤ C (1 + X(r) + Y(r))`, where `F` is the forcing term. -/
private theorem forcing_slice_le (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : ∃ Cg : ℝ≥0 → ℝ≥0,
    ∀ (M : ℝ≥0) (T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < T →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → ∀ r ∈ Ioo 0 T,
      covEnergy (N + 2) (conn X₀.a) X₀.φ ≤ M →
      (∀ k, ∀ n ≤ N, gradNorm n 2 (fun x => (hat adf acf).at r k x - X₀.a k x) ≤ M) →
      (∀ n ≤ N, gradNorm n 2 (fun x => higgsV lam φ (r, x)) ≤ M) →
      (∀ n, 1 ≤ n → n ≤ N → jetNorm (fun J =>
        iterCovD (conn ((hat adf acf).at r)) e J (sl ψ r)) n 2 ≤ M) →
      covSum N (hat adf acf) (pert X₀ ψ) r < ⊤ → ∀ J : List (Fin 2), J.length ≤ N →
      eLpNorm (fun x => iterCovD (spConn (hat adf acf)) ex J (fun q =>
        covLap (spConn (hat adf acf)) ex (fun q => X₀.φ q.2) q +
          ((sdiv (hat adf acf) q + higgsV lam φ q : ℝ) : ℂ) * X₀.φ q.2) (r, x)) 2 volume ≤
        Cg M * (1 + covSum N (hat adf acf) (pert X₀ ψ) r + topNorm N X₀ (hat adf acf) r) := by
  obtain ⟨Cg, hCg⟩ := forcing_le N hN
  refine ⟨Cg, fun M T X₀ aI φI a adf acf φ ψ hT h r hr hcov hvg hg0n hψ hXr J hJ => ?_⟩
  have hrI := Ioo_subset_Icc_self hr
  have hvH : ∀ k, Hinf (fun x => (hat adf acf).at r k x - X₀.a k x) := fun k =>
    (h.path_hat.a k).slice hT r hrI
  have hwH : Hinf (sl (pert X₀ ψ) r) := h.path_hat.φ.slice hT r hrI
  rw [forcing_slice hT h hr J]
  refine hCg M X₀ ((hat adf acf).at r) (fun k x => (hat adf acf).at r k x - X₀.a k x)
    (fun x => higgsV lam φ (r, x)) (sl (pert X₀ ψ) r) (covSum N (hat adf acf) (pert X₀ ψ) r)
    (topNorm N X₀ (hat adf acf) r) h.back hcov (fun k x => by ring) hvH hvg
    ((hinfPath_higgsV hT h.back h.path).slice hT r hrI) hg0n hwH ?_
    (fun n hn => jet_le_covSum hn _ _ r) hXr le_rfl
    (ENNReal.sum_lt_top.2 fun k _ => hinf_gradNorm_lt_top (hvH k) _) J hJ
  intro n h1 h2
  have e1 : (fun x => X₀.φ x + sl (pert X₀ ψ) r x) = sl ψ r := by
    funext x
    simp only [pert, sl]
    ring
  rw [e1]
  exact hψ n h1 h2

/-! ### The energy estimate and the Gronwall argument -/

/-- The triangle inequality for the right-hand side `∑ c_τ f_τ - G` of the equation. -/
private theorem eLpNorm_sum_sub_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → Plane → ℂ)
    (G : Plane → ℂ) {K C : ℝ≥0} {X Y : ℝ≥0∞} (hf : ∀ τ ∈ s, eLpNorm (f τ) 2 volume ≤ K * X)
    (hG : eLpNorm G 2 volume ≤ C * (1 + X + Y)) :
    eLpNorm (fun x => (∑ τ ∈ s, c τ * f τ x) - G x) 2 volume ≤
      (((∑ τ ∈ s, ‖c τ‖₊) * K + C : ℝ≥0) : ℝ≥0∞) * (1 + X + Y) := by
  refine (eLpNorm_sub_le one_le_two).trans ?_
  have hsum : eLpNorm (fun x => ∑ τ ∈ s, c τ * f τ x) 2 volume ≤
      ((∑ τ ∈ s, ‖c τ‖₊) * K : ℝ≥0) * X := by
    have e1 : (fun x => ∑ τ ∈ s, c τ * f τ x) = ∑ τ ∈ s, fun x => c τ * f τ x := by
      funext x; simp
    rw [e1]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun τ hτ => ?_
    have e2 : (fun x => c τ * f τ x) = c τ • f τ := rfl
    rw [e2, eLpNorm_const_smul, mul_assoc]
    exact mul_le_mul' le_rfl (hf τ hτ)
  refine (add_le_add hsum hG).trans ?_
  rw [ENNReal.coe_add, add_mul (((_ : ℝ≥0) : ℝ≥0∞))]
  exact add_le_add (mul_le_mul' le_rfl (le_add_self.trans le_self_add)) le_rfl

/-- The `L²` energy estimate for all `𝐃_J u`, summed over `|J| ≤ N`. -/
private theorem covSum_integral_le {N : ℕ} {T : ℝ} (hT : 0 < T) {A : Pot}
    (hA : ∀ k, CbPath T (A k)) {u : HPlane → ℂ} (hu : HinfPath T u) {V : HPlane → ℝ}
    (hV : CbPath T V) {Y : ℝ → ℝ≥0∞} {kap : List (Fin 2) → ℝ≥0}
    (hR : ∀ r ∈ Ioo 0 T, ∀ J : List (Fin 2), J.length ≤ N →
      eLpNorm (fun x => schrOp A V (covP A u J) (r, x)) 2 volume ≤
        kap J * (1 + covSum N A u r + Y r)) :
    ∀ s ∈ Icc 0 T, covSum N A u s ≤ covSum N A u 0 +
      ((∑ n ∈ Finset.range (N + 1), ∑ J : Fin n → Fin 2, kap (List.ofFn J) : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ r in Ioo 0 s, (1 + covSum N A u r + Y r) := by
  intro s hs
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hone : ∀ J : List (Fin 2), J.length ≤ N →
      eLpNorm (fun x => covP A u J (s, x)) 2 volume ≤
        eLpNorm (fun x => covP A u J (0, x)) 2 volume +
          kap J * ∫⁻ r in Ioo 0 s, (1 + covSum N A u r + Y r) := by
    intro J hJ
    have h1 := schrodinger_energy hT hA (hinfPath_covP hT hA hu J) hV
      (R := fun q => schrOp A V (covP A u J) q) (fun _ _ => rfl) 0 h0T s hs
    refine h1.trans (add_le_add le_rfl ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    exact hR r ⟨hr.1, hr.2.trans_le hs.2⟩ J hJ
  have hXW : ∀ r, covSum N A u r = ∑ n ∈ Finset.range (N + 1), ∑ J : Fin n → Fin 2,
      eLpNorm (fun x => covP A u (List.ofFn J) (r, x)) 2 volume := fun r =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun J _ => by
      beta_reduce
      rw [iterCovD_slice_covP]
  conv_lhs => rw [hXW s]
  conv_rhs => arg 1; rw [hXW 0]
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => hone _ ?_
  rw [List.length_ofFn]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)

/-- `X(r)` is finite and continuous in `r ∈ [0, T]`, as a real function. -/
private theorem covSum_eq_ofReal (N : ℕ) {T : ℝ} (hT : 0 < T) {A : Pot}
    (hA : ∀ k, CbPath T (A k)) {u : HPlane → ℂ} (hu : HinfPath T u) :
    ∃ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) ∧ (∀ r, 0 ≤ z r) ∧
      ∀ r ∈ Icc 0 T, covSum N A u r = ENNReal.ofReal (z r) := by
  set W : List (Fin 2) → HPlane → ℂ := covP A u with hW
  have hWP : ∀ J, HinfPath T (W J) := hinfPath_covP hT hA hu
  refine ⟨fun r => ∑ n ∈ Finset.range (N + 1), ∑ J : Fin n → Fin 2,
      l2N fun x => W (List.ofFn J) (r, x),
    continuousOn_finsetSum _ fun n _ => continuousOn_finsetSum _ fun J _ =>
      HinfPath.continuousOn_l2N hT (hWP _),
    fun r => Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun J _ => l2N_nonneg _,
    fun r hr => ?_⟩
  have hmem : ∀ J, MemLp (fun x => W J (r, x)) 2 volume := fun J =>
    ((hWP J).slice hT r hr).2 []
  unfold covSum
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => Finset.sum_nonneg fun J _ => l2N_nonneg _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun J _ => l2N_nonneg _]
  refine Finset.sum_congr rfl fun J _ => ?_
  beta_reduce
  rw [ofReal_l2N (hmem _), iterCovD_slice_covP]

/-- `∫_0^T (1 + W) ≤ 2 S + C²` if `∫_0^T W² ≤ C²` and `T ≤ S`. -/
private theorem lintegral_one_add_le {W : ℝ → ℝ≥0∞} {T S : ℝ} {C : ℝ≥0} (hTS : T ≤ S)
    (hsq : ∫⁻ r in Ioo 0 T, W r ^ 2 ≤ (C : ℝ≥0∞) ^ 2) :
    ∫⁻ r in Ioo 0 T, (1 + W r) ≤ ((S.toNNReal + C ^ 2 + S.toNNReal : ℝ≥0) : ℝ≥0∞) := by
  set σ : ℝ≥0 := S.toNNReal with hσ
  have h1 : ∀ y : ℝ≥0∞, y ≤ y ^ 2 + 1 := by
    intro y
    rcases le_total y 1 with h | h
    · exact h.trans le_add_self
    · exact (le_self_pow h two_ne_zero).trans le_self_add
  have hvol : ∫⁻ _r in Ioo 0 T, (1 : ℝ≥0∞) ≤ σ := by
    rw [setLIntegral_one, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_le_ofReal hTS
  have h2 : ∫⁻ r in Ioo 0 T, W r ≤ (C : ℝ≥0∞) ^ 2 + σ := by
    refine (lintegral_mono fun r => h1 (W r)).trans ?_
    rw [lintegral_add_right _ measurable_const]
    exact add_le_add hsq hvol
  rw [lintegral_add_left measurable_const]
  refine (add_le_add hvol h2).trans_eq ?_
  simp only [ENNReal.coe_add, ENNReal.coe_pow, add_assoc]

/-- Gronwall's lemma: `X(t) ≤ X(0) + κ ∫_0^t (1 + X + Y)` with `∫_0^T (1 + Y) ≤ Λ` gives
`X(t) ≤ (X(0) + κ Λ) e^{κ S}`. -/
private theorem affine_gronwall {X Y W : ℝ → ℝ≥0∞} {z : ℝ → ℝ} {T S : ℝ} {κ Λ : ℝ≥0}
    (hT : 0 ≤ T) (hTS : T ≤ S) (hzc : ContinuousOn z (Icc 0 T)) (hz0 : ∀ r, 0 ≤ z r)
    (hXz : ∀ r ∈ Icc 0 T, X r = ENNReal.ofReal (z r))
    (hXint : ∀ s ∈ Icc 0 T, X s ≤ X 0 + κ * ∫⁻ r in Ioo 0 s, (1 + X r + Y r))
    (hYW : ∀ r, Y r ≤ W r) (hW1 : ∫⁻ r in Ioo 0 T, (1 + W r) ≤ Λ) :
    ∀ t ∈ Icc 0 T, X t ≤ (X 0 + κ * Λ) * (Real.exp ((κ : ℝ) * S.toNNReal)).toNNReal := by
  intro t ht
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set α : ℝ≥0∞ := X 0 + κ * Λ with hα
  have hα' : α < ⊤ := ENNReal.add_lt_top.2
    ⟨(hXz 0 h0T).trans_lt ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top⟩
  have hXz' : ∀ s ∈ Icc 0 T, z s ≤ α.toReal + κ * ∫ r in (0 : ℝ)..s, z r := by
    intro s hs
    have hsub : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hs.2
    have hzi : IntegrableOn z (Ioo 0 s) :=
      ((hzc.mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hIz : ∫⁻ r in Ioo 0 s, X r = ENNReal.ofReal (∫ r in (0 : ℝ)..s, z r) := by
      rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hzi (Eventually.of_forall hz0)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun r hr =>
        hXz r (Ioo_subset_Icc_self (hsub hr))
    have hXm : AEMeasurable X (volume.restrict (Ioo 0 s)) := by
      refine (hzi.aemeasurable.ennreal_ofReal).congr ?_
      exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr =>
        (hXz r (Ioo_subset_Icc_self (hsub hr))).symm)
    have h1 : ∫⁻ r in Ioo 0 s, (1 + X r + Y r) ≤ Λ + ∫⁻ r in Ioo 0 s, X r := by
      have h2 : ∫⁻ r in Ioo 0 s, (1 + X r + Y r) ≤ ∫⁻ r in Ioo 0 s, (X r + (1 + W r)) := by
        refine lintegral_mono fun r => ?_
        rw [add_comm (1 : ℝ≥0∞), add_assoc]
        exact add_le_add le_rfl (add_le_add le_rfl (hYW r))
      rw [lintegral_add_left' hXm] at h2
      rw [add_comm (Λ : ℝ≥0∞)]
      exact h2.trans (add_le_add le_rfl ((lintegral_mono_set hsub).trans hW1))
    have h3 : X s ≤ α + κ * ENNReal.ofReal (∫ r in (0 : ℝ)..s, z r) := by
      refine (hXint s hs).trans ?_
      rw [hα, add_assoc, ← mul_add, ← hIz]
      exact add_le_add le_rfl (mul_le_mul' le_rfl h1)
    have hI0 : 0 ≤ ∫ r in (0 : ℝ)..s, z r :=
      intervalIntegral.integral_nonneg hs.1 fun r _ => hz0 r
    have h4 : κ * ENNReal.ofReal (∫ r in (0 : ℝ)..s, z r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hα'.ne, h4⟩) h3
    rw [ENNReal.toReal_add hα'.ne h4, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI0,
      hXz s hs, ENNReal.toReal_ofReal (hz0 s)] at h5
    simpa using h5
  have hgr := gronwall_integral hzc hT κ.2 hXz' t ht
  rw [hXz t ht]
  have h1 : z t ≤ α.toReal * Real.exp ((κ : ℝ) * S.toNNReal) := by
    refine hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg)
    refine mul_le_mul_of_nonneg_left ?_ κ.2
    exact ht.2.trans (hTS.trans (Real.le_coe_toNNReal S))
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hα'.ne]
  rfl

/-! ### The norms of the potential difference and of the perturbation -/

/-- A bound of `∑_k ‖v_k‖_{H^N}` bounds every derivative of order `≤ N` of every `v_k`. -/
private theorem gradNorm_le_of_sum_hNorm {N : ℕ} {v : Fin 2 → Plane → ℝ} {C : ℝ≥0∞}
    (h : ∑ k, hNorm N (v k) ≤ C) (k : Fin 2) (n : ℕ) (hn : n ≤ N) : gradNorm n 2 (v k) ≤ C := by
  have h1 : gradNorm n 2 (v k) ≤ hNorm N (v k) :=
    Finset.single_le_sum (f := fun n => gradNorm n 2 (v k)) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  refine h1.trans (le_trans ?_ h)
  exact Finset.single_le_sum (f := fun k => hNorm N (v k)) (fun _ _ => zero_le)
    (Finset.mem_univ k)

/-- Equivalence of the `H^N` norm with the covariant norm `∑_{n ≤ N} ‖𝐃_b^{(n)} w‖_{L²}`, when
`b - Å` is bounded in `H^N`. -/
private theorem jets_equiv (N : ℕ) (hN : 3 ≤ N) : ∃ Cq : ℝ≥0 → ℝ≥0 → ℝ≥0, ∀ (M C : ℝ≥0)
    (X₀ : FEConfig) (b : Fin 2 → Plane → ℝ) (w : Plane → ℂ), IsBackground X₀ →
    covEnergy N (conn X₀.a) X₀.φ ≤ M → (∀ k, Hinf fun x => b k x - X₀.a k x) → Hinf w →
    ∑ k, hNorm N (fun x => b k x - X₀.a k x) ≤ C →
    ∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn b) e J w) n 2 ≤
        Cq M C * hNorm N w ∧
      hNorm N w ≤
        Cq M C * ∑ n ∈ Finset.range (N + 1), jetNorm (fun J => iterCovD (conn b) e J w) n 2 := by
  obtain ⟨Cb, hCb⟩ := background_bound N (by omega)
  obtain ⟨Cq, hCq⟩ := iterate_equiv N (by omega)
  refine ⟨fun M C => Cq (Cb M + C), fun M C X₀ b w hb hcov hv hw hvC => ?_⟩
  refine (hCq (Cb M + C) X₀ b w hb hv hw ?_).1
  rw [ENNReal.coe_add]
  refine add_le_add (le_trans (Finset.sum_le_sum fun k _ => add_le_add le_rfl
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by omega))))
    (hCb M X₀ hb hcov)) (le_trans (Finset.sum_le_sum fun k _ => ?_) hvC)
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-! ### The affine bound -/

/-- Affine bounds for the scalar field on `[0, T]`, `T ≤ S`. -/
theorem scalar_affine_soft (N : ℕ) (hN : 3 ≤ N) (lam S : ℝ) : ∃ C : ℝ≥0 → ℝ≥0,
    ∀ (M : ℝ≥0) (T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < T → T ≤ S →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → covEnergy N (conn aI) φI ≤ M →
      covEnergy (N + 2) (conn X₀.a) X₀.φ + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M →
      (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ M) →
      (∀ t ∈ Icc 0 T, magEnergy N ((hat adf acf).at t) (sl ψ t) ≤ M) →
      ∀ t ∈ Icc 0 T, hNorm N (fun x => sl ψ t x - X₀.φ x) ≤
        C M * (1 + hNorm N fun x => φI x - X₀.φ x) := by
  obtain ⟨C1, hC1⟩ := conn_affine_soft N hN lam S
  obtain ⟨Cf, hCf⟩ := field_bounds N hN
  obtain ⟨Cq, hCq⟩ := jets_equiv N hN
  obtain ⟨K1, hK1⟩ := commutator_term_le N hN lam
  obtain ⟨Cg, hCg⟩ := forcing_slice_le N hN lam
  choose c hcA hc using perturbation_high
  set F3 : ℝ≥0 → ℝ≥0 := fun M => (2 ^ N * 3 + ‖lam‖₊) * Cf M with hF3
  set M' : ℝ≥0 → ℝ≥0 := fun M => M + C1 M + F3 M + 1 with hM'
  set kap : ℝ≥0 → List (Fin 2) → ℝ≥0 := fun M J =>
    (∑ τ ∈ (c J).support, ‖c J τ‖₊) * K1 (Cf M) + Cg (M' M) with hkap
  set κ : ℝ≥0 → ℝ≥0 := fun M =>
    ∑ n ∈ Finset.range (N + 1), ∑ J : Fin n → Fin 2, kap M (List.ofFn J) with hκ
  set Λ : ℝ≥0 → ℝ≥0 := fun M => S.toNNReal + C1 M ^ 2 + S.toNNReal with hΛ
  set E : ℝ≥0 → ℝ≥0 := fun M => (Real.exp ((κ M : ℝ) * S.toNNReal)).toNNReal with hE
  refine ⟨fun M => Cq M (C1 M) * (Cq M (C1 M) + κ M * Λ M) * E M,
    fun M T X₀ aI φI a adf acf φ ψ hT hTS h hG hdata hen hen' t ht => ?_⟩
  -- Step 1: the bounds of the data, of the potential and of the fields
  have hcov2 : covEnergy (N + 2) (conn X₀.a) X₀.φ ≤ M := le_self_add.trans hdata
  have hcovN : covEnergy N (conn X₀.a) X₀.φ ≤ M := (covEnergy_mono (by omega) _ _).trans hcov2
  have hdata' : covEnergy N (conn X₀.a) X₀.φ + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M :=
    (add_le_add (covEnergy_mono (by omega) _ _) le_rfl).trans hdata
  obtain ⟨hvb, hvL⟩ := hC1 M T X₀ aI φI a adf acf φ ψ hT hTS h hG hdata' hen
  obtain ⟨hGn, hρn, hKn⟩ := hCf M T X₀ aI φI a φ hT h.back h.path hG hen
  have d : FieldData N lam T X₀ aI φI a adf acf φ ψ (Cf M) := ⟨hT, h, hGn, hρn, hKn⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  set A := hat adf acf with hAdef
  set u : HPlane → ℂ := pert X₀ ψ with hudef
  set V := higgsV lam φ with hVdef
  have hu : HinfPath T u := h.path_hat.φ
  have hA : ∀ k, CbPath T (A k) := (IsAffinePath.fields hT h.back h.path_hat).1
  have hV : CbPath T V := (hinfPath_higgsV hT h.back h.path).cb hT
  obtain ⟨z, hzc, hz0, hXz⟩ := covSum_eq_ofReal N hT hA hu
  set X : ℝ → ℝ≥0∞ := covSum N A u with hX
  set Y : ℝ → ℝ≥0∞ := topNorm N X₀ A with hY
  have hXt : ∀ r ∈ Icc 0 T, X r < ⊤ := fun r hr => by
    rw [hXz r hr]; exact ENNReal.ofReal_lt_top
  set v : ℝ → Fin 2 → Plane → ℝ := fun r k x => A.at r k x - X₀.a k x with hv
  have hvH : ∀ r ∈ Icc 0 T, ∀ k, Hinf (v r k) := fun r hr k => (h.path_hat.a k).slice hT r hr
  have hvg : ∀ r ∈ Icc 0 T, ∀ k, ∀ n ≤ N, gradNorm n 2 (v r k) ≤ C1 M := fun r hr =>
    gradNorm_le_of_sum_hNorm (hvb r hr)
  have hM1 : M ≤ M' M := le_self_add.trans (le_self_add.trans le_self_add)
  have hg0n : ∀ r ∈ Ioo 0 T, ∀ n ≤ N, gradNorm n 2 (fun x => V (r, x)) ≤ M' M := by
    intro r hr n hn
    obtain ⟨P, _, hPe, hP⟩ := commField_bounds (lam := lam) h hT hN hGn hρn hKn 3
    have e1 : (fun x => V (r, x)) = fun x => P (r, x) := funext fun x => hPe ⟨hr, mem_univ x⟩
    rw [e1]
    refine ((hP r hr).2 n (by simpa using hn)).trans (ENNReal.coe_le_coe.2 ?_)
    exact le_add_self.trans le_self_add
  have hψ : ∀ r ∈ Icc 0 T, ∀ n, 1 ≤ n → n ≤ N →
      jetNorm (fun J => iterCovD (conn (A.at r)) e J (sl ψ r)) n 2 ≤ M' M := by
    intro r hr n h1 h2
    have h3 : jetNorm (fun J => iterCovD (conn (A.at r)) e J (sl ψ r)) n 2 ^ 2 ≤ M := by
      refine le_trans ?_ (hen' r hr)
      refine le_add_left ?_
      exact Finset.single_le_sum
        (f := fun n => jetNorm (fun J => iterCovD (conn (A.at r)) e J (sl ψ r)) n 2 ^ 2)
        (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨h1, h2⟩)
    refine (le_succ_of_sq_le h3).trans (ENNReal.coe_le_coe.2 ?_)
    exact add_le_add (le_self_add.trans le_self_add) le_rfl
  -- Step 2: the equation for `𝐃_J u`: commutator terms and forcing term
  have hR : ∀ r ∈ Ioo 0 T, ∀ J : List (Fin 2), J.length ≤ N →
      eLpNorm (fun x => schrOp A V (covP A u J) (r, x)) 2 volume ≤
        kap M J * (1 + X r + Y r) := by
    intro r hr J hJ
    have hrI := Ioo_subset_Icc_self hr
    have eR : (fun x => schrOp A V (covP A u J) (r, x)) = fun x =>
        (∑ τ ∈ (c J).support, c J τ * τ.eval A V u (r, x)) -
          iterCovD (spConn A) ex J (fun q => covLap (spConn A) ex (fun q => X₀.φ q.2) q +
            ((sdiv A q + V q : ℝ) : ℂ) * X₀.φ q.2) (r, x) := by
      funext x
      have hzm : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
      rw [← schrOp_congr (isOpen_slab_picard T) (iterCovD_eqOn_covP hT hA hu J) hzm]
      exact hc J lam T X₀ aI φI a adf acf φ ψ h (r, x) hzm
    rw [eR]
    refine eLpNorm_sum_sub_le (c J).support (c J) (fun τ x => τ.eval A V u (r, x)) _
      (fun τ hτ => hK1 T X₀ aI φI a adf acf φ ψ (Cf M) d r hr J hJ τ (hcA J τ hτ) (hXt r hrI)) ?_
    exact hCg (M' M) T X₀ aI φI a adf acf φ ψ hT h r hr
      (hcov2.trans (ENNReal.coe_le_coe.2 hM1))
      (fun k n hn => (hvg r hrI k n hn).trans (ENNReal.coe_le_coe.2
        (le_add_self.trans (le_self_add.trans le_self_add))))
      (hg0n r hr) (hψ r hrI) (hXt r hrI) J hJ
  -- Step 3: the energy estimate
  have hXint : ∀ s ∈ Icc 0 T, X s ≤ X 0 + κ M * ∫⁻ r in Ioo 0 s, (1 + X r + Y r) :=
    covSum_integral_le hT hA hu hV hR
  -- Step 4: Gronwall, using that the top order norm of the potential is square integrable
  set Wt : ℝ → ℝ≥0∞ := fun r => ∑ k, hNorm (N + 1) (v r k) with hWt
  have hYW : ∀ r, Y r ≤ Wt r := fun r => Finset.sum_le_sum fun k _ =>
    Finset.single_le_sum (f := fun n => gradNorm n 2 (v r k)) (fun _ _ => zero_le)
      (Finset.self_mem_range_succ (N + 1))
  have hsq : ∫⁻ r in Ioo 0 T, Wt r ^ 2 ≤ (C1 M : ℝ≥0∞) ^ 2 := by
    have h1 := ENNReal.rpow_le_rpow hvL (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul] at h1
    norm_num at h1
    simp only [hWt, Fin.sum_univ_two]
    exact h1
  have hXE : X t ≤ (X 0 + κ M * Λ M) * E M :=
    affine_gronwall hT.le hTS hzc hz0 hXz hXint hYW (lintegral_one_add_le hTS hsq) t ht
  -- Step 5: return to the flat norms by the equivalence of norms
  have heq := fun r (hr : r ∈ Icc 0 T) => hCq M (C1 M) X₀ (A.at r) (sl u r) h.back hcovN
    (hvH r hr) (hu.slice hT r hr) (hvb r hr)
  set h0 : ℝ≥0∞ := hNorm N fun x => φI x - X₀.φ x with hh0
  have hX0 : X 0 ≤ Cq M (C1 M) * h0 := by
    have e1 : sl u 0 = fun x => φI x - X₀.φ x := by
      funext x
      simp only [sl, hudef, pert, h.iterate.init_ψ]
    rw [hh0, ← e1]
    exact (heq 0 h0T).1
  have hfin := (heq t ht).2
  have e2 : (fun x => sl ψ t x - X₀.φ x) = sl u t := rfl
  rw [e2]
  refine hfin.trans ?_
  change (Cq M (C1 M) : ℝ≥0∞) * X t ≤ _
  refine (mul_le_mul' le_rfl (hXE.trans
    (mul_le_mul' (add_le_add hX0 le_rfl) le_rfl))).trans ?_
  have h1 : (Cq M (C1 M) : ℝ≥0∞) * h0 + κ M * Λ M ≤
      (Cq M (C1 M) + κ M * Λ M) * (1 + h0) := by
    rw [mul_add, mul_one, add_mul (Cq M (C1 M) : ℝ≥0∞),
      add_comm ((Cq M (C1 M) : ℝ≥0∞) * h0)]
    exact add_le_add le_add_self le_self_add
  refine (mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_add]
  ring

/-- Proposition C.6, (C.19): the affine bound for the scalar field, with the summand `1` that is
missing in the paper. -/
theorem iterate_scalar_affine (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∃ C : ℝ → ℝ≥0 → ℝ≥0, ∀ (E T : ℝ) (K : ℝ≥0) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ)
      (φI : Plane → ℂ) (a adf acf : Pot) (φ ψ : HPlane → ℂ), 0 < E → T ≤ T₀ E →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → covEnergy N (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      covEnergy (N + 2) (conn X₀.a) X₀.φ + ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ K →
      ∀ t ∈ Icc 0 T, hNorm N (fun x => sl ψ t x - X₀.φ x) ≤
        C E K * (1 + hNorm N fun x => φI x - X₀.φ x) := by
  obtain ⟨T₀, hT₀, hen⟩ := iterate_energy N hN lam
  obtain ⟨C, hC⟩ := scalar_affine_soft N hN lam 1
  refine ⟨fun E => min (T₀ E) 1, fun E => lt_min (hT₀ E) one_pos,
    fun E K => C ((2 * E).toNNReal + K) + 1,
    fun E T K X₀ aI φI a adf acf φ ψ hE hTT h hG hprev hdata t ht => ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · have ht0 : t = 0 := le_antisymm (ht.2.trans hT) ht.1
    have e1 : (fun x => sl ψ t x - X₀.φ x) = fun x => φI x - X₀.φ x := by
      funext x
      simp only [sl, ht0, h.iterate.init_ψ]
    rw [e1]
    refine le_add_self.trans (le_mul_of_one_le_left zero_le ?_)
    rw [ENNReal.coe_add, ENNReal.coe_one]
    exact le_add_self
  set M : ℝ≥0 := (2 * E).toNNReal + K with hM
  have h2E : ENNReal.ofReal (2 * E) ≤ M := by
    rw [hM, ENNReal.coe_add]
    exact le_self_add
  have hGM : covEnergy N (conn aI) φI ≤ M :=
    hG.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans h2E)
  have hdM : covEnergy (N + 2) (conn X₀.a) X₀.φ +
      ∑ k, hNorm N (fun x => aI k x - X₀.a k x) ≤ M := by
    refine hdata.trans (ENNReal.coe_le_coe.2 ?_)
    exact le_add_self
  have hnew := hen E T X₀ aI φI a adf acf φ ψ hE (hTT.trans (min_le_left _ _)) h hG hprev
  refine (hC M T X₀ aI φI a adf acf φ ψ hT (hTT.trans (min_le_right _ _)) h hGM hdM
    (fun s hs => (hprev s hs).trans h2E) (fun s hs => (hnew s hs).trans h2E) t ht).trans ?_
  exact mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl

end Magnetic
