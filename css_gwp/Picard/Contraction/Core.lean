module

public import css_gwp.Picard.Contraction.Scalar
import css_gwp.Picard.Differences
import css_gwp.Picard.Fields

/-!
# The difference estimate on time slices

Lemma C.10 of the paper, for iterates with different data, with the covariant derivatives taken on
the time slices, so that it holds on the closed time interval.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

/-! ### Passing to the end points -/

/-- A bound on `(0, T)` holds on `[0, T]` for a quantity which is Lipschitz continuous from
above. -/
theorem le_closed_of_lip {T : ℝ} (hT : 0 < T) {G : ℝ → ℝ≥0∞} {B : ℝ≥0∞} {L : ℝ≥0}
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, G t ≤ G s + L * ENNReal.ofReal |t - s|)
    (hB : ∀ s ∈ Ioo 0 T, G s ≤ B) : ∀ t ∈ Icc 0 T, G t ≤ B := by
  intro t ht
  have hcl : t ∈ closure (Ioo (0 : ℝ) T) := by rwa [closure_Ioo hT.ne]
  have : (𝓝[Ioo (0 : ℝ) T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hlim : Tendsto (fun s => B + L * ENNReal.ofReal |t - s|) (𝓝[Ioo (0 : ℝ) T] t) (𝓝 B) := by
    have h0 : Tendsto (fun s => ENNReal.ofReal |t - s|) (𝓝 t) (𝓝 0) := by
      have : Continuous fun s => ENNReal.ofReal |t - s| :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using this.tendsto t
    have h1 := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) h0 (Or.inr ENNReal.coe_ne_top)
    have h2 := (tendsto_const_nhds (x := B)).add h1
    rw [mul_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (h s (Ioo_subset_Icc_self hs) t ht).trans (add_le_add (hB s hs) le_rfl)

/-- The `L²` norm of a path is Lipschitz continuous in time. -/
theorem path_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    {f : HPlane → F} (hf : HinfPath T f) : ∃ L : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤
        eLpNorm (fun x : Plane => f (s, x)) 2 volume + L * ENNReal.ofReal |t - s| := by
  obtain ⟨L, hL⟩ := HinfPath.lipschitz hT hf 0
  refine ⟨L, fun s hs t ht => ?_⟩
  have h := hL s hs t ht
  have e0 : hNorm 0 (fun x : Plane => f (t, x) - f (s, x)) =
      eLpNorm (fun x : Plane => f (t, x) - f (s, x)) 2 volume := by
    simp [hNorm, gradNorm_zero']
  rw [e0] at h
  have e1 : (fun x : Plane => f (t, x)) =
      (fun x => f (s, x)) + fun x => f (t, x) - f (s, x) := by
    funext x
    simp
  rw [e1]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl h)

/-! ### The commutator difference -/

/-- The commutator term is smooth. -/
theorem contDiffOn_schrComm {Ω : Set HPlane} (hΩ : IsOpen Ω) {a : Pot} {V : HPlane → ℝ}
    {ψ : HPlane → ℂ} (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (k : Fin 2) : ContDiffOn ℝ ∞ (schrComm a V k ψ) Ω := by
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HPlane → F},
      ContDiffOn ℝ ∞ f Ω → ∀ v : HPlane, ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) Ω :=
    fun hf v => (hf.fderiv_of_isOpen hΩ (m := ∞) le_rfl).clm_apply contDiffOn_const
  have hofR : ∀ {f : HPlane → ℝ}, ContDiffOn ℝ ∞ f Ω →
      ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) Ω := fun hf =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hA : ContDiffOn ℝ ∞ (dtConn a) Ω := by
    have hs : ContDiffOn ℝ ∞ (sdiv a) Ω := by
      have h : ContDiffOn ℝ ∞ (fun z => ∑ j, fderiv ℝ (a j) z (ex j)) Ω :=
        ContDiffOn.sum fun j _ => hd (ha j) (ex j)
      refine h.congr fun z hz => sdiv_eq_sum_fderiv fun j => ?_
      exact ((ha j).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    exact (hs.smul contDiffOn_const).add (contDiffOn_spConn ha)
  have hsp : ContDiffOn ℝ ∞ (spConn a) Ω := contDiffOn_spConn ha
  have hcurv : ∀ {A : HPlane → HPlane →L[ℝ] ℝ}, ContDiffOn ℝ ∞ A Ω → ∀ v w : HPlane,
      ContDiffOn ℝ ∞ (curv A v w) Ω := fun hA v w =>
    (hd (hA.clm_apply contDiffOn_const) v).sub (hd (hA.clm_apply contDiffOn_const) w)
  have hcov : ∀ j : Fin 2, ContDiffOn ℝ ∞ (covD (spConn a) (ex j) ψ) Ω := fun j =>
    (hd hψ (ex j)).sub ((contDiffOn_const.mul (hofR (hsp.clm_apply contDiffOn_const))).mul hψ)
  refine (((hofR (hcurv hA es (ex k))).mul hψ).add (ContDiffOn.sum fun j _ => ?_)).sub
    ((hofR (hd hV (ex k))).mul hψ)
  exact ((contDiffOn_const.mul (hofR (hcurv hsp (ex k) (ex j)))).mul (hcov j)).add
    ((contDiffOn_const.mul (hofR (hd (hcurv hsp (ex k) (ex j)) (ex j)))).mul hψ)


/-! ### The steps of the difference estimate -/

variable {lam T M N : ℝ} {X₀ : FEConfig} {aI bI : Fin 2 → Plane → ℝ} {φI χI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}

/-- The difference `𝐃_j ψ - 𝐃_j θ` of the covariant derivatives of the new iterates, as a path. -/
private noncomputable def covDiff (adf acf bdf bcf : Pot) (ψ θ : HPlane → ℂ) (j : Fin 2) :
    HPlane → ℂ := fun z =>
  (Magnetic.sderiv j ψ z - Complex.I * (hat adf acf j z : ℂ) * ψ z) -
    (Magnetic.sderiv j θ z - Complex.I * (hat bdf bcf j z : ℂ) * θ z)

private theorem hinfPath_covDiff
    (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) (j : Fin 2) :
    HinfPath T (covDiff adf acf bdf bcf ψ θ j) :=
  ((P.step.path_hat.fields P.pos P.step.back).2.2.2.2.2.1 j).sub
    ((P.step'.path_hat.fields P.pos P.step'.back).2.2.2.2.2.1 j)

private theorem covDiff_eq
    (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) (j : Fin 2) {r : ℝ}
    (hr : r ∈ Ioo 0 T) (x : Plane) : covDiff adf acf bdf bcf ψ θ j (r, x) =
      covD (spConn (hat adf acf)) (ex j) ψ (r, x) -
        covD (spConn (hat bdf bcf)) (ex j) θ (r, x) := by
  simp only [covDiff, covD, spConn_ex, Magnetic.sderiv,
    fderiv_slice_slab P.step.contDiffOn_new hr, fderiv_slice_slab P.step'.contDiffOn_new hr]

/-- A covariant derivative of a smooth function is smooth on the slab. -/
private theorem contDiffOn_covD_spConn {p : Pot} {f : HPlane → ℂ}
    (hp : ∀ k, ContDiffOn ℝ ∞ (p k) (slab T)) (hf : ContDiffOn ℝ ∞ f (slab T)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (covD (spConn p) (ex j) f) (slab T) := by
  have hΩ := isOpen_slab_picard T
  have e1 : covD (spConn p) (ex j) f =
      fun z => fderiv ℝ f z (ex j) - Complex.I * (p j z : ℂ) * f z := by
    funext z
    rw [covD, spConn_ex]
  rw [e1]
  exact ((hf.fderiv_of_isOpen hΩ (m := ∞) le_rfl).clm_apply contDiffOn_const).sub
    ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hp j))).mul hf)

/-- The bounds of the potentials: `Q` controls `div Â - div B̂` and is integrable in time, and
`Â - B̂` is bounded in `L⁴`. -/
private structure PotBnd (c W T : ℝ) (adf acf bdf bcf : Pot) (D D₀ : ℝ≥0∞) (Q : ℝ → ℝ≥0∞) :
    Prop where
  meas : Measurable Q
  int : ∫⁻ r in Ioo 0 T, Q r ≤ ENNReal.ofReal c * (D₀ + ENNReal.ofReal T * D)
  div : ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => sdiv (hat adf acf) (r, x) -
    sdiv (hat bdf bcf) (r, x)) 2 volume ≤ Q r
  l4 : ∀ r ∈ Ioo 0 T, ∀ j, eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 4 volume ≤
    ENNReal.ofReal c * (D₀ + D + Q r)
  l4W : ∀ r ∈ Ioo 0 T, ∀ j, eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 4 volume ≤
    ENNReal.ofReal W

/-- The energy estimate for the difference `ψ - θ` of the scalar fields. -/
private theorem scalar_diff_le
    (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) {D D₀ : ℝ≥0∞}
    (hS : Small T aI φI a φ bI χI b χ D D₀) {c W : ℝ} (hc : 0 ≤ c) (hW : 0 ≤ W)
    {Q : ℝ → ℝ≥0∞} (hQ : PotBnd c W T adf acf bdf bcf D D₀ Q)
    (hn' : ∀ r ∈ Ioo 0 T, SliceBnd M (hat bdf bcf) θ r) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => ψ (t, x) - θ (t, x)) 2 volume ≤
      eLpNorm (fun x => φI x - χI x) 2 volume +
        ENNReal.ofReal ((2 * M + 2 * ((M * W + 2 * M) * c) + |lam| * M ^ 2) * (1 + c)) *
          (D₀ + ENNReal.ofReal T * D) := by
  set u : HPlane → ℂ := fun z => ψ z - θ z with hu
  have hup : HinfPath T u := (P.step.path_hat.φ.sub P.step'.path_hat.φ).congr fun z _ => by
    simp only [hu]
    ring
  have hu0 : eLpNorm (fun x : Plane => u (0, x)) 2 volume ≤
      eLpNorm (fun x => φI x - χI x) 2 volume := by
    refine le_of_eq (eLpNorm_congr_ae (ae_of_all _ fun x => ?_))
    simp only [hu, (P.step.init P.pos).2, (P.step'.init P.pos).2]
  have h := P.energy_diff (f := u) (zf := θ) (C := fun _ => 0) hS hQ.meas (cw := c)
    (W := W) (B := 0) hc le_rfl hQ.int hQ.div hQ.l4 hQ.l4W hW hup
    P.step'.contDiffOn_new (fun _ _ => continuous_const)
    (fun z hz => by
      have hΩ := isOpen_slab_picard T
      have h2 : ∀ {f : HPlane → ℂ}, ContDiffOn ℝ ∞ f (slab T) → ContDiffAt ℝ 2 f z :=
        fun hf => (hf.contDiffAt (hΩ.mem_nhds hz)).of_le (by
          exact WithTop.coe_le_coe.2 le_top)
      have hd : ∀ {p : Pot}, (∀ k, ContDiffOn ℝ ∞ (p k) (slab T)) →
          ∀ k, DifferentiableAt ℝ (p k) z := fun hp k =>
        ((hp k).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have hsp : DifferentiableAt ℝ (spConn (hat adf acf)) z :=
        ((contDiffOn_spConn P.step.contDiffOn_hat).contDiffAt
          (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have s1 := schrOp_sub (V := higgsV lam φ) hsp (h2 P.step.contDiffOn_new)
        (h2 P.step'.contDiffOn_new)
      have s2 := schrOp_sub_schrOp (V := higgsV lam φ) (W := higgsV lam χ)
        (hd P.step.contDiffOn_hat) (hd P.step'.contDiffOn_hat) (h2 P.step'.contDiffOn_new)
      rw [P.step.iterate.schrodinger z hz] at s1
      rw [P.step'.iterate.schrodinger z hz, sub_zero] at s2
      rw [hu, s1, s2]
      ring)
    (fun r hr x => (hn' r hr).φ_le x) (fun r hr j => (hn' r hr).D_four j) (BS := 0) (C' := 0)
    (fun r _ => by simp) ht
  refine h.trans ?_
  rw [zero_mul, ENNReal.ofReal_zero, zero_mul, add_zero, add_zero]
  exact add_le_add hu0 le_rfl

/-- The Gauss tension field and its gradient are bounded if its derivatives of order `≤ 3` are. -/
private theorem gauss_sup_le : ∃ Cs : ℝ≥0, ∀ (G : Plane → ℝ) (N : ℝ), 0 ≤ N → Hinf G →
    (∀ n ≤ 3, gradNorm n 2 G ≤ ENNReal.ofReal N) → ∀ x, |G x| ≤ Cs * (3 * N) ∧
      ∀ j, |fderiv ℝ G x (e j)| ≤ Cs * (3 * N) := by
  obtain ⟨Cs, hCs⟩ := norm_le_hNorm_two
  refine ⟨Cs, fun G N hN hGb hG x => ?_⟩
  have key : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      (∀ n < 3, gradNorm n 2 f ≤ ENNReal.ofReal N) → ∀ x, |f x| ≤ Cs * (3 * N) := by
    intro f hf hfn x
    have h3 : hNorm 2 f ≤ ENNReal.ofReal (3 * N) := by
      unfold hNorm
      refine (Finset.sum_le_sum fun n hn => hfn n (Finset.mem_range.1 hn)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      rfl
    have h := hCs f hf (h3.trans_lt ENNReal.ofReal_lt_top) x
    have h' := h.trans (mul_le_mul_right h3 _)
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cs.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
    exact h'
  refine ⟨key _ hGb.1 (fun n hn => hG n (by omega)) x, fun j => ?_⟩
  refine key _ (hGb.dirD j).1 (fun n hn => ?_) x
  exact (gradNorm_fderiv_le _ j n).trans (hG (n + 1) (by omega))

/-- The `L²` norm of the difference of the commutator terms at one time. -/
private theorem commutator_diff_le : ∃ Cs : ℝ≥0, ∀ (lam T M N : ℝ) (X₀ : FEConfig)
    (aI bI : Fin 2 → Plane → ℝ) (φI χI : Plane → ℂ) (a adf acf b bdf bcf : Pot)
    (φ ψ χ θ : HPlane → ℂ) (_ : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ),
    ∀ r ∈ Ioo 0 T, SliceBnd M (hat adf acf) ψ r → ∀ (D D₀ S : ℝ≥0∞) (cu : ℝ), 0 ≤ cu →
    hNorm 1 (fun x => gaussI aI φI x - gaussI bI χI x) ≤ D₀ →
    eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume +
      ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x) -
        covD (spConn b) (ex j) χ (r, x)) 2 volume ≤ D →
    eLpNorm (fun x : Plane => ψ (r, x) - θ (r, x)) 2 volume ≤ ENNReal.ofReal cu * (D₀ + D) →
    ∑ j, eLpNorm (fun x : Plane => covDiff adf acf bdf bcf ψ θ j (r, x)) 2 volume ≤ S →
    ∀ k, eLpNorm (fun x : Plane => schrComm (hat adf acf) (higgsV lam φ) k ψ (r, x) -
        schrComm (hat bdf bcf) (higgsV lam χ) k θ (r, x)) 2 volume ≤
      ENNReal.ofReal ((9 + |lam|) * (M ^ 2 + (3 * M ^ 2 + Cs * (3 * N))) * (1 + cu)) *
          (D₀ + D) +
        ENNReal.ofReal ((9 + |lam|) * (M ^ 2 + (3 * M ^ 2 + Cs * (3 * N)))) * S := by
  obtain ⟨Cs, hCs⟩ := gauss_sup_le
  refine ⟨Cs, fun lam T M N X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P r hr hn D D₀ S cu p4
    hdata hprev hukey hvS k => ?_⟩
  have hM := P.M_nonneg
  have hN := P.N_nonneg
  have hΩ := isOpen_slab_picard T
  have hrc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
  set Cc : ℝ := (9 + |lam|) * (M ^ 2 + (3 * M ^ 2 + Cs * (3 * N))) with hCc
  have p3 : 0 ≤ Cc := by positivity
  set u : HPlane → ℂ := fun z => ψ z - θ z with hu
  have hup : HinfPath T u := (P.step.path_hat.φ.sub P.step'.path_hat.φ).congr fun z _ => by
    simp only [hu]
    ring
  set v := covDiff adf acf bdf bcf ψ θ with hv
  set C : HPlane → ℂ := fun z => schrComm (hat adf acf) (higgsV lam φ) k ψ z -
    schrComm (hat bdf bcf) (higgsV lam χ) k θ z with hC
  have hCc' : Continuous fun x : Plane => C (r, x) :=
    (contDiff_slice_slab ((contDiffOn_schrComm hΩ P.step.contDiffOn_hat
      P.step.contDiffOn_V P.step.contDiffOn_new k).sub (contDiffOn_schrComm hΩ
        P.step'.contDiffOn_hat P.step'.contDiffOn_V P.step'.contDiffOn_new k)) hr).continuous
  have hG := P.hinf_gauss_sub
  have hsup := hCs _ N hN (P.step'.datum.hinf_gaussI P.step'.back) P.gauss'
  have hpt := fun x => P.comm_sub_le (A := 3 * M ^ 2 + Cs * (3 * N)) (Cs := Cs) le_rfl
    Cs.coe_nonneg (fun x => (hsup x).1) (fun j x => (hsup x).2 j) hr hn k x
  set f0 : Plane → ℝ := fun x => ‖sl φ r x - sl χ r x‖ with hf0
  set f1 : Fin 2 → Plane → ℝ := fun j x => ‖covD (spConn a) (ex j) φ (r, x) -
    covD (spConn b) (ex j) χ (r, x)‖ with hf1
  set g0 : Plane → ℝ := fun x => ‖gaussI aI φI x - gaussI bI χI x‖ with hg0
  set g1 : Fin 2 → Plane → ℝ := fun j x =>
    ‖fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j)‖ with hg1
  set h0 : Plane → ℝ := fun x => ‖u (r, x)‖ with hh0
  set h1 : Fin 2 → Plane → ℝ := fun j x => ‖v j (r, x)‖ with hh1
  set F : Plane → ℝ := (f0 + ∑ j, f1 j) + (g0 + ∑ j, g1 j) + (h0 + ∑ j, h1 j) with hF
  have hle : ∀ x, ‖C (r, x)‖ ≤ Cc * ‖F x‖ := by
    intro x
    refine (hpt x).trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (le_abs_self _)) p3)
    simp only [hF, Pi.add_apply, Finset.sum_apply, hf0, hf1, hg0, hg1, hh0, hh1,
      covDiff_eq P _ hr x, Real.norm_eq_abs, hu, hv]
    rfl
  have hsum : ∀ (p : Plane → ℝ) (q : Fin 2 → Plane → ℝ),
      eLpNorm (p + ∑ j, q j) 2 volume ≤ eLpNorm p 2 volume + ∑ j, eLpNorm (q j) 2 volume :=
    fun p q => (eLpNorm_add_le one_le_two).trans
      (add_le_add le_rfl (eLpNorm_sum_le one_le_two))
  have hFn : eLpNorm F 2 volume ≤ D + D₀ + (ENNReal.ofReal cu * (D₀ + D) + S) := by
    rw [hF]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_add_le one_le_two).trans
      (add_le_add ?_ ?_)) ?_)
    · refine (hsum _ _).trans (le_trans ?_ hprev)
      refine add_le_add (le_of_eq (eLpNorm_norm _ ?_))
        (Finset.sum_le_sum fun j _ => le_of_eq (eLpNorm_norm _ ?_))
      · exact ((P.cont_sl hr).1.sub (P.cont_sl hr).2).aestronglyMeasurable
      · exact ((P.cont_cov hr j).1.sub (P.cont_cov hr j).2).aestronglyMeasurable
    · have hGc : ∀ j, Continuous fun x => fderiv ℝ (gaussI aI φI) x (e j) -
          fderiv ℝ (gaussI bI χI) x (e j) := fun j =>
        (((P.step.datum.hinf_gaussI P.step.back).dirD j).1.continuous).sub
          ((P.step'.datum.hinf_gaussI P.step'.back).dirD j).1.continuous
      refine (hsum _ _).trans (le_trans ?_ hdata)
      have eN : hNorm 1 (fun x => gaussI aI φI x - gaussI bI χI x) =
          gradNorm 0 2 (fun x => gaussI aI φI x - gaussI bI χI x) +
            gradNorm 1 2 (fun x => gaussI aI φI x - gaussI bI χI x) := by
        rw [hNorm, Finset.sum_range_succ, Finset.sum_range_one]
      rw [eN, gradNorm_zero', gradNorm_one']
      refine add_le_add (le_of_eq (eLpNorm_norm _ hG.1.continuous.aestronglyMeasurable))
        (Finset.sum_le_sum fun j _ => le_of_eq ?_)
      rw [hg1, eLpNorm_norm _ (hGc j).aestronglyMeasurable]
      refine eLpNorm_congr_ae (ae_of_all _ fun x => ?_)
      have d1 := (P.step.datum.hinf_gaussI P.step.back).1.differentiable (by simp) x
      have d2 := (P.step'.datum.hinf_gaussI P.step'.back).1.differentiable (by simp) x
      simp only [fderiv_fun_sub d1 d2, sub_apply]
    · refine (hsum _ _).trans (add_le_add ?_ ?_)
      · rw [hh0, eLpNorm_norm _ (HinfPath.slice P.pos hup r
          hrc).1.continuous.aestronglyMeasurable]
        exact hukey
      · refine le_trans (Finset.sum_le_sum fun j _ => le_of_eq (eLpNorm_norm _ ?_)) hvS
        exact (HinfPath.slice P.pos (hinfPath_covDiff P j) r hrc).1.continuous.aestronglyMeasurable
  refine (l2_le (g := F) (c := Cc) hCc'.aestronglyMeasurable hle).trans ?_
  refine (mul_le_mul_right hFn _).trans_eq ?_
  rw [ENNReal.ofReal_mul p3, ENNReal.ofReal_add zero_le_one p4, ENNReal.ofReal_one]
  ring

/-- The energy estimate for the difference of the covariant derivatives, given the bound of the
commutator difference. -/
private theorem covDiff_energy
    (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) {D D₀ : ℝ≥0∞}
    (hS : Small T aI φI a φ bI χI b χ D D₀) {c W : ℝ} (hc : 0 ≤ c) (hW : 0 ≤ W)
    {Q : ℝ → ℝ≥0∞} (hQ : PotBnd c W T adf acf bdf bcf D D₀ Q)
    (hn' : ∀ r ∈ Ioo 0 T, SliceBnd M (hat bdf bcf) θ r) {B C' : ℝ} (hB : 0 ≤ B) {S : ℝ≥0∞}
    (k : Fin 2) (hCb : ∀ r ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => schrComm (hat adf acf) (higgsV lam φ) k ψ (r, x) -
        schrComm (hat bdf bcf) (higgsV lam χ) k θ (r, x)) 2 volume ≤
      ENNReal.ofReal B * (D₀ + D) + ENNReal.ofReal C' * S) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => covDiff adf acf bdf bcf ψ θ k (t, x)) 2 volume ≤
      eLpNorm (fun x : Plane => covDiff adf acf bdf bcf ψ θ k (0, x)) 2 volume +
        ENNReal.ofReal ((2 * M + 2 * ((M * W + 2 * M) * c) + |lam| * M ^ 2) * (1 + c) + B) *
          (D₀ + ENNReal.ofReal T * D) +
        ENNReal.ofReal (C' * T) * S := by
  have hΩ := isOpen_slab_picard T
  set v := covDiff adf acf bdf bcf ψ θ with hv
  set C : HPlane → ℂ := fun z => schrComm (hat adf acf) (higgsV lam φ) k ψ z -
    schrComm (hat bdf bcf) (higgsV lam χ) k θ z with hC
  have hCc' : ∀ r ∈ Ioo 0 T, Continuous fun x : Plane => C (r, x) := by
    intro r hr
    exact (contDiff_slice_slab ((contDiffOn_schrComm hΩ P.step.contDiffOn_hat
      P.step.contDiffOn_V P.step.contDiffOn_new k).sub (contDiffOn_schrComm hΩ
        P.step'.contDiffOn_hat P.step'.contDiffOn_V P.step'.contDiffOn_new k)) hr).continuous
  exact P.energy_diff (f := v k) (zf := covD (spConn (hat bdf bcf)) (ex k) θ) (C := C)
    hS hQ.meas (cw := c) (W := W) (B := B) hc hB hQ.int hQ.div hQ.l4 hQ.l4W hW
    (hinfPath_covDiff P k)
    (contDiffOn_covD_spConn P.step'.contDiffOn_hat P.step'.contDiffOn_new k) hCc'
    (fun z hz => by
      have h2 : ∀ {f : HPlane → ℂ}, ContDiffOn ℝ ∞ f (slab T) → ContDiffAt ℝ 2 f z :=
        fun hf => (hf.contDiffAt (hΩ.mem_nhds hz)).of_le (by
          exact WithTop.coe_le_coe.2 le_top)
      have hd : ∀ {p : Pot}, (∀ k, ContDiffOn ℝ ∞ (p k) (slab T)) →
          ∀ k, DifferentiableAt ℝ (p k) z := fun hp k =>
        ((hp k).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have hsp : DifferentiableAt ℝ (spConn (hat adf acf)) z :=
        ((contDiffOn_spConn P.step.contDiffOn_hat).contDiffAt
          (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have c1 := contDiffOn_covD_spConn P.step.contDiffOn_hat P.step.contDiffOn_new k
      have c2 := contDiffOn_covD_spConn P.step'.contDiffOn_hat P.step'.contDiffOn_new k
      have ev : v k =ᶠ[𝓝 z] fun w => covD (spConn (hat adf acf)) (ex k) ψ w -
          covD (spConn (hat bdf bcf)) (ex k) θ w := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        exact covDiff_eq P k hw.1 w.2
      have s1 := schrOp_sub (V := higgsV lam φ) hsp (h2 c1) (h2 c2)
      have s2 := schrOp_sub_schrOp (V := higgsV lam φ) (W := higgsV lam χ)
        (hd P.step.contDiffOn_hat) (hd P.step'.contDiffOn_hat) (h2 c2)
      rw [iterate_schrodinger_one P.step k z hz] at s1
      rw [iterate_schrodinger_one P.step' k z hz, sub_eq_iff_eq_add] at s2
      rw [schrOp_congr ev, s1, s2]
      simp only [hC]
      ring)
    (fun r hr x => (hn' r hr).D_le k x) (fun r hr j => (hn' r hr).DD_four j k)
    (BS := S) (C' := C') hCb ht

/-- Absorption: if `T ≤ 1/(4 C)`, the two inequalities `v_k ≤ v_k(0) + E Δ + C T S` give
`v_0 + v_1 ≤ (1 + 2 E) Δ + S/2`. -/
private theorem absorb_two {T C E : ℝ} (hC : 0 < C) (hE : 0 ≤ E) (hT : T ≤ (4 * C)⁻¹)
    {x y α β Δ S : ℝ≥0∞} (h0 : α + β ≤ Δ)
    (hx : x ≤ α + ENNReal.ofReal E * Δ + ENNReal.ofReal (C * T) * S)
    (hy : y ≤ β + ENNReal.ofReal E * Δ + ENNReal.ofReal (C * T) * S) :
    x + y ≤ ENNReal.ofReal (1 + 2 * E) * Δ + 2⁻¹ * S := by
  refine (add_le_add hx hy).trans ?_
  have h2 : 2 * ENNReal.ofReal (C * T) ≤ 2⁻¹ := by
    have h3 : C * T ≤ 4⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hT hC.le).trans_eq ?_
      rw [mul_inv, mul_comm (4 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) _).trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two hE), ENNReal.ofReal_one,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  set γ := ENNReal.ofReal E * Δ with hγ
  set δ := ENNReal.ofReal (C * T) with hδ
  calc α + γ + δ * S + (β + γ + δ * S) = (α + β) + 2 * γ + (2 * δ) * S := by ring
    _ ≤ Δ + 2 * γ + 2⁻¹ * S := add_le_add (add_le_add h0 le_rfl) (mul_le_mul_left h2 _)
    _ = (1 + 2 * ENNReal.ofReal E) * Δ + 2⁻¹ * S := by rw [hγ]; ring

/-- The supremum in time of the `L²` norm of a pair of `H^∞` paths is finite. -/
private theorem iSup_slice_ne_top {T : ℝ} (hT : 0 < T) {v : Fin 2 → HPlane → ℂ}
    (hvp : ∀ j, HinfPath T (v j)) :
    (⨆ r ∈ Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => v j (r, x)) 2 volume) ≠ ⊤ := by
  obtain ⟨L0, hL0⟩ := HinfPath.slice_bound hT (hvp 0) 0
  obtain ⟨L1, hL1⟩ := HinfPath.slice_bound hT (hvp 1) 0
  have e0 : ∀ f : Plane → ℂ, hNorm 0 f = eLpNorm f 2 volume := fun f => by
    simp [hNorm, gradNorm_zero']
  refine ne_top_of_le_ne_top (b := (L0 : ℝ≥0∞) + L1)
    (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (iSup₂_le fun r hr => ?_)
  have h0 := hL0 r (Ioo_subset_Icc_self hr)
  have h1 := hL1 r (Ioo_subset_Icc_self hr)
  rw [e0] at h0 h1
  rw [Fin.sum_univ_two]
  exact add_le_add h0 h1

/-- At time `0` the difference of the covariant derivatives is that of the data. -/
private theorem covDiff_zero
    (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) (j : Fin 2) :
    (fun x : Plane => covDiff adf acf bdf bcf ψ θ j (0, x)) =
      fun x => covD (conn aI) (e j) φI x - covD (conn bI) (e j) χI x := by
  funext x
  have c1 : conn aI x (e j) = aI j x := conn_at_e (fun k z => aI k z.2) 0 x j
  have c2 : conn bI x (e j) = bI j x := conn_at_e (fun k z => bI k z.2) 0 x j
  simp only [covDiff, covD, Magnetic.sderiv, c1, c2, (P.step.init P.pos).1,
    (P.step'.init P.pos).1, (P.step.init P.pos).2, (P.step'.init P.pos).2]

/-- A bound on `(0, T)` for the sum of the three differences holds on `[0, T]`, since the sum is
Lipschitz in time. -/
private theorem le_closed_of_open
    (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) {B : ℝ≥0∞}
    (hopen : ∀ t ∈ Ioo 0 T,
      ∑ k, eLpNorm (fun x : Plane => wpot adf acf bdf bcf k (t, x)) 2 volume +
        eLpNorm (fun x : Plane => ψ (t, x) - θ (t, x)) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => covDiff adf acf bdf bcf ψ θ j (t, x)) 2 volume ≤ B) :
    ∀ t ∈ Icc 0 T,
      ∑ k, eLpNorm (fun x => (hat adf acf).at t k x - (hat bdf bcf).at t k x) 2 volume +
        eLpNorm (fun x => sl ψ t x - sl θ t x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn ((hat adf acf).at t)) (e j) (sl ψ t) x -
          covD (conn ((hat bdf bcf).at t)) (e j) (sl θ t) x) 2 volume ≤ B := by
  set u : HPlane → ℂ := fun z => ψ z - θ z with hu
  have hup : HinfPath T u := (P.step.path_hat.φ.sub P.step'.path_hat.φ).congr fun z _ => by
    simp only [hu]
    ring
  set v := covDiff adf acf bdf bcf ψ θ with hv
  set G : ℝ → ℝ≥0∞ := fun t => ∑ k, eLpNorm (fun x : Plane => wpot adf acf bdf bcf k (t, x))
    2 volume + eLpNorm (fun x : Plane => u (t, x)) 2 volume +
      ∑ j, eLpNorm (fun x : Plane => v j (t, x)) 2 volume with hG
  replace hopen : ∀ t ∈ Ioo 0 T, G t ≤ B := hopen
  have hlip : ∃ L : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      G t ≤ G s + L * ENNReal.ofReal |t - s| := by
    obtain ⟨L0, h0⟩ := path_lip P.pos (P.path_wpot 0)
    obtain ⟨L1, h1⟩ := path_lip P.pos (P.path_wpot 1)
    obtain ⟨L2, h2⟩ := path_lip P.pos hup
    obtain ⟨L3, h3⟩ := path_lip P.pos (hinfPath_covDiff P 0)
    obtain ⟨L4, h4⟩ := path_lip P.pos (hinfPath_covDiff P 1)
    refine ⟨L0 + L1 + L2 + L3 + L4, fun s hs t ht => ?_⟩
    simp only [hG, Fin.sum_univ_two]
    refine (add_le_add (add_le_add (add_le_add (h0 s hs t ht) (h1 s hs t ht)) (h2 s hs t ht))
      (add_le_add (h3 s hs t ht) (h4 s hs t ht))).trans_eq ?_
    push_cast
    ring
  obtain ⟨L, hL⟩ := hlip
  intro t ht
  refine le_trans (le_of_eq ?_) (le_closed_of_lip P.pos hL hopen t ht)
  have hv' : ∀ j, (fun x : Plane => v j (t, x)) = fun x =>
      covD (conn ((hat adf acf).at t)) (e j) (sl ψ t) x -
        covD (conn ((hat bdf bcf).at t)) (e j) (sl θ t) x := by
    intro j
    funext x
    simp only [hv, covDiff, covD, conn_at_e]
    rfl
  simp only [hG, hv']
  rfl

/-- The difference estimate with the constants written in terms of the bounds `M` for the four
fields and `N` for the data. -/
theorem core_estimate (lam : ℝ) : ∃ c κ : ℝ → ℝ → ℝ, (∀ M N, 1 ≤ M → 1 ≤ N → 0 ≤ c M N) ∧
    (∀ M N, 1 ≤ M → 1 ≤ N → 0 < κ M N) ∧
    ∀ (T M N : ℝ) (X₀ : FEConfig) (aI bI : Fin 2 → Plane → ℝ) (φI χI : Plane → ℂ)
      (a adf acf b bdf bcf : Pot) (φ ψ χ θ : HPlane → ℂ)
      (_ : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)
      (_ : ∀ r ∈ Ioo 0 T, SliceBnd M (hat adf acf) ψ r)
      (_ : ∀ r ∈ Ioo 0 T, SliceBnd M (hat bdf bcf) θ r) (D D₀ : ℝ≥0∞)
      (_ : ∑ k, eLpNorm (fun x => aI k x - bI k x) 2 volume +
        eLpNorm (fun x => φI x - χI x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn aI) (e j) φI x - covD (conn bI) (e j) χI x) 2 volume +
        hNorm 1 (fun x => gaussI aI φI x - gaussI bI χI x) ≤ D₀)
      (_ : ∀ r ∈ Ioo 0 T, eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x) -
          covD (spConn b) (ex j) χ (r, x)) 2 volume ≤ D)
      (_ : T ≤ κ M N), ∀ t ∈ Icc 0 T,
      ∑ k, eLpNorm (fun x => (hat adf acf).at t k x - (hat bdf bcf).at t k x) 2 volume +
        eLpNorm (fun x => sl ψ t x - sl θ t x) 2 volume +
        ∑ j, eLpNorm (fun x => covD (conn ((hat adf acf).at t)) (e j) (sl ψ t) x -
          covD (conn ((hat bdf bcf).at t)) (e j) (sl θ t) x) 2 volume ≤
      ENNReal.ofReal (c M N) * (D₀ + ENNReal.ofReal T * D) := by
  obtain ⟨c0, W, hc0, hW, hpot⟩ := potential_bounds
  obtain ⟨Cs, hCs⟩ := commutator_diff_le
  set K : ℝ → ℝ → ℝ := fun M N =>
    2 * M + 2 * ((M * W M N + 2 * M) * c0 M N) + |lam| * M ^ 2 with hK
  set A : ℝ → ℝ → ℝ := fun M N => 3 * M ^ 2 + Cs * (3 * N) with hA
  set Cc : ℝ → ℝ → ℝ := fun M N => (9 + |lam|) * (M ^ 2 + A M N) with hCc
  set cu : ℝ → ℝ → ℝ := fun M N => 1 + K M N * (1 + c0 M N) with hcu
  set E1 : ℝ → ℝ → ℝ := fun M N => K M N * (1 + c0 M N) + Cc M N * (1 + cu M N) with hE1
  have pos : ∀ M N, 1 ≤ M → 1 ≤ N → 0 ≤ c0 M N ∧ 0 ≤ W M N ∧ 0 ≤ K M N ∧ 0 < Cc M N ∧
      0 ≤ cu M N ∧ 0 ≤ E1 M N := by
    intro M N hM hN
    have h0 := hc0 M N hM hN
    have h1 := hW M N hM hN
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hN0 : 0 ≤ N := zero_le_one.trans hN
    have hK0 : 0 ≤ K M N := by simp only [hK]; positivity
    have hA0 : 0 ≤ A M N := by simp only [hA]; positivity
    have hC0 : 0 < Cc M N := by
      simp only [hCc]
      have : 0 < M ^ 2 := pow_pos (zero_lt_one.trans_le hM) 2
      exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg this hA0)
    have hcu0 : 0 ≤ cu M N := by simp only [hcu]; positivity
    refine ⟨h0, h1, hK0, hC0, hcu0, ?_⟩
    simp only [hE1]
    have := hC0.le
    positivity
  refine ⟨fun M N => 2 * c0 M N + cu M N + 2 * (1 + 2 * E1 M N), fun M N => (4 * Cc M N)⁻¹,
    fun M N hM hN => ?_, fun M N hM hN => ?_, ?_⟩
  · obtain ⟨h0, -, -, -, h4, h5⟩ := pos M N hM hN
    positivity
  · obtain ⟨-, -, -, h3, -, -⟩ := pos M N hM hN
    positivity
  intro T M N X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P hn hn' D D₀ hdata hprev hTκ
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pos M N P.one_le_M P.one_le_N
  have hM := P.M_nonneg
  have hN := P.N_nonneg
  set Δ := D₀ + ENNReal.ofReal T * D with hΔ
  have hD₀Δ : D₀ ≤ Δ := le_self_add
  have hS : Small T aI φI a φ bI χI b χ D D₀ :=
    ⟨le_trans (add_le_add (le_self_add.trans le_self_add) le_rfl) hdata, hprev⟩
  obtain ⟨Q, hQm, hQi, hQ⟩ := hpot lam T M N X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P D D₀ hS
  have hQB : PotBnd (c0 M N) (W M N) T adf acf bdf bcf D D₀ Q :=
    ⟨hQm, hQi, fun r hr => (hQ r hr).1, fun r hr j => ((hQ r hr).2 j).2.1,
      fun r hr j => ((hQ r hr).2 j).2.2⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, P.pos.le⟩
  -- the differences of the scalar fields and of their covariant derivatives
  set u : HPlane → ℂ := fun z => ψ z - θ z with hu
  have hup : HinfPath T u := (P.step.path_hat.φ.sub P.step'.path_hat.φ).congr fun z _ => by
    simp only [hu]
    ring
  set v := covDiff adf acf bdf bcf ψ θ with hv
  have hvp : ∀ j, HinfPath T (v j) := hinfPath_covDiff P
  have hsum0 : eLpNorm (fun x => φI x - χI x) 2 volume ≤ D₀ := by
    refine le_trans ?_ hdata
    exact le_add_self.trans (le_self_add.trans le_self_add)
  have hsumv : ∑ j, eLpNorm (fun x : Plane => v j (0, x)) 2 volume ≤ D₀ := by
    simp only [hv, covDiff_zero P]
    exact le_add_self.trans (le_self_add.trans hdata)
  -- Step 1: the difference of the scalar fields
  have hukey : ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => u (t, x)) 2 volume ≤
      ENNReal.ofReal (cu M N) * Δ := by
    intro t ht
    refine (scalar_diff_le P hS p0 p1 hQB hn' ht).trans ?_
    have e1 : cu M N = 1 + (2 * M + 2 * ((M * W M N + 2 * M) * c0 M N) + |lam| * M ^ 2) *
        (1 + c0 M N) := rfl
    have h0 : 0 ≤ (2 * M + 2 * ((M * W M N + 2 * M) * c0 M N) + |lam| * M ^ 2) *
        (1 + c0 M N) := mul_nonneg p2 (by positivity)
    rw [e1, ENNReal.ofReal_add zero_le_one h0, ENNReal.ofReal_one, add_mul (1 : ℝ≥0∞), one_mul]
    exact add_le_add (hsum0.trans hD₀Δ) le_rfl
  -- Step 2: the difference of the covariant derivatives, in terms of its supremum `S`
  set S : ℝ≥0∞ := ⨆ r ∈ Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => v j (r, x)) 2 volume with hSd
  have hSfin : S ≠ ⊤ := iSup_slice_ne_top P.pos hvp
  have hvS : ∀ r ∈ Ioo 0 T, ∑ j, eLpNorm (fun x : Plane => v j (r, x)) 2 volume ≤ S :=
    fun r hr => le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 T) =>
      ∑ j, eLpNorm (fun x : Plane => v j (r, x)) 2 volume) r hr
  have hcuY : ENNReal.ofReal (cu M N) * Δ ≤ ENNReal.ofReal (cu M N) * (D₀ + D) :=
    mul_le_mul_right (add_mul_le P.le_one D D₀) _
  have hvkey : ∀ k, ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => v k (t, x)) 2 volume ≤
      eLpNorm (fun x : Plane => v k (0, x)) 2 volume + ENNReal.ofReal (E1 M N) * Δ +
        ENNReal.ofReal (Cc M N * T) * S := by
    intro k t ht
    refine covDiff_energy P hS p0 p1 hQB hn' (B := Cc M N * (1 + cu M N)) (C' := Cc M N)
      (mul_nonneg p3.le (by positivity)) k (fun r hr => ?_) ht
    exact hCs lam T M N X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P r hr (hn r hr) D D₀ S
      (cu M N) p4 (le_add_self.trans hdata) (hprev r hr) ((hukey r hr).trans hcuY) (hvS r hr) k
  -- Step 3: absorption
  have hvsum : ∀ t ∈ Ioo 0 T, ∑ k, eLpNorm (fun x : Plane => v k (t, x)) 2 volume ≤
      ENNReal.ofReal (1 + 2 * E1 M N) * Δ + 2⁻¹ * S := by
    intro t ht
    have hs := hsumv
    rw [Fin.sum_univ_two] at hs ⊢
    exact absorb_two p3 p5 hTκ (hs.trans hD₀Δ) (hvkey 0 t ht) (hvkey 1 t ht)
  have hSle : S ≤ 2 * (ENNReal.ofReal (1 + 2 * E1 M N) * Δ) :=
    le_two_mul_of_le_add_half hSfin (iSup₂_le hvsum)
  -- Step 4: the sum of the three differences on the open interval
  have hopen : ∀ t ∈ Ioo 0 T,
      ∑ k, eLpNorm (fun x : Plane => wpot adf acf bdf bcf k (t, x)) 2 volume +
        eLpNorm (fun x : Plane => u (t, x)) 2 volume +
        ∑ j, eLpNorm (fun x : Plane => v j (t, x)) 2 volume ≤
      ENNReal.ofReal (2 * c0 M N + cu M N + 2 * (1 + 2 * E1 M N)) * Δ := by
    intro t ht
    have h1 : 0 ≤ 1 + 2 * E1 M N := by positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) p4, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul (p := 2) (q := 1 + 2 * E1 M N) zero_le_two, ENNReal.ofReal_ofNat,
      add_mul, add_mul]
    refine add_le_add (add_le_add ?_ (hukey t ht)) ?_
    · rw [Fin.sum_univ_two, two_mul, add_mul]
      exact add_le_add ((hQ t ht).2 0).1 ((hQ t ht).2 1).1
    · rw [mul_assoc]
      exact (hvS t ht).trans hSle
  -- Step 5: the end points, by continuity
  exact le_closed_of_open P hopen

end Magnetic.Contraction
