module

public import css_gwp.Picard.ApproxData.Covariant
public import css_gwp.Picard.Defs
public import css_gwp.Conservation.Defs
import css_gwp.Picard.Background
import css_gwp.Picard.ExistsIterate.Potential
import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.IterD

/-!
# Approximation of data of finite order (Appendix C, proof of Theorem C.1)

`exists_approx_data`: a configuration in `𝔍^N`, `N ≥ 3`, is the limit of smooth data in the affine
class of the background, with bounded covariant energies of order `N`, with covariant energies of
order `3` bounded by `max E 0 + 1`, and which form a Cauchy sequence in `H² × H²` and in `H¹` for
the Gauss tension field. The approximations are the mollifications of `a - Å` and `φ - φ̊`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open FiniteOrder


/-! ### The approximating data and the background -/

/-- The perturbation `a_k - Å_k` of the potential, as a complex function. -/
private noncomputable def pertA (X₀ X : FEConfig) (k : Fin 2) : Plane → ℂ := fun x =>
  ((X.a k x - X₀.a k x : ℝ) : ℂ)

/-- The perturbation `φ - φ̊` of the scalar field. -/
private noncomputable def pertφ (X₀ X : FEConfig) : Plane → ℂ := fun x => X.φ x - X₀.φ x

/-- The approximating potential: `Å` plus the mollification of `a - Å`. -/
private noncomputable def apA (X₀ X : FEConfig) (n : ℕ) (k : Fin 2) : Plane → ℝ := fun x =>
  X₀.a k x + (smo n (pertA X₀ X k) x).re

/-- The approximating scalar field: `φ̊` plus the mollification of `φ - φ̊`. -/
private noncomputable def apφ (X₀ X : FEConfig) (n : ℕ) : Plane → ℂ := fun x =>
  X₀.φ x + smo n (pertφ X₀ X) x

/-- The weak derivatives, up to order `N`, of the perturbations of `a`, `φ` and `G` over the
background. -/
private structure Jets (N : ℕ) (X₀ X : FEConfig) where
  /-- `X₀` is a background. -/
  bg : IsBackground X₀
  /-- Weak derivatives of `a - Å`. -/
  Va : Fin 2 → List (Fin 2) → Plane → ℝ
  hVa : ∀ k, IsWeakJet N (fun x => X.a k x - X₀.a k x) (Va k)
  hVam : ∀ k (J : List (Fin 2)), J.length ≤ N → MemLp (Va k J) 2 volume
  /-- Weak derivatives of `φ - φ̊`. -/
  Wu : List (Fin 2) → Plane → ℂ
  hWu : IsWeakJet N (pertφ X₀ X) Wu
  hWum : ∀ J : List (Fin 2), J.length ≤ N → MemLp (Wu J) 2 volume
  /-- Weak derivatives of the Gauss tension field `G`. -/
  WG : List (Fin 2) → Plane → ℝ
  hWG : IsWeakJet N X.G WG
  hWGm : ∀ J : List (Fin 2), J.length ≤ N → MemLp (WG J) 2 volume

private theorem Jets.weakJetA {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) (k : Fin 2) :
    IsWeakJet N (pertA X₀ X k) (fun J x => (w.Va k J x : ℂ)) :=
  weakJet_ofReal (w.hVa k)

private theorem Jets.memLp_jetA {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) (k : Fin 2)
    (J : List (Fin 2)) (hJ : J.length ≤ N) :
    MemLp (fun x => (w.Va k J x : ℂ)) 2 volume :=
  SobolevScalar.memLp_complex_ofReal (w.hVam k J hJ)

private theorem Jets.memLp_pertA {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) (k : Fin 2) :
    MemLp (pertA X₀ X k) 2 volume :=
  (w.weakJetA k).nil ▸ w.memLp_jetA k [] (Nat.zero_le _)

private theorem Jets.memLp_pertφ {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) :
    MemLp (pertφ X₀ X) 2 volume :=
  w.hWu.nil ▸ w.hWum [] (Nat.zero_le _)

/-- The mollifications of `a - Å` are Cauchy in `H^N`. -/
private theorem Jets.hcA {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) (k : Fin 2) :
    HC N fun n => smo n (pertA X₀ X k) :=
  hc_smo (w.weakJetA k) (w.memLp_jetA k)

/-- The mollifications of `φ - φ̊` are Cauchy in `H^N`. -/
private theorem Jets.hcφ {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) :
    HC N fun n => smo n (pertφ X₀ X) :=
  hc_smo w.hWu w.hWum

private theorem Jets.smooth_apA {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) (n : ℕ) (k : Fin 2) :
    ContDiff ℝ ∞ (apA X₀ X n k) :=
  (w.bg.smooth_a k).add (Complex.reCLM.contDiff.comp ((w.hcA k).smooth n))

private theorem Jets.smooth_apφ {N : ℕ} {X₀ X : FEConfig} (w : Jets N X₀ X) (n : ℕ) :
    ContDiff ℝ ∞ (apφ X₀ X n) :=
  w.bg.smooth_φ.add (w.hcφ.smooth n)

/-- The mollification of the real function `a_k - Å_k` is real. -/
private theorem smo_pertA (X₀ X : FEConfig) (n : ℕ) (k : Fin 2) :
    smo n (pertA X₀ X k) = fun x => ((apA X₀ X n k x - X₀.a k x : ℝ) : ℂ) := by
  funext x
  have h1 : smo n (pertA X₀ X k) x =
      ((∫ y, LinEvo.mrho n (x - y) * (X.a k y - X₀.a k y) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    change (∫ y, LinEvo.mrho n (x - y) • ((X.a k y - X₀.a k y : ℝ) : ℂ)) = _
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [Complex.real_smul, Complex.ofReal_mul])
  simp only [apA, h1, Complex.ofReal_re, add_sub_cancel_left]

/-- The approximations are data in the affine class of the background. -/
private theorem isAffineDatum_ap {N : ℕ} {X₀ X : FEConfig} (j : Jets N X₀ X) (n : ℕ) :
    IsAffineDatum X₀ (apA X₀ X n) (apφ X₀ X n) := by
  refine ⟨fun k => ?_, ?_⟩
  · have he : (fun x => apA X₀ X n k x - X₀.a k x) =
        fun x => Complex.reCLM (smo n (pertA X₀ X k) x) := by
      funext x; exact add_sub_cancel_left (X₀.a k x) (smo n (pertA X₀ X k) x).re
    rw [he]
    exact hinf_clm (hinf_smo n (j.memLp_pertA k)) _
  · have he : (fun x => apφ X₀ X n x - X₀.φ x) = smo n (pertφ X₀ X) := by
      funext x; exact add_sub_cancel_left (X₀.φ x) _
    rw [he]
    exact hinf_smo n j.memLp_pertφ

/-- All derivatives of the background scalar field are bounded. -/
private theorem bound_iterD_bg {X₀ : FEConfig} (hX₀ : IsBackground X₀) (J : List (Fin 2)) :
    ∃ B : ℝ≥0, ∀ x, ‖iterD e J X₀.φ x‖ₑ ≤ B := by
  have h1 : eLpNorm (iterD e J X₀.φ) ⊤ volume ≤ gradNorm J.length ⊤ X₀.φ := by
    have h2 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
      eLpNorm (iterD e (List.ofFn K) X₀.φ) ⊤ volume) (fun _ _ => zero_le)
      (Finset.mem_univ J.get)
    simp only [List.ofFn_get] at h2
    exact h2
  exact bound_of_top (contDiff_iterD hX₀.smooth_φ J).continuous
    (h1.trans_lt (hX₀.gradNorm_φ _)).ne

/-- All derivatives of the covariant derivatives of the background are bounded. -/
private theorem bound_iterD_iterCovD_bg {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    (J p : List (Fin 2)) :
    ∃ B : ℝ≥0, ∀ x, ‖iterD e p (iterCovD (conn X₀.a) e J X₀.φ) x‖ₑ ≤ B := by
  rcases eq_or_ne J [] with rfl | hJ
  · exact bound_iterD_bg hX₀ p
  have hi : Hinf (iterCovD (conn X₀.a) e J X₀.φ) := hX₀.hinf_iterCovD J hJ
  have hsup : SupC fun _ : ℕ => iterD e p (iterCovD (conn X₀.a) e J X₀.φ) :=
    (hc_const (m := p.length + 2) hi.1 fun K _ => hi.2 K).supC p le_rfl
  obtain ⟨B, hB⟩ := hsup.bdd
  exact ⟨B, hB 0⟩

/-! ### The charge density -/

/-- The difference `(1 - |φ_n|²)/2 - (1 - |φ̊|²)/2`, written so that it is linear and quadratic
in the perturbation. -/
private noncomputable def chargeSeq (X₀ X : FEConfig) (n : ℕ) : Plane → ℂ := fun x =>
  (-(1 / 2) : ℂ) *
  (conj (X₀.φ x) * smo n (pertφ X₀ X) x + X₀.φ x * conj (smo n (pertφ X₀ X) x) +
    conj (smo n (pertφ X₀ X) x) * smo n (pertφ X₀ X) x)

private theorem chargeSeq_eq (X₀ X : FEConfig) (n : ℕ) (x : Plane) : chargeSeq X₀ X n x =
    (((1 - ‖apφ X₀ X n x‖ ^ 2) / 2 - (1 - ‖X₀.φ x‖ ^ 2) / 2 : ℝ) : ℂ) := by
  simp only [chargeSeq, apφ]
  push_cast
  rw [← Complex.conj_mul' (X₀.φ x + smo n (pertφ X₀ X) x), ← Complex.conj_mul' (X₀.φ x),
    map_add]
  ring

/-- The charge densities are Cauchy in `H^N`. -/
private theorem hc_chargeSeq {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X) :
    HC N (chargeSeq X₀ X) := by
  set Φ : Plane → ℂ := X₀.φ with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := j.bg.smooth_φ
  have hΦb : ∀ J : List (Fin 2), ∃ B : ℝ≥0, ∀ x, ‖iterD e J Φ x‖ₑ ≤ B := bound_iterD_bg j.bg
  have huc : HC N fun n => smo n (pertφ X₀ X) := j.hcφ
  have hcuc : HC N fun n x => conj (smo n (pertφ X₀ X) x) :=
    huc.clm Complex.conjCLE.toContinuousLinearMap
  have hcΦ : ∀ p : List (Fin 2), ∃ B : ℝ≥0, ∀ x, ‖iterD e p (fun y => conj (Φ y)) x‖ₑ ≤ B := by
    intro p
    obtain ⟨B, hB⟩ := hΦb p
    refine ⟨B, fun x => ?_⟩
    have h1 := congrFun
      (iterD_clm_comp e Complex.conjCLE.toContinuousLinearMap hΦs p) x
    change iterD e p (fun y => conj (Φ y)) x = conj (iterD e p Φ x) at h1
    rw [h1]
    refine le_of_eq_of_le ?_ (hB x)
    rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  have h1 : HC N fun n x => conj (Φ x) * smo n (pertφ X₀ X) x :=
    HC.bdd_mul (c := fun x => conj (Φ x)) (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      hΦs) hcΦ huc
  have h2 : HC N fun n x => Φ x * conj (smo n (pertφ X₀ X) x) := HC.bdd_mul hΦs hΦb hcuc
  exact ((h1.add h2).add (hcuc.mul huc hN le_rfl)).const_mul _

/-- The charge densities `1 - |φ_n|²` converge in `L²` norm and are uniformly bounded. -/
private theorem charge_limit {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X) :
    Tendsto (fun n => eLpNorm (fun x => 1 - ‖apφ X₀ X n x‖ ^ 2) 2 volume) atTop
      (𝓝 (eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume)) ∧
    ∃ B : ℝ≥0, ∀ n, eLpNorm (fun x => 1 - ‖apφ X₀ X n x‖ ^ 2) 2 volume ≤ B := by
  set ch : ℕ → Plane → ℂ := fun n x =>
    2 * (chargeSeq X₀ X n x + (((1 - ‖X₀.φ x‖ ^ 2) / 2 : ℝ) : ℂ)) with hch
  have hchm : MemLp (fun x => (((1 - ‖X₀.φ x‖ ^ 2) / 2 : ℝ) : ℂ)) 2 volume :=
    SobolevScalar.memLp_complex_ofReal (j.bg.memLp_iterD_charge [])
  have hchc : L2C ch :=
    (((hc_chargeSeq hN j).l2c [] (Nat.zero_le _)).add (L2C.const hchm)).clm
      (ContinuousLinearMap.mul ℝ ℂ 2)
  have hchn : ∀ n, eLpNorm (fun x => 1 - ‖apφ X₀ X n x‖ ^ 2) 2 volume =
      eLpNorm (ch n) 2 volume := by
    intro n
    have h1 : ch n = fun x => ((1 - ‖apφ X₀ X n x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      simp only [hch, chargeSeq_eq]
      push_cast
      ring
    have hs : ContDiff ℝ ∞ fun x => 1 - ‖apφ X₀ X n x‖ ^ 2 :=
      contDiff_const.sub ((j.smooth_apφ n).norm_sq ℝ)
    rw [h1, SobolevScalar.eLpNorm_complex_ofReal hs.continuous.aestronglyMeasurable]
  obtain ⟨B, hB⟩ := hchc.bdd
  refine ⟨?_, B, fun n => (hchn n).trans_le (hB n)⟩
  obtain ⟨f, hf, hft⟩ := hchc.exists_limit
  have h1 : f =ᵐ[volume] fun x => ((1 - ‖X.φ x‖ ^ 2 : ℝ) : ℂ) := by
    have h2 := ae_eq_of_tendsto_comp (u := fun n => smo n (pertφ X₀ X)) (F := ch)
      (v := pertφ X₀ X) (f := f)
      (Φ := fun x z => 2 * ((-(1 / 2) : ℂ) *
        (conj (X₀.φ x) * z + X₀.φ x * conj z + conj z * z) +
        (((1 - ‖X₀.φ x‖ ^ 2) / 2 : ℝ) : ℂ)))
      (fun x => by fun_prop) (tendsto_smo j.memLp_pertφ) hft (fun n x => rfl)
    filter_upwards [h2] with x hx
    rw [hx]
    simp only [pertφ]
    push_cast
    rw [← Complex.conj_mul' (X.φ x), ← Complex.conj_mul' (X₀.φ x), map_sub]
    ring
  have hm : AEStronglyMeasurable (fun x => 1 - ‖X.φ x‖ ^ 2) volume :=
    X.memLp_charge.aestronglyMeasurable
  have h3 : eLpNorm f 2 volume = eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume := by
    rw [eLpNorm_congr_ae h1, SobolevScalar.eLpNorm_complex_ofReal hm]
  rw [← h3]
  exact (tendsto_eLpNorm_of_sub hf.eLpNorm_ne_top hft).congr fun n => (hchn n).symm

/-! ### The Gauss tension field -/

/-- The Gauss tension field of the background is smooth, with all derivatives in `L²`. -/
private theorem background_tension {X₀ : FEConfig} (hX₀ : IsBackground X₀) :
    ContDiff ℝ ∞ (fun x => (((1 - ‖X₀.φ x‖ ^ 2) / 2 - curv (conn X₀.a) (e 0) (e 1) x : ℝ) : ℂ)) ∧
    ∀ J : List (Fin 2), MemLp (iterD e J fun x =>
      (((1 - ‖X₀.φ x‖ ^ 2) / 2 - curv (conn X₀.a) (e 0) (e 1) x : ℝ) : ℂ)) 2 volume := by
  set Φ : Plane → ℂ := X₀.φ with hΦ
  set Å : Fin 2 → Plane → ℝ := X₀.a with hÅ
  have hΦs : ContDiff ℝ ∞ Φ := hX₀.smooth_φ
  have hÅs : ∀ k, ContDiff ℝ ∞ (Å k) := hX₀.smooth_a
  set gr : Plane → ℝ := fun x => (1 - ‖Φ x‖ ^ 2) / 2 - curv (conn Å) (e 0) (e 1) x with hgr
  have hchs : ContDiff ℝ ∞ fun x => (1 - ‖Φ x‖ ^ 2) / 2 :=
    (contDiff_const.sub (hΦs.norm_sq ℝ)).div_const 2
  have hcurl : curv (conn Å) (e 0) (e 1) =
      fun x => fderiv ℝ (Å 1) x (e 0) - fderiv ℝ (Å 0) x (e 1) :=
    funext fun x => curv_conn_eq Å x
  have hcurls : ContDiff ℝ ∞ (curv (conn Å) (e 0) (e 1)) := by
    rw [hcurl]
    exact (((hÅs 1).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (((hÅs 0).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hgrs : ContDiff ℝ ∞ gr := hchs.sub hcurls
  set Gr : Plane → ℂ := fun x => (gr x : ℂ) with hGr
  have hGrs : ContDiff ℝ ∞ Gr := Complex.ofRealCLM.contDiff.comp hgrs
  refine ⟨Complex.ofRealCLM.contDiff.comp hgrs, fun J => ?_⟩
  have h1 : MemLp (iterD e J gr) 2 volume := by
    have he : gr = fun x => (1 - ‖Φ x‖ ^ 2) / 2 +
        (-ContinuousLinearMap.id ℝ ℝ) (curv (conn Å) (e 0) (e 1) x) := by
      funext x; simp [hgr, sub_eq_add_neg]
    rw [he, iterD_fun_add (g := fun x => (-ContinuousLinearMap.id ℝ ℝ)
        (curv (conn Å) (e 0) (e 1) x)) hchs
        ((-ContinuousLinearMap.id ℝ ℝ).contDiff.comp hcurls),
      iterD_clm_comp e (-ContinuousLinearMap.id ℝ ℝ) hcurls]
    exact (hX₀.memLp_iterD_charge J).add (hX₀.memLp_iterD_curv J).neg
  have h2 := iterD_clm_comp e Complex.ofRealCLM hgrs J
  change iterD e J (fun x => (gr x : ℂ)) = _ at h2
  rw [h2]
  exact Complex.ofRealCLM.comp_memLp' h1

/-- A sequence which is Cauchy in `H^N` has a limit with weak derivatives up to order `N`. -/
private theorem exists_limit_jet {N : ℕ} {σ : ℕ → Plane → ℂ} (hσc : HC N σ) :
    ∃ S : List (Fin 2) → Plane → ℂ, IsWeakJet N (S []) S ∧
      ∀ J : List (Fin 2), J.length ≤ N → MemLp (S J) 2 volume ∧
        Tendsto (fun n => eLpNorm (fun x => iterD e J (σ n) x - S J x) 2 volume) atTop (𝓝 0) := by
  have hex : ∀ J : List (Fin 2), ∃ f : Plane → ℂ, J.length ≤ N → MemLp f 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => iterD e J (σ n) x - f x) 2 volume) atTop (𝓝 0) := by
    intro J
    by_cases hJ : J.length ≤ N
    · obtain ⟨f, hf⟩ := (hσc.l2c J hJ).exists_limit
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hJ⟩
  choose S hS using hex
  refine ⟨S, ⟨rfl, fun j J hJ => ?_⟩, hS⟩
  have h1 := hS J hJ.le
  have h2 := hS (j :: J) (by simpa using hJ)
  have hs : ∀ n, ContDiff ℝ ∞ (iterD e J (σ n)) := fun n => contDiff_iterD (hσc.smooth n) J
  exact hasWeakDeriv_of_tendsto (fun n => weakDeriv_smooth (hs n) j) h1.1 h2.1 h1.2 h2.2
    (fun n => (hs n).continuous.aestronglyMeasurable)
    (fun n => (((hs n).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable)

/-- The weak curl of `a`, split into the curl of the background and that of the perturbation. -/
private theorem da_ae_eq {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X) (i k : Fin 2) :
    X.da i k =ᵐ[volume] fun x => fderiv ℝ (X₀.a k) x (e i) + j.Va k [i] x := by
  have h1 : HasWeakDeriv univ (e i) (X₀.a k) (fun x => fderiv ℝ (X₀.a k) x (e i)) :=
    hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      ((j.bg.smooth_a k).of_le (m := 1) (by simp)).contDiffOn (e i)
  have h2 := h1.add ((j.hVa k).cons i [] (by simp only [List.length_nil]; omega))
  have h3 : (fun x => X₀.a k x + j.Va k [] x) = X.a k := by
    funext x
    rw [(j.hVa k).nil]
    exact add_sub_cancel (X₀.a k x) (X.a k x)
  rw [h3] at h2
  have h4 := (X.weak_da i k).ae_unique isOpen_univ h2
  rwa [Measure.restrict_univ] at h4

/-- The Gauss tension fields of the approximations converge to `G` in `L²` and are Cauchy in
`H^N`: they are the charge density, plus the tension of the background, minus the mollification of
the curl of `a - Å`. -/
private theorem exists_gauss_seq {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X) :
    ∃ Gc : ℕ → Plane → ℂ, HC N Gc ∧
      (∀ n x, Gc n x = (gaussI (apA X₀ X n) (apφ X₀ X n) x : ℂ)) ∧
      Tendsto (fun n => eLpNorm (fun x => Gc n x - (X.G x : ℂ)) 2 volume) atTop (𝓝 0) := by
  set Φ : Plane → ℂ := X₀.φ with hΦ
  set Å : Fin 2 → Plane → ℝ := X₀.a with hÅ
  set u : Plane → ℂ := pertφ X₀ X with hu
  set σ : ℕ → Plane → ℂ := chargeSeq X₀ X with hσ
  have hσc : HC N σ := hc_chargeSeq hN j
  set gr : Plane → ℝ := fun x => (1 - ‖Φ x‖ ^ 2) / 2 - curv (conn Å) (e 0) (e 1) x with hgr
  set Gr : Plane → ℂ := fun x => (gr x : ℂ) with hGr
  have hGrs : ContDiff ℝ ∞ Gr := (background_tension j.bg).1
  have hGrm : ∀ J : List (Fin 2), MemLp (iterD e J Gr) 2 volume := (background_tension j.bg).2
  -- the weak jet of the limit of the charge densities
  obtain ⟨S, hSw, hS⟩ := exists_limit_jet hσc
  have hS0 : S [] =ᵐ[volume] fun x =>
      (((1 - ‖X.φ x‖ ^ 2) / 2 - (1 - ‖Φ x‖ ^ 2) / 2 : ℝ) : ℂ) := by
    have h1 := ae_eq_of_tendsto_comp (u := fun n => smo n u) (F := σ) (v := u) (f := S [])
      (Φ := fun x z => (-(1 / 2) : ℂ) * (conj (Φ x) * z + Φ x * conj z + conj z * z))
      (fun x => by fun_prop) (tendsto_smo j.memLp_pertφ) (hS [] (Nat.zero_le _)).2
      (fun n x => rfl)
    filter_upwards [h1] with x hx
    rw [hx]
    simp only [hu, pertφ, ← hΦ]
    push_cast
    rw [← Complex.conj_mul' (X.φ x), ← Complex.conj_mul' (Φ x), map_sub]
    ring
  -- the curl of the perturbation of the potential, a function in `H^N`
  set WGc : List (Fin 2) → Plane → ℂ := fun J x => (j.WG J x : ℂ) with hWGcd
  have hWGc : IsWeakJet N (fun x => (X.G x : ℂ)) WGc := weakJet_ofReal j.hWG
  have hWGcm : ∀ J : List (Fin 2), J.length ≤ N → MemLp (WGc J) 2 volume := fun J hJ =>
    SobolevScalar.memLp_complex_ofReal (j.hWGm J hJ)
  set T : List (Fin 2) → Plane → ℂ := fun J x => S J x - (WGc J x - iterD e J Gr x) with hT
  have hTj : IsWeakJet N (T []) T := by
    refine ⟨rfl, fun i J hJ => ?_⟩
    exact (hSw.cons i J hJ).sub ((hWGc.cons i J hJ).sub
      (weakDeriv_smooth (contDiff_iterD hGrs J) i))
  have hTm : ∀ J : List (Fin 2), J.length ≤ N → MemLp (T J) 2 volume := fun J hJ =>
    (hS J hJ).1.sub ((hWGcm J hJ).sub (hGrm J))
  have hMc : HC N fun n => smo n (T []) := hc_smo hTj hTm
  have hTcurl : T [] =ᵐ[volume] fun x => (j.Va 1 [0] x : ℂ) - (j.Va 0 [1] x : ℂ) := by
    filter_upwards [hS0, da_ae_eq hN j 0 1, da_ae_eq hN j 1 0] with x h0 h1 h2
    have hG : X.G x = (1 - ‖X.φ x‖ ^ 2) / 2 - (X.da 0 1 x - X.da 1 0 x) := rfl
    have hg : WGc [] x = (X.G x : ℂ) := by rw [hWGc.nil]
    change S [] x - (WGc [] x - Gr x) = _
    rw [h0, hg, hG, h1, h2]
    simp only [hGr, hgr, curv_conn_eq, ← hÅ]
    push_cast
    ring
  set Gc : ℕ → Plane → ℂ := fun n x => σ n x + Gr x - smo n (T []) x with hGc
  have hGcc : HC N Gc := (hσc.add (hc_const hGrs fun J _ => hGrm J)).sub hMc
  refine ⟨Gc, hGcc, fun n x => ?_, ?_⟩
  · set vn : Fin 2 → Plane → ℂ := fun k => smo n (pertA X₀ X k) with hvn
    set r : Fin 2 → Plane → ℝ := fun k x => apA X₀ X n k x - Å k x with hr
    have hrs : ∀ k, ContDiff ℝ ∞ (r k) := fun k => (j.smooth_apA n k).sub (j.bg.smooth_a k)
    have hvr : ∀ k, vn k = fun x => (r k x : ℂ) := smo_pertA X₀ X n
    have hd : ∀ (k i : Fin 2), fderiv ℝ (vn k) x (e i) =
        smo n (fun y => (j.Va k [i] y : ℂ)) x := fun k i =>
      congrFun (iterD_smo (j.weakJetA k) n [i]
        (by simp only [List.length_singleton]; omega)) x
    have hM : smo n (T []) x = fderiv ℝ (vn 1) x (e 0) - fderiv ℝ (vn 0) x (e 1) := by
      rw [hd, hd, ← smo_sub n (j.memLp_jetA 1 [0] (by simp only [List.length_singleton]; omega))
        (j.memLp_jetA 0 [1] (by simp only [List.length_singleton]; omega))]
      exact congrFun (LinEvo.conv_congr hTcurl) x
    have hdr : ∀ (k i : Fin 2), fderiv ℝ (vn k) x (e i) = (fderiv ℝ (r k) x (e i) : ℂ) := by
      intro k i
      have h1 : HasFDerivAt (fun y => (r k y : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ (r k) x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x ((hrs k).differentiable (by simp) x).hasFDerivAt
      rw [hvr k, h1.fderiv]
      rfl
    have hda : ∀ (k i : Fin 2), fderiv ℝ (apA X₀ X n k) x (e i) =
        fderiv ℝ (Å k) x (e i) + fderiv ℝ (r k) x (e i) := by
      intro k i
      have he : apA X₀ X n k = fun y => Å k y + r k y := by
        funext y; exact (add_sub_cancel (Å k y) _).symm
      rw [he, fderiv_fun_add ((j.bg.smooth_a k).differentiable (by simp) x)
        ((hrs k).differentiable (by simp) x), add_apply]
    have hg : gaussI (apA X₀ X n) (apφ X₀ X n) x = (1 - ‖apφ X₀ X n x‖ ^ 2) / 2 -
        (fderiv ℝ (apA X₀ X n 1) x (e 0) - fderiv ℝ (apA X₀ X n 0) x (e 1)) := by
      rw [← curv_conn_eq (apA X₀ X n) x]
      rfl
    change σ n x + Gr x - smo n (T []) x = _
    rw [hσ, chargeSeq_eq, hM, hg, hdr, hdr, hda, hda]
    simp only [hGr, hgr, curv_conn_eq, ← hΦ]
    push_cast
    ring
  · have h1 := (hS [] (Nat.zero_le _)).2
    have h2 := tendsto_smo (hTm [] (Nat.zero_le _))
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun n => ?_
    have he : (fun x => Gc n x - (X.G x : ℂ)) =
        (fun x => iterD e [] (σ n) x - S [] x) - fun x => smo n (T []) x - T [] x := by
      funext x
      have hg : WGc [] x = (X.G x : ℂ) := by rw [hWGc.nil]
      have ht : T [] x = S [] x - (WGc [] x - Gr x) := rfl
      simp only [Pi.sub_apply, hGc, ht, hg, iterD]
      ring
    rw [he]
    exact eLpNorm_sub_le one_le_two

/-! ### The covariant derivatives -/

/-- The covariant derivatives of order `1 ≤ |J| ≤ N` of the approximations are Cauchy in `L²`. -/
private theorem l2c_iterCovD_ap {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X)
    (J : List (Fin 2)) (hJ0 : J ≠ []) (hJ : J.length ≤ N) :
    L2C fun n => iterCovD (conn (apA X₀ X n)) e J (apφ X₀ X n) := by
  have hÅs := j.bg.smooth_a
  have hΦs := j.bg.smooth_φ
  set r : Fin 2 → ℕ → Plane → ℝ := fun k n x => apA X₀ X n k x - X₀.a k x with hr
  have hrs : ∀ k n, ContDiff ℝ ∞ (r k n) := fun k n => (j.smooth_apA n k).sub (hÅs k)
  have hvc : ∀ k, HC N fun n x => (r k n x : ℂ) := fun k => by
    have h1 : (fun n x => (r k n x : ℂ)) = fun n => smo n (pertA X₀ X k) :=
      funext fun n => (smo_pertA X₀ X n k).symm
    rw [h1]; exact j.hcA k
  have he : ∀ n, apA X₀ X n = fun k x => X₀.a k x + r k n x := fun n => by
    funext k x; exact (add_sub_cancel (X₀.a k x) _).symm
  have hwc := hc_iterCovD hN hÅs hΦs (fun k J => bound_of_gradNorm (hÅs k)
    (fun n => j.bg.gradNorm_a.1 n k) J) (bound_iterD_iterCovD_bg j.bg) hrs hvc j.hcφ J hJ
  have h2 := (hwc.l2c [] (Nat.zero_le _)).add (L2C.const (j.bg.hinf_iterCovD J hJ0 |>.2 []))
  simp only [he]
  have h3 : (fun n x => iterD e [] (fun y =>
      iterCovD (conn fun k x => X₀.a k x + r k n x) e J
        (fun x => X₀.φ x + smo n (pertφ X₀ X) x) y - iterCovD (conn X₀.a) e J X₀.φ y) x +
      iterD e [] (iterCovD (conn X₀.a) e J X₀.φ) x) =
      fun n => iterCovD (conn fun k x => X₀.a k x + r k n x) e J (apφ X₀ X n) := by
    funext n x
    exact sub_add_cancel _ _
  rwa [h3] at h2

/-- The covariant derivatives of order at most `3` of the finite energy limit are square
integrable as soon as `|J| ≥ 1`. -/
private theorem memLp_cov_jet {U : List (Fin 2) → Plane → ℂ} {E : ℝ}
    (hen : ∑ n ∈ Finset.Icc 1 3, wordNorm U n 2 ^ 2 ≤ ENNReal.ofReal E)
    (J : List (Fin 2)) (hJ0 : J ≠ []) (hJ : J.length ≤ 3) : MemLp (U J) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  refine (eLpNorm_le_wordNorm U J 2).trans_lt ?_
  have h1 : wordNorm U J.length 2 ^ 2 ≤ ENNReal.ofReal E := by
    refine le_trans ?_ hen
    exact Finset.single_le_sum (f := fun n => wordNorm U n 2 ^ 2) (fun _ _ => zero_le)
      (Finset.mem_Icc.2 ⟨List.length_pos_iff.2 hJ0, hJ⟩)
  exact (ENNReal.pow_lt_top_iff.1 (h1.trans_lt ENNReal.ofReal_lt_top)).resolve_right two_ne_zero

/-- The covariant derivatives of order at most `3` of the approximations converge in `L²`. -/
private theorem tendsto_iterCovD_ap {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X)
    {U : List (Fin 2) → Plane → ℂ} (hU : IsCovJet (conn X.a) 3 X.φ U)
    (hUfin : ∀ J : List (Fin 2), J ≠ [] → J.length ≤ 3 → MemLp (U J) 2 volume)
    (J : List (Fin 2)) (hJ : J.length ≤ 3) :
    Tendsto (fun n => eLpNorm (fun x =>
      iterCovD (conn (apA X₀ X n)) e J (apφ X₀ X n) x - U J x) 2 volume) atTop (𝓝 0) := by
  set Φ : Plane → ℂ := X₀.φ with hΦ
  set Å : Fin 2 → Plane → ℝ := X₀.a with hÅ
  set u : Plane → ℂ := pertφ X₀ X with hu
  have hΦs : ContDiff ℝ ∞ Φ := j.bg.smooth_φ
  have hum : MemLp u 2 volume := j.memLp_pertφ
  set D : List (Fin 2) → ℕ → Plane → ℂ := fun J n =>
    iterCovD (conn (apA X₀ X n)) e J (apφ X₀ X n) with hD
  have hDs : ∀ J n, ContDiff ℝ ∞ (D J n) := fun J n =>
    contDiff_iterCovD_conn (j.smooth_apA n) (j.smooth_apφ n) J
  -- local square integrability
  have hloc : ∀ (f : Plane → ℂ), Continuous f → ∀ K : Set Plane, IsCompact K →
      MemLp f 2 (volume.restrict K) := by
    intro f hf K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hK.measurableSet).mono hC)
  have hU0 : U [] = fun x => Φ x + u x := by
    rw [hU.nil]; funext x; simp only [hu, hΦ, pertφ, add_sub_cancel]
  have hUloc : ∀ J : List (Fin 2), J.length ≤ 3 → ∀ K : Set Plane, IsCompact K →
      MemLp (U J) 2 (volume.restrict K) := by
    intro J hJ K hK
    rcases eq_or_ne J [] with rfl | hJ0
    · rw [hU0]
      exact (hloc Φ hΦs.continuous K hK).add (hum.restrict K)
    · exact (hUfin J hJ0 hJ).restrict K
  have hXa : ∀ (i : Fin 2) (K : Set Plane), IsCompact K →
      MemLp (fun x => (X.a i x : ℂ)) 2 (volume.restrict K) := by
    intro i K hK
    have he : (fun x => (X.a i x : ℂ)) = fun x => (Å i x : ℂ) + pertA X₀ X i x := by
      funext x
      simp only [pertA, hÅ, Complex.ofReal_sub, add_sub_cancel]
    rw [he]
    exact (hloc _ (Complex.ofRealCLM.continuous.comp (j.bg.smooth_a i).continuous) K hK).add
      ((j.memLp_pertA i).restrict K)
  have hD0 : Tendsto (fun n => eLpNorm (fun x => D [] n x - U [] x) 2 volume) atTop (𝓝 0) := by
    refine (tendsto_smo hum).congr fun n => ?_
    congr 1
    funext x
    rw [hU0]
    exact (add_sub_add_left_eq_sub (smo n u x) (u x) (Φ x)).symm
  have haIt : ∀ i, Tendsto (fun n => eLpNorm (fun x => (apA X₀ X n i x : ℂ) - (X.a i x : ℂ)) 2
      volume) atTop (𝓝 0) := by
    intro i
    refine (tendsto_smo (j.memLp_pertA i)).congr fun n => ?_
    congr 1
    funext x
    rw [smo_pertA X₀ X n i]
    simp only [pertA, Complex.ofReal_sub]
    ring
  have hUm : AEStronglyMeasurable (U []) volume := by
    rw [hU0]
    exact hΦs.continuous.aestronglyMeasurable.add hum.aestronglyMeasurable
  have hrec : ∀ (i : Fin 2) (J : List (Fin 2)) (n : ℕ) (x : Plane), D (i :: J) n x =
      fderiv ℝ (D J n) x (e i) - Complex.I * (apA X₀ X n i x : ℂ) * D J n x := by
    intro i J n x
    rw [← conn_single (apA X₀ X n) x i]; rfl
  exact tendsto_iterCovD hU hUfin hUm (hUloc [] (Nat.zero_le _)) hXa hDs j.smooth_apA hrec haIt
    hD0 (fun J hJ0 hJ => l2c_iterCovD_ap hN j J hJ0 (by omega)) J hJ

/-! ### The energies and the Cauchy property -/

/-- The norms of the derivatives of the Gauss tension are those of `Gc`. -/
private theorem eLpNorm_iterD_gauss {N : ℕ} {X₀ X : FEConfig} {Gc : ℕ → Plane → ℂ}
    (hGcc : HC N Gc) (hGcg : ∀ n x, Gc n x = (gaussI (apA X₀ X n) (apφ X₀ X n) x : ℂ))
    (n : ℕ) (J : List (Fin 2)) :
    eLpNorm (iterD e J (gaussTension (apφ X₀ X n)
        (curv (conn (apA X₀ X n)) (e 0) (e 1)))) 2 volume =
      eLpNorm (iterD e J (Gc n)) 2 volume := by
  have h1 : Gc n = fun x => (gaussI (apA X₀ X n) (apφ X₀ X n) x : ℂ) := funext (hGcg n)
  have h2 : ContDiff ℝ ∞ (gaussI (apA X₀ X n) (apφ X₀ X n)) := by
    have h3 : gaussI (apA X₀ X n) (apφ X₀ X n) = fun x => (Gc n x).re := by
      funext x; rw [hGcg, Complex.ofReal_re]
    rw [h3]
    exact Complex.reCLM.contDiff.comp (hGcc.smooth n)
  rw [h1, eLpNorm_iterD_ofReal h2]
  rfl

/-- The covariant energies of order `3` of the approximations are eventually at most
`max E 0 + 1`: they converge to the energy of the limit. -/
private theorem eventually_covEnergy_le {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig}
    (j : Jets N X₀ X) {Gc : ℕ → Plane → ℂ} (hGcc : HC N Gc)
    (hGcg : ∀ n x, Gc n x = (gaussI (apA X₀ X n) (apφ X₀ X n) x : ℂ))
    (hGc0 : Tendsto (fun n => eLpNorm (fun x => Gc n x - (X.G x : ℂ)) 2 volume) atTop (𝓝 0))
    {E : ℝ} (hE : HasEnergyLe 3 X (ENNReal.ofReal E)) :
    ∀ᶠ n in atTop, covEnergy 3 (conn (apA X₀ X n)) (apφ X₀ X n) ≤
      ENNReal.ofReal (max E 0 + 1) := by
  obtain ⟨U, V, hU, hV, hen⟩ := hE
  have hUfin := memLp_cov_jet (le_add_self.trans hen)
  set D : List (Fin 2) → ℕ → Plane → ℂ := fun J n =>
    iterCovD (conn (apA X₀ X n)) e J (apφ X₀ X n) with hD
  have hXGm : MemLp (fun x => (X.G x : ℂ)) 2 volume :=
    SobolevScalar.memLp_complex_ofReal (j.hWG.nil ▸ j.hWGm [] (Nat.zero_le _))
  have hVc : IsWeakJet 3 (fun x => (X.G x : ℂ)) (fun J x => (V J x : ℂ)) := weakJet_ofReal hV
  have hlimG : ∀ m ∈ Finset.range (3 + 1), Tendsto (fun n => gradNorm m 2
      (gaussTension (apφ X₀ X n) (curv (conn (apA X₀ X n)) (e 0) (e 1)))) atTop
      (𝓝 (wordNorm V m 2)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    refine tendsto_finsetSum _ fun J _ => ?_
    have hJ : (List.ofFn J).length = m := List.length_ofFn
    obtain ⟨hmem, ht⟩ := hGcc.tendsto_jet hVc hXGm hGc0 (List.ofFn J) (by omega) (by omega)
    obtain ⟨hmem, ht⟩ := hGcc.tendsto_jet hVc hXGm hGc0 (List.ofFn J) (by omega) (by omega)
    have hVm : AEStronglyMeasurable (V (List.ofFn J)) volume := by
      have := Complex.reCLM.continuous.comp_aestronglyMeasurable hmem.aestronglyMeasurable
      exact this.congr (Eventually.of_forall fun x => by simp)
    have h1 := tendsto_eLpNorm_of_sub hmem.eLpNorm_ne_top ht
    rw [SobolevScalar.eLpNorm_complex_ofReal hVm] at h1
    exact h1.congr fun n => (eLpNorm_iterD_gauss hGcc hGcg n _).symm
  have hlimU : ∀ m ∈ Finset.Icc 1 3, Tendsto (fun n => jetNorm (fun J => D J n) m 2) atTop
      (𝓝 (jetNorm U m 2)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    refine tendsto_finsetSum _ fun J _ => ?_
    have hJ : (List.ofFn J).length = m := List.length_ofFn
    have hJ0 : List.ofFn J ≠ [] := by
      intro h0; rw [h0, List.length_nil] at hJ; omega
    exact tendsto_eLpNorm_of_sub (hUfin _ hJ0 (by omega)).eLpNorm_ne_top
      (tendsto_iterCovD_ap hN j hU hUfin _ (by omega))
  have hlim : Tendsto (fun n => covEnergy 3 (conn (apA X₀ X n)) (apφ X₀ X n)) atTop
      (𝓝 (eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2 +
        ∑ n ∈ Finset.range (3 + 1), wordNorm V n 2 ^ 2 +
        ∑ n ∈ Finset.Icc 1 3, jetNorm U n 2 ^ 2)) := by
    refine ((ENNReal.Tendsto.pow (charge_limit hN j).1).add ?_).add ?_
    · exact tendsto_finsetSum _ fun m hm => ENNReal.Tendsto.pow (hlimG m hm)
    · exact tendsto_finsetSum _ fun m hm => ENNReal.Tendsto.pow (hlimU m hm)
  have hlt : ENNReal.ofReal E < ENNReal.ofReal (max E 0 + 1) := by
    refine (ENNReal.ofReal_le_ofReal (le_max_left E 0)).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
  exact (hlim.eventually_lt_const (lt_of_le_of_lt hen hlt)).mono fun _ => le_of_lt

/-- The covariant energies of order `N` and the `H^N` norms of the perturbations are uniformly
bounded. -/
private theorem exists_uniform_bound {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X)
    {Gc : ℕ → Plane → ℂ} (hGcc : HC N Gc)
    (hGcg : ∀ n x, Gc n x = (gaussI (apA X₀ X n) (apφ X₀ X n) x : ℂ)) :
    ∃ Mb : ℝ≥0∞, Mb ≠ ⊤ ∧ ∀ n, covEnergy N (conn (apA X₀ X n)) (apφ X₀ X n) +
      ∑ k, hNorm N (fun x => apA X₀ X n k x - X₀.a k x) +
      hNorm N (fun x => apφ X₀ X n x - X₀.φ x) ≤ Mb := by
  set D : List (Fin 2) → ℕ → Plane → ℂ := fun J n =>
    iterCovD (conn (apA X₀ X n)) e J (apφ X₀ X n) with hD
  obtain ⟨Bch, hBch⟩ := (charge_limit hN j).2
  obtain ⟨BG, hBG⟩ := hGcc.hNorm_bdd
  obtain ⟨Bu, hBu⟩ := j.hcφ.hNorm_bdd
  choose Bv hBv using fun k => (j.hcA k).hNorm_bdd
  have hBD : ∀ (m : ℕ) (J : Fin m → Fin 2), ∃ B : ℝ≥0, 1 ≤ m → m ≤ N →
      ∀ n, eLpNorm (D (List.ofFn J) n) 2 volume ≤ B := by
    intro m J
    by_cases hm : 1 ≤ m ∧ m ≤ N
    · have h0 : List.ofFn J ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_ofFn, List.length_nil] at this
        omega
      obtain ⟨B, hB⟩ := (l2c_iterCovD_ap hN j _ h0
        (by rw [List.length_ofFn]; exact hm.2)).bdd
      exact ⟨B, fun _ _ => hB⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  choose BD hBD using hBD
  refine ⟨(Bch : ℝ≥0∞) ^ 2 + ∑ _m ∈ Finset.range (N + 1), (BG : ℝ≥0∞) ^ 2 +
    ∑ m ∈ Finset.Icc 1 N, (∑ J : Fin m → Fin 2, (BD m J : ℝ≥0∞)) ^ 2 +
    ∑ k, (Bv k : ℝ≥0∞) + Bu, ?_, fun n => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top ENNReal.coe_ne_top, ?_⟩, ?_⟩, ?_⟩,
      ENNReal.coe_ne_top⟩
    · exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top
    · exact ENNReal.sum_ne_top.2 fun _ _ =>
        ENNReal.pow_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top)
    · exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · exact pow_le_pow_left' (hBch n) 2
  · refine Finset.sum_le_sum fun m hm => pow_le_pow_left' ?_ 2
    have h1 : gradNorm m 2 (gaussTension (apφ X₀ X n)
        (curv (conn (apA X₀ X n)) (e 0) (e 1))) = gradNorm m 2 (Gc n) :=
      Finset.sum_congr rfl fun J _ => eLpNorm_iterD_gauss hGcc hGcg n _
    rw [h1]
    exact (Finset.single_le_sum (f := fun k => gradNorm k 2 (Gc n))
      (fun _ _ => zero_le) hm).trans (hBG n)
  · refine Finset.sum_le_sum fun m hm => pow_le_pow_left' ?_ 2
    rw [Finset.mem_Icc] at hm
    exact Finset.sum_le_sum fun J _ => hBD m J hm.1 hm.2 n
  · refine Finset.sum_le_sum fun k _ => ?_
    have h1 : (fun x => apA X₀ X n k x - X₀.a k x) =
        fun x => (smo n (pertA X₀ X k) x).re := by
      funext x
      exact add_sub_cancel_left (X₀.a k x) _
    have h2 : (fun x => (((smo n (pertA X₀ X k) x).re : ℝ) : ℂ)) = smo n (pertA X₀ X k) := by
      funext x
      rw [congrFun (smo_pertA X₀ X n k) x, Complex.ofReal_re]
    have h3 : ContDiff ℝ ∞ fun x => (smo n (pertA X₀ X k) x).re :=
      Complex.reCLM.contDiff.comp ((j.hcA k).smooth n)
    rw [h1, ← hNorm_ofReal h3, h2]
    exact hBv k n
  · have h1 : (fun x => apφ X₀ X n x - X₀.φ x) = smo n (pertφ X₀ X) := by
      funext x
      exact add_sub_cancel_left (X₀.φ x) _
    rw [h1]
    exact hBu n

/-- The approximations converge to `(a, φ)` in `L²`. -/
private theorem tendsto_L2_ap {N : ℕ} {X₀ X : FEConfig} (j : Jets N X₀ X) :
    Tendsto (fun n => ∑ k, eLpNorm (fun x => apA X₀ X n k x - X.a k x) 2 volume +
      eLpNorm (fun x => apφ X₀ X n x - X.φ x) 2 volume) atTop (𝓝 0) := by
  have h1 : ∀ k, Tendsto (fun n => eLpNorm (fun x => apA X₀ X n k x - X.a k x) 2 volume) atTop
      (𝓝 0) := by
    intro k
    refine (tendsto_smo (j.memLp_pertA k)).congr fun n => ?_
    have h2 : (fun x => smo n (pertA X₀ X k) x - pertA X₀ X k x) =
        fun x => ((apA X₀ X n k x - X.a k x : ℝ) : ℂ) := by
      funext x
      rw [congrFun (smo_pertA X₀ X n k) x]
      simp only [pertA, Complex.ofReal_sub]
      ring
    have hm : AEStronglyMeasurable (fun x => apA X₀ X n k x - X.a k x) volume :=
      (j.smooth_apA n k).continuous.aestronglyMeasurable.sub (X.memLp_a k).aestronglyMeasurable
    rw [h2, SobolevScalar.eLpNorm_complex_ofReal hm]
  have h2 : Tendsto (fun n => eLpNorm (fun x => apφ X₀ X n x - X.φ x) 2 volume) atTop (𝓝 0) := by
    refine (tendsto_smo j.memLp_pertφ).congr fun n => ?_
    congr 1
    funext x
    change smo n (pertφ X₀ X) x - (X.φ x - X₀.φ x) =
      X₀.φ x + smo n (pertφ X₀ X) x - X.φ x
    ring
  have h3 := (tendsto_finsetSum Finset.univ fun k _ => h1 k).add h2
  rwa [Finset.sum_const_zero, add_zero] at h3

/-- The approximations are Cauchy in `H² × H²`, and their Gauss tension fields in `H¹`. -/
private theorem cauchy_ap {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (j : Jets N X₀ X)
    {Gc : ℕ → Plane → ℂ} (hGcc : HC N Gc)
    (hGcg : ∀ n x, Gc n x = (gaussI (apA X₀ X n) (apφ X₀ X n) x : ℂ))
    (ε : ℝ≥0) (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀,
      ∑ k, hNorm 2 (fun x => apA X₀ X n k x - apA X₀ X m k x) +
      hNorm 2 (fun x => apφ X₀ X n x - apφ X₀ X m x) +
      hNorm 1 (fun x => gaussI (apA X₀ X n) (apφ X₀ X n) x -
        gaussI (apA X₀ X m) (apφ X₀ X m) x) ≤ ε := by
  set δ : ℝ≥0 := ε / 4 with hδd
  have hδ : 0 < δ := div_pos hε (by norm_num)
  choose nv hnv using fun k => ((j.hcA k).mono (by omega : 2 ≤ N)).hNorm_cauchy hδ
  obtain ⟨nu, hnu⟩ := (j.hcφ.mono (by omega : 2 ≤ N)).hNorm_cauchy hδ
  obtain ⟨nG, hnG⟩ := (hGcc.mono (by omega : 1 ≤ N)).hNorm_cauchy hδ
  refine ⟨max (max (nv 0) (nv 1)) (max nu nG), fun n hn m hm => ?_⟩
  have hn' : ∀ p, max (max (nv 0) (nv 1)) (max nu nG) ≤ p →
      (∀ k, nv k ≤ p) ∧ nu ≤ p ∧ nG ≤ p := by
    intro p hp
    simp only [max_le_iff] at hp
    refine ⟨fun k => ?_, hp.2.1, hp.2.2⟩
    fin_cases k
    · exact hp.1.1
    · exact hp.1.2
  obtain ⟨a1, a2, a3⟩ := hn' n hn
  obtain ⟨b1, b2, b3⟩ := hn' m hm
  have hsum : (ε : ℝ≥0∞) = (∑ _k : Fin 2, (δ : ℝ≥0∞)) + δ + δ := by
    have h1 : ε = δ + δ + δ + δ := by
      rw [← NNReal.coe_inj]
      push_cast [hδd]
      ring
    rw [h1, Fin.sum_univ_two]
    push_cast
    rfl
  rw [hsum]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_) ?_
  · set r : ℕ → Plane → ℝ := fun p x => (smo p (pertA X₀ X k) x).re with hr
    have hrs : ∀ p, ContDiff ℝ ∞ (r p) := fun p =>
      Complex.reCLM.contDiff.comp ((j.hcA k).smooth p)
    have h1 : (fun x => apA X₀ X n k x - apA X₀ X m k x) = fun x => r n x - r m x := by
      funext x
      exact add_sub_add_left_eq_sub _ _ (X₀.a k x)
    have h2 : (fun x => ((r n x - r m x : ℝ) : ℂ)) =
        fun x => smo n (pertA X₀ X k) x - smo m (pertA X₀ X k) x := by
      funext x
      rw [Complex.ofReal_sub, congrFun (smo_pertA X₀ X n k) x,
        congrFun (smo_pertA X₀ X m k) x]
      simp only [hr, congrFun (smo_pertA X₀ X _ k) x, Complex.ofReal_re]
    have h3 : ContDiff ℝ ∞ fun x => r n x - r m x := (hrs n).sub (hrs m)
    rw [h1, ← hNorm_ofReal h3, h2]
    exact hnv k _ (a1 k) _ (b1 k)
  · have h1 : (fun x => apφ X₀ X n x - apφ X₀ X m x) =
        fun x => smo n (pertφ X₀ X) x - smo m (pertφ X₀ X) x := by
      funext x
      exact add_sub_add_left_eq_sub _ _ (X₀.φ x)
    rw [h1]
    exact hnu _ a2 _ b2
  · have h2 : (fun x => ((gaussI (apA X₀ X n) (apφ X₀ X n) x -
        gaussI (apA X₀ X m) (apφ X₀ X m) x : ℝ) : ℂ)) = fun x => Gc n x - Gc m x := by
      funext x
      rw [hGcg, hGcg, Complex.ofReal_sub]
    have h3 : ∀ p, ContDiff ℝ ∞ (gaussI (apA X₀ X p) (apφ X₀ X p)) := fun p => by
      have h4 : gaussI (apA X₀ X p) (apφ X₀ X p) = fun x => (Gc p x).re := by
        funext x; rw [hGcg, Complex.ofReal_re]
      rw [h4]
      exact Complex.reCLM.contDiff.comp (hGcc.smooth p)
    have h5 : ContDiff ℝ ∞ fun x => gaussI (apA X₀ X n) (apφ X₀ X n) x -
        gaussI (apA X₀ X m) (apφ X₀ X m) x := (h3 _).sub (h3 _)
    rw [← hNorm_ofReal h5, h2]
    exact hnG _ a3 _ b3

/-! ### The approximation theorem -/

/-- Data in `𝔍^N` are limits of smooth data, with convergence of the covariant energies. -/
theorem exists_approx_data {N : ℕ} (hN : 3 ≤ N) {X₀ X : FEConfig} (hX₀ : IsBackground X₀)
    (h : IsAffineData N X₀ X) {E : ℝ} (hE : HasEnergyLe 3 X (ENNReal.ofReal E)) :
    ∃ (aI : ℕ → Fin 2 → Plane → ℝ) (φI : ℕ → Plane → ℂ) (M : ℝ≥0),
      (∀ n, IsAffineDatum X₀ (aI n) (φI n)) ∧
      (∀ n, covEnergy 3 (conn (aI n)) (φI n) ≤ ENNReal.ofReal (max E 0 + 1)) ∧
      (∀ n, covEnergy N (conn (aI n)) (φI n) + ∑ k, hNorm N (fun x => aI n k x - X₀.a k x) +
        hNorm N (fun x => φI n x - X₀.φ x) ≤ M) ∧
      Tendsto (fun n => ∑ k, eLpNorm (fun x => aI n k x - X.a k x) 2 volume +
        eLpNorm (fun x => φI n x - X.φ x) 2 volume) atTop (𝓝 0) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∑ k, hNorm 2 (fun x => aI n k x - aI m k x) +
        hNorm 2 (fun x => φI n x - φI m x) +
        hNorm 1 (fun x => gaussI (aI n) (φI n) x - gaussI (aI m) (φI m) x) ≤ ε := by
  -- Step 0: the weak derivatives of the perturbations
  choose Va hVa hVaf using h.a
  obtain ⟨Wu, hWu, hWuf⟩ := h.φ
  obtain ⟨WG, hWG, hWGf⟩ := h.G
  have j : Jets N X₀ X :=
    ⟨hX₀, Va, hVa, fun k => memLp_of_sobNorm (hVaf k), Wu, hWu, memLp_of_sobNorm hWuf,
      WG, hWG, memLp_of_sobNorm hWGf⟩
  -- Step 1: the Gauss tension fields of the mollified data
  obtain ⟨Gc, hGcc, hGcg, hGc0⟩ := exists_gauss_seq hN j
  -- Step 2: the energies of order `3` converge, hence are eventually at most `max E 0 + 1`
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_covEnergy_le hN j hGcc hGcg hGc0 hE)
  -- Step 3: uniform bounds of order `N`
  obtain ⟨Mb, hMb, hMbb⟩ := exists_uniform_bound hN j hGcc hGcg
  -- Step 4: take the tail of the sequence
  refine ⟨fun n => apA X₀ X (n + n₁), fun n => apφ X₀ X (n + n₁), Mb.toNNReal,
    fun n => isAffineDatum_ap j _, fun n => hn₁ _ (Nat.le_add_left _ _), fun n => ?_,
    (tendsto_L2_ap j).comp (tendsto_add_atTop_nat n₁), fun ε hε => ?_⟩
  · rw [ENNReal.coe_toNNReal hMb]
    exact hMbb _
  · obtain ⟨n₀, hn₀⟩ := cauchy_ap hN j hGcc hGcg ε hε
    exact ⟨n₀, fun n hn m hm => hn₀ _ (le_add_right hn) _ (le_add_right hm)⟩

end Magnetic
