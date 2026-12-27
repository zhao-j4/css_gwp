module

public import css_gwp.Configurations.SmoothRep
public import css_gwp.Configurations.Schematic
import css_gwp.Configurations.ConnSmooth
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.MagneticJet
import Mathlib.MeasureTheory.Function.L2Space
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import css_gwp.Configurations.ProductJet

/-!
# Smoothness and bounds for the scalar field of a smooth configuration

Proposition B.5 of the paper: in Coulomb gauge the scalar field of a smooth configuration is smooth
and bounded with all its derivatives, with the bound (B.2).

For the smoothness, the covariant derivatives `𝐃_L φ`, multiplied by smooth coefficients, form a
class of functions which is closed under weak differentiation, since the potential is smooth; hence
`φ` has weak derivatives of every order in `L²_loc`. For the bounds, `∇^{(n)} φ` is expanded in
terms of the covariant derivatives by the schematic formula (Lemma B.7).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Covariant jets for a smooth representative of the connection -/

private lemma conn_apply_e (a : Fin 2 → Plane → ℝ) (j : Fin 2) (x : Plane) :
    conn a x (e j) = a j x := by
  simp [conn, e, Fin.sum_univ_two]
  fin_cases j <;> simp

private lemma contDiff_conn_smooth {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k)) :
    ContDiff ℝ ∞ (conn a) := by
  unfold conn
  exact ContDiff.sum fun k _ => (ha k).smul contDiff_const

private lemma memLpLoc_of_cont {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLpLoc f p := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hM))

/-- A covariant jet only depends on the a.e. class of the connection. -/
private lemma isCovJet_congr_conn {a b : Fin 2 → Plane → ℝ} (hab : ∀ k, a k =ᵐ[volume] b k)
    {N : ℕ} {Φ : Plane → ℂ} {U : List (Fin 2) → Plane → ℂ} (h : IsCovJet (conn a) N Φ U) :
    IsCovJet (conn b) N Φ U := by
  refine ⟨h.nil, fun j J hJ => ?_⟩
  obtain ⟨h1, h2⟩ := h.cons j J hJ
  have he : (fun x => (conn a x (e j) : ℂ) * U J x) =ᵐ[volume]
      fun x => (conn b x (e j) : ℂ) * U J x := by
    filter_upwards [hab j] with x hx
    rw [conn_apply_e, conn_apply_e, hx]
  refine ⟨h1.congr (ae_restrict_of_ae he), h2.congr_ae EventuallyEq.rfl (ae_restrict_of_ae ?_)⟩
  filter_upwards [hab j] with x hx
  rw [conn_apply_e, conn_apply_e, hx]

/-- Uniqueness of covariant jets: those of a smooth function are its classical covariant
derivatives. -/
private lemma iterCovD_ae_eq {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k)) {N : ℕ}
    {Φ g : Plane → ℂ} {U : List (Fin 2) → Plane → ℂ} (hU : IsCovJet (conn a) N Φ U)
    (hg : ContDiff ℝ ∞ g) (hae : Φ =ᵐ[volume] g) :
    ∀ J : List (Fin 2), J.length ≤ N → iterCovD (conn a) e J g =ᵐ[volume] U J := by
  intro J
  induction J with
  | nil =>
    intro _
    rw [hU.nil]
    exact hae.symm
  | cons j J ih =>
    intro hJ
    have hJ' : J.length < N := by simpa using hJ
    have ih' := ih hJ'.le
    have hg' := (isCovJet_of_contDiff (contDiff_conn_smooth ha) hg (J.length + 1)).cons j J
      (Nat.lt_succ_self _)
    have h1 := hg'.2.congr_ae (f' := U J)
      (g' := fun x => iterCovD (conn a) e (j :: J) g x +
        Complex.I * (conn a x (e j) : ℂ) * U J x)
      (ae_restrict_of_ae ih') (ae_restrict_of_ae (by
        filter_upwards [ih'] with x hx
        rw [hx]))
    have h2 := HasWeakDeriv.ae_unique isOpen_univ h1 (hU.cons j J hJ').2
    rw [Measure.restrict_univ] at h2
    filter_upwards [h2] with x hx
    exact add_right_cancel hx

/-! ### Sup norms of the covariant derivatives -/

private lemma linfty_nil : ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ), MemLpLoc A 2 → IsCovJet A 2 Φ U → wordNorm U 1 2 < ⊤ →
    wordNorm U 2 2 < ⊤ → MemLp (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume →
    eLpNorm (U []) ⊤ volume ≤ C * (1 + eLpNorm (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume ^ (1 / 3 : ℝ) *
      wordNorm U 2 2 ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC⟩ := magnetic_sobolev_Linfty
  refine ⟨C, fun A Φ U hA hU h1 h2 hq => ?_⟩
  rw [hU.nil]
  exact hC A Φ U hA hU h1 h2 hq

private lemma linfty_word : ∃ C : ℝ≥0, ∀ (A : Plane → Plane →L[ℝ] ℝ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ) (N : ℕ) (L : List (Fin 2)), MemLpLoc A 2 → IsCovJet A N Φ U →
    L.length + 2 ≤ N → (∀ J : List (Fin 2), J.length ≤ 2 → MemLp (U (J ++ L)) 2 volume) →
    eLpNorm (U L) ⊤ volume ≤ C * eLpNorm (U L) 2 volume ^ (1 / 2 : ℝ) *
      wordNorm (fun J => U (J ++ L)) 2 2 ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  refine ⟨C, fun A Φ U N L hA hU hN hmem => ?_⟩
  have hjet : IsCovJet A 2 (U L) (fun J => U (J ++ L)) :=
    ⟨rfl, fun j J hJ => hU.cons j (J ++ L) (by rw [List.length_append]; omega)⟩
  have hfin : ∀ m ≤ 2, jetNorm (fun J => U (J ++ L)) m 2 < ⊤ := fun m hm =>
    ENNReal.sum_lt_top.2 fun J _ =>
      (hmem (List.ofFn J) (by rw [List.length_ofFn]; exact hm)).eLpNorm_lt_top
  exact hC A (U L) (fun J => U (J ++ L)) hA ⟨hjet, hfin⟩

/-! ### The derivatives in terms of the covariant derivatives -/

private lemma enorm_list_prod_le {α : Type*} (f : α → ℂ) {M : ℝ≥0∞} :
    ∀ l : List α, (∀ q ∈ l, ‖f q‖ₑ ≤ M) → ‖(l.map f).prod‖ₑ ≤ M ^ l.length
  | [], _ => by simp
  | q :: l, h => by
    rw [List.map_cons, List.prod_cons, eNorm_mul, List.length_cons, pow_succ']
    exact mul_le_mul' (h q List.mem_cons_self)
      (enorm_list_prod_le f l fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- The bound of `∂_J g` for one word `J`, from the schematic formula with the connections `0`
and `a`. -/
private lemma eLpNorm_iterD_le (J : List (Fin 2)) : ∃ K : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ)
    (g : Plane → ℂ) (A B : ℝ≥0∞), (∀ k, ContDiff ℝ ∞ (a k)) → ContDiff ℝ ∞ g →
    (∀ k (L : List (Fin 2)), L.length < J.length → eLpNorm (iterD e L (a k)) ⊤ volume ≤ A) →
    (∀ L : List (Fin 2), L.length ≤ J.length →
      eLpNorm (iterCovD (conn a) e L g) ⊤ volume ≤ B) →
    eLpNorm (iterD e J g) ⊤ volume ≤ K * max A 1 ^ J.length * B := by
  obtain ⟨c, hsupp, hc⟩ := schematic_identity J
  refine ⟨1 + ∑ τ ∈ c.support, ‖c τ‖₊, fun a g A B ha hg hA hB => ?_⟩
  set M := max A 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have h1 : ∀ᵐ x, ∀ (k : Fin 2) (L : List (Fin 2)), L.length < J.length →
      ‖iterD e L (a k) x‖ₑ ≤ M := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun L => ?_
    by_cases hL : L.length < J.length
    · filter_upwards [eNorm_ae_le_eLpNormEssSup (iterD e L (a k)) volume] with x hx _
      exact hx.trans (eLpNormEssSup_le_eLpNorm_top.trans ((hA k L hL).trans (le_max_left _ _)))
    · exact Eventually.of_forall fun x h => absurd h hL
  have h2 : ∀ᵐ x, ∀ L : List (Fin 2), L.length ≤ J.length →
      ‖iterCovD (conn a) e L g x‖ₑ ≤ B := by
    refine ae_all_iff.2 fun L => ?_
    by_cases hL : L.length ≤ J.length
    · filter_upwards [eNorm_ae_le_eLpNormEssSup (iterCovD (conn a) e L g) volume] with x hx _
      exact hx.trans (eLpNormEssSup_le_eLpNorm_top.trans (hB L hL))
    · exact Eventually.of_forall fun x h => absurd h hL
  have hgm : AEStronglyMeasurable (iterD e J g) volume :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hg.contDiffOn e J)).continuous
      |>.aestronglyMeasurable
  rw [eLpNorm_exponent_top hgm]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [h1, h2] with x hx1 hx2
  have hconn : conn (fun (_ : Fin 2) (_ : Plane) => (0 : ℝ)) = 0 := by
    funext y
    simp [conn]
  have hid := hc (fun _ _ => 0) a g (fun _ => contDiff_const) ha hg x
  rw [hconn, iterCovD_zero] at hid
  rw [hid]
  have hterm : ∀ τ ∈ c.support, ‖c τ * τ.eval (fun k L => iterD e L fun y => 0 - a k y)
      (fun L => iterCovD (conn a) e L g) x‖ₑ ≤ ‖c τ‖₊ * (M ^ J.length * B) := by
    intro τ hτ
    obtain ⟨hlen, hsum⟩ := hsupp τ hτ
    have hd : τ.derivs = (τ.1.map fun q => q.1.length).sum + τ.2.length := rfl
    rw [eNorm_mul]
    refine mul_le_mul' le_rfl (le_trans ?_ (mul_le_mul'
      (pow_le_pow_right₀ hM1 (show τ.1.length ≤ J.length by omega)) le_rfl))
    rw [STerm.eval, eNorm_mul]
    refine mul_le_mul' (enorm_list_prod_le _ _ fun q hq => ?_) (hx2 _ (by omega))
    have hq' : q.1.length ≤ (τ.1.map fun q => q.1.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hq)
    have hneg : iterD e q.1 (fun y => 0 - a q.2 y) = fun y => -iterD e q.1 (a q.2) y := by
      have h := iterD_clm_comp e (-ContinuousLinearMap.id ℝ ℝ) (ha q.2) q.1
      simpa using h
    rw [hneg, ← ofReal_norm, Complex.norm_real, norm_neg, ofReal_norm]
    exact hx1 q.2 q.1 (by omega)
  calc ‖iterCovD (conn a) e J g x + c.sum fun τ z => z * τ.eval
          (fun k L => iterD e L fun y => 0 - a k y) (fun L => iterCovD (conn a) e L g) x‖ₑ
      ≤ B + ∑ τ ∈ c.support, ‖c τ‖₊ * (M ^ J.length * B) := by
        refine (eNorm_add_le _ _).trans (add_le_add (hx2 J le_rfl) ?_)
        exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ M ^ J.length * B + ∑ τ ∈ c.support, ‖c τ‖₊ * (M ^ J.length * B) := by
        gcongr
        exact le_mul_of_one_le_left' (one_le_pow₀ hM1)
    _ = _ := by
        rw [← Finset.sum_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.ofNNReal_finsetSum]
        ring

/-- The bound of `∇^{(n)} g` in terms of the sup norms of the derivatives of the potential of order
`< n` and of the covariant derivatives of `g` of order `≤ n`. -/
private lemma gradNorm_top_le (n : ℕ) : ∃ K : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ)
    (g : Plane → ℂ) (A B : ℝ≥0∞), (∀ k, ContDiff ℝ ∞ (a k)) → ContDiff ℝ ∞ g →
    (∀ k (L : List (Fin 2)), L.length < n → eLpNorm (iterD e L (a k)) ⊤ volume ≤ A) →
    (∀ L : List (Fin 2), L.length ≤ n → eLpNorm (iterCovD (conn a) e L g) ⊤ volume ≤ B) →
    gradNorm n ⊤ g ≤ K * max A 1 ^ n * B := by
  choose K hK using fun J : Fin n → Fin 2 => eLpNorm_iterD_le (List.ofFn J)
  refine ⟨∑ J, K J, fun a g A B ha hg hA hB => ?_⟩
  rw [gradNorm, ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun J _ => ?_
  have h := hK J a g A B ha hg (by simpa only [List.length_ofFn] using hA)
    (by simpa only [List.length_ofFn] using hB)
  simpa only [List.length_ofFn] using h

/-! ### Weak derivatives of every order of the scalar field -/

/-- The functions obtained from the covariant derivatives `U L` by multiplication with smooth
coefficients and addition. -/
private inductive Gen (U : List (Fin 2) → Plane → ℂ) : (Plane → ℂ) → Prop
  | base (c : Plane → ℂ) (hc : ContDiff ℝ ∞ c) (L : List (Fin 2)) : Gen U (fun x => c x • U L x)
  | add {f g : Plane → ℂ} : Gen U f → Gen U g → Gen U (fun x => f x + g x)

/-- The class `Gen U` consists of `L²_loc` functions and is closed under weak differentiation. -/
private lemma Gen.step {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    {U : List (Fin 2) → Plane → ℂ}
    (hU : ∀ (j : Fin 2) J, HasWeakCovD univ (conn a) (e j) (U J) (U (j :: J)))
    (h2 : ∀ J, MemLpLoc (U J) 2) {f : Plane → ℂ} (hf : Gen U f) (j : Fin 2) :
    MemLpLoc f 2 ∧ ∃ f', Gen U f' ∧ HasWeakDeriv univ (e j) f f' := by
  induction hf with
  | base c hc L =>
    refine ⟨fun K hK => ?_, ?_⟩
    · exact (memLpLoc_of_cont hc.continuous ⊤ K hK).smul (r := 2) (h2 L K hK)
    have haj : ContDiff ℝ ∞ fun x => Complex.I * (a j x : ℂ) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ha j))
    have hdc : ContDiff ℝ ∞ fun x => fderiv ℝ c x (e j) :=
      (hc.fderiv_right (by simp)).clm_apply contDiff_const
    refine ⟨fun x => (fderiv ℝ c x (e j) + c x * (Complex.I * (a j x : ℂ))) • U L x +
      c x • U (j :: L) x, .add (.base _ (hdc.add (hc.mul haj)) L) (.base c hc (j :: L)), ?_⟩
    refine (HasWeakDeriv.smul_smooth isOpen_univ hc.contDiffOn (hU j L).2).congr_right
      MeasurableSet.univ fun x _ => ?_
    simp only [conn_apply_e, smul_eq_mul]
    ring
  | add _ _ ihf ihg =>
    obtain ⟨mf, f', hf', df⟩ := ihf
    obtain ⟨mg, g', hg', dg⟩ := ihg
    exact ⟨fun K hK => (mf K hK).add (mg K hK), _, .add hf' hg', df.add dg⟩

/-- A scalar field with covariant derivatives of every order in `L²_loc`, for a smooth connection,
is a.e. equal to a smooth function. -/
private lemma exists_smooth_of_covJet {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    {U : List (Fin 2) → Plane → ℂ}
    (hU : ∀ (j : Fin 2) J, HasWeakCovD univ (conn a) (e j) (U J) (U (j :: J)))
    (h2 : ∀ J, MemLpLoc (U J) 2) :
    ∃ g : Plane → ℂ, ContDiff ℝ ∞ g ∧ U [] =ᵐ[volume] g := by
  have key : ∀ (j : Fin 2) (f : {f // Gen U f}), ∃ f' : {f // Gen U f},
      HasWeakDeriv univ (e j) f.1 f'.1 := by
    intro j f
    obtain ⟨-, f', hf', h⟩ := Gen.step ha hU h2 f.2 j
    exact ⟨⟨f', hf'⟩, h⟩
  choose D hD using key
  have h0 : Gen U (U []) := by
    have h : Gen U (fun x => (1 : ℂ) • U [] x) := .base (fun _ => 1) contDiff_const []
    simpa only [one_smul] using h
  let W : List (Fin 2) → {f // Gen U f} := fun J => J.foldr D ⟨U [], h0⟩
  obtain ⟨g, hg, hae⟩ := exists_contDiff_rep (V := fun J => (W J).1)
    (fun j J => hD j (W J)) (fun J => (Gen.step ha hU h2 (W J).2 0).1)
  exact ⟨g, hg, (hae []).symm⟩

private lemma memLpLoc_two_of_charge {φ : Plane → ℂ} (hφ : AEStronglyMeasurable φ volume)
    (hq : MemLp (fun x => 1 - ‖φ x‖ ^ 2) 2 volume) : MemLpLoc φ 2 := by
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  rw [memLp_two_iff_integrable_sq_norm hφ.restrict]
  have h1 : Integrable (fun x => 1 - ‖φ x‖ ^ 2) (volume.restrict K) :=
    (hq.restrict K).integrable one_le_two
  refine ((integrable_const (1 : ℝ)).sub h1).congr (Eventually.of_forall fun x => ?_)
  simp

/-! ### Proposition B.5 -/

/-- Proposition B.5, qualitative part. -/
theorem scalar_smooth {X : FEConfig} (hX : IsSmoothConfig X) (hC : X.IsCoulomb) :
    ∃ φ : Plane → ℂ, ContDiff ℝ ∞ φ ∧ X.φ =ᵐ[volume] φ ∧ ∀ n, gradNorm n ⊤ φ < ⊤ := by
  obtain ⟨a, ha, haae, hainf, -⟩ := conn_smooth hX hC
  obtain ⟨U, hUX, hU2⟩ := hX.scalar
  have hUa : ∀ N, IsCovJet (conn a) N X.φ U := fun N => isCovJet_congr_conn haae (hUX N)
  have hnil : U [] = X.φ := (hUa 0).nil
  have hcons : ∀ (j : Fin 2) J, HasWeakCovD univ (conn a) (e j) (U J) (U (j :: J)) :=
    fun j J => (hUa (J.length + 1)).cons j J (Nat.lt_succ_self _)
  have hφm : AEStronglyMeasurable X.φ volume := by
    have h := (hcons 0 []).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ, hnil] at h
  have h2 : ∀ J, MemLpLoc (U J) 2 := by
    intro J
    rcases eq_or_ne J [] with rfl | hJ
    · rw [hnil]
      exact memLpLoc_two_of_charge hφm X.memLp_charge
    · exact fun K _ => (hU2 J hJ).restrict K
  obtain ⟨φ, hφ, hφae⟩ := exists_smooth_of_covJet ha hcons h2
  rw [hnil] at hφae
  refine ⟨φ, hφ, hφae, fun n => ?_⟩
  have hA : MemLpLoc (conn a) 2 := memLpLoc_of_cont (contDiff_conn_smooth ha).continuous 2
  have hw : ∀ (V : List (Fin 2) → Plane → ℂ) (m : ℕ),
      (∀ J : List (Fin 2), J.length = m → MemLp (V J) 2 volume) → wordNorm V m 2 < ⊤ :=
    fun V m h => ENNReal.sum_lt_top.2 fun J _ => (h _ List.length_ofFn).eLpNorm_lt_top
  have hne : ∀ J : List (Fin 2), 0 < J.length → MemLp (U J) 2 volume :=
    fun J hJ => hU2 J (List.ne_nil_of_length_pos hJ)
  have hsup : ∀ L : List (Fin 2), eLpNorm (U L) ⊤ volume < ⊤ := by
    intro L
    rcases eq_or_ne L [] with rfl | hL
    · obtain ⟨C, hC⟩ := linfty_nil
      have h1 := hw U 1 fun J hJ => hne J (by omega)
      have h2' := hw U 2 fun J hJ => hne J (by omega)
      refine (hC _ _ U hA (hUa 2) h1 h2' X.memLp_charge).trans_lt ?_
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩)
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) X.memLp_charge.eLpNorm_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2'.ne)
    · obtain ⟨C, hC⟩ := linfty_word
      have hmem : ∀ J : List (Fin 2), MemLp (U (J ++ L)) 2 volume :=
        fun J => hU2 _ (by simp [hL])
      refine (hC _ _ U (L.length + 2) L hA (hUa _) le_rfl fun J _ => hmem J).trans_lt ?_
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hU2 L hL).eLpNorm_ne_top))
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hw _ 2 fun J _ => hmem J).ne)
  obtain ⟨K, hK⟩ := gradNorm_top_le n
  set A : ℝ≥0∞ := ∑ m ∈ Finset.range n, ∑ k, gradNorm m ⊤ (a k) with hAdef
  set B : ℝ≥0∞ := ∑ m ∈ Finset.range (n + 1), wordNorm U m ⊤ with hBdef
  have hAtop : A ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => ENNReal.sum_ne_top.2 fun k _ =>
    (hainf m k).ne
  have hBtop : B ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => ENNReal.sum_ne_top.2 fun J _ =>
    (hsup _).ne
  refine (hK a φ A B ha hφ (fun k L hL => ?_) (fun L hL => ?_)).trans_lt ?_
  · refine (eLpNorm_le_wordNorm (fun J => iterD e J (a k)) L ⊤).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 hL))
    exact Finset.single_le_sum (f := fun k => gradNorm L.length ⊤ (a k)) (fun _ _ => zero_le)
      (Finset.mem_univ k)
  · rw [eLpNorm_congr_ae (iterCovD_ae_eq ha (hUa L.length) hφ hφae L le_rfl)]
    exact (eLpNorm_le_wordNorm U L ⊤).trans (Finset.single_le_sum (f := fun m => wordNorm U m ⊤)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hL)))
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.pow_lt_top (max_lt hAtop.lt_top ENNReal.one_lt_top))) hBtop.lt_top

/-- Proposition B.5, the bound (B.2): `‖∇^{(n)} φ‖_{L^∞}` is bounded in terms of
`‖𝐃^{(≤n+1)} 𝐃φ‖_{L²}`, `‖½(1 - |φ|²)‖_{L²}` and `‖F₁₂‖_{H^n}`. -/
theorem scalar_bound (n : ℕ) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0) (X : FEConfig)
    (U : List (Fin 2) → Plane → ℂ) (V : List (Fin 2) → Plane → ℝ) (a : Fin 2 → Plane → ℝ)
    (φ : Plane → ℂ), X.IsCoulomb → IsCovJet (conn X.a) (n + 2) X.φ U → IsWeakJet n X.F V →
    (∀ k, ContDiff ℝ ∞ (a k)) → (∀ k, X.a k =ᵐ[volume] a k) → ContDiff ℝ ∞ φ →
    X.φ =ᵐ[volume] φ → eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) / 2) 2 volume ≤ M → sobNorm V n ≤ M →
    ∑ m ∈ Finset.Icc 1 (n + 2), wordNorm U m 2 ≤ M → gradNorm n ⊤ φ ≤ C M := by
  obtain ⟨K, hK⟩ := gradNorm_top_le n
  obtain ⟨C₀, hC₀⟩ := linfty_nil
  obtain ⟨C₁, hC₁⟩ := linfty_word
  choose Ca hCa using conn_bound
  let A : ℝ≥0 → ℝ≥0∞ := fun M => ∑ m ∈ Finset.range n, (Ca m M : ℝ≥0∞)
  let B : ℝ≥0 → ℝ≥0∞ := fun M =>
    C₀ * (1 + (2 * M : ℝ≥0∞) ^ (1 / 3 : ℝ) * (M : ℝ≥0∞) ^ (1 / 3 : ℝ)) +
      C₁ * (M : ℝ≥0∞) ^ (1 / 2 : ℝ) * (4 * M : ℝ≥0∞) ^ (1 / 2 : ℝ)
  have htop : ∀ M, (K : ℝ≥0∞) * max (A M) 1 ^ n * B M ≠ ⊤ := by
    intro M
    have hA : A M ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top
    have h2 : (2 * M : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
    have h4 : (4 * M : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
    have r : ∀ {x : ℝ≥0∞} {p : ℝ}, 0 ≤ p → x ≠ ⊤ → x ^ p ≠ ⊤ :=
      fun hp hx => ENNReal.rpow_ne_top_of_nonneg hp hx
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.pow_ne_top (max_lt hA.lt_top ENNReal.one_lt_top).ne)) ?_
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
        (r (by norm_num) h2) (r (by norm_num) ENNReal.coe_ne_top)⟩), ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (r (by norm_num) ENNReal.coe_ne_top)) (r (by norm_num) h4)
  refine ⟨fun M => ((K : ℝ≥0∞) * max (A M) 1 ^ n * B M).toNNReal,
    fun M X U V a φ hC hU hV ha haae hφ hφae hq hVM hUM => ?_⟩
  rw [ENNReal.coe_toNNReal (htop M)]
  have hUa : IsCovJet (conn a) (n + 2) X.φ U := isCovJet_congr_conn haae hU
  have hac : MemLpLoc (conn a) 2 := memLpLoc_of_cont (contDiff_conn_smooth ha).continuous 2
  have hword : ∀ m, 1 ≤ m → m ≤ n + 2 → wordNorm U m 2 ≤ M := fun m h1 h2 =>
    (Finset.single_le_sum (f := fun m => wordNorm U m 2) (fun _ _ => zero_le)
      (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans hUM
  have hmem : ∀ J : List (Fin 2), 1 ≤ J.length → J.length ≤ n + 2 →
      eLpNorm (U J) 2 volume ≤ M ∧ MemLp (U J) 2 volume := by
    intro J h1 h2
    have h := (eLpNorm_le_wordNorm U J 2).trans (hword _ h1 h2)
    exact ⟨h, memLp_of_eLpNorm_lt_top' two_ne_zero (h.trans_lt ENNReal.coe_lt_top)⟩
  have hq2 : eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ≤ 2 * M := by
    have h : (fun x => 1 - ‖X.φ x‖ ^ 2) = (2 : ℝ) • fun x => (1 - ‖X.φ x‖ ^ 2) / 2 := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : ‖(2 : ℝ)‖ₑ = 2 := by
      rw [← ofReal_norm]
      norm_num
    rw [h, eLpNorm_const_smul, h2]
    exact mul_le_mul' le_rfl hq
  have hsup : ∀ L : List (Fin 2), L.length ≤ n → eLpNorm (U L) ⊤ volume ≤ B M := by
    intro L hL
    rcases eq_or_ne L [] with rfl | hne
    · have h1 := hword 1 le_rfl (by omega)
      have h2 := hword 2 (by omega) (by omega)
      refine le_trans ?_ le_self_add
      refine (hC₀ _ _ U hac ⟨hUa.nil, fun j J hJ => hUa.cons j J (by omega)⟩
        (h1.trans_lt ENNReal.coe_lt_top)
        (h2.trans_lt ENNReal.coe_lt_top) X.memLp_charge).trans ?_
      exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul'
        (ENNReal.rpow_le_rpow hq2 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))))
    · have h1 : 1 ≤ L.length := List.length_pos_iff.2 hne
      have hJL : ∀ J : List (Fin 2), J.length ≤ 2 →
          1 ≤ (J ++ L).length ∧ (J ++ L).length ≤ n + 2 := by
        intro J hJ
        rw [List.length_append]
        omega
      refine le_trans ?_ le_add_self
      refine (hC₁ _ _ U (n + 2) L hac hUa (by omega)
        fun J hJ => (hmem _ (hJL J hJ).1 (hJL J hJ).2).2).trans ?_
      have h4 : wordNorm (fun J => U (J ++ L)) 2 2 ≤ 4 * M := by
        have hcard : (4 : ℝ≥0∞) * M = ∑ _J : Fin 2 → Fin 2, (M : ℝ≥0∞) := by
          simp
        rw [hcard]
        refine Finset.sum_le_sum fun J _ => ?_
        have h := hJL (List.ofFn J) (by simp)
        exact (hmem _ h.1 h.2).1
      exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (hmem L h1 (by omega)).1 (by norm_num))) (ENNReal.rpow_le_rpow h4 (by norm_num))
  refine hK a φ (A M) (B M) ha hφ (fun k L hL => ?_) (fun L hL => ?_)
  · have hmono : sobNorm V (L.length + 1) ≤ M := by
      refine le_trans ?_ hVM
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    have h12 : wordNorm U 1 2 + wordNorm U 2 2 ≤ M := by
      refine le_trans ?_ hUM
      rw [← Finset.sum_pair (f := fun m => wordNorm U m 2) (show (1 : ℕ) ≠ 2 by omega)]
      refine Finset.sum_le_sum_of_subset fun m hm => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Finset.mem_Icc.2 (by omega)
    have h := hCa L.length M X U V a hC ⟨hU.nil, fun j J hJ => hU.cons j J (by omega)⟩
      ⟨hV.nil, fun j J hJ => hV.cons j J (by omega)⟩ ha haae hq hmono h12 k
    refine (eLpNorm_le_wordNorm (fun J => iterD e J (a k)) L ⊤).trans (h.trans ?_)
    exact Finset.single_le_sum (f := fun m => (Ca m M : ℝ≥0∞)) (fun _ _ => zero_le)
      (Finset.mem_range.2 hL)
  · rw [eLpNorm_congr_ae (iterCovD_ae_eq ha hUa hφ hφae L (by omega))]
    exact hsup L hL

end Magnetic
