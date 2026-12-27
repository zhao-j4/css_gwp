module

public import css_gwp.Picard.FiniteOrder
public import css_gwp.Picard.Background
import css_gwp.Picard.ExistsIterate.Potential
import css_gwp.Configurations.SmoothRep
import css_gwp.Configurations.ConnSmooth
import css_gwp.Configurations.ScalarSmooth
import css_gwp.Magnetic.Covariant.IterD

/-!
# Smooth data and the absorption argument

Auxiliary file for Theorem C.1: smooth representatives of data of all orders, the smooth background
attached to a smooth configuration in Coulomb gauge, the `L²` distance of covariant derivatives, and
the absorption of the right hand side in the difference estimate.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.FiniteOrder

/-- Weak derivatives up to order `N` of a smooth function are its classical derivatives. -/
theorem ae_eq_iterD_of_weakJet_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : Plane → F} (hg : ContDiff ℝ ∞ g) {N : ℕ}
    {V : List (Fin 2) → Plane → F} (hV : IsWeakJet N f V) (hfg : f =ᵐ[volume] g) :
    ∀ J : List (Fin 2), J.length ≤ N → V J =ᵐ[volume] iterD e J g := by
  intro J
  induction J with
  | nil => exact fun _ => by rw [hV.nil]; exact hfg
  | cons j J ih =>
    intro hJ
    have hJ' : J.length < N := by simpa [Nat.succ_le_iff] using hJ
    have h1 : HasWeakDeriv univ (e j) (iterD e J g) (iterD e (j :: J) g) :=
      hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
        ((contDiff_iterD hg J).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
    have h2 := (hV.cons j J hJ').congr_ae (ae_restrict_of_ae (ih hJ'.le)) Filter.EventuallyEq.rfl
    have h3 := h2.ae_unique isOpen_univ h1
    rwa [Measure.restrict_univ] at h3

/-- A function with weak jets of all orders in `L²` is a.e. equal to a function of `H^∞`. -/
theorem exists_hinf_rep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : Plane → F}
    (h : ∀ N, ∃ V, IsWeakJet N f V ∧ sobNorm V N < ⊤) :
    ∃ g : Plane → F, Hinf g ∧ f =ᵐ[volume] g := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  choose V hV hVn using h
  have hm : ∀ (N : ℕ) (J : List (Fin 2)), J.length ≤ N → MemLp (V N J) 2 volume := by
    intro N J hJ
    have h1 : eLpNorm (V N J) 2 volume ≤ sobNorm (V N) N := by
      have h2 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
        eLpNorm (V N (List.ofFn K)) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ J.get)
      simp only [List.ofFn_get] at h2
      exact h2.trans (Finset.single_le_sum (f := fun n => wordNorm (V N) n 2) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hJ)))
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h1.trans_lt (hVn N))
  -- the jets of different orders agree
  have hag : ∀ (N M : ℕ) (J : List (Fin 2)), J.length ≤ N → J.length ≤ M →
      V N J =ᵐ[volume] V M J := by
    intro N M J
    induction J with
    | nil => exact fun _ _ => by rw [(hV N).nil, (hV M).nil]
    | cons j J ih =>
      intro hN hM
      have hN' : J.length < N := by simpa [Nat.succ_le_iff] using hN
      have hM' : J.length < M := by simpa [Nat.succ_le_iff] using hM
      have h1 := ((hV N).cons j J hN').congr_ae (ae_restrict_of_ae (ih hN'.le hM'.le))
        Filter.EventuallyEq.rfl
      have h2 := h1.ae_unique isOpen_univ ((hV M).cons j J hM')
      rwa [Measure.restrict_univ] at h2
  set W : List (Fin 2) → Plane → F := fun J => V J.length J with hW
  have hWd : ∀ (j : Fin 2) (J : List (Fin 2)), HasWeakDeriv univ (e j) (W J) (W (j :: J)) := by
    intro j J
    have h1 := (hV (J.length + 1)).cons j J (Nat.lt_succ_self _)
    refine h1.congr_ae (ae_restrict_of_ae ?_) Filter.EventuallyEq.rfl
    exact hag _ _ J (Nat.le_succ _) le_rfl
  have hWm : ∀ J, MemLp (W J) 2 volume := fun J => hm _ J le_rfl
  obtain ⟨g, hg, hae⟩ := exists_contDiff_rep (V := W) hWd fun J K _ => (hWm J).restrict K
  refine ⟨g, ⟨hg, fun J => (hWm J).ae_eq (hae J).symm⟩, ?_⟩
  have h0 : W [] = f := (hV 0).nil
  rw [← h0]
  exact (hae []).symm

private theorem conn_e (a : Fin 2 → Plane → ℝ) (j : Fin 2) (x : Plane) :
    conn a x (e j) = a j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

/-- A covariant jet only depends on the a.e. classes of the connection and of the field. -/
theorem isCovJet_congr {a b : Fin 2 → Plane → ℝ} (hab : ∀ k, a k =ᵐ[volume] b k)
    {N : ℕ} {Φ Ψ : Plane → ℂ} {U : List (Fin 2) → Plane → ℂ} (h : IsCovJet (conn a) N Φ U)
    (hΦ : Φ =ᵐ[volume] Ψ) :
    IsCovJet (conn b) N Ψ (fun J => if J = [] then Ψ else U J) := by
  refine ⟨ite_eq_left rfl, fun j J hJ => ?_⟩
  obtain ⟨h1, h2⟩ := h.cons j J hJ
  have hU : U J =ᵐ[volume] (if J = [] then Ψ else U J) := by
    by_cases h0 : J = []
    · rw [ite_eq_left h0, h0, h.nil]; exact hΦ
    · rw [ite_eq_right h0]
  have hmul : (fun x => (conn a x (e j) : ℂ) * U J x) =ᵐ[volume]
      fun x => (conn b x (e j) : ℂ) * (if J = [] then Ψ else U J) x := by
    filter_upwards [hab j, hU] with x hx hx'
    rw [conn_e, conn_e, hx, hx']
  have h3 : (fun x => Complex.I * (conn a x (e j) : ℂ) * U J x) =ᵐ[volume]
      fun x => Complex.I * (conn b x (e j) : ℂ) * (if J = [] then Ψ else U J) x := by
    filter_upwards [hmul] with x hx
    rw [mul_assoc, mul_assoc, hx]
  rw [ite_eq_right (List.cons_ne_nil j J)]
  refine ⟨h1.congr (ae_restrict_of_ae hmul), h2.congr_ae (ae_restrict_of_ae hU)
    (ae_restrict_of_ae ?_)⟩
  filter_upwards [h3] with x hx
  rw [hx]

/-- Data of all orders have smooth representatives in `(Å, φ̊) + H^∞`, with the same energy. -/
theorem exists_smooth_datum {X₀ X : FEConfig} (hX₀ : IsBackground X₀)
    (h : ∀ N, IsAffineData N X₀ X) {E : ℝ≥0∞} (hE : HasEnergyLe 3 X E) :
    ∃ (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ), IsAffineDatum X₀ aI φI ∧
      (∀ k, X.a k =ᵐ[volume] aI k) ∧ X.φ =ᵐ[volume] φI ∧ covEnergy 3 (conn aI) φI ≤ E := by
  have hka : ∀ k, ∃ g : Plane → ℝ, Hinf g ∧ (fun x => X.a k x - X₀.a k x) =ᵐ[volume] g :=
    fun k => exists_hinf_rep fun N => (h N).a k
  choose g hg hgae using hka
  obtain ⟨u, hu, huae⟩ := exists_hinf_rep fun N => (h N).φ
  set aI : Fin 2 → Plane → ℝ := fun k x => X₀.a k x + g k x with haI
  set φI : Plane → ℂ := fun x => X₀.φ x + u x with hφI
  have haIs : ∀ k, ContDiff ℝ ∞ (aI k) := fun k => (hX₀.smooth_a k).add (hg k).1
  have hφIs : ContDiff ℝ ∞ φI := hX₀.smooth_φ.add hu.1
  have haae : ∀ k, X.a k =ᵐ[volume] aI k := fun k => by
    filter_upwards [hgae k] with x hx
    simp only [haI, ← hx]; ring
  have hφae : X.φ =ᵐ[volume] φI := by
    filter_upwards [huae] with x hx
    simp only [hφI, ← hx]; ring
  refine ⟨aI, φI, ⟨fun k => ?_, ?_⟩, haae, hφae, ?_⟩
  · have h1 : (fun x => aI k x - X₀.a k x) = g k := by
      funext x; simp [haI]
    rw [h1]; exact hg k
  · have h1 : (fun x => φI x - X₀.φ x) = u := by
      funext x; simp [hφI]
    rw [h1]; exact hu
  obtain ⟨U, V, hU, hV, hle⟩ := hE
  -- the weak derivatives of the magnetic potential
  have hda : ∀ j k, X.da j k =ᵐ[volume] fun x => fderiv ℝ (aI k) x (e j) := by
    intro j k
    have h1 := (X.weak_da j k).congr_ae (ae_restrict_of_ae (haae k)) Filter.EventuallyEq.rfl
    have h2 : HasWeakDeriv univ (e j) (aI k) (fun x => fderiv ℝ (aI k) x (e j)) :=
      hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
        ((haIs k).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
    have h3 := h1.ae_unique isOpen_univ h2
    rwa [Measure.restrict_univ] at h3
  have hG : X.G =ᵐ[volume] gaussI aI φI := by
    filter_upwards [hda 0 1, hda 1 0, hφae] with x h1 h2 h3
    simp only [FEConfig.G, FEConfig.F, gaussI, gaussTension, curv_conn_eq, h1, h2, h3]
  have hGs : ContDiff ℝ ∞ (gaussI aI φI) := by
    have h1 : gaussI aI φI = fun x => (1 - ‖φI x‖ ^ 2) / 2 -
        (fderiv ℝ (aI 1) x (e 0) - fderiv ℝ (aI 0) x (e 1)) := by
      funext x
      simp only [gaussI, gaussTension, curv_conn_eq]
    have hd : ∀ (k : Fin 2) (v : Plane), ContDiff ℝ ∞ fun x => fderiv ℝ (aI k) x v := fun k v =>
      ((haIs k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [h1]
    exact ((contDiff_const.sub (hφIs.norm_sq ℝ)).div_const 2).sub ((hd 1 _).sub (hd 0 _))
  have hV' := ae_eq_iterD_of_weakJet_le hGs hV hG
  have hU' := ae_eq_iterCovD_of_covJet haIs hφIs (isCovJet_congr haae hU hφae)
  have h1 : eLpNorm (fun x => 1 - ‖φI x‖ ^ 2) 2 volume =
      eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hφae] with x hx
    rw [hx]
  have h2 : ∀ n ∈ Finset.range (3 + 1),
      gradNorm n 2 (gaussTension φI (curv (conn aI) (e 0) (e 1))) = wordNorm V n 2 := by
    intro n hn
    refine Finset.sum_congr rfl fun J _ => (eLpNorm_congr_ae ?_).symm
    exact hV' _ (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h3 : ∀ n ∈ Finset.Icc 1 3,
      jetNorm (fun J => iterCovD (conn aI) e J φI) n 2 = wordNorm U n 2 := by
    intro n hn
    refine Finset.sum_congr rfl fun J _ => (eLpNorm_congr_ae ?_).symm
    have h0 : List.ofFn J ≠ [] := by
      intro h0
      have h4 := congrArg List.length h0
      rw [List.length_ofFn, List.length_nil] at h4
      have h5 := (Finset.mem_Icc.1 hn).1
      omega
    have h6 := hU' (List.ofFn J) (by rw [List.length_ofFn]; exact (Finset.mem_Icc.1 hn).2)
    rwa [ite_eq_right h0] at h6
  unfold covEnergy
  rw [h1, Finset.sum_congr rfl fun n (hn : n ∈ Finset.range (3 + 1)) =>
      congrArg (· ^ 2) (h2 n hn),
    Finset.sum_congr rfl fun n (hn : n ∈ Finset.Icc 1 3) => congrArg (· ^ 2) (h3 n hn)]
  exact hle

/-- A smooth configuration in Coulomb gauge has a smooth representative `X₀`, which is a
background, and it lies in `𝔍^N` for this background, for every `N`. -/
theorem exists_background {X : FEConfig} (hX : IsSmoothConfig X) (hC : X.IsCoulomb) :
    ∃ X₀ : FEConfig, IsBackground X₀ ∧ ∀ N, IsAffineData N X₀ X := by
  obtain ⟨a, ha, haae, -, -⟩ := conn_smooth hX hC
  obtain ⟨φ, hφ, hφae, -⟩ := scalar_smooth hX hC
  have hG : X.G =ᵐ[volume] gaussTension φ (fun x => X.da 0 1 x - X.da 1 0 x) := by
    filter_upwards [hφae] with x hx
    simp only [FEConfig.G, FEConfig.F, gaussTension, hx]
  let X₀ : FEConfig :=
    { a := a
      φ := φ
      da := X.da
      Dφ := X.Dφ
      dG := X.dG
      weak_da := fun j k =>
        (X.weak_da j k).congr_ae (ae_restrict_of_ae (haae k)) Filter.EventuallyEq.rfl
      weak_Dφ := fun j => by
        obtain ⟨h1, h2⟩ := X.weak_Dφ j
        have hmul : (fun x => (conn X.a x (e j) : ℂ) * X.φ x) =ᵐ[volume]
            fun x => (conn a x (e j) : ℂ) * φ x := by
          filter_upwards [haae j, hφae] with x hx hx'
          rw [conn_e, conn_e, hx, hx']
        refine ⟨h1.congr (ae_restrict_of_ae hmul), h2.congr_ae (ae_restrict_of_ae hφae)
          (ae_restrict_of_ae ?_)⟩
        filter_upwards [hmul] with x hx
        rw [mul_assoc, mul_assoc, hx]
      weak_dG := fun j =>
        (X.weak_dG j).congr_ae (ae_restrict_of_ae hG) Filter.EventuallyEq.rfl
      memLp_a := fun k => (X.memLp_a k).ae_eq (haae k)
      memLp_da := X.memLp_da
      memLp_Dφ := X.memLp_Dφ
      memLp_charge := X.memLp_charge.ae_eq (by
        filter_upwards [hφae] with x hx
        rw [hx])
      memLp_G := X.memLp_G.ae_eq hG
      memLp_dG := X.memLp_dG }
  have hsc : IsSmoothConfig X₀ := by
    obtain ⟨U, hU, hU2⟩ := hX.scalar
    refine ⟨⟨fun J => if J = [] then φ else U J,
      fun N => isCovJet_congr haae (hU N) hφae, fun J hJ => ?_⟩, ?_⟩
    · dsimp only
      rw [ite_eq_right hJ]; exact hU2 J hJ
    · exact hX.mag
  have hbg : IsBackground X₀ := ⟨hsc, hC, ha, hφ⟩
  have hz : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (N : ℕ) (f : Plane → F),
      f =ᵐ[volume] 0 → ∃ V, IsWeakJet N f V ∧ sobNorm V N < ⊤ := by
    intro F _ _ N f hf
    refine ⟨fun J => if J = [] then f else 0, ⟨ite_eq_left rfl, fun j J _ => ?_⟩, ?_⟩
    · have h0 : HasWeakDeriv univ (e j) (0 : Plane → F) 0 := by
        refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ _ _ => ?_⟩
        simp
      have h1 : (0 : Plane → F) =ᵐ[volume] if J = [] then f else 0 := by
        split
        · exact hf.symm
        · exact Filter.EventuallyEq.rfl
      rw [ite_eq_right (List.cons_ne_nil j J)]
      exact h0.congr_ae (ae_restrict_of_ae h1) Filter.EventuallyEq.rfl
    · refine ENNReal.sum_lt_top.2 fun n _ => ENNReal.sum_lt_top.2 fun J _ => ?_
      dsimp only
      split
      · rw [eLpNorm_congr_ae hf, eLpNorm_zero]; exact ENNReal.zero_lt_top
      · rw [eLpNorm_zero]; exact ENNReal.zero_lt_top
  refine ⟨X₀, hbg, fun N => ⟨fun k => hz ℝ N _ ?_, hz ℂ N _ ?_, ?_⟩⟩
  · filter_upwards [haae k] with x hx
    change X.a k x - a k x = 0
    rw [hx, sub_self]
  · filter_upwards [hφae] with x hx
    change X.φ x - φ x = 0
    rw [hx, sub_self]
  -- the Gauss tension field belongs to `H^∞`
  have hG0 : X.G =ᵐ[volume] fun x => (1 - ‖φ x‖ ^ 2) / 2 - curv (conn a) (e 0) (e 1) x := by
    filter_upwards [hG, hbg.F_ae] with x h1 h2
    change X.da 0 1 x - X.da 1 0 x = curv (conn a) (e 0) (e 1) x at h2
    rw [h1, gaussTension, h2]
  have hc : ContDiff ℝ ∞ (curv (conn a) (e 0) (e 1)) := by
    have h1 : curv (conn a) (e 0) (e 1) = fun x =>
        fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1) := funext (curv_conn_eq a)
    have hd : ∀ (k : Fin 2) (v : Plane), ContDiff ℝ ∞ fun x => fderiv ℝ (a k) x v := fun k v =>
      ((ha k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [h1]
    exact (hd 1 _).sub (hd 0 _)
  have hq : ContDiff ℝ ∞ fun x => (1 - ‖φ x‖ ^ 2) / 2 :=
    (contDiff_const.sub (hφ.norm_sq ℝ)).div_const 2
  set g : Plane → ℝ := fun x => (1 - ‖φ x‖ ^ 2) / 2 - curv (conn a) (e 0) (e 1) x with hg
  have hgs : ContDiff ℝ ∞ g := hq.sub hc
  have hgm : ∀ J, MemLp (iterD e J g) 2 volume := by
    intro J
    have h1 : iterD e J g = fun x => iterD e J (fun x => (1 - ‖φ x‖ ^ 2) / 2) x -
        iterD e J (curv (conn a) (e 0) (e 1)) x := by
      have h2 : g = fun x => (1 - ‖φ x‖ ^ 2) / 2 +
          (-ContinuousLinearMap.id ℝ ℝ) (curv (conn a) (e 0) (e 1) x) := by
        funext x; simp [hg, sub_eq_add_neg]
      rw [h2, iterD_fun_add
        (g := fun x => (-ContinuousLinearMap.id ℝ ℝ) (curv (conn a) (e 0) (e 1) x)) hq
        ((-ContinuousLinearMap.id ℝ ℝ).contDiff.comp hc),
        iterD_clm_comp e (-ContinuousLinearMap.id ℝ ℝ) hc]
      funext x
      simp [sub_eq_add_neg]
    rw [h1]
    exact (hbg.memLp_iterD_charge J).sub (hbg.memLp_iterD_curv J)
  refine ⟨fun J => if J = [] then X.G else iterD e J g, ⟨ite_eq_left rfl, fun j J _ => ?_⟩, ?_⟩
  · have h1 : HasWeakDeriv univ (e j) (iterD e J g) (iterD e (j :: J) g) :=
      hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
        ((contDiff_iterD hgs J).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
    have h2 : iterD e J g =ᵐ[volume] if J = [] then X.G else iterD e J g := by
      split
      · next h0 => subst h0; exact hG0.symm
      · exact Filter.EventuallyEq.rfl
    rw [ite_eq_right (List.cons_ne_nil j J)]
    exact h1.congr_ae (ae_restrict_of_ae h2) Filter.EventuallyEq.rfl
  · refine ENNReal.sum_lt_top.2 fun n _ => ENNReal.sum_lt_top.2 fun J _ => ?_
    dsimp only
    split
    · rw [eLpNorm_congr_ae hG0]; exact (hgm []).eLpNorm_lt_top
    · exact (hgm _).eLpNorm_lt_top

/-- The `L²` distance of covariant derivatives of fields which are bounded in `(Å, φ̊) + H²`. -/
theorem exists_covD_sub_le {X₀ : FEConfig} (hX₀ : IsBackground X₀) (K : ℝ≥0) : ∃ L : ℝ≥0,
    ∀ (a b : Fin 2 → Plane → ℝ) (φ χ : Plane → ℂ),
      (∀ k, Hinf fun x => a k x - X₀.a k x) → (Hinf fun x => χ x - X₀.φ x) →
      (Hinf fun x => φ x - X₀.φ x) → (∀ k, Hinf fun x => b k x - X₀.a k x) →
      (∀ k, hNorm 2 (fun x => a k x - X₀.a k x) ≤ K) → hNorm 2 (fun x => χ x - X₀.φ x) ≤ K →
      ∀ j : Fin 2, eLpNorm (fun x => covD (conn a) (e j) φ x - covD (conn b) (e j) χ x) 2 volume ≤
        L * (eLpNorm (iterD e [j] fun x => φ x - χ x) 2 volume +
          eLpNorm (fun x => φ x - χ x) 2 volume + eLpNorm (fun x => a j x - b j x) 2 volume) := by
  obtain ⟨C, hC⟩ := exists_sup_le
  have hsup : ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → hNorm 2 f ≤ K → ∀ x, ‖f x‖ₑ ≤ C * K :=
    fun f hf h x => hC f K hf (fun J hJ => (le_hNorm J hJ).trans h) x
  have hA : ∀ k : Fin 2, ∃ A : ℝ≥0, ∀ x, ‖(X₀.a k x : ℂ)‖ₑ ≤ A := fun k =>
    bound_of_gradNorm (hX₀.smooth_a k) (fun n => hX₀.gradNorm_a.1 n k) []
  choose A hA using hA
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, ∀ x, ‖X₀.φ x‖ₑ ≤ B := by
    refine bound_of_top hX₀.smooth_φ.continuous ?_
    have h := hX₀.gradNorm_φ 0
    simpa [gradNorm] using h.ne
  set Ma : ℝ≥0 := A 0 + A 1 + C * K with hMa
  set Mφ : ℝ≥0 := B + C * K with hMφ
  refine ⟨1 + Ma + Mφ, fun a b φ χ ha hχ hφ hb haK hχK j => ?_⟩
  have haM : ∀ x, ‖(a j x : ℂ)‖ₑ ≤ Ma := by
    intro x
    have h1 := hsup (fun x => ((a j x - X₀.a j x : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (ha j).1) (by rw [hNorm_ofReal (ha j).1]; exact haK j) x
    have h2 : (a j x : ℂ) = (X₀.a j x : ℂ) + ((a j x - X₀.a j x : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2]
    refine (eNorm_add_le _ _).trans ?_
    have hAj : A j ≤ A 0 + A 1 := by
      fin_cases j
      · exact le_self_add
      · exact le_add_self
    rw [hMa, ENNReal.coe_add, ENNReal.coe_mul]
    exact add_le_add ((hA j x).trans (ENNReal.coe_le_coe.2 hAj)) h1
  have hχM : ∀ x, ‖χ x‖ₑ ≤ Mφ := by
    intro x
    have h1 := hsup _ hχ.1 hχK x
    have h2 : χ x = X₀.φ x + (χ x - X₀.φ x) := by ring
    rw [h2]
    refine (eNorm_add_le _ _).trans ?_
    rw [hMφ, ENNReal.coe_add, ENNReal.coe_mul]
    exact add_le_add (hB x) h1
  have hsum : ∀ f : Plane → ℂ, (Hinf fun x => f x - X₀.φ x) → ContDiff ℝ ∞ f := fun f hf => by
    have h := hf.1.add hX₀.smooth_φ
    simpa only [sub_add_cancel] using h
  have hφs : ContDiff ℝ ∞ φ := hsum φ hφ
  have hχs : ContDiff ℝ ∞ χ := hsum χ hχ
  have has : ∀ a : Fin 2 → Plane → ℝ, (∀ k, Hinf fun x => a k x - X₀.a k x) →
      Continuous (a j) := fun a ha => by
    have h := (ha j).1.continuous.add (hX₀.smooth_a j).continuous
    exact h.congr fun x => sub_add_cancel _ _
  set δ : Plane → ℂ := fun x => φ x - χ x with hδ
  set α : Plane → ℂ := fun x => ((a j x - b j x : ℝ) : ℂ) with hα
  have hδs : ContDiff ℝ ∞ δ := hφs.sub hχs
  have hαc : Continuous α :=
    Complex.continuous_ofReal.comp ((has a ha).sub (has b hb))
  have he : (fun x => covD (conn a) (e j) φ x - covD (conn b) (e j) χ x) =
      fun x => iterD e [j] δ x - Complex.I * ((a j x : ℂ) * δ x + χ x * α x) := by
    funext x
    have h1 : iterD e [j] δ x = fderiv ℝ φ x (e j) - fderiv ℝ χ x (e j) := by
      change fderiv ℝ δ x (e j) = _
      rw [hδ, fderiv_fun_sub ((hφs.differentiable (by simp)) x)
        ((hχs.differentiable (by simp)) x), sub_apply]
    rw [h1]
    simp only [covD, conn_e, hδ, hα]
    push_cast
    ring
  have hb1 : eLpNorm (fun x => (a j x : ℂ) * δ x) 2 volume ≤ Ma * eLpNorm δ 2 volume :=
    eLpNorm_mul_le_of_bound
      (Complex.continuous_ofReal.comp (has a ha)).aestronglyMeasurable
      hδs.continuous.aestronglyMeasurable haM
  have hb2 : eLpNorm (fun x => χ x * α x) 2 volume ≤ Mφ * eLpNorm α 2 volume :=
    eLpNorm_mul_le_of_bound hχs.continuous.aestronglyMeasurable hαc.aestronglyMeasurable hχM
  have hαn : eLpNorm α 2 volume = eLpNorm (fun x => a j x - b j x) 2 volume :=
    SobolevScalar.eLpNorm_complex_ofReal
      ((has a ha).sub (has b hb)).aestronglyMeasurable 2
  rw [he]
  refine (eLpNorm_sub_le one_le_two).trans ?_
  have h3 : eLpNorm (fun x => Complex.I * ((a j x : ℂ) * δ x + χ x * α x)) 2 volume ≤
      Ma * eLpNorm δ 2 volume + Mφ * eLpNorm α 2 volume := by
    have h4 : eLpNorm (fun x => Complex.I * ((a j x : ℂ) * δ x + χ x * α x)) 2 volume =
        eLpNorm (fun x => (a j x : ℂ) * δ x + χ x * α x) 2 volume :=
      eLpNorm_congr_eNorm_ae
        (((((Complex.continuous_ofReal.comp (has a ha)).mul hδs.continuous).add
          (hχs.continuous.mul hαc)).const_smul Complex.I).aestronglyMeasurable)
        (((Complex.continuous_ofReal.comp (has a ha)).mul hδs.continuous).add
          (hχs.continuous.mul hαc)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_I, one_mul])
    rw [h4]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hb1 hb2)
  refine (add_le_add le_rfl h3).trans ?_
  rw [hαn]
  push_cast
  rw [mul_add, mul_add]
  have h5 : (1 : ℝ≥0∞) ≤ 1 + Ma + Mφ := le_add_right le_self_add
  rw [add_assoc (_ * eLpNorm (iterD e [j] δ) 2 volume)]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · exact le_of_eq_of_le (one_mul _).symm (mul_le_mul' h5 le_rfl)
  · exact mul_le_mul' (le_add_left le_rfl |>.trans (le_self_add)) le_rfl
  · exact mul_le_mul' le_add_self le_rfl

/-- Absorption: an estimate `f(t) ≤ C (D₀ + T sup g)` with `g ≤ f` and `T C ≤ ½`. -/
theorem le_of_absorb {T : ℝ} {C : ℝ≥0} {D₀ : ℝ≥0∞} {f g : ℝ → ℝ≥0∞}
    (hT : ENNReal.ofReal T * C ≤ 2⁻¹) (hgf : ∀ t ∈ Ioo 0 T, g t ≤ f t)
    (hfin : (⨆ t ∈ Ioo 0 T, g t) ≠ ⊤)
    (h : ∀ D : ℝ≥0∞, (∀ t ∈ Ioo 0 T, g t ≤ D) →
      ∀ t ∈ Ioo 0 T, f t ≤ C * (D₀ + ENNReal.ofReal T * D)) :
    ∀ t ∈ Ioo 0 T, f t ≤ 2 * C * D₀ := by
  set D : ℝ≥0∞ := ⨆ t ∈ Ioo 0 T, g t with hD
  have h1 := h D fun t ht => le_iSup₂ (f := fun t _ => g t) t ht
  have h2 : (C : ℝ≥0∞) * (D₀ + ENNReal.ofReal T * D) ≤ C * D₀ + D / 2 := by
    rw [mul_add, ← mul_assoc, mul_comm (C : ℝ≥0∞) (ENNReal.ofReal T), div_eq_mul_inv,
      mul_comm D]
    exact add_le_add le_rfl (mul_le_mul' hT le_rfl)
  have h3 : D ≤ C * D₀ + D / 2 :=
    iSup₂_le fun t ht => (hgf t ht).trans ((h1 t ht).trans h2)
  have h4 : D / 2 ≤ C * D₀ := by
    have h5 : D / 2 + D / 2 ≤ C * D₀ + D / 2 := by rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hfin two_ne_zero)).1 h5
  intro t ht
  refine (h1 t ht).trans (h2.trans ?_)
  rw [two_mul, add_mul]
  exact add_le_add le_rfl h4

end Magnetic.FiniteOrder
