module

public import css_gwp.Configurations.HigherLipschitz.Mixed

/-!
# Lipschitz continuity of the higher order covariant derivatives (Appendix B, Proposition B.9)

`magnetic_lipschitz` is (B.12) and `magnetic_lipschitz_affine` is (B.13).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- Proposition B.9, (B.12). For `n ≥ 2` the constant depends on the quantities named in the paper.
For `n = 0` it depends also on `‖B‖_{L⁴}`, and for `n = 1` also on `‖𝐃_A^{(2)} Φ‖_{L²}`. The
derivatives of order `n + 1` need not be square integrable. -/
theorem magnetic_lipschitz (n : ℕ) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0) (a b : Fin 2 → Plane → ℝ)
    (Φ Ψ : Plane → ℂ) (UΦ UΨ Z : List (Fin 2) → Plane → ℂ)
    (W V : Fin 2 → List (Fin 2) → Plane → ℝ),
    IsCovJet (conn a) (n + 1) Φ UΦ → IsCovJet (conn b) (n + 1) Ψ UΨ →
    (∀ k, IsWeakJet n (a k) (W k)) → (∀ k, IsWeakJet n (fun x => a k x - b k x) (V k)) →
    IsWeakJet (n + 1) (fun x => Φ x - Ψ x) Z →
    (∀ k, MemLp (b k) 4 volume) → connNorm W n ≤ M → ∑ k, sobNorm (V k) n ≤ M →
    zhidNorm UΦ n ≤ M → (n = 0 → ∑ k, eLpNorm (b k) 4 volume ≤ M) →
    (n = 1 → wordNorm UΦ 2 2 ≤ M) →
    ∑ J : Fin (n + 1) → Fin 2,
        eLpNorm (fun x => UΦ (List.ofFn J) x - UΨ (List.ofFn J) x) 2 volume ≤
      C M * (∑ k, sobNorm (V k) n + sobNorm Z (n + 1)) := by
  obtain ⟨Cl, hCl⟩ := exists_jet_lipschitz n
  obtain ⟨C2, h2c⟩ := exists_coreBound_of_two
  obtain ⟨Cn, hcn⟩ := exists_connNorm_le_sobNorm
  refine ⟨fun M => Cl ((C2 + Cn + 1) * M), fun M a b Φ Ψ UΦ UΨ Z W V hΦ hΨ hW hV hZ hb4 hdW
    hSV hzU h0 h1 => ?_⟩
  set M' : ℝ≥0 := (C2 + Cn + 1) * M with hM'
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have hMM : M ≤ M' := le_mul_of_one_le_left' le_add_self
  have hcore : CoreBound n M' UΦ := by
    have h : CoreBound n (C2 * M : ℝ≥0) UΦ := by
      rw [ENNReal.coe_mul]
      refine h2c n a Φ UΦ M hM hΦ ((eLpNorm_top_le_zhidNorm UΦ n).trans hzU)
        (fun L h1' h2' => (eLpNorm_two_le_zhidNorm UΦ h1' h2').trans hzU) fun hn L hL => ?_
      exact (by simpa only [hL] using eLpNorm_le_wordNorm UΦ L 2 :
        eLpNorm (UΦ L) 2 volume ≤ wordNorm UΦ 2 2).trans (h1 hn)
    exact h.mono (ENNReal.coe_le_coe.2
      (mul_le_mul_left (le_add_right le_self_add) _))
  set Wb : Fin 2 → List (Fin 2) → Plane → ℝ := fun k J x => W k J x - V k J x with hWb
  have hWbjet : ∀ k, IsWeakJet n (b k) (Wb k) := by
    intro k
    have h := (hW k).sub_jet (hV k)
    have e : (fun x => a k x - (a k x - b k x)) = b k := by
      funext x
      ring
    rwa [e] at h
  have hdWb : connNorm Wb n ≤ M' := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have e : connNorm Wb n = ∑ k, eLpNorm (b k) 4 volume := by
        unfold connNorm
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hWbjet k).nil, hn, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      rw [e]
      exact (h0 hn).trans (ENNReal.coe_le_coe.2 hMM)
    have hSk : ∀ k, sobNorm (V k) n < ⊤ := fun k => ((Finset.single_le_sum
      (f := fun k => sobNorm (V k) n) (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      hSV).trans_lt hM
    have hdV : connNorm V n ≤ (Cn * M : ℝ≥0) := by
      refine (hcn n _ V hn hV hSk).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul_right hSV _
    have e : Wb = fun k J x => W k J x + (-V k J x) := by
      funext k J x
      simp only [hWb, sub_eq_add_neg]
    rw [e]
    refine (connNorm_add_le W (fun k J x => -V k J x) n).trans ?_
    rw [connNorm_neg]
    refine (add_le_add hdW hdV).trans ?_
    rw [← ENNReal.coe_add]
    refine ENNReal.coe_le_coe.2 ?_
    rw [hM', add_mul, add_mul, one_mul, add_comm M]
    exact add_le_add le_add_self le_rfl
  exact hCl M' a b Φ Ψ UΦ UΨ Z Wb V hΦ hΨ hWbjet hV hZ hdWb
    (hSV.trans (ENNReal.coe_le_coe.2 hMM)) hcore

/-- Proposition B.9, (B.13), with the same additional dependence of the constant for `n = 0, 1`. -/
theorem magnetic_lipschitz_affine (n : ℕ) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0)
    (a₀ a b : Fin 2 → Plane → ℝ) (Φ₀ u v : Plane → ℂ)
    (U₀ UΦ UΨ Zu Zv : List (Fin 2) → Plane → ℂ) (W₀ Va Vb : Fin 2 → List (Fin 2) → Plane → ℝ),
    IsCovJet (conn a₀) (n + 1) Φ₀ U₀ → (∀ k, IsWeakJet n (a₀ k) (W₀ k)) →
    (∀ k, IsWeakJet n (a k) (Va k)) → (∀ k, IsWeakJet n (b k) (Vb k)) →
    IsWeakJet (n + 1) u Zu → IsWeakJet (n + 1) v Zv →
    IsCovJet (conn fun k x => a₀ k x + a k x) (n + 1) (fun x => Φ₀ x + u x) UΦ →
    IsCovJet (conn fun k x => a₀ k x + b k x) (n + 1) (fun x => Φ₀ x + v x) UΨ →
    connNorm W₀ n ≤ M → zhidNorm U₀ n ≤ M → ∑ k, (sobNorm (Va k) n + sobNorm (Vb k) n) ≤ M →
    zhidNorm Zu n + zhidNorm Zv n ≤ M →
    (n = 0 → ∑ k, eLpNorm (b k) 4 volume ≤ M) →
    (n = 1 → wordNorm U₀ 2 2 + wordNorm Zu 2 2 ≤ M) →
    ∑ J : Fin (n + 1) → Fin 2,
        eLpNorm (fun x => UΦ (List.ofFn J) x - UΨ (List.ofFn J) x) 2 volume ≤
      C M * (∑ k, sobNorm (fun J x => Va k J x - Vb k J x) n +
        sobNorm (fun J x => Zu J x - Zv J x) (n + 1)) := by
  obtain ⟨Cl, hCl⟩ := exists_jet_lipschitz n
  obtain ⟨Cn, hcn⟩ := exists_connNorm_le_sobNorm
  choose M₁ hM₁ using exists_coreBound_affine n
  refine ⟨fun M => Cl (M₁ M + (Cn + 2) * M), fun M a₀ a b Φ₀ u v U₀ UΦ UΨ Zu Zv W₀ Va Vb hU₀
    hW₀ hVa hVb hZu hZv hUΦ hUΨ hdW hzU hSab hzZ h0 h1 => ?_⟩
  set M' : ℝ≥0 := M₁ M + (Cn + 2) * M with hM'
  have hM : (M : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have hMM : M ≤ M' := (le_mul_of_one_le_left' (one_le_two.trans le_add_self)).trans le_add_self
  have hSa : ∑ k, sobNorm (Va k) n ≤ M :=
    (Finset.sum_le_sum fun k _ => le_self_add).trans hSab
  have hSb : ∑ k, sobNorm (Vb k) n ≤ M :=
    (Finset.sum_le_sum fun k _ => le_add_self).trans hSab
  have hcore : CoreBound n M' UΦ :=
    (hM₁ M a₀ a Φ₀ u U₀ UΦ Zu W₀ Va hU₀ hW₀ hVa hZu hUΦ hdW hzU hSa
      (le_self_add.trans hzZ) (fun hn => le_self_add.trans (h1 hn))
      fun hn => le_add_self.trans (h1 hn)).mono (ENNReal.coe_le_coe.2 le_self_add)
  set Wb : Fin 2 → List (Fin 2) → Plane → ℝ := fun k J x => W₀ k J x + Vb k J x with hWb
  have hWbjet : ∀ k, IsWeakJet n (fun x => a₀ k x + b k x) (Wb k) := fun k =>
    (hW₀ k).add_jet (hVb k)
  have hdWb : connNorm Wb n ≤ ((Cn + 2) * M : ℝ≥0) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have e : ∀ (V : Fin 2 → List (Fin 2) → Plane → ℝ),
          connNorm V n = ∑ k, eLpNorm (V k []) 4 volume := by
        intro V
        unfold connNorm
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hn, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      have hsum : ∑ k, eLpNorm (Wb k []) 4 volume ≤
          ∑ k, eLpNorm (W₀ k []) 4 volume + ∑ k, eLpNorm (b k) 4 volume := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have h := eLpNorm_add_le (μ := volume) (p := 4) (f := W₀ k []) (g := Vb k [])
          (by norm_num)
        rw [(hVb k).nil] at h
        have e' : Wb k [] = W₀ k [] + b k := by
          funext x
          simp only [hWb, (hVb k).nil, Pi.add_apply]
        rw [e']
        exact h
      rw [e]
      refine hsum.trans ((add_le_add ((e W₀).symm.le.trans hdW) (h0 hn)).trans ?_)
      rw [← ENNReal.coe_add]
      refine ENNReal.coe_le_coe.2 ?_
      rw [add_mul, two_mul]
      exact le_add_self
    have hSk : ∀ k, sobNorm (Vb k) n < ⊤ := fun k => ((Finset.single_le_sum
      (f := fun k => sobNorm (Vb k) n) (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      hSb).trans_lt hM
    have hdV : connNorm Vb n ≤ (Cn * M : ℝ≥0) := by
      refine (hcn n _ Vb hn hVb hSk).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul_right hSb _
    refine (connNorm_add_le W₀ Vb n).trans ((add_le_add hdW hdV).trans ?_)
    rw [← ENNReal.coe_add]
    refine ENNReal.coe_le_coe.2 ?_
    rw [add_mul, two_mul, add_comm (Cn * M)]
    exact add_le_add le_self_add le_rfl
  have hV : ∀ k, IsWeakJet n (fun x => (a₀ k x + a k x) - (a₀ k x + b k x))
      (fun J x => Va k J x - Vb k J x) := by
    intro k
    have h := (hVa k).sub_jet (hVb k)
    have e : (fun x => (a₀ k x + a k x) - (a₀ k x + b k x)) = fun x => a k x - b k x := by
      funext x
      ring
    rwa [e]
  have hZ : IsWeakJet (n + 1) (fun x => (Φ₀ x + u x) - (Φ₀ x + v x))
      (fun J x => Zu J x - Zv J x) := by
    have h := hZu.sub_jet hZv
    have e : (fun x => (Φ₀ x + u x) - (Φ₀ x + v x)) = fun x => u x - v x := by
      funext x
      ring
    rwa [e]
  have hS : ∑ k, sobNorm (fun J x => Va k J x - Vb k J x) n ≤ M' :=
    ((Finset.sum_le_sum fun k _ => sobNorm_sub_le (Va k) (Vb k) n).trans hSab).trans
      (ENNReal.coe_le_coe.2 hMM)
  exact hCl M' _ _ _ _ UΦ UΨ _ Wb _ hUΦ hUΨ hWbjet hV hZ
    (hdWb.trans (ENNReal.coe_le_coe.2 le_add_self)) hS hcore

end Magnetic
