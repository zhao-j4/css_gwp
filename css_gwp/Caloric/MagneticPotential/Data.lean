module

public import css_gwp.Caloric.MagneticPotential
import css_gwp.Caloric.MagneticPotential.Basic
import css_gwp.Caloric.SmoothExt

/-!
# The magnetic potential difference bound at `s = 0`

`eq:Ax-diff-linfty` for the data: the `L^∞` bound of `conn_diff_Linfty` on the slices passes to the
initial traces, along an a.e. convergent sequence of slices.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- An `L^p` bound for the differences `A_k(s) - A'_k(s)` on `(0, S)` passes to the difference of
the initial traces, for every exponent `p`. -/
theorem eLpNorm_conn_trace_le {S T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hS : 0 < S) (hST : S < T)
    (k : Fin 2) {p M : ℝ≥0∞}
    (hM : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) p volume ≤ M) :
    eLpNorm (fun x => X.a k x - X'.a k x) p volume ≤ M :=
  eLpNorm_trace_le_of_forall_Ioo h h' hS hST k hM

/-- **Magnetic potential `L^∞`-difference bound at `s = 0`** (paper: `eq:Ax-diff-linfty`). The
constant depends on `S`. -/
theorem conn_data_diff_Linfty {lam S : ℝ} (hlam : 0 < lam) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (s₀ : ℝ),
    IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' → 0 < s₀ → s₀ < S / 1000 →
    ∑ k, eLpNorm (fun x => X.a k x - X'.a k x) ⊤ volume ≤
      C * ENNReal.ofReal (Real.log (S / s₀)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨C, hC⟩ := conn_diff_Linfty (S := S) hlam N hM
  refine ⟨2 * C, fun X X' A A' φ φ' s₀ h h' hs₀ hsS => ?_⟩
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  obtain ⟨hS, -⟩ := h.basic hlam
  set R : ℝ≥0∞ := C * ENNReal.ofReal (Real.log (S / s₀)) *
    (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') with hR
  have hk : ∀ k : Fin 2, eLpNorm (fun x => X.a k x - X'.a k x) ⊤ volume ≤ R := by
    intro k
    refine eLpNorm_conn_trace_le hf hf' hS hST k fun s hs => ?_
    refine le_trans ?_ ((le_supNorm (g := fun s => ∑ k, eLpNorm
      (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) ⊤ volume) (I := Ioc 0 S)
      ⟨hs.1, hs.2.le⟩).trans (hC X X' A A' φ φ' s₀ h h' hs₀ hsS))
    exact Finset.single_le_sum (f := fun k => eLpNorm
      (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) ⊤ volume) (fun _ _ => zero_le)
      (Finset.mem_univ k)
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two, hR, ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

end Magnetic
