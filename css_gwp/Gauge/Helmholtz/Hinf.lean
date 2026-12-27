module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.Defs
import css_gwp.Picard.PathHelmholtz.Slice
import css_gwp.Gauge.Helmholtz.Classes

/-!
# Section 7: the Helmholtz decomposition of an `H^∞` field

The `L²` Helmholtz projections of an `H^∞` vector field are its `L⁴` projections, take values in
`H^∞` and are bounded in every `Ḣⁿ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The smooth Helmholtz decomposition of a field in `H^∞`: it is also the decomposition in `L⁴`,
both parts are in `H^∞`, and the projections are bounded in every `Ḣⁿ`. -/
theorem IsHelmholtz.hinf {v b c : Fin 2 → Plane → ℝ} (hv : ∀ k, Hinf (v k))
    (h : IsHelmholtz 2 v b c) (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hc : ∀ k, ContDiff ℝ ∞ (c k)) :
    (∀ k, Hinf (b k)) ∧ (∀ k, Hinf (c k)) ∧ IsHelmholtz 4 v b c ∧
      ∀ n, ∑ k, gradNorm n 2 (b k) ≤ 2 * ∑ k, gradNorm n 2 (v k) ∧
        ∑ k, gradNorm n 2 (c k) ≤ 2 * ∑ k, gradNorm n 2 (v k) := by
  have hJ := h.iterD hv hb hc
  have hbI : ∀ k, Hinf (b k) := fun k => ⟨hb k, fun J => (hJ J).memLp_df k⟩
  have hcI : ∀ k, Hinf (c k) := fun k => ⟨hc k, fun J => (hJ J).memLp_cf k⟩
  refine ⟨hbI, hcI, ⟨fun k => (hbI k).memLp_four_of_sobolev,
    fun k => (hcI k).memLp_four_of_sobolev, h.add, h.div_free, h.curl_free⟩, fun n => ?_⟩
  have key : ∀ d : Fin 2 → Plane → ℝ, (∀ (J : List (Fin 2)) k,
      eLpNorm (Magnetic.iterD e J (d k)) 2 volume ≤
        ∑ j, eLpNorm (Magnetic.iterD e J (v j)) 2 volume) →
      ∑ k, gradNorm n 2 (d k) ≤ 2 * ∑ k, gradNorm n 2 (v k) := by
    intro d hd
    have e1 : ∑ k, gradNorm n 2 (v k) =
        ∑ J : Fin n → Fin 2, ∑ j, eLpNorm (Magnetic.iterD e (List.ofFn J) (v j)) 2 volume := by
      unfold gradNorm
      exact Finset.sum_comm
    rw [e1, Finset.mul_sum]
    unfold gradNorm
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun J _ => ?_
    rw [two_mul,
      Fin.sum_univ_two (fun k => eLpNorm (Magnetic.iterD e (List.ofFn J) (d k)) 2 volume)]
    exact add_le_add (hd _ 0) (hd _ 1)
  exact ⟨key b fun J k => ((hJ J).eLpNorm_le k).1, key c fun J k => ((hJ J).eLpNorm_le k).2⟩

end Magnetic
