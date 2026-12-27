module

public import css_gwp.Strichartz.Defs

/-!
# Exponents of the Strichartz estimate on the plane

Section 8 of the paper, Lemma 8.3. For an admissible pair `(p, q)` the time exponent `p` is not
`2`, and the scaling relation reads `2/p + 2/q = 1` for the real parts of the reciprocals.
-/

open scoped ENNReal

public section

namespace Magnetic

/-- On the plane the time exponent of an admissible pair is never `2`. -/
theorem classical_admissible_ne_two {p q : ℝ≥0∞} (h : IsAdmissible p q) : p ≠ 2 := by
  intro hp
  have h1 := h.scaling
  rw [hp, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top] at h1
  have h2 : 2 / q = 0 :=
    (ENNReal.add_right_inj ENNReal.one_ne_top).1 (h1.trans (add_zero 1).symm)
  rcases ENNReal.div_eq_zero_iff.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · exact h.not_endpoint ⟨hp, h3⟩

/-- The scaling relation of an admissible pair, in real numbers. -/
theorem classical_admissible_scaling {p q : ℝ≥0∞} (h : IsAdmissible p q) :
    2 * (p⁻¹).toReal + 2 * (q⁻¹).toReal = 1 := by
  have hfin : ∀ r : ℝ≥0∞, 2 ≤ r → 2 / r ≠ ⊤ := fun r hr =>
    ENNReal.div_ne_top ENNReal.ofNat_ne_top (zero_lt_two.trans_le hr).ne'
  have h1 := congrArg ENNReal.toReal h.scaling
  rw [ENNReal.toReal_add (hfin p h.two_le_left) (hfin q h.two_le_right), ENNReal.toReal_one,
    div_eq_mul_inv, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at h1
  exact h1

end Magnetic
