/- Module paths and namespaces were relocated; see PROVENANCE.md. -/



import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.ASScales

namespace LambertDigits.Correlation.Construction

open Filter

/-- The original minor bound with its explicit budget in h. -/
theorem column_minor_size_exp_of_budget (L : ℝ) (h : ℕ)
    (hL : 1 ≤ L) (hbudget : 4 * (h : ℝ) * Real.exp 1 ≤ L)
    (R Q D B : ℕ) (hR : (R : ℝ) ≤ 2 * L)
    (hQ : (Q : ℝ) ≤ Real.exp (100 * L + 1))
    (hD : (D : ℝ) ≤ Real.exp (2 * L)) (hB : (B : ℝ) ≤ Real.exp L) :
    ((2 * R * (h * Q * D) * B : ℕ) : ℝ) ≤ Real.exp (105 * L) := by
  have hconst : 4 * (h : ℝ) * Real.exp 1 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L]
  have hlinear : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ 2 * (2 * L) * ((h : ℝ) * Real.exp (100 * L + 1) *
        Real.exp (2 * L)) * Real.exp L := by
      push_cast
      gcongr
    _ = (4 * (h : ℝ) * Real.exp 1) * L *
        (Real.exp (100 * L) * Real.exp (2 * L) * Real.exp L) := by
      rw [Real.exp_add]
      ring
    _ = (4 * (h : ℝ) * Real.exp 1) * L * Real.exp (103 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp L * Real.exp L * Real.exp (103 * L) := by
      gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- All variables, including h, are chosen after the absolute threshold
for large L. No atTop threshold depending on h is used. -/
theorem eventually_column_minor_size_exp_uniform :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℕ, (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      ∀ R Q D B : ℕ,
        (R : ℝ) ≤ 2 * L → (Q : ℝ) ≤ Real.exp (100 * L + 1) →
        (D : ℝ) ≤ Real.exp (2 * L) → (B : ℝ) ≤ Real.exp L →
        ((2 * R * (h * Q * D) * B : ℕ) : ℝ) ≤ Real.exp (105 * L) := by
  filter_upwards [as_eventually_shift_minor_budget, eventually_ge_atTop (1 : ℝ)]
    with L hbudget hL
  intro h hh R Q D B hR hQ hD hB
  exact column_minor_size_exp_of_budget L h hL (hbudget h hh) R Q D B hR hQ hD hB

end LambertDigits.Correlation.Construction
