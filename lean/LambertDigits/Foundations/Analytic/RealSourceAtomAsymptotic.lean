import LambertDigits.Arithmetic.Model.Positions

noncomputable section
open Finset
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:arith-atom (Equation B.28), the two-sided relative error
of every actual atom on the original real source. -/
theorem realSourceAtomRelativeError {N : ℝ} {Q n : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hn : n ∈ LambertDigits.Arithmetic.Model.sample N) :
    |N * LambertDigits.Arithmetic.Model.pointMass N Q n - 1| ≤ 4 * (Q : ℝ) / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hNr : 0 < N := by linarith
  let D : ℝ := (Q : ℝ) * (LambertDigits.Arithmetic.Model.initialClass N Q n).card
  have herr : |D - N| ≤ 2 * (Q : ℝ) := by
    have h := LambertDigits.Arithmetic.Model.initial_class_card_error (s := n) hNr.le hQ
    change |D - N| < Q + 1 at h
    linarith
  have hlow : N / 2 ≤ D := by
    have h := (abs_le.mp herr).1
    linarith
  have hD : 0 < D := by linarith
  have heq : N * (1 / D) - 1 = (N - D) / D := by
    field_simp
  change |N * (if n ∈ LambertDigits.Arithmetic.Model.sample N then 1 / D else 0) - 1| ≤ _
  rw [if_pos hn, heq, abs_div, abs_of_pos hD]
  apply (div_le_div_iff₀ hD hNr).2
  calc
    |N - D| * N ≤ (2 * (Q : ℝ)) * N := by
      apply mul_le_mul_of_nonneg_right _ hNr.le
      simpa only [abs_sub_comm] using herr
    _ ≤ 4 * (Q : ℝ) * D := by nlinarith

/-- Paper: eq:arith-atom (Equation B.28), the literal two-sided
`(1 + error) / N` atom formula, with an explicit absolute error. -/
theorem realSourceAtomFormula {N : ℝ} {Q n : ℕ}
    (hQ : 0 < Q) (hN : 4 * (Q : ℝ) ≤ N) (hn : n ∈ LambertDigits.Arithmetic.Model.sample N) :
    ∃ e : ℝ, |e| ≤ 4 * (Q : ℝ) / N ∧
      LambertDigits.Arithmetic.Model.pointMass N Q n = (1 + e) / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : N ≠ 0 := by linarith
  refine ⟨N * LambertDigits.Arithmetic.Model.pointMass N Q n - 1, realSourceAtomRelativeError hQ hN hn, ?_⟩
  field_simp
  ring

/-- Paper: eq:arith-atom (Equation B.28), the accompanying literal
ceiling-fiber bound on the same real source. -/
alias realSourceCeilingAtomBound := LambertDigits.Arithmetic.Model.point_mass_cover_atom_le

end LambertDigits.Foundations.Analytic
