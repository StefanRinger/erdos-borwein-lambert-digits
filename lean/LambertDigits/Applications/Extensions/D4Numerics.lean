
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the paper's rational error bound. -/
theorem d4NumericalTailBound {M : ℝ} (hM0 : 0 ≤ M) (hM : M < 1762) :
    4 * Real.pi * M / (2 : ℝ) ^ 20 < 1 / 45 := by
  have hpi : Real.pi < (22 : ℝ) / 7 :=
    Real.pi_lt_d4.trans (by norm_num)
  have hfirst : 4 * Real.pi * M < 4 * Real.pi * 1762 := by
    nlinarith [Real.pi_pos]
  have hsecond : 4 * Real.pi * (1762 : ℝ) < 4 * (22 / 7 : ℝ) * 1762 := by
    nlinarith
  have hrat : 4 * (22 / 7 : ℝ) * 1762 / (2 : ℝ) ^ 20 = 9691 / 458752 := by
    norm_num
  have hmargin : (9691 / 458752 : ℝ) < 1 / 45 := by norm_num
  calc
    4 * Real.pi * M / (2 : ℝ) ^ 20 <
        4 * (22 / 7 : ℝ) * 1762 / (2 : ℝ) ^ 20 := by
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (hfirst.trans hsecond)
    _ = 9691 / 458752 := hrat
    _ < 1 / 45 := hmargin

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact positive rational margin. -/
theorem d4RationalMargin :
    (1 / 45 : ℝ) - 9691 / 458752 = 22657 / 20643840 ∧
    (0 : ℝ) < 22657 / 20643840 ∧
    45 * 88 * (1762 : ℕ) < 7 * 2 ^ 20 := by norm_num

/-- Paper: prop:carry-phase-d4 (Proposition D.2), separation at R=20 from
the separately named actual parity, moment, and Fourier-tail estimates. -/
theorem d4AlternatingSeparationOfBounds {A0 A1 π0 π1 M : ℝ}
    (hparity : π0 - π1 ≤ -(1 / 9 : ℝ))
    (hM0 : 0 ≤ M) (hM : M < 1762)
    (h0 : |A0 - 2 * π1| ≤ 2 * Real.pi * M / (2 : ℝ) ^ 20)
    (h1 : |A1 - 2 * π0| ≤ 2 * Real.pi * M / (2 : ℝ) ^ 20) :
    (1 / 5 : ℝ) < A0 - A1 := by
  have h0lower := (abs_le.mp h0).1
  have h1upper := (abs_le.mp h1).2
  have htail := d4NumericalTailBound hM0 hM
  nlinarith

end LambertDigits.Applications.Extensions
