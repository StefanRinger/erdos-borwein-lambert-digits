import LambertDigits.Applications.Classical.Definitions

/-! # The original q-logarithm normalization and its plus series -/

noncomputable section
open scoped BigOperators
namespace LambertDigits.Applications.Classical

/-- The paper's original L_q(2), with positive indices and alternating numerator. -/
def qLogTwo (q : ℝ) : ℝ :=
  ∑' n : ℕ+, (-1 : ℝ) ^ ((n : ℕ) - 1) / (q ^ (n : ℕ) - 1)

/-- The literal plus Lambert value, to be identified with qLogTwo for q=±B. -/
def plusLambertValueAt (q : ℝ) : ℝ :=
  ∑' n : ℕ+, 1 / (q ^ (n : ℕ) + 1)

end LambertDigits.Applications.Classical
