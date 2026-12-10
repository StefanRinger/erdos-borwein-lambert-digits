import LambertDigits.MultiValue.Model.Exponential.ConcreteCells

/-! # The complete logarithmic mean in the literal cell geometry -/

noncomputable section
open Finset LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential.CellParameters
variable {rank : ℕ} (P : CellParameters rank)

/-- the geometry's total mean is exactly the
sum of all class means and outside centers in the current pivot base.
-/
theorem totalMean_eq_sum (hpivot : P.theta P.pivot = 1) (mean : Fin rank → ℝ) :
    P.totalMean mean = ∑ b : Fin rank, P.theta b * (mean b + (P.center b : ℝ)) := by
  rw [sum_eq_pivot_add_other P.pivot, hpivot]
  unfold totalMean effectiveMean otherMeanSize
  ring

/-- The selected windows are literally b ≤ M-j*angle < b+H. -/
theorem inMultiCell_iff (mean : Fin rank → ℝ) (b : ℝ) (j : ℤ) :
    InMultiCell (pivot := P.pivot) P.theta mean P.center P.angle b P.H j ↔
      b ≤ P.totalMean mean - (j : ℝ) * P.angle ∧
        P.totalMean mean - (j : ℝ) * P.angle < b + P.H := by
  rfl

#print axioms totalMean_eq_sum

end LambertDigits.MultiValue.Model.Exponential.CellParameters
