import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.LinearAlgebra.Basis.Defs

/-! # Integer unknowns after expansion in a Z-basis

Both axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`.

The entries of the original matrix may lie in a free Z-module. Only
the rows are expanded into basis coordinates. The unknowns remain
integers; they are not extracted afterwards from a solution over a ring
of integers. The exact supremum-norm bound is unchanged from the existing
integer Siegel theorem.
-/

noncomputable section

open scoped BigOperators Matrix

namespace LambertDigits.Transcendence.LinearForms

open Module

attribute [local instance] Matrix.seminormedAddCommGroup

variable {rows cols ι R : Type*}
variable [Fintype rows] [Fintype cols] [Fintype ι]
variable [AddCommGroup R] [Module ℤ R]

/-- Integer coordinate matrix: rows are expanded and columns are retained. -/
def integerCoordinateMatrix (b : Basis ι ℤ R) (A : rows → cols → R) :
    Matrix (rows × ι) cols ℤ :=
  fun ri j => b.repr (A ri.1 j) ri.2

/-- The expanded integer system is exactly the original system
with integer unknowns. -/
theorem integerCoordinateMatrix_mulVec_eq_zero_iff
    (b : Basis ι ℤ R) (A : rows → cols → R) (c : cols → ℤ) :
    integerCoordinateMatrix b A *ᵥ c = 0 ↔
      ∀ r, ∑ j : cols, (c j) • A r j = 0 := by
  classical
  constructor
  · intro h r
    apply b.ext_elem
    intro i
    have hri := congrFun h (r, i)
    simpa only [integerCoordinateMatrix, Matrix.mulVec, dotProduct,
      map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
      zsmul_eq_mul, Int.cast_id, map_zero, Finsupp.zero_apply, Pi.zero_apply, mul_comm] using hri
  · intro h
    funext ri
    have hri := congrArg (fun z : R => b.repr z ri.2) (h ri.1)
    simpa only [integerCoordinateMatrix, Matrix.mulVec, dotProduct,
      map_sum, map_zsmul, Finset.sum_apply', Finsupp.smul_apply,
      zsmul_eq_mul, Int.cast_id, map_zero, Finsupp.zero_apply, Pi.zero_apply, mul_comm] using hri

/-- Siegel with actual integer unknowns and the exact norm bound
of the expanded matrix, including for the zero matrix. -/
theorem exists_ne_zero_integer_solution_norm_le
    (b : Basis ι ℤ R) (A : rows → cols → R)
    (hsize : Fintype.card rows * Fintype.card ι < Fintype.card cols)
    (hrows : 0 < Fintype.card rows * Fintype.card ι) :
    ∃ c : cols → ℤ, c ≠ 0 ∧
      (∀ r, ∑ j : cols, (c j) • A r j = 0) ∧
      ‖c‖ ≤ ((Fintype.card cols : ℝ) * max 1 ‖integerCoordinateMatrix b A‖) ^
        (((Fintype.card rows * Fintype.card ι : ℕ) : ℝ) /
          ((Fintype.card cols : ℝ) -
            ((Fintype.card rows * Fintype.card ι : ℕ) : ℝ))) := by
  classical
  obtain ⟨c, hc, hkernel, hbound⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (integerCoordinateMatrix b A)
      (by simpa only [Fintype.card_prod] using hsize)
      (by simpa only [Fintype.card_prod] using hrows)
  refine ⟨c, hc, (integerCoordinateMatrix_mulVec_eq_zero_iff b A c).mp hkernel, ?_⟩
  simpa only [Fintype.card_prod] using hbound

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.integerCoordinateMatrix_mulVec_eq_zero_iff
#print axioms LambertDigits.Transcendence.LinearForms.exists_ne_zero_integer_solution_norm_le
