import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.MatrixMomentNorm
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexClosedWords

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction.ComplexGraph
open scoped Classical
namespace LambertDigits.Foundations.Analytic
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Paper: as:norm, the literal complex Hilbert--Schmidt square is nonnegative.
-/
theorem complexMatrixHilbertSchmidtNonnegative (A : Matrix V V ℂ) :
    0 ≤ matrixHilbertSchmidtSq A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

/-- Paper: as:norm, complex row Cauchy--Schwarz before the operator comparison.
-/
theorem complexMatrixRowSquare (A : Matrix V V ℂ) (v : V → ℂ) (i : V) :
    ‖∑ j, A i j * v j‖ ^ 2 ≤
      (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  have htri : ‖∑ j, A i j * v j‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    simpa only [norm_mul] using norm_sum_le univ (fun j => A i j * v j)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr htri
  exact hsq.trans hcs

/-- Paper: as:norm, the norm of the actual complex matrix operator is controlled by its Hilbert--Schmidt square.
-/
theorem complexMatrixOperatorNorm (A : Matrix V V ℂ) :
    ‖matrixOperator A‖ ≤ Real.sqrt (matrixHilbertSchmidtSq A) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hsum : ‖matrixOperator A v‖ ^ 2 ≤ matrixHilbertSchmidtSq A * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [matrixOperator_apply]
    calc
      _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
        sum_le_sum (fun i _ => complexMatrixRowSquare A (fun j => v j) i)
      _ = _ := by rw [← sum_mul]; rfl
  have hroot := Real.sq_sqrt (complexMatrixHilbertSchmidtNonnegative A)
  have hn := norm_nonneg (matrixOperator A v)
  have hprod : 0 ≤ Real.sqrt (matrixHilbertSchmidtSq A) * ‖v‖ := by positivity
  nlinarith

/-- Paper: as:norm, the same complex moment controls each actual operator power.
-/
theorem complexMatrixOperatorPowerNorm (A : Matrix V V ℂ) (k : ℕ) :
    ‖matrixOperator A ^ k‖ ≤ Real.sqrt (matrixHilbertSchmidtSq (A ^ k)) := by
  rw [← matrixOperator_pow]
  exact complexMatrixOperatorNorm (A ^ k)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.complexMatrixHilbertSchmidtNonnegative
#print axioms LambertDigits.Foundations.Analytic.complexMatrixRowSquare
#print axioms LambertDigits.Foundations.Analytic.complexMatrixOperatorNorm
#print axioms LambertDigits.Foundations.Analytic.complexMatrixOperatorPowerNorm
