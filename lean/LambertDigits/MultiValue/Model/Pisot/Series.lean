import LambertDigits.MultiValue.Model.Growth
import LambertDigits.Normality.Divergence.PisotBilateral

/-! Absolute convergence and the exact bilateral matrix identity for the
actual signed multivalue coefficient sequence. -/
noncomputable section
open Filter LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Matrix Topology
namespace LambertDigits.MultiValue.Model

/-- the positive-index beta series is an actual convergent sum.
-/
theorem hasSum_betaSeries_multivalue {β : ℝ} (hβ : 1 < β)
    {rank : ℕ} {a : Fin rank → ℕ} {u : ℕ → ℤ} (hu : IsMultiValue a u) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (LambertDigits.Pisot.Geometry.betaSeries β u) := by
  obtain ⟨C, hC, e, hbound⟩ := polynomialGrowth hu
  exact LambertDigits.Normality.Divergence.hasSum_betaSeries_of_polynomial_bound hβ hbound

/-- the bilateral identity uses the true coefficients.
-/
theorem matrix_bilateralIdentity {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) (v : Fin q → ℤ)
    {rank : ℕ} {a : Fin rank → ℕ} {u : ℕ → ℤ} (hu : IsMultiValue a u) (m : ℕ) :
    matrixOrbit A (matrixSeriesPoint A β v u) m =
      torusQuotient (bilateralFullPoint β u (expandingPart A β v)
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j)
          (D.stableProjection (intVectorCast v))) m) :=
  LambertDigits.Normality.Divergence.matrix_fullPoint_quotient hA D v u (hasSum_betaSeries_multivalue hA.1 hu) m

#print axioms hasSum_betaSeries_multivalue
#print axioms matrix_bilateralIdentity
end LambertDigits.MultiValue.Model
