
import LambertDigits.Applications.Extensions.QuadraticInterfaces
import LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel

/-!
# Density zero and exact torus transport for the two chi-four corrections

The finite CRT argument is instantiated with the proved valuation-one
exclusion. The only new standard-theory parameter is reciprocal-prime
divergence; bounded means and support density are conclusions.
-/

noncomputable section

namespace LambertDigits.NumberFields.Quadratic

theorem h_sparse (hDiv : standardPrimeReciprocalsModFourDivergence) :
    LambertDigits.Pisot.Transfer.SparseCoefficientSupport h :=
  CorrectionDensityKernel.h_sparse hDiv

theorem hOdd_sparse (hDiv : standardPrimeReciprocalsModFourDivergence) :
    LambertDigits.Pisot.Transfer.SparseCoefficientSupport hOdd :=
  CorrectionDensityKernel.hOdd_sparse hDiv

theorem hEven_sparse (hDiv : standardPrimeReciprocalsModFourDivergence) :
    LambertDigits.Pisot.Transfer.SparseCoefficientSupport hEven :=
  CorrectionDensityKernel.hEven_sparse hDiv

/-- The initial arithmetic proof obligation is now constructed. -/
theorem correction_assumptions
    (hDiv : standardPrimeReciprocalsModFourDivergence) : CorrectionAssumptions :=
  ⟨hOdd_abs_prefix_le, hEven_abs_prefix_le, hOdd_sparse hDiv, hEven_sparse hDiv⟩

theorem hOdd_meanPeriodicApproximation
    (hDiv : standardPrimeReciprocalsModFourDivergence)
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.MeanPeriodicApproximation
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β hOdd) (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  CorrectionDensityKernel.hOdd_meanPeriodicApproximation hDiv hβ

theorem hEven_meanPeriodicApproximation
    (hDiv : standardPrimeReciprocalsModFourDivergence)
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.MeanPeriodicApproximation
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β hEven) (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  CorrectionDensityKernel.hEven_meanPeriodicApproximation hDiv hβ

theorem haarGeneric_add_hOdd_iff
    (hDiv : standardPrimeReciprocalsModFourDivergence)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (t + LambertDigits.Pisot.Geometry.betaSeries β hOdd) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
        LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  CorrectionDensityKernel.haarGeneric_add_hOdd_iff hDiv hβ

theorem haarGeneric_add_hEven_iff
    (hDiv : standardPrimeReciprocalsModFourDivergence)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (t + LambertDigits.Pisot.Geometry.betaSeries β hEven) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
        LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  CorrectionDensityKernel.haarGeneric_add_hEven_iff hDiv hβ

theorem betaNormal_add_hOdd_iff
    (hDiv : standardPrimeReciprocalsModFourDivergence)
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (t + LambertDigits.Pisot.Geometry.betaSeries β hOdd) ↔
      LambertDigits.Pisot.Geometry.IsBetaNormal β t :=
  CorrectionDensityKernel.betaNormal_add_hOdd_iff hDiv hBM hβ

theorem betaNormal_add_hEven_iff
    (hDiv : standardPrimeReciprocalsModFourDivergence)
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (t + LambertDigits.Pisot.Geometry.betaSeries β hEven) ↔
      LambertDigits.Pisot.Geometry.IsBetaNormal β t :=
  CorrectionDensityKernel.betaNormal_add_hEven_iff hDiv hBM hβ

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.h_sparse
#print axioms LambertDigits.NumberFields.Quadratic.hOdd_sparse
#print axioms LambertDigits.NumberFields.Quadratic.hEven_sparse
#print axioms LambertDigits.NumberFields.Quadratic.correction_assumptions
#print axioms LambertDigits.NumberFields.Quadratic.hOdd_meanPeriodicApproximation
#print axioms LambertDigits.NumberFields.Quadratic.hEven_meanPeriodicApproximation
#print axioms LambertDigits.NumberFields.Quadratic.haarGeneric_add_hOdd_iff
#print axioms LambertDigits.NumberFields.Quadratic.haarGeneric_add_hEven_iff
#print axioms LambertDigits.NumberFields.Quadratic.betaNormal_add_hOdd_iff
#print axioms LambertDigits.NumberFields.Quadratic.betaNormal_add_hEven_iff
