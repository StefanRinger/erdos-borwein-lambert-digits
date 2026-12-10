import LambertDigits.NumberFields.Quadratic.CorrectionArithmetic
import LambertDigits.NumberFields.Quadratic.CorrectionSieve
import LambertDigits.Pisot.Transfer.ThinSupportTransport

/-!
# Density zero and exact torus transport for the two chi-four corrections

The finite CRT argument is instantiated with the proved valuation-one
exclusion. The only new standard-theory parameter is reciprocal-prime
divergence; bounded means and support density are conclusions.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel

theorem h_sparse (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹) :
    LambertDigits.Pisot.Transfer.SparseCoefficientSupport h := by
  apply sparseCoefficientSupport_of_prime_avoidance h hDiv
  intro p n hp hp4 hpn hpn2
  exact h_zero_of_prime_three_dvd_not_sq hp hp4 hpn hpn2

theorem hOdd_sparse (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹) :
    LambertDigits.Pisot.Transfer.SparseCoefficientSupport hOdd := by
  apply sparseCoefficientSupport_mono (h_sparse hDiv)
  intro n hn hz
  simp [hOdd, hz] at hn

theorem hEven_sparse (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹) :
    LambertDigits.Pisot.Transfer.SparseCoefficientSupport hEven := by
  apply sparseCoefficientSupport_mono (h_sparse hDiv)
  intro n hn hz
  simp [hEven, hz] at hn

theorem hOdd_meanPeriodicApproximation
    (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹)
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.MeanPeriodicApproximation
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β hOdd) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  apply LambertDigits.Pisot.Transfer.meanPeriodicApproximation_of_sparse_support (C := 1) hβ hOdd
    (by norm_num) ?_ (hOdd_sparse hDiv)
  intro K
  simpa only [one_mul] using hOdd_abs_prefix_le K

theorem hEven_meanPeriodicApproximation
    (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹)
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.MeanPeriodicApproximation
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β hEven) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  apply LambertDigits.Pisot.Transfer.meanPeriodicApproximation_of_sparse_support (C := 1) hβ hEven
    (by norm_num) ?_ (hEven_sparse hDiv)
  intro K
  simpa only [one_mul] using hEven_abs_prefix_le K

theorem haarGeneric_add_hOdd_iff
    (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (t + LambertDigits.Pisot.Geometry.betaSeries β hOdd) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
        LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  apply LambertDigits.Pisot.Transfer.haarGeneric_add_sparse_betaSeries_iff (C := 1) hβ hOdd
    (by norm_num) ?_ (hOdd_sparse hDiv)
  intro K
  simpa only [one_mul] using hOdd_abs_prefix_le K

theorem haarGeneric_add_hEven_iff
    (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (t + LambertDigits.Pisot.Geometry.betaSeries β hEven) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
        LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  apply LambertDigits.Pisot.Transfer.haarGeneric_add_sparse_betaSeries_iff (C := 1) hβ hEven
    (by norm_num) ?_ (hEven_sparse hDiv)
  intro K
  simpa only [one_mul] using hEven_abs_prefix_le K

theorem betaNormal_add_hOdd_iff
    (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹)
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (t + LambertDigits.Pisot.Geometry.betaSeries β hOdd) ↔
      LambertDigits.Pisot.Geometry.IsBetaNormal β t := by
  apply LambertDigits.Pisot.Transfer.betaNormal_add_sparse_betaSeries_iff (C := 1) hBM hβ hOdd
    (by norm_num) ?_ (hOdd_sparse hDiv)
  intro K
  simpa only [one_mul] using hOdd_abs_prefix_le K

theorem betaNormal_add_hEven_iff
    (hDiv : ∀ C : ℝ, ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹)
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    {β t : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (t + LambertDigits.Pisot.Geometry.betaSeries β hEven) ↔
      LambertDigits.Pisot.Geometry.IsBetaNormal β t := by
  apply LambertDigits.Pisot.Transfer.betaNormal_add_sparse_betaSeries_iff (C := 1) hBM hβ hEven
    (by norm_num) ?_ (hEven_sparse hDiv)
  intro K
  simpa only [one_mul] using hEven_abs_prefix_le K

end LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel

#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.h_sparse
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.hOdd_sparse
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.hEven_sparse
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.hOdd_meanPeriodicApproximation
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.hEven_meanPeriodicApproximation
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.haarGeneric_add_hOdd_iff
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.haarGeneric_add_hEven_iff
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.betaNormal_add_hOdd_iff
#print axioms LambertDigits.NumberFields.Quadratic.CorrectionDensityKernel.betaNormal_add_hEven_iff
