

import LambertDigits.NumberFields.Quadratic.ChiFourSeries
import LambertDigits.Applications.Extensions.QuadraticCorrectionDensity
import LambertDigits.Applications.Extensions.PrimeFour
import LambertDigits.Pisot.Transfer.QuadraticLambert

/-!
# The positive-norm Lucas series: exact original arithmetic inputs

The coefficient is the literal character divisor sum from the existing
quadratic library.  This file introduces no arithmetic or analytic assumption.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

theorem lucasPlus_parameters {k : ℤ} (hk : 3 ≤ k) :
    LambertDigits.Pisot.Transfer.QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩

theorem lucasPlus_beta_gt_two {k : ℤ} (hk : 3 ≤ k) :
    2 < LambertDigits.Pisot.Transfer.quadraticBeta k 1 := by
  have hd := LambertDigits.Pisot.Transfer.five_le_quadraticDiscriminant (lucasPlus_parameters hk)
  have hs := Real.sqrt_nonneg (LambertDigits.Pisot.Transfer.quadraticDiscriminant k 1)
  have hs2 := Real.sq_sqrt (show 0 ≤ LambertDigits.Pisot.Transfer.quadraticDiscriminant k 1 by linarith)
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs1 : 1 < Real.sqrt (LambertDigits.Pisot.Transfer.quadraticDiscriminant k 1) := by nlinarith
  dsimp only [LambertDigits.Pisot.Transfer.quadraticBeta]
  linarith

theorem lucasPlus_conjugate {k : ℤ} (hk : 3 ≤ k) :
    (k : ℝ) - LambertDigits.Pisot.Transfer.quadraticBeta k 1 = (LambertDigits.Pisot.Transfer.quadraticBeta k 1)⁻¹ := by
  simpa using LambertDigits.Pisot.Transfer.quadratic_conjugate_eq_div
    (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk))
    (LambertDigits.Pisot.Transfer.quadraticBeta_root (lucasPlus_parameters hk))

/-- The actual reciprocal series, without a parity filter, is the h-series. -/
theorem lucasPlus_series_eq_h {k : ℤ} (hk : 3 ≤ k) :
    LambertDigits.Pisot.Transfer.quadraticVSeries k 1 =
      LambertDigits.Pisot.Geometry.betaSeries (LambertDigits.Pisot.Transfer.quadraticBeta k 1) LambertDigits.NumberFields.Quadratic.h := by
  rw [← LambertDigits.NumberFields.Quadratic.tsum_plusKernel_eq_h
    (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk))]
  unfold LambertDigits.Pisot.Transfer.quadraticVSeries
  apply tsum_congr
  intro n
  rw [LambertDigits.Pisot.Transfer.quadraticV_binet
    (LambertDigits.Pisot.Transfer.quadraticBeta_root (lucasPlus_parameters hk)),
    lucasPlus_conjugate hk, inv_pow]

theorem lucas_h_sparse : LambertDigits.Pisot.Transfer.SparseCoefficientSupport LambertDigits.NumberFields.Quadratic.h :=
  LambertDigits.NumberFields.Quadratic.h_sparse LambertDigits.Additive.Assembly.standard_prime_reciprocals_mod_four_divergence

theorem lucas_h_prefix (N : ℕ) :
    (∑ n ∈ Icc 1 N, |(LambertDigits.NumberFields.Quadratic.h n : ℝ)|) ≤ (1 : ℝ) * N := by
  simpa only [one_mul] using LambertDigits.NumberFields.Quadratic.h_abs_prefix_le N

theorem lucasPlus_hasSum {k : ℤ} (hk : 3 ≤ k) :
    HasSum (fun n : ℕ => (LambertDigits.NumberFields.Quadratic.h (n + 1) : ℝ) /
      LambertDigits.Pisot.Transfer.quadraticBeta k 1 ^ (n + 1)) (LambertDigits.Pisot.Transfer.quadraticVSeries k 1) := by
  rw [lucasPlus_series_eq_h hk]
  exact LambertDigits.Pisot.Transfer.hasSum_betaSeries_of_prefix_bound
    (LambertDigits.Pisot.Transfer.one_lt_quadraticBeta (lucasPlus_parameters hk))
    LambertDigits.NumberFields.Quadratic.h lucas_h_prefix

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.lucasPlus_series_eq_h
#print axioms LambertDigits.NumberFields.Galois.lucas_h_sparse
#print axioms LambertDigits.NumberFields.Galois.lucasPlus_hasSum
