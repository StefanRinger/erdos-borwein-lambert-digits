import LambertDigits.MultiValue.Model.Exponential.PoissonLinearMoments

/-! # Explicit typical-card probabilities

The local-mass argument uses the actual
variance of the nonpivot Poisson vector. These finite-scale inequalities
provide the constant `2 sqrt C + 1` and the stated atypical bound.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A bound for each class mean gives the fixed variance constant used
when a positive-mass pivot is selected adaptively. -/
theorem poissonLinearVariance_le_scaled_pivot (theta mean : ι → ℝ)
    {ratio pivotMean : ℝ} (hmean : ∀ i, mean i ≤ ratio * pivotMean) :
    (∑ i, theta i ^ 2 * mean i) ≤ (ratio * ∑ i, theta i ^ 2) * pivotMean := by
  calc
    (∑ i, theta i ^ 2 * mean i) ≤ ∑ i, theta i ^ 2 * (ratio * pivotMean) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hmean i) (sq_nonneg _))
    _ = _ := by rw [← sum_mul]; ring

/-- The explicit good-shift radius in the local-mass estimate.
-/
def goodShiftConstant (C : ℝ) : ℝ := 2 * Real.sqrt C + 1

theorem goodShiftConstant_pos (C : ℝ) : 0 < goodShiftConstant C := by
  unfold goodShiftConstant
  positivity

theorem four_mul_le_goodShiftConstant_sq {C : ℝ} (hC : 0 ≤ C) :
    4 * C ≤ goodShiftConstant C ^ 2 := by
  have hs := Real.sq_sqrt hC
  have hp := Real.sqrt_nonneg C
  unfold goodShiftConstant
  nlinarith

/-- the good centered shift has probability at
least one half under the literal independent nonpivot Poisson law.
-/
theorem poisson_good_shift_mass_half {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (theta : ι → ℝ) {C pivotMean H : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) (hscale : pivotMean ≤ 2 * H ^ 2)
    (hvariance : (∑ i, theta i ^ 2 * mean i) ≤ C * pivotMean) :
    (1 / 2 : ℝ) ≤ weightedEventMass (poissonProductWeight mean)
      {x | |centeredPoissonLinearForm theta mean x| ≤ goodShiftConstant C * H} := by
  apply centeredPoissonLinearForm_good_mass_half hmean theta
    (mul_pos (goodShiftConstant_pos C) hH)
  have hvar := hvariance.trans (mul_le_mul_of_nonneg_left hscale hC)
  have hsq := mul_le_mul_of_nonneg_right (four_mul_le_goodShiftConstant_sq hC)
    (sq_nonneg H)
  nlinarith

/-- atypical full nonpivot vectors have probability
at most `2 C / L^2`, including classes with zero mean.
-/
theorem poisson_atypical_mass_le {mean : ι → ℝ} (hmean : ∀ i, 0 ≤ mean i)
    (theta : ι → ℝ) {C pivotMean H L : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) (hL : 0 < L) (hscale : pivotMean ≤ 2 * H ^ 2)
    (hvariance : (∑ i, theta i ^ 2 * mean i) ≤ C * pivotMean) :
    weightedEventMass (poissonProductWeight mean)
      {x | L * H < |centeredPoissonLinearForm theta mean x|} ≤ 2 * C / L ^ 2 := by
  apply (centeredPoissonLinearForm_chebyshev hmean theta (mul_pos hL hH)).trans
  apply (div_le_div_iff₀ (sq_pos_of_pos (mul_pos hL hH)) (sq_pos_of_pos hL)).mpr
  have hvar := hvariance.trans (mul_le_mul_of_nonneg_left hscale hC)
  have hh := mul_le_mul_of_nonneg_right hvar (sq_nonneg L)
  nlinarith

#print axioms poisson_good_shift_mass_half
#print axioms poisson_atypical_mass_le

end LambertDigits.MultiValue.Model.Exponential
