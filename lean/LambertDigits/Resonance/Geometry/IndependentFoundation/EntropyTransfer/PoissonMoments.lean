import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonCells.PoissonSwap
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Taylor
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exact moments of the literal Poisson weights

The normalized weights, first two factorial moments and centered second
moment are derived from the exponential series and consecutive ratios.
No variance or tail estimate is an input.
-/

open Finset

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open LambertDigits.Digits.Foundation.PoissonCells

theorem hasSum_poissonWeight {mu : ℝ} (hmu : 0 ≤ mu) :
    HasSum (poissonWeight mu) 1 := by
  convert! (NormedSpace.expSeries_div_hasSum_exp mu).mul_left (Real.exp (-mu)) using 1
  · ext n
    simp only [poissonWeight, mul_div_assoc]
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    simp

theorem poissonWeight_nonneg {mu : ℝ} (hmu : 0 ≤ mu) (n : ℕ) :
    0 ≤ poissonWeight mu n := by unfold poissonWeight; positivity

theorem poisson_first_step (mu : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poissonWeight mu (n + 1) = mu * poissonWeight mu n := by
  rw [poissonWeight_succ]
  push_cast
  field_simp

theorem hasSum_poisson_first_moment {mu : ℝ} (hmu : 0 ≤ mu) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonWeight mu n) mu := by
  have hh := (hasSum_poissonWeight hmu).mul_left mu
  simp only [mul_one] at hh
  have hs : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonWeight mu (n + 1)) mu := by
    simpa only [poisson_first_step] using hh
  have h := (hasSum_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) * poissonWeight mu n)).mp hs
  simpa using h

theorem poisson_second_step (mu : ℝ) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * poissonWeight mu (n + 2) =
      mu^2 * poissonWeight mu n := by
  rw [show n + 2 = (n + 1) + 1 by omega, poissonWeight_succ, poissonWeight_succ]
  push_cast
  field_simp
  <;> ring

theorem hasSum_poisson_second_factorial_moment {mu : ℝ} (hmu : 0 ≤ mu) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * poissonWeight mu n) (mu^2) := by
  have hh := (hasSum_poissonWeight hmu).mul_left (mu^2)
  simp only [mul_one] at hh
  have hs : HasSum (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
      poissonWeight mu (n + 2)) (mu^2) := by
    simpa only [poisson_second_step] using hh
  have h := (hasSum_nat_add_iff 2
    (f := fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * poissonWeight mu n)).mp hs
  simpa [sum_range_succ] using h

theorem hasSum_poisson_second_moment {mu : ℝ} (hmu : 0 ≤ mu) :
    HasSum (fun n : ℕ => (n : ℝ)^2 * poissonWeight mu n) (mu^2 + mu) := by
  have h := (hasSum_poisson_second_factorial_moment hmu).add (hasSum_poisson_first_moment hmu)
  convert! h using 1
  ext n
  ring

theorem hasSum_poisson_variance {mu : ℝ} (hmu : 0 ≤ mu) :
    HasSum (fun n : ℕ => ((n : ℝ) - mu)^2 * poissonWeight mu n) mu := by
  have h := ((hasSum_poisson_second_moment hmu).sub
    ((hasSum_poisson_first_moment hmu).mul_left (2 * mu))).add
      ((hasSum_poissonWeight hmu).mul_left (mu^2))
  convert! h using 1
  · ext n
    ring
  · ring

theorem hasSum_poisson_exponential (mu t : ℝ) :
    HasSum (fun n : ℕ => poissonWeight mu n * Real.exp (t * n))
      (Real.exp (mu * (Real.exp t - 1))) := by
  have hh := (NormedSpace.expSeries_div_hasSum_exp (mu * Real.exp t)).mul_left (Real.exp (-mu))
  have hpow (n : ℕ) : Real.exp (t * n) = (Real.exp t)^n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  convert! hh using 1
  · ext n
    rw [hpow]
    simp only [poissonWeight, mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

theorem hasSum_poisson_centered_exponential (mu t : ℝ) :
    HasSum (fun n : ℕ => poissonWeight mu n * Real.exp (t * ((n : ℝ) - mu)))
      (Real.exp (mu * (Real.exp t - 1 - t))) := by
  have h := (hasSum_poisson_exponential mu t).mul_right (Real.exp (-t * mu))
  convert! h using 1
  · ext n
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

end LambertDigits.Digits.Foundation.EntropyTransfer
