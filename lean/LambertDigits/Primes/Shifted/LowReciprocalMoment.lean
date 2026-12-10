import LambertDigits.Primes.Shifted.OmegaDeviations

/-! # Reciprocal lower deviations for the full prime-factor count -/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: a reciprocal lower-deviation bound for cofactors of large divisors.
-/
theorem exists_low_reciprocal_log_moment {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ m ∈ (Icc 1 X).filter (fun m =>
        (cardFactors m : ℝ) ≤ z * Real.log (Real.log (X : ℝ))), (1 : ℝ) / m) ≤
      C * (Real.log (X : ℝ)) ^ (1 - omegaRate z) := by
  obtain ⟨C, hC, hPi⟩ := exists_primeEulerProduct_log_bound
  refine ⟨C ^ z, Real.rpow_pos_of_pos hC _, ?_⟩
  intro X hX
  have hlX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let A := (Icc 1 X).filter (fun m =>
    (cardFactors m : ℝ) ≤ z * Real.log (Real.log (X : ℝ)))
  let E := Real.exp (-(z * Real.log (Real.log (X : ℝ))) * Real.log z)
  have hpoint (m : ℕ) (hm : m ∈ A) :
      (1 : ℝ) / m ≤ E * (LambertDigits.Rates.factorWeight z m / m) := by
    have hh := LambertDigits.Rates.lower_rankin_ge_one hz0 hz1 (mem_filter.mp hm).2
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ (1 : ℝ) / m by positivity)
    simpa only [one_mul, LambertDigits.Rates.factorWeight, E, div_eq_mul_inv, mul_one, mul_assoc] using hh'
  have hsum : (∑ m ∈ A, LambertDigits.Rates.factorWeight z m / m) ≤ LambertDigits.Rates.factorEulerProduct z X := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans
      (LambertDigits.Rates.sum_factorWeight_div_le hz0.le (by linarith : z < 2) X)
    intro m hm hm'
    exact div_nonneg (LambertDigits.Rates.factorWeight_nonneg hz0.le m) (Nat.cast_nonneg _)
  have hpower : LambertDigits.Rates.factorEulerProduct z X ≤ C ^ z * (Real.log (X : ℝ)) ^ z := by
    refine (LambertDigits.Rates.factorEulerProduct_le_mertens_rpow hz0.le hz1.le X).trans ?_
    have hh := Real.rpow_le_rpow (LambertDigits.Rates.primeEulerProduct_pos X).le (hPi X hX) hz0.le
    rwa [Real.mul_rpow hC.le hlX.le] at hh
  have hh := sum_le_sum hpoint
  rw [← mul_sum] at hh
  have hbound := hh.trans (mul_le_mul_of_nonneg_left (hsum.trans hpower) (Real.exp_pos _).le)
  have hid : E * (C ^ z * (Real.log (X : ℝ)) ^ z) =
      C ^ z * (Real.log (X : ℝ)) ^ (1 - omegaRate z) := by
    dsimp [E]
    rw [show Real.exp (-(z * Real.log (Real.log (X : ℝ))) * Real.log z) *
        (C ^ z * (Real.log (X : ℝ)) ^ z) = C ^ z *
        (Real.exp (-(z * Real.log (Real.log (X : ℝ))) * Real.log z) * (Real.log (X : ℝ)) ^ z) by ring]
    congr 1
    rw [Real.rpow_def_of_pos hlX, Real.rpow_def_of_pos hlX, ← Real.exp_add]
    congr 1
    unfold omegaRate
    ring
  exact hid ▸ hbound

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.exists_low_reciprocal_log_moment
