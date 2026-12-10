import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Companion
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Summability of the prime-power correction

Proposition requires the sum of `|c_{p,k}|/p^k` for `k ≥ 2` to be finite.
A separable majorant, proportional to `p⁻² (k+2) 2⁻ᵏ`, proves the required
unconditional summability without evaluating the geometric derivative explicitly.
-/

namespace LambertDigits.Averages

/-- The reciprocal squares of primes form a summable sequence.
-/
theorem summable_prime_reciprocal_squares :
    Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ) ^ 2) := by
  refine ((Nat.Primes.summable_rpow (r := (-2 : ℝ))).2 (by norm_num)).congr fun p => ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]

/-- A linear factor times the geometric sequence `2⁻ᵏ` is summable.
-/
theorem summable_add_two_div_two_pow :
    Summable (fun k : ℕ => ((k : ℝ) + 2) / (2 : ℝ) ^ k) := by
  have h₁ : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h₀ : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h₁.add (h₀.mul_left 2)).congr fun k => ?_
  change (k : ℝ) * (1 / 2 : ℝ) ^ k + 2 * (1 / 2 : ℝ) ^ k = _
  simp only [div_eq_mul_inv, one_mul, inv_pow]
  ring

/-- Separable prime-square and geometric majorant for the correction coefficients. -/
theorem primePowerCorrection_majorant {f : ℕ → ℤ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M) (p : Nat.Primes) (k : ℕ) :
    |(primePowerCorrection f p (k + 2) : ℝ)| / (p : ℝ) ^ (k + 2) ≤
      (2 * M) * ((1 / (p : ℝ) ^ 2) * (((k : ℝ) + 2) / (2 : ℝ) ^ k)) := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hc := abs_primePowerCorrection_le hM p.prop (by omega : 2 ≤ k + 2)
  calc |(primePowerCorrection f p (k + 2) : ℝ)| / (p : ℝ) ^ (k + 2)
      ≤ (2 * M * ((k : ℝ) + 2)) / (p : ℝ) ^ (k + 2) := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hp0.le _)
        exact_mod_cast hc
    _ = (2 * M) * ((1 / (p : ℝ) ^ 2) * (((k : ℝ) + 2) / (p : ℝ) ^ k)) := by
        rw [pow_add]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
    _ ≤ (2 * M) * ((1 / (p : ℝ) ^ 2) * (((k : ℝ) + 2) / (2 : ℝ) ^ k)) := by
        gcongr

/-- The exact unconditional summability hypothesis needed for the Lambert correction
in Proposition, indexed by prime and exponent at least two.
-/
theorem summable_primePowerCorrection {f : ℕ → ℤ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : PrimePowerBound f M) :
    Summable (fun v : Nat.Primes × ℕ =>
      |(primePowerCorrection f v.1 (v.2 + 2) : ℝ)| / (v.1 : ℝ) ^ (v.2 + 2)) := by
  have hprod := summable_prime_reciprocal_squares.mul_of_nonneg
    summable_add_two_div_two_pow (fun _ => by positivity) (fun _ => by positivity)
  refine (hprod.mul_left (2 * M)).of_norm_bounded fun v => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact primePowerCorrection_majorant hM0 hM v.1 v.2

end LambertDigits.Averages
