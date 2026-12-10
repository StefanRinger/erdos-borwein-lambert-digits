import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.SymmetricBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Degree and tail budgets for the prime bands

The elementary geometric estimates in Lemma are independent of the number of
bands and of the progression modulus. They control the total remainder and the
product of primes appearing in every retained monomial.
-/

open Finset

namespace LambertDigits.Averages

/-- A finite arithmetic-geometric sum, used for the degree budget in Lemma.
-/
theorem sum_linear_div_two_pow (A : ℝ) (J : ℕ) :
    (∑ j ∈ range J, (A + j) / (2 : ℝ) ^ j) =
      2 * A + 2 - 2 * (A + J + 1) / (2 : ℝ) ^ J := by
  induction J with
  | zero => simp; ring
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

/-- The weighted degree sum has an absolute bound independent of the terminal
band index.
-/
theorem sum_linear_div_two_pow_le (A : ℝ) (hA : 0 ≤ A) (J : ℕ) :
    (∑ j ∈ range J, (A + j) / (2 : ℝ) ^ j) ≤ 2 * A + 2 := by
  rw [sum_linear_div_two_pow]
  exact sub_le_self _ (by positivity)

/-- Degrees increasing at least linearly make the total independent remainder
geometrically small.
-/
theorem sum_four_inv_pow_le (X : ℝ) (J : ℕ) (m : ℕ → ℕ)
    (hm : ∀ j ∈ range J, X + j + 1 ≤ (m j : ℝ)) :
    (∑ j ∈ range J, (4 : ℝ)⁻¹ ^ m j) ≤ (4 : ℝ) ^ (-X) / 2 := by
  have hterm (j : ℕ) (hj : j ∈ range J) :
      (4 : ℝ)⁻¹ ^ m j ≤ ((4 : ℝ)⁻¹ ^ X / 4) * (1 / 2 : ℝ) ^ j := by
    have hpow : (4 : ℝ)⁻¹ ^ m j ≤ (4 : ℝ)⁻¹ ^ (X + j + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hm j hj)
    have hhalf : (4 : ℝ)⁻¹ ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) j
    calc
      (4 : ℝ)⁻¹ ^ m j ≤ (4 : ℝ)⁻¹ ^ (X + j + 1) := hpow
      _ = ((4 : ℝ)⁻¹ ^ X / 4) * (4 : ℝ)⁻¹ ^ j := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          Real.rpow_natCast, Real.rpow_one]
        ring
      _ ≤ ((4 : ℝ)⁻¹ ^ X / 4) * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
  calc
    (∑ j ∈ range J, (4 : ℝ)⁻¹ ^ m j) ≤
        ((4 : ℝ)⁻¹ ^ X / 4) * ∑ j ∈ range J, (1 / 2 : ℝ) ^ j := by
      rw [mul_sum]
      exact sum_le_sum hterm
    _ ≤ ((4 : ℝ)⁻¹ ^ X / 4) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by positivity)
    _ = (4 : ℝ) ^ (-X) / 2 := by rw [Real.rpow_neg_eq_inv_rpow]; ring

/-- The product remainder envelope has expectation at most `4⁻ˣ`, once the local
expectations satisfy the degree schedule of Lemma.
-/
theorem prod_one_add_le_one_add_four_rpow (X : ℝ) (hX : 0 ≤ X)
    (J : ℕ) (m : ℕ → ℕ) (r : ℕ → ℝ)
    (hm : ∀ j ∈ range J, X + j + 1 ≤ (m j : ℝ))
    (hr : ∀ j ∈ range J, 0 ≤ r j)
    (hbound : ∀ j ∈ range J, r j ≤ (4 : ℝ)⁻¹ ^ m j) :
    (∏ j ∈ range J, (1 + r j)) - 1 ≤ (4 : ℝ) ^ (-X) := by
  have hsum₀ : 0 ≤ ∑ j ∈ range J, r j := sum_nonneg hr
  have hsum : (∑ j ∈ range J, r j) ≤ (4 : ℝ) ^ (-X) / 2 :=
    (sum_le_sum hbound).trans (sum_four_inv_pow_le X J m hm)
  have hpow : (4 : ℝ) ^ (-X) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have he := Real.abs_exp_sub_one_le (x := ∑ j ∈ range J, r j)
    (by rw [abs_of_nonneg hsum₀]; linarith)
  rw [abs_of_nonneg hsum₀] at he
  calc
    (∏ j ∈ range J, (1 + r j)) - 1 ≤ Real.exp (∑ j ∈ range J, r j) - 1 :=
      sub_le_sub_right (prod_one_add_le_exp_sum (range J) r hr) 1
    _ ≤ |Real.exp (∑ j ∈ range J, r j) - 1| := le_abs_self _
    _ ≤ 2 * ∑ j ∈ range J, r j := he
    _ ≤ (4 : ℝ) ^ (-X) := by linarith

end LambertDigits.Averages
