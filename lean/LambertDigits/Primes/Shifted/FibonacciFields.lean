import LambertDigits.Primes.Shifted.FibonacciIdentities
import LambertDigits.LargeDivisors

/-! # The Fibonacci field criterion on the two parity classes

Both parity criteria are immediate applications of the complete
large-divisor theorem to the exact identities. They are sufficient for
the translated-prime corollary after one rational term is removed.
-/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Divisors
open scoped Classical BigOperators goldenRatio

namespace LambertDigits.Primes.Shifted

/-- The nonprincipal modulo-four character is nonzero on every unit class. -/
theorem chiFour_unit_ne_zero (z : ZMod 4) (hz : IsUnit z) : chiFour (z.val : ℤ) ≠ 0 := by
  have hc : Nat.Coprime z.val 4 := (ZMod.isUnit_iff_coprime z.val 4).mp
    (by simpa only [ZMod.natCast_zmod_val] using hz)
  have ho : Odd z.val := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide : 2 ∣ 4))
  exact chiFour_nonzero_of_odd (by simpa only [Int.odd_coe_nat] using ho)

/-- Multiplication by the nonzero field element sqrt(5) preserves exact
membership in the golden quadratic field. -/
theorem sqrt_five_mul_mem_iff (x : ℝ) :
    Real.sqrt 5*x ∈ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ↔
      x ∈ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) := by
  let K := IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)
  have hs : Real.sqrt 5 ∈ K := IntermediateField.mem_adjoin_simple_self ℚ _
  have hs0 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ)<5)).ne'
  constructor
  · intro hx
    have hh := K.div_mem hx hs
    simpa only [mul_div_cancel_left₀ x hs0] using hh
  · exact fun hx => K.mul_mem hs hx

/-- The odd-character coefficient support is exactly the original odd set. -/
theorem support_oddFibonacciCoefficients (A : Set ℕ) (hA : ∀ a ∈ A, Odd a) :
    Function.support (oddFibonacciCoefficients A) = A := by
  ext a
  by_cases ha : a ∈ A
  · have hc : chiFour (a : ℤ) ≠ 0 := chiFour_nonzero_of_odd
      (by simpa only [Int.odd_coe_nat] using hA a ha)
    simp [Function.mem_support, oddFibonacciCoefficients, indicatorCoefficients,
      LambertDigits.Applications.Classical.setCoefficients, ha, hc]
  · simp [Function.mem_support, oddFibonacciCoefficients, indicatorCoefficients,
      LambertDigits.Applications.Classical.setCoefficients, ha]

/-- The signed odd-character coefficients inherit the original whole-tail moment. -/
theorem HasLargeDivisorMoment.oddFibonacci {A : Set ℕ} {α : ℝ}
    (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) (hα : 0 ≤ α) :
    HasLargeDivisorMoment (oddFibonacciCoefficients A) α := by
  apply hc.of_abs_le_mul hα zero_le_one
  intro a ha
  dsimp [oddFibonacciCoefficients]
  rw [Int.cast_mul, abs_mul, one_mul]
  exact (mul_le_mul_of_nonneg_right (chiFour_abs_le_one (a : ℤ)) (abs_nonneg _)).trans_eq (one_mul _)

/-- `cor:pisot-prime-shifts`: an odd Fibonacci moment subsum belongs
to the golden field exactly for a finite set of original indices. -/
theorem fibonacciValue_odd_mem_iff (A : Set ℕ) (hA : ∀ a ∈ A, Odd a)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) :
    fibonacciValue A ∈ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ↔ A.Finite := by
  have hunit (a : ℕ) (ha : 0<a) (hca : oddFibonacciCoefficients A a ≠ 0) :
      Nat.Coprime a 4 := by
    have haA : a ∈ A := by
      by_contra hn
      exact hca (by simp [oddFibonacciCoefficients, indicatorCoefficients,
        LambertDigits.Applications.Classical.setCoefficients, hn])
    simpa using (hA a haA).coprime_two_right.pow_right 2
  rw [fibonacciValue_odd A hA, sqrt_five_mul_mem_iff,
    ← adjoin_goldenRatio_eq_adjoin_sqrt_five]
  have hh := (LambertDigits.pisot_large_divisors_twisted goldenRatio_isPisot hα hα1
    (HasLargeDivisorMoment.oddFibonacci hc hα.le) chiFour 4 (by norm_num) chiFour_periodic chiFour_unit_ne_zero hunit).1
  simpa only [support_oddFibonacciCoefficients A hA] using hh

/-- `cor:pisot-prime-shifts`: an even Fibonacci moment subsum belongs
to the golden field exactly when its doubling difference has finite support. -/
theorem fibonacciValue_even_mem_iff (A : Set ℕ) (hA : ∀ a ∈ A, Even a)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) :
    fibonacciValue A ∈ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ↔
      (Function.support (fun a => indicatorCoefficients A a-
        dilateCoefficient 2 (indicatorCoefficients A) a)).Finite := by
  have hd := HasLargeDivisorMoment.dilate hc hα.le (by norm_num : 0<2)
  have hs := HasLargeDivisorMoment.sub hc hd hα.le hα1
  rw [fibonacciValue_even A hA, sqrt_five_mul_mem_iff,
    ← adjoin_goldenRatio_eq_adjoin_sqrt_five]
  exact (LambertDigits.pisot_large_divisors goldenRatio_isPisot hα hα1 hs).1

#print axioms chiFour_unit_ne_zero
#print axioms sqrt_five_mul_mem_iff
#print axioms support_oddFibonacciCoefficients
#print axioms HasLargeDivisorMoment.oddFibonacci
#print axioms fibonacciValue_odd_mem_iff
#print axioms fibonacciValue_even_mem_iff

end LambertDigits.Primes.Shifted
