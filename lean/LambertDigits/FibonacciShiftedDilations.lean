import LambertDigits.FibonacciMoment
import LambertDigits.ShiftedPrimeDilations

/-! # Fibonacci subsums on finite unions of dilated shifted primes -/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Divisors LambertDigits.Primes.Shifted
open scoped Classical BigOperators goldenRatio symmDiff
namespace LambertDigits

/-- proof of `cor:pisot-prime-shifts`: every infinite subset of
a finite union of positive dilates of a nonzero shifted-prime set gives
an irrational Fibonacci subsum which is not normal in the golden base.
Its field membership is exactly the general original-index criterion.
-/
theorem fibonacci_shifted_prime_finite_dilations
    (s : ℤ) (hs : s≠0) (K : Finset ℕ) (hK : ∀ k∈K, 0<k)
    (A : Set ℕ) (hA : A.Infinite) (hsub : A⊆finiteDilatedShiftedPrimes s K) :
    Irrational (∑' a : ℕ+, if (a : ℕ)∈A then (1 : ℝ)/Nat.fib (a : ℕ) else 0) ∧
    ¬ IsBetaNormal φ (∑' a : ℕ+, if (a : ℕ)∈A then (1 : ℝ)/Nat.fib (a : ℕ) else 0) ∧
    ((∑' a : ℕ+, if (a : ℕ)∈A then (1 : ℝ)/Nat.fib (a : ℕ) else 0) ∈
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ↔
      {a : ℕ | a∈A ∧ Odd a}.Finite ∧
      ({a : ℕ | a∈A ∧ Even a} ∆
        ((fun a=>2*a) '' {a : ℕ | a∈A ∧ Even a})).Finite) := by
  have hm := shifted_prime_finite_dilations_moment s hs K hK A hsub
    (by norm_num : (0 : ℝ)<1/768) (by norm_num : (1/768 : ℝ)<1/384)
  have hh := fibonacci_large_divisors A hA (by norm_num : (0 : ℝ)<1/768)
    (by norm_num : (1/768 : ℝ)≤1) hm
  exact ⟨hh.1,hh.2,fibonacci_moment_field_criterion A (by norm_num : (0 : ℝ)<1/768)
    (by norm_num : (1/768 : ℝ)≤1) hm⟩

end LambertDigits
#print axioms LambertDigits.fibonacci_shifted_prime_finite_dilations
