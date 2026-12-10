import LambertDigits.Primes.Shifted.FibonacciGeneralIrrational

/-! # The complete Fibonacci consequence of the large-divisor moment -/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Divisors LambertDigits.Primes.Shifted
open scoped Classical BigOperators goldenRatio symmDiff
namespace LambertDigits

/-- Fibonacci paragraph following `thm:pisot-large-divisors`:
the original Fibonacci subsum belongs to Q(sqrt(5)) exactly when the
odd original indices form a finite set and the even original indices
have finite symmetric difference with their twofold dilation.
The hypothesis is the literal real-prefix supremum moment.
-/
theorem fibonacci_moment_field_criterion (A : Set ℕ) {α : ℝ}
    (hα : 0<α) (hα1 : α≤1)
    (hc : HasUniformTailMoment (indicatorCoefficients A) α) :
    ((∑' a : ℕ+, if (a : ℕ)∈A then (1 : ℝ)/Nat.fib (a : ℕ) else 0) ∈
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ↔
      {a : ℕ | a∈A ∧ Odd a}.Finite ∧
      ({a : ℕ | a∈A ∧ Even a} ∆
        ((fun a=>2*a) '' {a : ℕ | a∈A ∧ Even a})).Finite) :=
  fibonacciValue_mem_iff A hα hα1 ((hasUniformTailMoment_iff _ _).mp hc)

/-- Fibonacci paragraph following `thm:pisot-large-divisors`:
every infinite original index set satisfying the printed whole-tail
moment gives an irrational Fibonacci subsum which is not normal in
the golden base, including all of its exceptional field cases.
-/
theorem fibonacci_large_divisors (A : Set ℕ) (hA : A.Infinite) {α : ℝ}
    (hα : 0<α) (hα1 : α≤1)
    (hc : HasUniformTailMoment (indicatorCoefficients A) α) :
    Irrational (∑' a : ℕ+, if (a : ℕ)∈A then (1 : ℝ)/Nat.fib (a : ℕ) else 0) ∧
    ¬ IsBetaNormal φ (∑' a : ℕ+, if (a : ℕ)∈A then (1 : ℝ)/Nat.fib (a : ℕ) else 0) := by
  have hm := (hasUniformTailMoment_iff _ _).mp hc
  exact ⟨fibonacciValue_moment_irrational A hA hα hα1 hm,
    fibonacciValue_moment_not_normal A hα hα1 hm⟩

end LambertDigits
#print axioms LambertDigits.fibonacci_moment_field_criterion
#print axioms LambertDigits.fibonacci_large_divisors
