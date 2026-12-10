import LambertDigits.Primes.Shifted.ShiftedPrimeArithmetic
import LambertDigits.Primes.Shifted.KernelMomentTransfer
import LambertDigits.Applications.Extensions.PrimeIndices
import LambertDigits.Applications.Extensions.ThinPisot

/-! # Exact arithmetic and normality conclusions for translated primes

The sieve input is isolated in one whole-tail moment. The arithmetic
converse uses parity and the finite-field doubling obstruction, without
any unproved lower-density estimate for primes.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Applications.Extensions LambertDigits.Divisors
open scoped Classical BigOperators goldenRatio symmDiff

namespace LambertDigits.Primes.Shifted

/-- The support of an integer indicator is the original set. -/
theorem support_indicatorCoefficients (A : Set ℕ) :
    Function.support (indicatorCoefficients A) = A := by
  ext a
  simp [Function.mem_support, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients]

/-- The moment-theorem value is the literal positive-index set sum. -/
theorem lambertValue_indicator (β : ℝ) (A : Set ℕ) :
    lambertValue β (indicatorCoefficients A) =
      ∑' a : ℕ+, if (a : ℕ)∈A then (1 : ℝ)/(β^(a : ℕ)-1) else 0 := by
  apply tsum_congr
  intro a
  by_cases ha : (a : ℕ)∈A <;>
    simp [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, ha]

/-- `cor:pisot-prime-shifts`: the Fibonacci field exclusion from
the actual translated-prime whole-tail moment, for either shift parity. -/
theorem shifted_fibonacci_not_mem_of_moment (s : ℤ) {α : ℝ}
    (hα : 0<α) (hα1 : α≤1)
    (hc : HasLargeDivisorMoment (indicatorCoefficients (positiveShiftedPrimes s)) α) :
    fibonacciValue (positiveShiftedPrimes s) ∉
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) := by
  have hsub : oddPrimeShiftedPrimes s ⊆ positiveShiftedPrimes s := Set.sdiff_subset
  have hm := indicator_moment_mono hsub hα.le hc
  intro hx
  have hx' : fibonacciValue (oddPrimeShiftedPrimes s) ∈
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) :=
    (fibonacciValue_erase_mem_iff _ _).mp hx
  rcases Int.even_or_odd s with hs | hs
  · exact oddPrimeShiftedPrimes_infinite s
      ((fibonacciValue_odd_mem_iff _ (oddPrimeShiftedPrimes_odd hs) hα hα1 hm).mp hx')
  · exact doubling_difference_infinite (oddPrimeShiftedPrimes_infinite s) hsub
      ((fibonacciValue_even_mem_iff _ (oddPrimeShiftedPrimes_even hs) hα hα1 hm).mp hx')

/-- `cor:pisot-prime-shifts`: both field exclusions and both failures
of normality follow from the same translated-prime moment. -/
theorem shifted_conclusions_of_moment {β α : ℝ} (hβ : IsPisot β) (s : ℤ)
    (hα : 0<α) (hα1 : α≤1)
    (hc : HasLargeDivisorMoment (indicatorCoefficients (positiveShiftedPrimes s)) α) :
    lambertValue β (indicatorCoefficients (positiveShiftedPrimes s)) ∉
      IntermediateField.adjoin ℚ ({β} : Set ℝ) ∧
    ¬ IsBetaNormal β (lambertValue β (indicatorCoefficients (positiveShiftedPrimes s))) ∧
    fibonacciValue (positiveShiftedPrimes s) ∉
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ∧
    ¬ IsBetaNormal φ (fibonacciValue (positiveShiftedPrimes s)) := by
  have hh := LambertDigits.pisot_large_divisors hβ hα hα1 hc
  refine ⟨?_, hh.2, shifted_fibonacci_not_mem_of_moment s hα hα1 hc,
    fibonacciValue_moment_not_normal _ hα hα1 hc⟩
  intro hx
  have hf := hh.1.mp hx
  rw [support_indicatorCoefficients] at hf
  exact positiveShiftedPrimes_infinite s hf

/-- `cor:pisot-prime-shifts`: the zero shift is exactly the already
proved prime Lambert and Fibonacci case, in every Pisot base. -/
theorem shifted_conclusions_zero {β : ℝ} (hβ : IsPisot β) :
    lambertValue β (indicatorCoefficients (positiveShiftedPrimes 0)) ∉
      IntermediateField.adjoin ℚ ({β} : Set ℝ) ∧
    IsBetaNormal β (lambertValue β (indicatorCoefficients (positiveShiftedPrimes 0))) ∧
    fibonacciValue (positiveShiftedPrimes 0) ∉
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ∧
    IsBetaNormal φ (fibonacciValue (positiveShiftedPrimes 0)) := by
  rw [positiveShiftedPrimes_zero]
  have ht : Summable (fun n : ℕ => if n ∈ ({p : ℕ | p.Prime} ∆ {p : ℕ | p.Prime})
      then (n : ℝ)⁻¹ else 0) := by simp
  have hL := thinSetPisot β hβ {p : ℕ | p.Prime} {p : ℕ | p.Prime} (fun _ h=>h) ht
  have hF := thinPrimeFibonacciLucas {p : ℕ | p.Prime} ht
  rw [lambertValue_indicator]
  exact ⟨hL.2 primeReciprocalDivergence_all, hL.1.mpr primeReciprocalDivergence_all,
    hF.2.2.1, hF.1⟩

#print axioms support_indicatorCoefficients
#print axioms lambertValue_indicator
#print axioms shifted_fibonacci_not_mem_of_moment
#print axioms shifted_conclusions_of_moment
#print axioms shifted_conclusions_zero

end LambertDigits.Primes.Shifted
