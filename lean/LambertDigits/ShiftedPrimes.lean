import LambertDigits.Primes.Shifted.ShiftedMoments
import LambertDigits.Primes.Shifted.ShiftedSeries

/-! # The complete shifted-prime Lambert and Fibonacci corollary

The sums are indexed by the original primes with positive translated
index. The moment input is discharged by the full finite sieve,
three-class estimate and logarithmic-rate-to-moment transfer.
-/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Divisors LambertDigits.Primes.Shifted
open scoped Classical goldenRatio

namespace LambertDigits

/-- `cor:pisot-prime-shifts`: every integral translate gives
Lambert and Fibonacci sums outside their respective base fields.
The literal sums over original primes are normal exactly at zero shift.
-/
theorem pisot_prime_shifts {β : ℝ} (hβ : IsPisot β) (s : ℤ) :
    shiftedPrimeLambertSeries β s ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ) ∧
    shiftedPrimeFibonacciSeries s ∉ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ∧
    (IsBetaNormal β (shiftedPrimeLambertSeries β s) ↔ s=0) ∧
    (IsBetaNormal φ (shiftedPrimeFibonacciSeries s) ↔ s=0) := by
  rw [shiftedPrimeLambertSeries_eq, shiftedPrimeFibonacciSeries_eq]
  by_cases hs : s=0
  · subst s
    obtain ⟨hL,hLN,hF,hFN⟩ := shifted_conclusions_zero hβ
    exact ⟨hL,hF,iff_of_true hLN rfl,iff_of_true hFN rfl⟩
  · have hm := shifted_primes_hasLargeDivisorMoment s hs
      (by norm_num : (0 : ℝ)<1/768) (by norm_num : (1/768 : ℝ)<1/384)
    obtain ⟨hL,hLN,hF,hFN⟩ := shifted_conclusions_of_moment hβ s
      (by norm_num : (0 : ℝ)<1/768) (by norm_num : (1/768 : ℝ)≤1) hm
    exact ⟨hL,hF,iff_of_false hLN hs,iff_of_false hFN hs⟩

/-- proof of `cor:pisot-prime-shifts`: every infinite subset
of a nonzero shifted-prime index set satisfies the same Lambert
field exclusion and failure of normality in every Pisot base.
-/
theorem pisot_shifted_prime_subseries {β : ℝ} (hβ : IsPisot β) (s : ℤ) (hs : s≠0)
    (A : Set ℕ) (hA : A.Infinite) (hsub : A⊆positiveShiftedPrimes s) :
    lambertValue β (indicatorCoefficients A) ∉
      IntermediateField.adjoin ℚ ({β} : Set ℝ) ∧
      ¬ IsBetaNormal β (lambertValue β (indicatorCoefficients A)) := by
  have hm := indicator_moment_mono hsub (by norm_num : (0 : ℝ)≤1/768)
    (shifted_primes_hasLargeDivisorMoment s hs (by norm_num : (0 : ℝ)<1/768)
      (by norm_num : (1/768 : ℝ)<1/384))
  have hh := pisot_large_divisors hβ (by norm_num : (0 : ℝ)<1/768)
    (by norm_num : (1/768 : ℝ)≤1) hm
  refine ⟨?_,hh.2⟩
  intro hx
  exact hA (by simpa only [support_indicatorCoefficients] using hh.1.mp hx)

end LambertDigits
#print axioms LambertDigits.pisot_prime_shifts
#print axioms LambertDigits.pisot_shifted_prime_subseries
