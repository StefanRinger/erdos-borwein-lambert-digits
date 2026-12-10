import LambertDigits.Primes.Shifted.FiniteDilations
import LambertDigits.Primes.Shifted.ShiftedConclusions

/-! # Finite dilations in the shifted-prime corollary -/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Divisors LambertDigits.Primes.Shifted
open scoped Classical BigOperators
namespace LambertDigits

/-- proof of `cor:pisot-prime-shifts`: every subset of a finite
union of positive integer multiples of the shifted indices satisfies
the printed supremum moment for every exponent below 1/384.
-/
theorem shifted_prime_finite_dilations_moment (s : ℤ) (hs : s ≠ 0)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) (A : Set ℕ)
    (hA : A ⊆ finiteDilatedShiftedPrimes s K) {α : ℝ}
    (hα : 0 < α) (hαbound : α < 1/384) :
    HasUniformTailMoment (indicatorCoefficients A) α :=
  finite_dilated_shifted_primes_moment s hs K hK A hA hα hαbound

/-- proof of `cor:pisot-prime-shifts`: the literal Lambert
subseries of every infinite subset of a finite union of positive
dilates is outside the Pisot field and is not normal in that base.
-/
theorem pisot_shifted_prime_finite_dilations {β : ℝ} (hβ : IsPisot β)
    (s : ℤ) (hs : s ≠ 0) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k)
    (A : Set ℕ) (hA : A.Infinite) (hsub : A ⊆ finiteDilatedShiftedPrimes s K) :
    (∑' a : ℕ+, if (a : ℕ) ∈ A then (1 : ℝ)/(β^(a : ℕ)-1) else 0) ∉
      IntermediateField.adjoin ℚ ({β} : Set ℝ) ∧
      ¬ IsBetaNormal β
        (∑' a : ℕ+, if (a : ℕ) ∈ A then (1 : ℝ)/(β^(a : ℕ)-1) else 0) := by
  have hm := finite_dilated_shifted_primes_moment s hs K hK A hsub
    (by norm_num : (0 : ℝ)<1/768) (by norm_num : (1/768 : ℝ)<1/384)
  have hh := pisot_large_divisors_uniform hβ (by norm_num : (0 : ℝ)<1/768)
    (by norm_num : (1/768 : ℝ)≤1) hm
  have hnot : lambertValue β (indicatorCoefficients A) ∉
      IntermediateField.adjoin ℚ ({β} : Set ℝ) := by
    intro hx
    exact hA (by simpa only [support_indicatorCoefficients] using hh.1.mp hx)
  simpa only [lambertValue_indicator] using And.intro hnot hh.2

end LambertDigits
#print axioms LambertDigits.shifted_prime_finite_dilations_moment
#print axioms LambertDigits.pisot_shifted_prime_finite_dilations
