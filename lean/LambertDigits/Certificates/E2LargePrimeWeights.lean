import LambertDigits.Certificates.E2FinePrimeConvolutionSparse
import LambertDigits.Certificates.E2PrimeModelExtension

/-! Two additive certificates suffice for a lower distribution on marks one and
three from a whole family of large primes. Multiple mark-three events are lost. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2LargePrimeSquareSum (S : Finset ℕ) : ℚ := ∑ p ∈ S, 1 / (p : ℚ)^2

def e2LargePrimeThirdSum (S : Finset ℕ) : ℚ := ∑ p ∈ S, e2LocalPrimeWeight p 2

theorem e2LargePrimeSquareSum_nonneg (S : Finset ℕ) : 0 ≤ e2LargePrimeSquareSum S := by
  unfold e2LargePrimeSquareSum
  exact sum_nonneg (fun p _ => by positivity)

theorem e2LargePrimeThirdSum_nonneg (S : Finset ℕ) : 0 ≤ e2LargePrimeThirdSum S := by
  unfold e2LargePrimeThirdSum
  exact sum_nonneg (fun p _ => e2LocalPrimeWeight_nonneg p 2)

/-- Retain no mark-three prime, or exactly one mark-three prime. The correction
terms lost in the induction are nonnegative, so only two additive sums remain. -/
theorem e2LargePrime_linear_bounds (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    1 - e2LargePrimeSquareSum S ≤ e2LowerMarkMass S 64 1 ∧
    (1 - e2LargePrimeSquareSum S) * e2LargePrimeThirdSum S ≤ e2LowerMarkMass S 64 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [e2LargePrimeSquareSum, e2LargePrimeThirdSum, e2LowerMarkMass_empty]
  | @insert p S hpS ih =>
      have hp : 1 ≤ p := hS p (by simp)
      have hSS : ∀ q ∈ S, 1 ≤ q := fun q hq => hS q (by simp [hq])
      obtain ⟨h1, h3⟩ := ih hSS
      let x : ℚ := 1 / (p : ℚ)^2
      let b : ℚ := e2LocalPrimeWeight p 2
      let A : ℚ := e2LargePrimeSquareSum S
      let B : ℚ := e2LargePrimeThirdSum S
      have hx : 0 ≤ x := by dsimp [x]; positivity
      have hb : 0 ≤ b := e2LocalPrimeWeight_nonneg p 2
      have hA : 0 ≤ A := e2LargePrimeSquareSum_nonneg S
      have hB : 0 ≤ B := e2LargePrimeThirdSum_nonneg S
      have ha : 0 ≤ 1 - x := e2UnitPrimeFactor_nonneg p hp
      change 1 - A ≤ e2LowerMarkMass S 64 1 at h1
      change (1 - A) * B ≤ e2LowerMarkMass S 64 3 at h3
      have he1 : (1 - x) * e2LowerMarkMass S 64 1 ≤ e2LowerMarkMass (insert p S) 64 1 := by
        simpa [x, e2LocalPrimeWeight_zero_add_one p hp] using e2LargePrimeExactStep_le S p 0 hpS
      have he3 : (1 - x) * e2LowerMarkMass S 64 3 + b * e2LowerMarkMass S 64 1 ≤
          e2LowerMarkMass (insert p S) 64 3 := by
        simpa [x, b, e2LocalPrimeWeight_zero_add_one p hp] using e2LargePrimeExactStep_le S p 1 hpS
      constructor
      · rw [e2LargePrimeSquareSum, sum_insert hpS]
        change 1 - (x + A) ≤ _
        calc
          _ ≤ (1 - x) * (1 - A) := by nlinarith [mul_nonneg hx hA]
          _ ≤ (1 - x) * e2LowerMarkMass S 64 1 := mul_le_mul_of_nonneg_left h1 ha
          _ ≤ _ := he1
      · rw [e2LargePrimeSquareSum, e2LargePrimeThirdSum, sum_insert hpS, sum_insert hpS]
        change (1 - (x + A)) * (b + B) ≤ _
        calc
          _ ≤ (1 - x) * ((1 - A) * B) + b * (1 - A) := by
            nlinarith [mul_nonneg (mul_nonneg hx hA) hB, mul_nonneg hx hb]
          _ ≤ (1 - x) * e2LowerMarkMass S 64 3 + b * e2LowerMarkMass S 64 1 :=
            add_le_add (mul_le_mul_of_nonneg_left h3 ha) (mul_le_mul_of_nonneg_left h1 hb)
          _ ≤ _ := he3

/-- Round the square sum upwards and the third-power sum downwards; the resulting
weights on marks one and three remain genuine lower masses.
-/
theorem e2LargePrime_linear_bounds_of_sum_bounds (S : Finset ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p) (A B : ℚ)
    (hA : e2LargePrimeSquareSum S ≤ A) (hA1 : A ≤ 1)
    (hB0 : 0 ≤ B) (hB : B ≤ e2LargePrimeThirdSum S) :
    1 - A ≤ e2LowerMarkMass S 64 1 ∧
    (1 - A) * B ≤ e2LowerMarkMass S 64 3 := by
  obtain ⟨h1, h3⟩ := e2LargePrime_linear_bounds S hS
  have hc : 1 - A ≤ 1 - e2LargePrimeSquareSum S := sub_le_sub_left hA 1
  have he : 0 ≤ 1 - e2LargePrimeSquareSum S := sub_nonneg.mpr (hA.trans hA1)
  exact ⟨hc.trans h1, (mul_le_mul hc hB hB0 he).trans h3⟩

#print axioms e2LargePrime_linear_bounds
#print axioms e2LargePrime_linear_bounds_of_sum_bounds

end LambertDigits.Certificates
