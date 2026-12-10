import LambertDigits.Indices.Coprime.Classification
import Mathlib.Algebra.Order.Floor.Ring

/-! # Real bounds on prime divisibility fibers

The multiplicity majorant in `rem:erdos257` may be real valued.
Taking its natural floor preserves every finite cardinality bound and
decreases the square-reciprocal majorant.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Indices.Coprime

/-- A real upper bound for every finite subset of a prime divisibility fiber. -/
def RealPrimeMultiplicityBound (A : Set ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ s : Finset ℕ,
    (∀ n ∈ s, n ∈ A ∧ p ∣ n) → (s.card : ℝ) ≤ K p

/-- Nonnegativity on primes is already forced by the empty finite subset. -/
theorem realPrimeMultiplicityBound_nonneg {A : Set ℕ} {K : ℕ → ℝ}
    (hK : RealPrimeMultiplicityBound A K) {p : ℕ} (hp : p.Prime) : 0 ≤ K p := by
  simpa using hK p hp ∅ (by simp)

/-- Rounding down a real cardinality bound does not lose any member. -/
theorem primeMultiplicityBound_floor {A : Set ℕ} {K : ℕ → ℝ}
    (hK : RealPrimeMultiplicityBound A K) :
    PrimeMultiplicityBound A (fun p => ⌊K p⌋₊) := by
  intro p hp s hs
  exact Nat.le_floor (hK p hp s hs)

/-- Natural floors decrease the summable prime-square majorant. -/
theorem real_prime_majorant_floor_summable {A : Set ℕ} {K : ℕ → ℝ}
    (hK : RealPrimeMultiplicityBound A K)
    (hs : Summable (fun p : ℕ => if p.Prime then K p / (p : ℝ) ^ 2 else 0)) :
    Summable (fun p : ℕ => if p.Prime then (⌊K p⌋₊ : ℝ) / (p : ℝ) ^ 2 else 0) := by
  apply hs.of_nonneg_of_le
  · intro p
    split_ifs <;> positivity
  · intro p
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      exact div_le_div_of_nonneg_right
        (Nat.floor_le (realPrimeMultiplicityBound_nonneg hK hp)) (sq_nonneg _)
    · simp [hp]

/-- `rem:erdos257`: the thin nonprime conclusion for real multiplicities.
-/
theorem nonprime_reciprocals_summable_of_real_bound (A : Set ℕ) (K : ℕ → ℝ)
    (hK : RealPrimeMultiplicityBound A K)
    (hs : Summable (fun p : ℕ => if p.Prime then K p / (p : ℝ) ^ 2 else 0)) :
    Summable (fun n : ℕ => if n ∈ A ∧ ¬ n.Prime then (1 : ℝ) / n else 0) :=
  nonprime_reciprocals_summable A (fun p => ⌊K p⌋₊)
    (primeMultiplicityBound_floor hK) (real_prime_majorant_floor_summable hK hs)

/-- A constant real majorant has a summable prime-square series. -/
theorem real_constant_prime_square_majorant_summable (K : ℝ) :
    Summable (fun p : ℕ => if p.Prime then K / (p : ℝ) ^ 2 else 0) := by
  have h := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left K).indicator
    {p : ℕ | p.Prime}
  apply h.congr
  intro p
  by_cases hp : p.Prime <;> simp [hp, div_eq_mul_inv]

#print axioms realPrimeMultiplicityBound_nonneg
#print axioms primeMultiplicityBound_floor
#print axioms real_prime_majorant_floor_summable
#print axioms nonprime_reciprocals_summable_of_real_bound
#print axioms real_constant_prime_square_majorant_summable

end LambertDigits.Indices.Coprime
