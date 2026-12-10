import LambertDigits.Indices.Coprime.LogarithmicBounds

/-! # Real and logarithmic bounds for prime multiplicities

These are the remaining multiplicity examples in `rem:erdos257`.
The real bounds include the natural bounds without a rounding error.
-/

noncomputable section
open scoped Classical BigOperators

namespace LambertDigits

/-- `rem:erdos257`: real prime-fiber cardinality bounds.
-/
abbrev realPrimeMultiplicityBound := LambertDigits.Indices.Coprime.RealPrimeMultiplicityBound

/-- `rem:erdos257`: the general summable multiplicity criterion permits
arbitrary real majorants; the conclusion includes every integer base at least two.
-/
theorem real_bounded_prime_multiplicity_lambert_classification
    (B : ℕ) (hB : 2 ≤ B) (A : Set ℕ) (hA : A.Infinite) (K : ℕ → ℝ)
    (hK : realPrimeMultiplicityBound A K)
    (hs : Summable (fun p : ℕ => if p.Prime then K p / (p : ℝ) ^ 2 else 0)) :
    Irrational (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ↔
        ¬ Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)) :=
  LambertDigits.Indices.Coprime.thin_nonprime_classification B hB A hA
    (LambertDigits.Indices.Coprime.nonprime_reciprocals_summable_of_real_bound A K hK hs)

/-- `rem:erdos257`: uniformly bounded real prime multiplicities suffice.
-/
theorem uniformly_real_bounded_prime_multiplicity_lambert_classification
    (B : ℕ) (hB : 2 ≤ B) (A : Set ℕ) (hA : A.Infinite) (K : ℝ)
    (hK : realPrimeMultiplicityBound A (fun _ => K)) :
    Irrational (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ↔
        ¬ Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)) :=
  real_bounded_prime_multiplicity_lambert_classification B hB A hA (fun _ => K) hK
    (LambertDigits.Indices.Coprime.real_constant_prime_square_majorant_summable K)

/-- `rem:erdos257`: the explicit example `K p ≤ p / log p` implies
irrationality and the exact normality criterion in every integer base.
-/
theorem logarithmically_bounded_prime_multiplicity_lambert_classification
    (B : ℕ) (hB : 2 ≤ B) (A : Set ℕ) (hA : A.Infinite) (K : ℕ → ℝ)
    (hK : realPrimeMultiplicityBound A K)
    (hlog : ∀ p : ℕ, p.Prime → K p ≤ (p : ℝ) / Real.log p) :
    Irrational (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ↔
        ¬ Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)) :=
  real_bounded_prime_multiplicity_lambert_classification B hB A hA K hK
    (LambertDigits.Indices.Coprime.real_prime_square_majorant_summable_of_log_bound hK hlog)

#print axioms real_bounded_prime_multiplicity_lambert_classification
#print axioms uniformly_real_bounded_prime_multiplicity_lambert_classification
#print axioms logarithmically_bounded_prime_multiplicity_lambert_classification

end LambertDigits
