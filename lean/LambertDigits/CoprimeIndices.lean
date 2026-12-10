import LambertDigits.Indices.Coprime.Classification

/-! # Lambert series on sets with bounded prime multiplicities

New heads for Remark 9.10 (`rem:erdos257`). Every series is displayed
with positive indices. The optional natural index zero has no effect.
-/

noncomputable section
open scoped Classical BigOperators
namespace LambertDigits

/-- `rem:erdos257`: each prime divides at most `K p` indices.
The finite-subset formulation is exactly a bound on the size of every
prime divisibility fiber, including when `A` is infinite.
-/
abbrev primeMultiplicityBound := LambertDigits.Indices.Coprime.PrimeMultiplicityBound

/-- `rem:erdos257`: a summable prime-square multiplicity majorant
implies irrationality of every infinite index set in every integer base;
normality holds exactly when the prime-index reciprocal sum diverges.
-/
theorem bounded_prime_multiplicity_lambert_classification
    (B : ℕ) (hB : 2 ≤ B) (A : Set ℕ) (hA : A.Infinite) (K : ℕ → ℕ)
    (hK : primeMultiplicityBound A K)
    (hs : Summable (fun p : ℕ => if p.Prime then (K p : ℝ) / (p : ℝ) ^ 2 else 0)) :
    Irrational (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ↔
        ¬ Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)) :=
  LambertDigits.Indices.Coprime.thin_nonprime_classification B hB A hA
    (LambertDigits.Indices.Coprime.nonprime_reciprocals_summable A K hK hs)

/-- `rem:erdos257`: a uniform finite bound on the number of
indices divisible by each prime is sufficient, in every integer base.
-/
theorem uniformly_bounded_prime_multiplicity_lambert_classification
    (B : ℕ) (hB : 2 ≤ B) (A : Set ℕ) (hA : A.Infinite) (K : ℕ)
    (hK : primeMultiplicityBound A (fun _ => K)) :
    Irrational (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ↔
        ¬ Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)) :=
  bounded_prime_multiplicity_lambert_classification B hB A hA (fun _ => K) hK
    (LambertDigits.Indices.Coprime.constant_prime_square_majorant_summable K)

/-- `rem:erdos257`: every infinite pairwise coprime index set
has an irrational Lambert sum; it is normal exactly when its prime
reciprocal sum diverges. This includes all integer bases at least two.
-/
theorem pairwise_coprime_lambert_classification
    (B : ℕ) (hB : 2 ≤ B) (A : Set ℕ) (hA : A.Infinite)
    (hcoprime : A.Pairwise Nat.Coprime) :
    Irrational (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
        (∑' n : ℕ+, if (n : ℕ) ∈ A then 1 / ((B : ℝ) ^ (n : ℕ) - 1) else 0) ↔
        ¬ Summable (fun p : ℕ => if p ∈ A ∧ p.Prime then (1 : ℝ) / p else 0)) :=
  uniformly_bounded_prime_multiplicity_lambert_classification B hB A hA 1
    (LambertDigits.Indices.Coprime.primeMultiplicityBound_of_pairwise_coprime A hcoprime)

end LambertDigits
