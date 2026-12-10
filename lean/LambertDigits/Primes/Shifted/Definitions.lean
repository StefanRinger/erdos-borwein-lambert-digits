import LambertDigits.Divisors.Definitions
import LambertDigits.Applications.Classical.Definitions
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Counting interfaces for shifted prime divisors

All counting functions use positive natural prefixes. Tail sums are
finite and nonnegative, so no nonsummable infinite sum can satisfy a
bound through the default value of an infinite-sum operation.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Primes.Shifted

/-- `cor:pisot-prime-shifts`: the positive indices obtained
by translating the primes by an arbitrary integer.
-/
def positiveShiftedPrimes (s : ℤ) : Set ℕ :=
  {a : ℕ | 0 < a ∧ ∃ p : ℕ, p.Prime ∧ (a : ℤ) = (p : ℤ) + s}

/-- `lem:rate-to-moment`: the indicator coefficient sequence.
-/
abbrev indicatorCoefficients (S : Set ℕ) : ℕ → ℤ :=
  LambertDigits.Applications.Classical.setCoefficients S

/-- `lem:rate-to-moment`: the number of large supported
positive divisors of one integer.
-/
def divisorTailCount (S : Set ℕ) (R n : ℕ) : ℕ :=
  (n.divisors.filter (fun a => a ∈ S ∧ R < a)).card

/-- `lem:ew`: the number of positive integers in a prefix
having some supported divisor beyond the cutoff.
-/
def multiplesCount (S : Set ℕ) (X Y : ℕ) : ℕ :=
  ((Icc 1 X).filter (fun n => ∃ a ∈ S, Y < a ∧ a ∣ n)).card

/-- `lem:rate-to-moment`: the uniform logarithmic bound for
the multiples of large supported indices.
-/
def HasMultiplesRate (S : Set ℕ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 3 ≤ Y →
    (multiplesCount S X Y : ℝ) ≤
      C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-c)

/-- `lem:ew`: the logarithmic counting hypothesis.
-/
def HasLogCountingBound (S : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    (((Icc 1 X).filter (fun a => a ∈ S)).card : ℝ) ≤
      C * (X : ℝ) / Real.log (X : ℝ)

/-- `lem:ew`: the absolute reciprocal mass of supported
indices with few prime factors, over an arbitrary finite tail.
-/
def HasRareSmallOmega (S : Set ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 3 ≤ Y →
    (∑ a ∈ (Ioc Y X).filter (fun a => a ∈ S ∧
      (ArithmeticFunction.cardFactors a : ℝ) ≤
        ε * Real.log (Real.log (a : ℝ))), (1 : ℝ) / a) ≤
      C * (Real.log (Y : ℝ)) ^ (-ε)

/-- `lem:shifted-omega`: the actual translated-prime count
with an arbitrary nonnegative real prime-factor threshold.
-/
def shiftedOmegaCount (s : ℤ) (X : ℕ) (k : ℝ) : ℕ :=
  ((Icc 1 X).filter (fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + s ∧
    (ArithmeticFunction.cardFactors (Int.toNat ((p : ℤ) + s)) : ℝ) ≤ k)).card

/-- `lem:shifted-omega`: the full estimate, with constants
uniform in the weight and the prime-factor threshold.
-/
def HasShiftedOmegaBound (s : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k : ℝ, 0 ≤ k →
      (shiftedOmegaCount s X k : ℝ) ≤
        C * w ^ (-k) * (X : ℝ) * (Real.log (X : ℝ)) ^ (w - 2) *
          (Real.log (Real.log (X : ℝ))) ^ (4 : ℕ)

end LambertDigits.Primes.Shifted
