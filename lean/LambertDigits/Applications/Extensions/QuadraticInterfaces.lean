
import LambertDigits.NumberFields.Quadratic.Definitions
import LambertDigits.Pisot.Transfer.QuadraticLambert
import LambertDigits.Pisot.Transfer.ThinSupportMean
import LambertDigits.Applications.Extensions.OddDivisors

/-! # Explicit standard input and proved paper interfaces

Every item here is a proposition or a structure passed in a theorem head.
No declaration adds an axiom. The three paper interfaces below were initially
open; all are now constructed by the arithmetic, series and matrix modules.
Their constructors are `LambertDigits.NumberFields.Quadratic.correction_assumptions`, `LambertDigits.NumberFields.Quadratic.negative_series_identities`
and the main-series hypothesis constructor. None remains a parameter of the final endpoints.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic

/-- STANDARD THEORY: the reciprocal sum over primes congruent to three modulo
four diverges, expressed by unbounded finite subsums. No support density,
coefficient estimate, or orbit conclusion occurs in this assumption.

Source: K. S. Kedlaya, Notes on Analytic Number Theory, Chapter 4,
Theorem and its proof, https://kskedlaya.org/ant/chap-primes-in-ap.html.
For residue 3 modulo 4 the proof gives sum p^(-s) = -log(s-1)/2 + O(1)
as s decreases to one. Bounded reciprocal finite subsums would bound these
sums for every s>1, a contradiction. This is precisely the consequence of
paper equation (the corresponding statement) needed by the finite CRT argument.
-/
def standardPrimeReciprocalsModFourDivergence : Prop :=
  ∀ C : ℝ, ∃ P : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3) ∧ C < ∑ p ∈ P, (p : ℝ)⁻¹

/-- Arithmetic interface to sparse transport from the explicit
prime-reciprocal standard input.
The actual hOdd and hEven coefficients occur, not arbitrary near-goal numbers. -/
structure CorrectionAssumptions : Prop where
  odd_mean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(hOdd n : ℝ)| ≤ (K : ℝ)
  even_mean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(hEven n : ℝ)| ≤ (K : ℝ)
  odd_sparse : LambertDigits.Pisot.Transfer.SparseCoefficientSupport hOdd
  even_sparse : LambertDigits.Pisot.Transfer.SparseCoefficientSupport hEven

/-- Literal identities from subsection 10.5, constructed in the negative-series module. -/
structure NegativeSeriesIdentities : Prop where
  u : ∀ (k : ℤ), 1 ≤ k →
    (Real.sqrt (LambertDigits.Pisot.Transfer.quadraticDiscriminant k (-1)))⁻¹ *
      LambertDigits.Pisot.Transfer.quadraticUSeries k (-1) =
      LambertDigits.Pisot.Geometry.betaSeries (LambertDigits.Pisot.Transfer.quadraticBeta k (-1) ^ 2) LambertDigits.Pisot.Transfer.oddDivisorSum +
      LambertDigits.Pisot.Geometry.betaSeries (LambertDigits.Pisot.Transfer.quadraticBeta k (-1)) hOdd
  v : ∀ (k : ℤ), 1 ≤ k →
    LambertDigits.Pisot.Transfer.quadraticVSeries k (-1) =
      LambertDigits.Pisot.Geometry.betaSeries (LambertDigits.Pisot.Transfer.quadraticBeta k (-1)) oddTau +
      LambertDigits.Pisot.Geometry.betaSeries (LambertDigits.Pisot.Transfer.quadraticBeta k (-1)) hEven

/-- Applications of the main series theorem. The first field is in the
original beta pair coordinates, although its scalar series has base beta^2.
-/
structure MainSeriesAssumptions : Prop where
  u : ∀ (k : ℤ), 1 ≤ k →
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k (-1))
      (LambertDigits.Pisot.Geometry.betaSeries (LambertDigits.Pisot.Transfer.quadraticBeta k (-1) ^ 2) LambertDigits.Pisot.Transfer.oddDivisorSum) 2)
  v : ∀ (k : ℤ), 1 ≤ k →
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k (-1))
      (LambertDigits.Pisot.Geometry.betaSeries (LambertDigits.Pisot.Transfer.quadraticBeta k (-1)) oddTau) 2)

end LambertDigits.NumberFields.Quadratic
