import LambertDigits.Foundations.Analytic.ErdosNonprimeDivergence
import LambertDigits.Foundations.Analytic.MobiusTotientLambert

namespace LambertDigits.Distribution

/-- Paper: rem:erdos257 (Remark 9.10), the positive-index and full natural
indicator Lambert series are the same actual number; index zero contributes zero.
Source declaration: `LambertDigits.Foundations.Analytic.setLambertPositiveIndex`.
-/
alias setLambertPositiveIndex := LambertDigits.Foundations.Analytic.setLambertPositiveIndex

/-- Paper: rem:erdos257 (Remark 9.10), the necessary reciprocal divergence
may be restricted to the nonprime elements of the infinite set, in every
integer base. No correlation hypothesis or extra arithmetic input is used.
Source declaration: `LambertDigits.Foundations.Analytic.erdosNonprimeReciprocalDivergence`.
-/
alias erdosNonprimeReciprocalDivergence := LambertDigits.Foundations.Analytic.erdosNonprimeReciprocalDivergence

/-- Paper: rem:erdos257 (Remark 9.10), the exact signed Möbius divisor
sum supplying the nonthin rational Lambert example.
Source declaration: `LambertDigits.Foundations.Analytic.mobiusFullDivisorSum`.
-/
alias mobiusFullDivisorSum := LambertDigits.Foundations.Analytic.mobiusFullDivisorSum

/-- Paper: rem:erdos257 (Remark 9.10), the Möbius Lambert identity in
all real bases greater than one, with absolute convergence supplied by
the unchanged bounded-coefficient double-series theorem.
Source declaration: `LambertDigits.Foundations.Analytic.mobiusLambertIdentity`.
-/
alias mobiusLambertIdentity := LambertDigits.Foundations.Analytic.mobiusLambertIdentity

/-- Paper: rem:erdos257 (Remark 9.10), the exact displayed signed series
for every positive integer a, retaining the positive index j=1.
Source declaration: `LambertDigits.Foundations.Analytic.mobiusBinaryMultipleIdentity`.
-/
alias mobiusBinaryMultipleIdentity := LambertDigits.Foundations.Analytic.mobiusBinaryMultipleIdentity

/-- Paper: rem:erdos257 (Remark 9.10), Euler's exact divisor sum.
Source declaration: `LambertDigits.Foundations.Analytic.totientFullDivisorSum`.
-/
alias totientFullDivisorSum := LambertDigits.Foundations.Analytic.totientFullDivisorSum

/-- Paper: rem:erdos257 (Remark 9.10), the two displayed totient and
linear-coefficient series both equal two, without any thinness premise.
Source declaration: `LambertDigits.Foundations.Analytic.totientBinaryLambertIdentity`.
-/
alias totientBinaryLambertIdentity := LambertDigits.Foundations.Analytic.totientBinaryLambertIdentity

end LambertDigits.Distribution
