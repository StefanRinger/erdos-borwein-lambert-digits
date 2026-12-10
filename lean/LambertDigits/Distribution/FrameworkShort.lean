import LambertDigits.Foundations.Analytic.BinaryOccurrences

import LambertDigits.Foundations.Analytic.LambertIdentities

import LambertDigits.Foundations.Analytic.NaturalOccurrences

import LambertDigits.Foundations.Analytic.Positions

import LambertDigits.Foundations.Analytic.PrimeMertens

import LambertDigits.Foundations.Analytic.RoughChainTransfer

import LambertDigits.Foundations.Analytic.RoughChains

import LambertDigits.Foundations.Analytic.SupportFilters

namespace LambertDigits.Distribution

/-- Paper: lem:positions (Lemma A.4), the actual total-variation bound for the original two-stage source.
-/
alias positionsTotalVariation := LambertDigits.Foundations.Analytic.positionsTotalVariation

/-- Paper: lem:chain (Lemma F.8), the exact finite CRT expectation.
-/
alias roughChainCrtMean := LambertDigits.Foundations.Analytic.roughChainMean

/-- Paper: lem:chain (Lemma F.8), the variance about the same CRT expectation.
-/
alias roughChainCrtVariance := LambertDigits.Foundations.Analytic.roughChainVariance

/-- Paper: lem:chain (Lemma F.8), the finite CRT empty-chain probability with numerator one.
-/
alias roughChainCrtEmpty := LambertDigits.Foundations.Analytic.roughChainEmpty

/-- Paper: lem:chain (Lemma F.8), the finite CRT three-fifths lower tail with constant seven.
-/
alias roughChainCrtSmall := LambertDigits.Foundations.Analytic.roughChainSmall

/-- Paper: lem:chain (Lemma F.8), the exact expectation for the actual ceiling source in every translated window.
-/
alias actualRoughChainMean := LambertDigits.Foundations.Analytic.actualRoughChainMean

/-- Paper: lem:chain (Lemma F.8), the actual-source variance in every translated window.
-/
alias actualRoughChainVariance := LambertDigits.Foundations.Analytic.actualRoughChainVariance

/-- Paper: lem:chain (Lemma F.8), the actual-source empty-window probability with numerator one.
-/
alias actualRoughChainEmpty := LambertDigits.Foundations.Analytic.actualRoughChainEmpty

/-- Paper: lem:chain (Lemma F.8), the actual-source three-fifths lower tail with constant seven.
-/
alias actualRoughChainSmall := LambertDigits.Foundations.Analytic.actualRoughChainSmall

/-- Paper: lem:chain (Lemma F.8), all four original cofactor conclusions in every consecutive positive window.
-/
alias roughChain := LambertDigits.Foundations.Analytic.roughChain

/-- Paper: prime:mertens (Equation (the corresponding statement)), the real-scale reciprocal-prime formula with its O(1/log x) remainder.
-/
alias primeReciprocalMertensRate := LambertDigits.Foundations.Analytic.primeReciprocalMertensRate

/-- Paper: prime:mertens (Equation (the corresponding statement)), the Euler-product comparison on the entire original range x >= 2.
-/
alias primeEulerProductMertensBounds := LambertDigits.Foundations.Analytic.primeEulerProductMertensBounds

/-- Paper: intro:lambert (Equation (1.1)), the full positive-index divisor Lambert identity.
-/
alias lambertDivisorIdentity := LambertDigits.Foundations.Analytic.lambertDivisorIdentity

/-- Paper: intro:lambert (Equation (1.1)), the literal prime-index Lambert identity with the original distinct-prime count.
-/
alias lambertPrimeIdentity := LambertDigits.Foundations.Analytic.lambertPrimeIdentity

/-- Paper: intro:lambert (Equation (1.1)), both introductory identities in every integer base B >= 2.
-/
alias introductoryLambertIdentities := LambertDigits.Foundations.Analytic.introductoryLambertIdentities

/-- Paper: cor:binary-support (Corollary 9.4), the support criterion at the literal common base a = B = 2.
-/
alias binarySupportCriterion := LambertDigits.Foundations.Analytic.binarySupportCriterion

/-- Paper: cor:binary-support (Corollary 9.4), the actual squarefree coefficient support bound.
-/
alias squarefreeTauSupportDensity := LambertDigits.Foundations.Analytic.squarefreeTauSupportDensity

/-- Paper: cor:binary-support (Corollary 9.4), the literal Mobius-square times divisor-count series.
-/
alias squarefreeTauNotNormal := LambertDigits.Foundations.Analytic.squarefreeTauNotNormal

/-- Paper: cor:binary-support (Corollary 9.4), the actual coprimality support bound with phi(q) residue classes.
-/
alias coprimeTauSupportDensity := LambertDigits.Foundations.Analytic.coprimeTauSupportDensity

/-- Paper: cor:binary-support (Corollary 9.4), the full coprimality-filtered positive-index series.
-/
alias coprimeTauNotNormal := LambertDigits.Foundations.Analytic.coprimeTauNotNormal

/-- Paper: cor:binary-support (Corollary 9.4), the literal odd-index series.
-/
alias oddTauNotNormal := LambertDigits.Foundations.Analytic.oddTauNotNormal

/-- Paper: cor:binary-support (Corollary 9.4), the literal series over indices not divisible by three.
-/
alias threeFilteredTauNotNormal := LambertDigits.Foundations.Analytic.threeFilteredTauNotNormal

/-- Paper: rem:log-positive-occurrence (Remark 3.17), the eventual linear lower bound from an actual positive natural frequency.
-/
alias naturalCountEventuallyLinear := LambertDigits.Foundations.Analytic.naturalCountEventuallyLinear

/-- Paper: rem:log-positive-occurrence (Remark 3.17), the divergence of the actual positive prefix count on real scales.
-/
alias naturalCountTendstoInfinity := LambertDigits.Foundations.Analytic.naturalCountTendstoInfinity

/-- Paper: rem:log-positive-occurrence (Remark 3.17), infinitude from a positive natural frequency.
-/
alias infiniteOfPositiveNaturalFrequency := LambertDigits.Foundations.Analytic.infiniteOfPositiveNaturalFrequency

/-- Paper: rem:log-positive-occurrence (Remark 3.17), arbitrarily late occurrences from a positive natural frequency.
-/
alias arbitrarilyLateOfPositiveNaturalFrequency := LambertDigits.Foundations.Analytic.arbitrarilyLateOfPositiveNaturalFrequency

/-- Paper: rem:log-positive-occurrence (Remark 3.17), arbitrarily late occurrences of every actual binary word in E(2).
-/
alias erdosBorweinWordArbitrarilyLate := LambertDigits.Foundations.Analytic.erdosBorweinWordArbitrarilyLate

/-- Paper: rem:log-positive-occurrence (Remark 3.17), arbitrarily late occurrences of every actual binary word in Q_2.
-/
alias qTwoWordArbitrarilyLate := LambertDigits.Foundations.Analytic.qTwoWordArbitrarilyLate

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.positionsTotalVariation

#print axioms LambertDigits.Distribution.roughChainCrtMean

#print axioms LambertDigits.Distribution.roughChainCrtVariance

#print axioms LambertDigits.Distribution.roughChainCrtEmpty

#print axioms LambertDigits.Distribution.roughChainCrtSmall

#print axioms LambertDigits.Distribution.actualRoughChainMean

#print axioms LambertDigits.Distribution.actualRoughChainVariance

#print axioms LambertDigits.Distribution.actualRoughChainEmpty

#print axioms LambertDigits.Distribution.actualRoughChainSmall

#print axioms LambertDigits.Distribution.roughChain

#print axioms LambertDigits.Distribution.primeReciprocalMertensRate

#print axioms LambertDigits.Distribution.primeEulerProductMertensBounds

#print axioms LambertDigits.Distribution.lambertDivisorIdentity

#print axioms LambertDigits.Distribution.lambertPrimeIdentity

#print axioms LambertDigits.Distribution.introductoryLambertIdentities

#print axioms LambertDigits.Distribution.binarySupportCriterion

#print axioms LambertDigits.Distribution.squarefreeTauSupportDensity

#print axioms LambertDigits.Distribution.squarefreeTauNotNormal

#print axioms LambertDigits.Distribution.coprimeTauSupportDensity

#print axioms LambertDigits.Distribution.coprimeTauNotNormal

#print axioms LambertDigits.Distribution.oddTauNotNormal

#print axioms LambertDigits.Distribution.threeFilteredTauNotNormal

#print axioms LambertDigits.Distribution.naturalCountEventuallyLinear

#print axioms LambertDigits.Distribution.naturalCountTendstoInfinity

#print axioms LambertDigits.Distribution.infiniteOfPositiveNaturalFrequency

#print axioms LambertDigits.Distribution.arbitrarilyLateOfPositiveNaturalFrequency

#print axioms LambertDigits.Distribution.erdosBorweinWordArbitrarilyLate

#print axioms LambertDigits.Distribution.qTwoWordArbitrarilyLate
