import LambertDigits.Applications.Extensions.PrimeIndices

/-! Closed periodic-factor and full thin-prime-index assemblies.
The original assembly prime head covered prime sets only; the new final
head additionally permits every thin change to an arbitrary natural set.
-/

namespace LambertDigits.Distribution

/-- Paper: thm:addpisot-twist (Theorem 7.5), the actual torus criterion.
-/
alias periodicTwistTorus := LambertDigits.Applications.Extensions.periodicTwistTorus

/-- Paper: thm:addpisot-twist (Theorem 7.5), torus and full greedy normality.
-/
alias periodicTwistCriterion := LambertDigits.Applications.Extensions.periodicTwistCriterion

/-- Paper: thm:addpisot-twist (Theorem 7.5), field exclusion in the divergent case.
-/
alias periodicTwistNotMem := LambertDigits.Applications.Extensions.periodicTwistNotMem

/-- Paper: thm:addpisot-twist (Theorem 7.5), the negative conclusion for
every periodic multiplier, without a nonvanishing hypothesis.
-/
alias periodicTwistNonnormal := LambertDigits.Applications.Extensions.periodicTwistNonnormal

/-- Paper: cor:prime-index (Corollary 9.18), U/V for both signs,
Fibonacci/Lucas, every Pisot plus kernel, the exact prime-divergence
criterion and field exclusion after every thin change of original indices. The new thin extension is LambertDigits.Applications.Extensions.primeIndicesWithThinChanges.
-/
alias primeIndices := LambertDigits.Applications.Extensions.primeIndicesWithThinChanges

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.periodicTwistTorus
#print axioms LambertDigits.Distribution.periodicTwistCriterion
#print axioms LambertDigits.Distribution.periodicTwistNotMem
#print axioms LambertDigits.Distribution.periodicTwistNonnormal
#print axioms LambertDigits.Distribution.primeIndices
