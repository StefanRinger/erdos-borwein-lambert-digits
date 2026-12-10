import LambertDigits.Certificates.E2FineMarksFoundations
import LambertDigits.Certificates.E2CertificateFineMarks
import LambertDigits.Certificates.FinePrimes.Assembly

/-!
# The complete fine mark certificate under the actual arithmetic mark law

The inverse-witness blocks identify the prime family and certify both large-
prime sums. The small-prime fold and the final prime-tail rounding are the
kernel-checked integer operations. No probability value is an input premise.
-/

namespace LambertDigits.Certificates

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- The concrete starting row is dominated by exactly the large-prime CRT law. -/
theorem e2FineInitialGrid_le_lowerMass (u : Fin 512) :
    e2GridWeight e2FineGridScale 511 e2FineInitialGrid u ≤
      e2LowerMarkMass (Nat.primesLE 4000000 \ Nat.primesLE 2048) 64 u.val := by
  rw [e2FineInitialGrid_eq_startLift]
  apply e2FineLargeStartLift_le e2FineGridScale 511
    72039828178676163439496557 72021302925519755574412039 FinePrimes.primeFactorial
    e2FineGridScale_pos (by decide +kernel) FinePrimes.primeFactorial_eq_factorial
    FinePrimes.witnesses FinePrimes.witnesses_length FinePrimes.witnesses_valid
  · change e2LargePrimeSquareGridSum FinePrimes.primeGrid FinePrimes.largePrimes = _
    exact FinePrimes.largeSquareSum
  · change e2LargePrimeThirdGridSum FinePrimes.primeGrid FinePrimes.largePrimes = _
    exact FinePrimes.largeThirdSum

/-- Every small-prime update preserves domination by the corresponding CRT law. -/
theorem e2FineMarkGridBeforeTail_le_lowerMass (u : Fin 512) :
    e2GridWeight e2FineGridScale 511 e2FineMarkGridBeforeTail u ≤
      e2LowerMarkMass (Nat.primesLE 4000000) 64 u.val := by
  rw [← e2FineMarkGrid_fold]
  exact e2FineSmallFold_lower e2FineGridScale 511 e2FineGridScale_pos
    e2FinePrimeCap e2PrimeList e2PrimeList_nodup e2PrimeList_set
    (fun p _ => e2FinePrimeCap_le p) e2FineInitialGrid e2FineInitialGrid_le_lowerMass u

/-- The fine integer mark vector is a lower weight for the actual arithmetic
integer-mark law used by the Erdos--Borwein circle model. -/
theorem e2FineMarkGrid_le_actual_mass (u : Fin 512) :
    (e2GridWeight e2FineGridScale 511 e2FineMarkGrid u : ℝ) ≤
      (LambertDigits.Digits.Laws.integerMarkLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real {u.val} := by
  rw [e2FineMarkGrid_tail]
  exact e2GridTailRound_le_actualMarkLaw LambertDigits.Digits.Laws.elementaryMarkDensity
    LambertDigits.Digits.Laws.elementaryMarkDensity_spec e2FineGridScale 511 4000000 64
    e2FineGridScale_pos (by decide) (by decide) e2FineMarkGridBeforeTail
    e2FineMarkGridBeforeTail_le_lowerMass u

#print axioms e2FineInitialGrid_le_lowerMass
#print axioms e2FineMarkGridBeforeTail_le_lowerMass
#print axioms e2FineMarkGrid_le_actual_mass

end LambertDigits.Certificates
