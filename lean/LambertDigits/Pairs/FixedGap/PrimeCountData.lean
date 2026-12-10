import LambertDigits.Pairs.FixedGap.Definitions
import LambertDigits.Resonance.Natural.Examples

/-! # The exact pure factors of ω and Ω -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Binary.PrimeFactorPowers

/-- Paper: cor:single-gap (Corollary 4.7), the existing prime-count
pure factors, with t=1, repackaged without changing any exponent or mark. -/
def primeCountFactors (multiplicity : Bool) : LambertDigits.Resonance.Natural.PureLocalFactors 2 1 :=
  LambertDigits.Resonance.Natural.PureLocalFactors.ofGeneralLocalData
    (localData 1 (by decide) multiplicity) (pureData 1 (by decide) multiplicity)
    (by decide) (by decide)

/-- Paper: cor:single-gap (Corollary 4.7), the actual exponent is
ω when multiplicity=false and Ω when multiplicity=true, including n=0. -/
theorem primeCountExponent (multiplicity : Bool) (n : ℕ) :
    exponent (primeCountFactors multiplicity) n = primeCount multiplicity n := by
  change (pureData 1 (by decide) multiplicity).exponent n = _
  simpa only [one_mul] using pureData_exponent 1 (by decide) multiplicity n

/-- Paper: cor:single-gap (Corollary 4.7), both actual prime-count
marks are identically one. -/
theorem primeCountMark (multiplicity : Bool) (n : ℕ) :
    unitMark (primeCountFactors multiplicity) n = 1 := by
  change (pureData 1 (by decide) multiplicity).unitMark n = _
  exact pureData_unit 1 (by decide) multiplicity n

/-- Paper: cor:single-gap (Corollary 4.7), the exact event for
m=0 is the literal equality of ω or Ω at the two sites. -/
theorem primeCountExactEvent (multiplicity : Bool) (b n : ℕ) :
    exactEvent (primeCountFactors multiplicity) b 0 Set.univ n ↔
      primeCount multiplicity n = primeCount multiplicity (n+b) := by
  simp only [exactEvent, Set.mem_univ, true_and, exponentDifference,
    primeCountExponent, sub_eq_zero, Int.natCast_inj]
  exact eq_comm

/-- Paper: cor:single-gap (Corollary 4.7), the literal phase density
is exactly one for ω and Ω. -/
theorem primeCountPhaseDensity (multiplicity : Bool) (b : ℕ) (m : ℤ) :
    HasPhaseDensity (primeCountFactors multiplicity) b m Set.univ 1 := by
  have he (n : ℕ) : phaseEvent (primeCountFactors multiplicity) b m Set.univ n := by
    simp [phaseEvent]
  unfold HasPhaseDensity phaseFrequency
  simpa only [he, filter_true, Nat.card_Ioc, Nat.sub_zero] using
    (tendsto_nat_floor_div_atTop : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)/x) atTop (𝓝 1))

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.primeCountExponent
#print axioms LambertDigits.Pairs.FixedGap.primeCountPhaseDensity
