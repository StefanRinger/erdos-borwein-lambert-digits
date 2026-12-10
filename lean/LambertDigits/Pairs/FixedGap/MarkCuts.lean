import LambertDigits.Pairs.FixedGap.PhaseTypes
import LambertDigits.Pairs.FixedGap.PairTypes
import LambertDigits.Pairs.FixedGap.MismatchTail

/-! # One common fixed truncation of the exact mark pair -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Binary

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the fixed common
mark truncation, without replacing the exact exponent equation. -/
def cappedMarkEvent {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (S : Set (ℤ × ℤ)) (y k n : ℕ) : Prop :=
  (typePureUnit d.toPureLocalData (cappedSourceType d.toGeneralLocalData 1 y k n),
    typePureUnit d.toPureLocalData (cappedSourceType d.toGeneralLocalData 1 y k (n+b))) ∈ S

/-- Paper: app:proof-single-gap (Appendix C.2), both truncated
marks use one actual period, with no product-law assumption. -/
theorem cappedMarkEventPeriodic {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (S : Set (ℤ × ℤ)) (y k : ℕ) :
    Function.Periodic (cappedMarkEvent d b S y k) (typeModulus 1 y k) := by
  intro n
  unfold cappedMarkEvent
  rw [cappedSourceType_periodic,
    show n+typeModulus 1 y k+b = (n+b)+typeModulus 1 y k by omega,
    cappedSourceType_periodic]

/-- Paper: app:proof-single-gap (Appendix C.2), the common fixed
mark event is literally correct off the two actual truncation exceptions. -/
theorem markEventEqCapped {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (S : Set (ℤ × ℤ)) (y k : ℕ) {n : ℕ} (hn : 0 < n)
    (hS : ∀ p ∈ d.S₀, p ≤ y)
    (hzero : ¬markMismatch y k n) (hshift : ¬markMismatch y k (n+b)) :
    markPair d b n ∈ S ↔ cappedMarkEvent d b S y k n := by
  change (d.toPureLocalData.unitMark n, d.toPureLocalData.unitMark (n+b)) ∈ S ↔ _
  rw [← typePureUnit_source_eq (q := 1), ← typePureUnit_source_eq (q := 1),
    sourceType_eq_cappedSourceType d.toGeneralLocalData hn hS
      (fun h => hzero ((markMismatchIffBadType y k n).mpr h)),
    sourceType_eq_cappedSourceType d.toGeneralLocalData (show 0 < n+b by omega) hS
      (fun h => hshift ((markMismatchIffBadType y k (n+b)).mpr h))]
  rfl

/-- Paper: eq:sg-mark-split (Equation C.16), the literal cutoff
error is exactly the existing arithmetic type error, not a surrogate. -/
theorem markCutoffErrorEqTypeError (y k : ℕ) :
    markCutoffError y k = badTypeError y k := by
  have he : (range (y+1)).filter Nat.Prime = y.primesLE := by
    ext p
    simp only [mem_filter, mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hprime⟩
      exact ⟨Nat.lt_succ_iff.mp hp, hprime⟩
    · rintro ⟨hp, hprime⟩
      exact ⟨Nat.lt_succ_iff.mpr hp, hprime⟩
  rw [markCutoffError, badTypeError, he]
  simp only [badTypePrimeTail, add_comm]

/-- Paper: app:proof-single-gap (Appendix C.2), the fixed cuts
may finally be removed along y→∞ and k=2y, after the scale limit. -/
theorem markCutoffDiagonalTendsto :
    Tendsto (fun y : ℕ => markCutoffError y (2*y)) atTop (𝓝 0) := by
  simpa only [markCutoffErrorEqTypeError] using badTypeError_diagonal_tendsto_zero

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.markEventEqCapped
#print axioms LambertDigits.Pairs.FixedGap.markCutoffDiagonalTendsto
