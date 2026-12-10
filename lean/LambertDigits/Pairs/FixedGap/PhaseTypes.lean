import LambertDigits.Pairs.FixedGap.Definitions
import LambertDigits.Pairs.FixedGap.Assumptions
import LambertDigits.Binary.PureTypes

/-! # The literal phase-and-mark event as a predicate of the actual type pair -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Binary

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the unchanged arbitrary
mark predicate and congruence, expressed on the actual countable type pair. -/
def phaseTypePredicate {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (m : ℤ) (S : Set (ℤ × ℤ)) (T : LocalType × LocalType) : Prop :=
  (typePureUnit d.toPureLocalData T.1, typePureUnit d.toPureLocalData T.2) ∈ S ∧
    (t : ℤ) ∣ typePureDelta d.toPureLocalData T.2 -
      typePureDelta d.toPureLocalData T.1 - m

/-- Paper: cor:single-gap (Corollary 4.7), the source-type
predicate is exactly the original phase event, including zero and negative marks. -/
theorem phaseTypePredicateOnSource {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (n : ℕ) :
    phaseTypePredicate d m S (sourceType d.toGeneralLocalData 1 n,
      sourceType d.toGeneralLocalData 1 (n+b)) ↔ phaseEvent d b m S n := by
  unfold phaseTypePredicate
  rw [typePureUnit_source_eq, typePureUnit_source_eq,
    typePureDelta_source_eq, typePureDelta_source_eq]
  have he :
      ((d.toPureLocalData.exponent (n+b) : ℤ) - (t : ℤ)*(n+b).factorization.support.card) -
        ((d.toPureLocalData.exponent n : ℤ) - (t : ℤ)*n.factorization.support.card) - m =
      ((d.toPureLocalData.exponent (n+b) : ℤ) - d.toPureLocalData.exponent n - m) -
        (t : ℤ)*((n+b).factorization.support.card - (n.factorization.support.card : ℤ)) := by ring
  rw [he, dvd_sub_left (dvd_mul_right _ _)]
  rfl

/-- Paper: eq:sg-mark-split (Equation C.16), the literal mark
mismatch is the same arithmetic exception used by the existing type truncation. -/
theorem markMismatchIffBadType (y k n : ℕ) :
    markMismatch y k n ↔ badType y k n := by
  constructor
  · rintro (⟨p, hp, hpy, hdiv⟩ | ⟨p, hp, hyp, hdiv⟩)
    · exact Or.inr ⟨p, Nat.mem_primesLE.mpr ⟨hpy, hp⟩, hdiv⟩
    · exact Or.inl ⟨p, hp, hyp, hdiv⟩
  · rintro (⟨p, hp, hyp, hdiv⟩ | ⟨p, hp, hdiv⟩)
    · exact Or.inr ⟨p, hp, hyp, hdiv⟩
    · exact Or.inl ⟨p, (Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hp).1, hdiv⟩

/-- Paper: cor:single-gap (Corollary 4.7), a single genuine
periodic approximation to the entire phase-and-mark event at both sites. -/
def cappedPhaseEvent {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (y k n : ℕ) : Prop :=
  phaseTypePredicate d m S (cappedSourceType d.toGeneralLocalData 1 y k n,
    cappedSourceType d.toGeneralLocalData 1 y k (n+b))

/-- Paper: cor:single-gap (Corollary 4.7), both sites have the
same exact period; there is no product-distribution hypothesis. -/
theorem cappedPhaseEventPeriodic {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ)
    (S : Set (ℤ × ℤ)) (y k n : ℕ) :
    cappedPhaseEvent d b m S y k (n+typeModulus 1 y k) ↔
      cappedPhaseEvent d b m S y k n := by
  unfold cappedPhaseEvent
  rw [cappedSourceType_periodic,
    show n+typeModulus 1 y k+b = (n+b)+typeModulus 1 y k by omega,
    cappedSourceType_periodic]

/-- Paper: cor:single-gap (Corollary 4.7), exact agreement off
the two fixed truncation exceptions, with all exceptional primes retained. -/
theorem phaseEventEqCapped {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ)
    (S : Set (ℤ × ℤ)) (y k : ℕ) {n : ℕ} (hn : 0 < n)
    (hS : ∀ p ∈ d.S₀, p ≤ y)
    (hzero : ¬markMismatch y k n) (hshift : ¬markMismatch y k (n+b)) :
    phaseEvent d b m S n ↔ cappedPhaseEvent d b m S y k n := by
  rw [← phaseTypePredicateOnSource]
  rw [sourceType_eq_cappedSourceType d.toGeneralLocalData hn hS
      (fun h => hzero ((markMismatchIffBadType y k n).mpr h)),
    sourceType_eq_cappedSourceType d.toGeneralLocalData (show 0 < n+b by omega) hS
      (fun h => hshift ((markMismatchIffBadType y k (n+b)).mpr h))]
  rfl

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.phaseTypePredicateOnSource
#print axioms LambertDigits.Pairs.FixedGap.phaseEventEqCapped
