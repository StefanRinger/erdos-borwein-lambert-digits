import LambertDigits.Pairs.FixedGap.ExponentDecomposition
import LambertDigits.Pairs.FixedGap.RecordedIndicator
import LambertDigits.Pairs.FixedGap.FourierResonances

/-! # The exact low-frequency expression on the common good event -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the true resonance
condition is exactly the recorded periodic condition on the good event. -/
theorem recordedPhaseOnGood {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u : ℝ} (hu : 0 ≤ u)
    (b : ℕ) (m : ℤ) {n : ℕ} (hn : n ≠ 0) (hgood : goodSource u b n)
    (hS : d.S₀ ⊆ smallPrimes u)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u) :
    ((t : ℤ) ∣ exponentDifference d b n - m) ↔ recordedPhase d u b m n := by
  have hnb : n+b ≠ 0 := by omega
  have hzero := exponentDecompositionOnGood d hu hn hgood.1 hS horder
  have hshift := exponentDecompositionOnGood d hu hnb hgood.2 hS horder
  have he : exponentDifference d b n - m =
      ((recordedExponent d u (n+b) : ℤ) - recordedExponent d u n - m) +
        (t : ℤ) * ((modelPrimeCount u (n+b) : ℤ) + recordedLargeCount u (n+b) -
          modelPrimeCount u n - recordedLargeCount u n) := by
    rw [exponentDifference, hzero, hshift]
    push_cast
    ring
  rw [he, dvd_add_left (dvd_mul_right _ _)]
  rfl

/-- Paper: lem:sg-progressions (Lemma C.2), the exact quotient
is the genuine coupled difference plus the globally recorded correction. -/
theorem exponentQuotientOnGood {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u : ℝ} (hu : 0 ≤ u)
    (b : ℕ) (m : ℤ) {n : ℕ} (hn : n ≠ 0) (hgood : goodSource u b n)
    (hS : d.S₀ ⊆ smallPrimes u)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u) :
    (((exponentDifference d b n - m : ℤ) : ℝ) / t) =
      (pairDifference (modelPrimes u) (b : ℤ) n : ℝ) + recordedShift d u b m n := by
  have hnb : n+b ≠ 0 := by omega
  have hzero := exponentDecompositionOnGood d hu hn hgood.1 hS horder
  have hshift := exponentDecompositionOnGood d hu hnb hgood.2 hS horder
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 from by have := d.one_le_t; omega)
  rw [pairDifferenceEq, recordedShift, exponentDifference, hzero, hshift]
  push_cast
  field_simp
  <;> ring

/-- Paper: lem:sg-progressions (Lemma C.2), the genuine low term
equals the recorded test with the actual dependent shift on the good event. -/
theorem trueLowPartOnGood {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u : ℝ} (hu : 0 ≤ u)
    (b : ℕ) (m : ℤ) (L : ℝ) {n : ℕ} (hn : n ≠ 0) (hgood : goodSource u b n)
    (hS : d.S₀ ⊆ smallPrimes u)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u) :
    trueLowPart d b m L n = recordedIndicator d u b m n *
      LambertDigits.Collision.kernel L ((pairDifference (modelPrimes u) (b : ℤ) n : ℝ) +
        recordedShift d u b m n) := by
  have hphase := recordedPhaseOnGood d hu b m hn hgood hS horder
  by_cases hr : recordedPhase d u b m n
  · rw [trueLowPart, if_pos (hphase.mpr hr), recordedIndicator, if_pos hr, one_mul,
      exponentQuotientOnGood d hu b m hn hgood hS horder]
  · rw [trueLowPart, if_neg (fun h => hr (hphase.mp h)),
      recordedIndicator, if_neg hr, zero_mul]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.trueLowPartOnGood
