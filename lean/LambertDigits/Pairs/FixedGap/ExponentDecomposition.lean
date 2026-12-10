import LambertDigits.Pairs.FixedGap.CappedArithmetic
import LambertDigits.Pairs.FixedGap.PairModelTest
import LambertDigits.Pairs.FixedGap.PrimePartition

/-! # The literal pure exponent on the common good event -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the actual exponent
is the recorded small part plus t times the remaining distinct primes. -/
theorem exponentAboveCutoffOnGood {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hgood : goodAtSite u n) (hS : d.S₀ ⊆ smallPrimes u) :
    exponent d n = recordedExponent d u n +
      t * (n.primeFactors \ smallPrimes u).card := by
  let R := n.primeFactors \ smallPrimes u
  let T := smallPrimes u ∪ R
  have hprime : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).2
    · exact Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hS0 : d.S₀ ⊆ T := fun p hp => mem_union_left _ (hS hp)
  have hsupp : n.factorization.support ⊆ T := by
    intro p hp
    have hp' : p ∈ n.primeFactors := by simpa only [Nat.support_factorization] using hp
    by_cases hsmall : p ∈ smallPrimes u
    · exact mem_union_left _ hsmall
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp', hsmall⟩)
  have hdisjoint : Disjoint (smallPrimes u) R := by
    apply disjoint_left.mpr
    intro p hp hR
    exact (mem_sdiff.mp hR).2 hp
  have hpoint (p : ℕ) (hp : p ∈ R) : d.e p (n.factorization p) = t := by
    obtain ⟨hpn, hnotSmall⟩ := mem_sdiff.mp hp
    have hpPrime := Nat.prime_of_mem_primeFactors hpn
    have hP : primeCutoff u < p := by
      by_contra h
      apply hnotSmall
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpPrime⟩
    have hpos : 0 < n.factorization p :=
      hpPrime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
    have hle := factorizationLeOneOnGood hn hgood hpPrime hP
    have hv : n.factorization p = 1 := by omega
    rw [hv]
    exact (d.ordinary_one p hpPrime (fun hpS => hnotSmall (hS hpS))).1
  calc
    exponent d n = ∑ p ∈ T, d.e p (n.factorization p) :=
      exponentSumOverSupport d n T hprime hS0 hsupp
    _ = (∑ p ∈ smallPrimes u, d.e p (n.factorization p)) +
        ∑ p ∈ R, d.e p (n.factorization p) := sum_union hdisjoint
    _ = recordedExponent d u n + t * R.card := by
      rw [← recordedExponentOnGood d hn hgood]
      congr 1
      calc
        _ = ∑ _p ∈ R, t := sum_congr rfl hpoint
        _ = _ := by simp [Nat.mul_comm]

/-- Paper: lem:sg-progressions (Lemma C.2), the literal good-event
decomposition into recorded, model-window and large-prime contributions. -/
theorem exponentDecompositionOnGood {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hn : n ≠ 0) (hgood : goodAtSite u n) (hS : d.S₀ ⊆ smallPrimes u)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u) :
    exponent d n = recordedExponent d u n +
      t * (modelPrimeCount u n + recordedLargeCount u n) := by
  rw [exponentAboveCutoffOnGood d hn hgood hS,
    aboveCutoffCardPartition hu hn horder, recordedLargeCountOnGood hgood]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.exponentAboveCutoffOnGood
#print axioms LambertDigits.Pairs.FixedGap.exponentDecompositionOnGood
