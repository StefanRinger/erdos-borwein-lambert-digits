import LambertDigits.Pairs.FixedGap.GoodEvent
import LambertDigits.Pairs.FixedGap.CappedPeriod
import LambertDigits.Pairs.FixedGap.RecordedBounds
import LambertDigits.Pairs.FixedGap.ExponentCharacter

/-! # Exact recorded valuations on the actual good event -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the cap at every small
prime is the true valuation on the stated good event. -/
theorem cappedValuationOnGood {u : ℝ} {n p : ℕ} (hn : n ≠ 0)
    (hgood : goodAtSite u n) (hp : p ∈ smallPrimes u) :
    cappedValuation u p n = n.factorization p :=
  cappedValuationEqFactorization (mem_filter.mp hp).2 hn
    (fun h => hgood.2.1 ⟨p, hp, h⟩)

/-- Paper: lem:sg-progressions (Lemma C.2), the full small-prime
valuation sum is bounded by the actual outside Ω count. -/
theorem smallValuationSumLeOutside (u : ℝ) (n : ℕ) :
    (∑ p ∈ smallPrimes u, n.factorization p) ≤ outsideOmega u n := by
  let F := n.primeFactors.filter (fun p => p ∈ LambertDigits.Collision.outsidePrimes u u)
  have he : (∑ p ∈ smallPrimes u, n.factorization p) =
      ∑ p ∈ smallPrimes u ∩ F, n.factorization p := by
    symm
    apply sum_subset (inter_subset_left)
    intro p hp hnot
    have hpP : p ≤ primeCutoff u :=
      Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    have hpF : p ∉ n.primeFactors := by
      intro hprime
      have hm : p ∈ F := mem_filter.mpr ⟨hprime, Or.inl hpP⟩
      exact hnot (mem_inter.mpr ⟨hp, hm⟩)
    exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hpF)
  rw [he]
  change _ ≤ ∑ p ∈ F, n.factorization p
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => Nat.zero_le _)

/-- Paper: lem:sg-progressions (Lemma C.2), the total recorded
valuation stays within the clipping budget on the actual good event. -/
theorem cappedTotalOnGood {u : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hgood : goodAtSite u n) : cappedValuationTotal u n ≤ tailBudget u := by
  have he : cappedValuationTotal u n = ∑ p ∈ smallPrimes u, n.factorization p := by
    apply sum_congr rfl
    intro p hp
    exact cappedValuationOnGood hn hgood hp
  rw [he]
  exact (smallValuationSumLeOutside u n).trans hgood.2.2

/-- Paper: lem:sg-progressions (Lemma C.2), the recorded κ_Q is
the actual small-prime exponent sum on the good event. -/
theorem recordedExponentOnGood {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) {u : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hgood : goodAtSite u n) :
    recordedExponent d u n = ∑ p ∈ smallPrimes u, d.e p (n.factorization p) := by
  unfold recordedExponent
  rw [if_pos (cappedTotalOnGood hn hgood)]
  apply sum_congr rfl
  intro p hp
  rw [cappedValuationOnGood hn hgood hp]

/-- Paper: lem:sg-progressions (Lemma C.2), the literal large-prime
count is dominated by the full outside Ω count. -/
theorem largePrimeCountLeOutside (u : ℝ) (n : ℕ) :
    largePrimeCount u n ≤ outsideOmega u n := by
  have hs : n.primeFactors.filter (fun p : ℕ => modelUpperEndpoint u < (p : ℝ)) ⊆
      n.primeFactors.filter (fun p => p ∈ LambertDigits.Collision.outsidePrimes u u) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inr (mem_filter.mp hp).2⟩
  exact (card_le_card hs).trans (LambertDigits.Collision.outside_count_le_omega u u n)

/-- Paper: lem:sg-progressions (Lemma C.2), the clipped large
count agrees with its actual value on the good event. -/
theorem recordedLargeCountOnGood {u : ℝ} {n : ℕ}
    (hgood : goodAtSite u n) : recordedLargeCount u n = largePrimeCount u n :=
  min_eq_left ((largePrimeCountLeOutside u n).trans hgood.2.2)

/-- Paper: lem:sg-progressions (Lemma C.2), every prime above P
has valuation at most one on the actual good event. -/
theorem factorizationLeOneOnGood {u : ℝ} {n p : ℕ} (hn : n ≠ 0)
    (hgood : goodAtSite u n) (hp : p.Prime) (hP : primeCutoff u < p) :
    n.factorization p ≤ 1 := by
  have hnot : ¬2 ≤ n.factorization p := by
    intro h
    exact hgood.1 ⟨p, hp, hP, (hp.pow_dvd_iff_le_factorization hn).mpr h⟩
  omega

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.recordedExponentOnGood
#print axioms LambertDigits.Pairs.FixedGap.recordedLargeCountOnGood
