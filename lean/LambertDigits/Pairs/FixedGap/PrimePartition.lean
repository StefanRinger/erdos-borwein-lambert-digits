import LambertDigits.Pairs.FixedGap.CappedArithmetic
import LambertDigits.Pairs.FixedGap.PairModelTest

/-! # The exact finite prime-window partition of the arithmetic source -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the literal number of
window primes dividing the arithmetic source. -/
def modelPrimeCount (u : ℝ) (n : ℕ) : ℕ :=
  ((modelPrimes u).filter (fun p => p ∣ n)).card

/-- Paper: lem:sg-progressions (Lemma C.2), both actual coordinates
of the existing two-site coupling are precisely these window counts. -/
theorem modelCountPair (u : ℝ) (b n : ℕ) :
    LambertDigits.Sieve.pairCount (modelPrimes u) (b : ℤ) n =
      (modelPrimeCount u n, modelPrimeCount u (n+b)) := by
  simp only [LambertDigits.Sieve.pairCount, modelPrimeCount, ← Int.natCast_add,
    Int.natCast_dvd_natCast]

/-- Paper: lem:sg-progressions (Lemma C.2), the coupled integer
difference is the true signed difference of the two window counts. -/
theorem pairDifferenceEq (u : ℝ) (b n : ℕ) :
    pairDifference (modelPrimes u) (b : ℤ) n =
      (modelPrimeCount u (n+b) : ℤ) - modelPrimeCount u n := by
  rw [pairDifference, modelCountPair]

/-- Paper: lem:sg-progressions (Lemma C.2), the model window
divisors agree with the corresponding part of the actual prime support. -/
theorem modelPrimeDivisorsEq {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : n ≠ 0) :
    ((modelPrimes u).filter (fun p => p ∣ n)) =
      (n.primeFactors \ smallPrimes u).filter
        (fun p : ℕ => (p : ℝ) ≤ modelUpperEndpoint u) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpModel, hpn⟩ := mem_filter.mp hp
    obtain ⟨hpTop, hpPrime, hpLow⟩ := mem_filter.mp hpModel
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpPrime.mem_primeFactors hpn hn, ?_⟩, ?_⟩
    · intro hpSmall
      have hsmall := mem_range.mp (mem_filter.mp hpSmall).1
      omega
    · have htop : p ≤ ⌊modelUpperEndpoint u⌋₊ := by
        have h := mem_range.mp hpTop
        omega
      exact (show (p : ℝ) ≤ (⌊modelUpperEndpoint u⌋₊ : ℝ) by exact_mod_cast htop).trans
        (Nat.floor_le (Real.rpow_nonneg hu _))
  · intro hp
    obtain ⟨hpSupport, hpTop⟩ := mem_filter.mp hp
    obtain ⟨hpn, hpSmall⟩ := mem_sdiff.mp hpSupport
    have hpPrime := Nat.prime_of_mem_primeFactors hpn
    have hlow : primeCutoff u < p := by
      by_contra h
      apply hpSmall
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpPrime⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hpPrime, hlow⟩,
      Nat.dvd_of_mem_primeFactors hpn⟩
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hpTop))

/-- Paper: lem:sg-progressions (Lemma C.2), the complement of the
window above P is exactly the actual large-prime support. -/
theorem largePrimeComplementEq {u : ℝ}
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u) (n : ℕ) :
    ((n.primeFactors \ smallPrimes u).filter
      (fun p : ℕ => ¬(p : ℝ) ≤ modelUpperEndpoint u)) =
        n.primeFactors.filter (fun p : ℕ => modelUpperEndpoint u < (p : ℝ)) := by
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hp).1).1,
      lt_of_not_ge (mem_filter.mp hp).2⟩
  · intro hp
    obtain ⟨hpSupport, hpTop⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpSupport, ?_⟩, not_le.mpr hpTop⟩
    intro hpSmall
    have hsmall : p ≤ primeCutoff u :=
      Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hpSmall).1)
    have hsmallR : (p : ℝ) ≤ (primeCutoff u : ℝ) := by exact_mod_cast hsmall
    exact (not_le.mpr hpTop) (hsmallR.trans horder)

/-- Paper: lem:sg-progressions (Lemma C.2), an exact cardinality
partition of every actual source, before any probabilistic comparison. -/
theorem aboveCutoffCardPartition {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : n ≠ 0)
    (horder : (primeCutoff u : ℝ) ≤ modelUpperEndpoint u) :
    (n.primeFactors \ smallPrimes u).card =
      modelPrimeCount u n + largePrimeCount u n := by
  have h := (card_filter_add_card_filter_not
    (s := n.primeFactors \ smallPrimes u)
    (fun p : ℕ => (p : ℝ) ≤ modelUpperEndpoint u)).symm
  rw [← modelPrimeDivisorsEq hu hn, largePrimeComplementEq horder n] at h
  exact h

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.aboveCutoffCardPartition
