import LambertDigits.Pairs.FixedGap.Assumptions

/-! # Globally bounded recorded corrections for the low-frequency comparison

The correction is defined on every arithmetic source. Its bounds keep
the exceptional zero-valuation contribution and do not assume independence.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the retained
exceptional zero-valuation exponent A₀. -/
def initialExponent {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) : ℝ :=
  ∑ p ∈ d.S₀, (d.e p 0 : ℝ)

/-- Paper: app:proof-single-gap (Appendix C.2), the literal number
of prime factors above the upper model endpoint. -/
def largePrimeCount (u : ℝ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p : ℕ => modelUpperEndpoint u < (p : ℝ))).card

/-- Paper: app:proof-single-gap (Appendix C.2), the globally
recorded large-prime count, clipped at the stated w. -/
def recordedLargeCount (u : ℝ) (n : ℕ) : ℕ :=
  min (largePrimeCount u n) (tailBudget u)

/-- Paper: lem:sg-progressions (Lemma C.2), the initial exceptional
exponent contribution is nonnegative. -/
theorem initialExponentNonnegative {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) : 0 ≤ initialExponent d := by
  exact sum_nonneg (fun p hp => Nat.cast_nonneg _)

/-- Paper: lem:sg-progressions (Lemma C.2), the actual recorded
κ_Q is uniformly bounded on every source, including the bad event. -/
theorem recordedExponentBound {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (u : ℝ) (n : ℕ) :
    (recordedExponent d u n : ℝ) ≤ initialExponent d + d.C * tailBudget u := by
  have hC : 0 ≤ d.C := le_trans (by norm_num) d.one_le_C
  unfold recordedExponent
  split_ifs with htotal
  · push_cast
    have hpoint (p : ℕ) (hp : p ∈ smallPrimes u) :
        (d.e p (cappedValuation u p n) : ℝ) ≤
          (if p ∈ d.S₀ then (d.e p 0 : ℝ) else 0) +
            d.C * cappedValuation u p n := by
      by_cases hS : p ∈ d.S₀
      · simpa only [if_pos hS] using d.exponent_exceptional p hS (cappedValuation u p n)
      · simpa only [if_neg hS, zero_add] using
          d.exponent_ordinary p (mem_filter.mp hp).2 hS (cappedValuation u p n)
    have hsmall : (∑ p ∈ smallPrimes u,
        if p ∈ d.S₀ then (d.e p 0 : ℝ) else 0) ≤ initialExponent d := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact (mem_filter.mp hp).2
      · intro p hp hpn
        positivity
    have htotal' : (∑ p ∈ smallPrimes u, (cappedValuation u p n : ℝ)) ≤
        (tailBudget u : ℝ) := by exact_mod_cast htotal
    calc
      _ ≤ ∑ p ∈ smallPrimes u,
          ((if p ∈ d.S₀ then (d.e p 0 : ℝ) else 0) +
            d.C * cappedValuation u p n) := sum_le_sum hpoint
      _ = (∑ p ∈ smallPrimes u, if p ∈ d.S₀ then (d.e p 0 : ℝ) else 0) +
          d.C * (∑ p ∈ smallPrimes u, (cappedValuation u p n : ℝ)) := by
            rw [sum_add_distrib, mul_sum]
      _ ≤ _ := add_le_add hsmall (mul_le_mul_of_nonneg_left htotal' hC)
  · simp only [Nat.cast_zero]
    exact add_nonneg (initialExponentNonnegative d) (mul_nonneg hC (Nat.cast_nonneg _))

/-- Paper: lem:sg-progressions (Lemma C.2), the difference of two
recorded exponents costs one common interval length. -/
theorem recordedExponentDifferenceBound {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (u : ℝ) (n b : ℕ) :
    |(recordedExponent d u (n+b) : ℝ) - recordedExponent d u n| ≤
      initialExponent d + d.C * tailBudget u := by
  have hn := recordedExponentBound d u n
  have hnb := recordedExponentBound d u (n+b)
  have hn0 := Nat.cast_nonneg (α := ℝ) (recordedExponent d u n)
  have hnb0 := Nat.cast_nonneg (α := ℝ) (recordedExponent d u (n+b))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: lem:sg-progressions (Lemma C.2), the recorded large
count lies below w at every source. -/
theorem recordedLargeCountLe (u : ℝ) (n : ℕ) :
    recordedLargeCount u n ≤ tailBudget u := min_le_right _ _

/-- Paper: lem:sg-progressions (Lemma C.2), the globally defined
large-count difference is bounded by w. -/
theorem recordedLargeDifferenceBound (u : ℝ) (n b : ℕ) :
    |(recordedLargeCount u (n+b) : ℝ) - recordedLargeCount u n| ≤ tailBudget u := by
  have hn : (recordedLargeCount u n : ℝ) ≤ tailBudget u := by exact_mod_cast recordedLargeCountLe u n
  have hnb : (recordedLargeCount u (n+b) : ℝ) ≤ tailBudget u := by exact_mod_cast recordedLargeCountLe u (n+b)
  have hn0 := Nat.cast_nonneg (α := ℝ) (recordedLargeCount u n)
  have hnb0 := Nat.cast_nonneg (α := ℝ) (recordedLargeCount u (n+b))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: lem:sg-progressions (Lemma C.2), the recorded shift δ,
defined on every source before any Poisson comparison. -/
def recordedShift {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (u : ℝ) (b : ℕ) (m : ℤ) (n : ℕ) : ℝ :=
  ((recordedLargeCount u (n+b) : ℝ) - recordedLargeCount u n) +
    ((recordedExponent d u (n+b) : ℝ) - recordedExponent d u n - m) / t

/-- Paper: lem:sg-progressions (Lemma C.2), the recorded shift has
a global O(w) bound without an independence assertion. -/
theorem recordedShiftBound {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (u : ℝ) (b : ℕ) (m : ℤ)
    (hw : (1 : ℝ) ≤ tailBudget u) (n : ℕ) :
    |recordedShift d u b m n| ≤
      (1 + initialExponent d + d.C + |(m : ℝ)|) * tailBudget u := by
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast d.one_le_t
  have ht0 : (0 : ℝ) < t := by linarith
  have hC : 0 ≤ d.C := le_trans (by norm_num) d.one_le_C
  have hA := initialExponentNonnegative d
  have hnum : |(recordedExponent d u (n+b) : ℝ) - recordedExponent d u n - m| ≤
      initialExponent d + d.C * tailBudget u + |(m : ℝ)| :=
    (abs_sub _ _).trans (add_le_add (recordedExponentDifferenceBound d u n b) le_rfl)
  unfold recordedShift
  calc
    _ ≤ |(recordedLargeCount u (n+b) : ℝ) - recordedLargeCount u n| +
        |((recordedExponent d u (n+b) : ℝ) - recordedExponent d u n - m) / t| := abs_add_le _ _
    _ ≤ (tailBudget u : ℝ) +
        (initialExponent d + d.C * tailBudget u + |(m : ℝ)|) / t := by
      rw [abs_div, abs_of_pos ht0]
      exact add_le_add (recordedLargeDifferenceBound u n b)
        (div_le_div_of_nonneg_right hnum ht0.le)
    _ ≤ (tailBudget u : ℝ) +
        (initialExponent d + d.C * tailBudget u + |(m : ℝ)|) := by
      apply add_le_add le_rfl
      apply (div_le_iff₀ ht0).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht
        (show 0 ≤ initialExponent d + d.C * tailBudget u + |(m : ℝ)| by positivity)
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left hw hA,
        mul_le_mul_of_nonneg_left hw (abs_nonneg (m : ℝ))]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.recordedExponentBound
#print axioms LambertDigits.Pairs.FixedGap.recordedShiftBound
