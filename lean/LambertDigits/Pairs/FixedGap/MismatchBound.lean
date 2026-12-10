import LambertDigits.Pairs.FixedGap.MismatchUnion
import LambertDigits.Pairs.FixedGap.MismatchParameters
import LambertDigits.Pairs.FixedGap.MismatchTail
import LambertDigits.Pairs.FixedGap.ExceptionRates

/-! # The complete relative mark-truncation budget from the genuine progression law -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:sg-mark-split (Equation C.16), the exact event with
fixed mark cuts has the sharp ε(y,k) coefficient and a vanishing large-square remainder. -/
theorem mismatchMassBudget (hProgressions : UniformProgressionLaw)
    {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) (y k h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      markMismatchMass d b m y k h u ≤
        centralMass u * (1+C*relativeErrorRate u) * markCutoffError y k +
          2 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
  obtain ⟨C, hC, hbound⟩ := divisorEqualityUpperBound hProgressions d b hb m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, fixedPrimePowersAdmissible y (k+1),
    smallPrimeSquaresAdmissible, squareExceptionRateEventually h,
    lambdaTendstoAtTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
      with u hclasses hfixed hsquares hlarge hlam hu
  let M := centralMass u * (1+C*relativeErrorRate u)
  have hr : 0 ≤ relativeErrorRate u := by
    unfold relativeErrorRate
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hM : 0 ≤ M := mul_nonneg (centralMassPositive u).le (by positivity)
  have hfirst :
      (∑ p ∈ (range (y+1)).filter Nat.Prime,
        (divisorEqualityCount d b m (p ^ (k+1)) h u : ℝ) / u) ≤
      M * ∑ p ∈ (range (y+1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ (k+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpPrime := (mem_filter.mp hp).2
    have hh := hclasses (p ^ (k+1)) (pow_pos hpPrime.pos _)
      (hfixed p hp).1 (hfixed p hp).2 h
    simpa only [M, Nat.cast_pow, div_eq_mul_inv, one_mul] using hh
  have hsecond :
      (∑ p ∈ (smallPrimes u).filter (fun p => y < p),
        (divisorEqualityCount d b m (p ^ 2) h u : ℝ) / u) ≤
      M * ∑ p ∈ (smallPrimes u).filter (fun p => y < p), (1 : ℝ) / (p : ℝ)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpSmall := (mem_filter.mp hp).1
    have hpPrime := (mem_filter.mp hpSmall).2
    have hh := hclasses (p ^ 2) (pow_pos hpPrime.pos _)
      (hsquares p hpSmall).1 (hsquares p hpSmall).2 h
    simpa only [M, Nat.cast_pow, div_eq_mul_inv, one_mul] using hh
  have htail := mul_le_mul_of_nonneg_left (smallPrimeSquareTailLe u y) hM
  have hlarge' : ((squareException u 1 0 h).card : ℝ) / u ≤
      2 / LambertDigits.Correlation.Interface.lam u ^ 5 := by
    have hOne : (1 : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 := one_le_pow₀ hlam
    simpa only [Nat.cast_one, one_div, mul_comm, div_eq_mul_inv, one_mul, mul_one] using
      hlarge 1 0 (by decide) (one_dvd _) (by simpa only [Nat.cast_one] using hOne)
  calc
    _ ≤ _ := mismatchMassFiniteCover d b m y k h hu
    _ ≤ (M * ∑ p ∈ (range (y+1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)^(k+1)) +
        (M * ∑' p : ℕ, if p.Prime ∧ y < p then (1 : ℝ)/(p : ℝ)^2 else 0) +
        2 / LambertDigits.Correlation.Interface.lam u ^ 5 :=
      add_le_add (add_le_add hfirst (hsecond.trans htail)) hlarge'
    _ = _ := by rw [markCutoffError, mul_add]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.mismatchMassBudget
