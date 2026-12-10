import LambertDigits.Pairs.FixedGap.CapExceptions
import LambertDigits.Arithmetic.Model.Exceptions

/-! # Large prime squares in the actual W-progression -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the finite set of
possible large square divisors for sources at most 3u. -/
def largeSquarePrimes (u : ℝ) : Finset ℕ :=
  (⌊Real.sqrt (3 * u)⌋₊).primesLE.filter (fun p => primeCutoff u < p)

/-- Paper: lem:sg-progressions (Lemma C.2), the literal square
exception inside the progression, at a fixed shifted site. -/
def squareException (u : ℝ) (W s h : ℕ) : Finset ℕ :=
  (initialClass u W s).filter
    (fun n => ∃ p : ℕ, p.Prime ∧ primeCutoff u < p ∧ p ^ 2 ∣ n + h)

/-- Paper: lem:sg-progressions (Lemma C.2), every prime above P
is coprime to the literal model period Q. -/
theorem largePrimeCoprimePeriod (u : ℝ) {p : ℕ}
    (hp : p.Prime) (hlow : primeCutoff u < p) : p.Coprime (modelPeriod u) := by
  unfold modelPeriod
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  have hqP : q ≤ primeCutoff u := by
    have hh := (mem_filter.mp hq).1
    exact Nat.lt_succ_iff.mp (mem_range.mp hh)
  have hqPrime : q.Prime := (mem_filter.mp hq).2
  exact (Nat.coprime_of_lt_prime hqPrime.ne_zero (hqP.trans_lt hlow) hp).pow_right _

/-- Paper: lem:sg-progressions (Lemma C.2), all actual square
exceptions are covered by the finite set of possible square divisors. -/
theorem squareExceptionSubset {u : ℝ} (hu : 0 ≤ u) (W s h : ℕ)
    (hh : (h : ℝ) ≤ u) : squareException u W s h ⊆
      (largeSquarePrimes u).biUnion (fun p => divisibilityProgression u W s (p ^ 2) h) := by
  intro n hn
  obtain ⟨hnClass, p, hp, hpP, hdiv⟩ := mem_filter.mp hn
  have hnIoc := mem_Ioc.mp (mem_filter.mp hnClass).1
  have hnPos : 0 < n + h := by omega
  have hpSq : p ^ 2 ≤ n + h := Nat.le_of_dvd hnPos hdiv
  have hnR : (n : ℝ) ≤ 2 * u :=
    (by exact_mod_cast hnIoc.2 : (n : ℝ) ≤ ⌊2 * u⌋₊).trans (Nat.floor_le (by positivity))
  have hpSqR : (p : ℝ) ^ 2 ≤ 3 * u := by
    have hh' : (p : ℝ) ^ 2 ≤ (n : ℝ) + h := by exact_mod_cast hpSq
    linarith
  have hpRoot : (p : ℝ) ≤ Real.sqrt (3 * u) :=
    (Real.le_sqrt (Nat.cast_nonneg p) (by positivity)).mpr hpSqR
  have hpFloor : p ≤ ⌊Real.sqrt (3 * u)⌋₊ := Nat.le_floor hpRoot
  exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpFloor, hp⟩, hpP⟩,
    mem_filter.mpr ⟨hnClass, hdiv⟩⟩

/-- Paper: lem:sg-progressions (Lemma C.2), the actual finite
inverse-square sum has the P⁻¹ bound without a density hypothesis. -/
theorem largeSquareReciprocalSum {u : ℝ} (hP : 0 < primeCutoff u) :
    (∑ p ∈ largeSquarePrimes u, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (primeCutoff u : ℝ) := by
  apply (sum_le_sum_of_subset_of_nonneg (show largeSquarePrimes u ⊆
    Ioc (primeCutoff u) ⌊Real.sqrt (3 * u)⌋₊ from by
      intro p hp
      obtain ⟨hpRange, hpLow⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨hpLow, (Nat.mem_primesLE.mp hpRange).1⟩)
    (by intro p _ _; positivity)).trans (inverse_square_tail_le hP _)

/-- Paper: lem:sg-progressions (Lemma C.2), condition (i) has
mass at most P⁻¹ + W sqrt(3u)/u, uniformly over every divisor W of Q. -/
theorem squareExceptionMass {u : ℝ} (hu : 0 < u) (hP : 0 < primeCutoff u)
    {W : ℕ} (hW : 0 < W) (hWQ : W ∣ modelPeriod u) (s h : ℕ)
    (hh : (h : ℝ) ≤ u) :
    (W : ℝ) / u * ((squareException u W s h).card : ℝ) ≤
      1 / (primeCutoff u : ℝ) + Real.sqrt (3 * u) * ((W : ℝ) / u) := by
  have hc : ((squareException u W s h).card : ℝ) ≤
      ∑ p ∈ largeSquarePrimes u, ((divisibilityProgression u W s (p ^ 2) h).card : ℝ) := by
    exact_mod_cast (card_le_card (squareExceptionSubset hu.le W s h hh)).trans
      (card_biUnion_le : ((largeSquarePrimes u).biUnion
        (fun p => divisibilityProgression u W s (p ^ 2) h)).card ≤ _)
  have hcard : ((largeSquarePrimes u).card : ℝ) ≤ Real.sqrt (3 * u) := by
    have hs : largeSquarePrimes u ⊆ Ioc 0 ⌊Real.sqrt (3 * u)⌋₊ := by
      intro p hp
      have hprime := Nat.mem_primesLE.mp (mem_filter.mp hp).1
      exact mem_Ioc.mpr ⟨hprime.2.pos, hprime.1⟩
    have hc' : (largeSquarePrimes u).card ≤ ⌊Real.sqrt (3 * u)⌋₊ := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hs
    exact (by exact_mod_cast hc' : ((largeSquarePrimes u).card : ℝ) ≤
      (⌊Real.sqrt (3 * u)⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  calc
    _ ≤ (W : ℝ) / u *
        ∑ p ∈ largeSquarePrimes u, ((divisibilityProgression u W s (p ^ 2) h).card : ℝ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ∑ p ∈ largeSquarePrimes u, (W : ℝ) / u *
        ((divisibilityProgression u W s (p ^ 2) h).card : ℝ) := mul_sum _ _ _
    _ ≤ ∑ p ∈ largeSquarePrimes u, ((1 : ℝ) / (p : ℝ) ^ 2 + (W : ℝ) / u) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpRange, hpLow⟩ := mem_filter.mp hp
      have hprime := (Nat.mem_primesLE.mp hpRange).2
      have hcoprime : W.Coprime (p ^ 2) :=
        ((largePrimeCoprimePeriod u hprime hpLow).of_dvd_right hWQ).symm.pow_right 2
      simpa only [Nat.cast_pow] using coprimeDivisibilityProgressionMass u hu hW
        (pow_pos hprime.pos 2) hcoprime s h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (largeSquareReciprocalSum hP)
        (mul_le_mul_of_nonneg_right hcard (by positivity))

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.squareExceptionMass
