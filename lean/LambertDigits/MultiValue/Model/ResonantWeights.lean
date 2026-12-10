import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Buffer
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Weighted exponent buffers for several resonant values

The common-power case replaces one multiple of an
active-prime count by a finite weighted sum. These elementary adapters
separate that change from the arithmetic distribution of the counts.
-/

namespace LambertDigits.MultiValue.Model

open Finset
open scoped BigOperators

/-- the exponent contributed by finitely many classes.
-/
def weightedCount {ι : Type*} (s : Finset ι) (weight count : ι → ℕ) : ℕ :=
  ∑ b ∈ s, weight b * count b

/-- splitting each class count splits the total exponent.
-/
theorem weightedCount_add {ι : Type*} (s : Finset ι) (weight K F : ι → ℕ) :
    weightedCount s weight (fun b => K b + F b) =
      weightedCount s weight K + weightedCount s weight F := by
  simp only [weightedCount, Nat.mul_add, Finset.sum_add_distrib]

/-- one common weight gives the original scalar count.
-/
theorem weightedCount_const {ι : Type*} (s : Finset ι) (r : ℕ) (count : ι → ℕ) :
    weightedCount s (fun _ => r) count = r * ∑ b ∈ s, count b := by
  exact (Finset.mul_sum s count r).symm

/-- the weighted upper-prime exponent is bounded by the
largest class exponent times the unweighted total number of primes.
-/
theorem weightedCount_le_max_mul {ι : Type*} (s : Finset ι)
    (weight count : ι → ℕ) (maxWeight : ℕ)
    (hweight : ∀ b ∈ s, weight b ≤ maxWeight) :
    weightedCount s weight count ≤ maxWeight * ∑ b ∈ s, count b := by
  calc
    _ ≤ ∑ b ∈ s, maxWeight * count b :=
      Finset.sum_le_sum (fun b hb => Nat.mul_le_mul_right (count b) (hweight b hb))
    _ = _ := (Finset.mul_sum s count maxWeight).symm

/-- the retained unweighted count supplies the required
weighted buffer, with the largest class exponent.
-/
theorem weightedCount_le_buffer {ι : Type*} (s : Finset ι)
    (weight count : ι → ℕ) (maxWeight Δ : ℕ)
    (hweight : ∀ b ∈ s, weight b ≤ maxWeight)
    (hcount : (∑ b ∈ s, count b) ≤ Δ) :
    weightedCount s weight count ≤ maxWeight * Δ :=
  (weightedCount_le_max_mul s weight count maxWeight hweight).trans
    (Nat.mul_le_mul_left maxWeight hcount)

/-- a product of common powers has exactly the weighted
sum of class counts as its exponent.
-/
theorem prod_common_powers {ι M : Type*} [CommMonoid M]
    (s : Finset ι) (c : M) (weight count : ι → ℕ) :
    (∏ b ∈ s, (c ^ weight b) ^ count b) = c ^ weightedCount s weight count := by
  simp only [weightedCount, ← pow_mul, Finset.prod_pow_eq_pow_sum]

/-- the unbuffered height condition for weighted counts.
-/
def weightedTrueHit {ι : Type*} (s : Finset ι) (weight K F : ι → ℕ)
    (J E width h : ℕ) : Prop :=
  LambertDigits.Digits.Foundation.Resonant.trueHit J E 1
    (weightedCount s weight K) (weightedCount s weight F) width h

/-- the buffered core height condition. The buffer is
`maxWeight * Δ`, whereas the core count retains its exact weights.
-/
def weightedBufferedHit {ι : Type*} (s : Finset ι) (weight K : ι → ℕ)
    (J E width h maxWeight Δ : ℕ) : Prop :=
  LambertDigits.Digits.Foundation.Resonant.bufferedHit J E 1
    (weightedCount s weight K) width h (maxWeight * Δ)

/-- a retained true hit implies the weighted buffered
hit.
-/
theorem weightedBufferedHit_of_trueHit {ι : Type*} (s : Finset ι)
    (weight K F : ι → ℕ) (J E width h maxWeight Δ : ℕ)
    (hweight : ∀ b ∈ s, weight b ≤ maxWeight)
    (hhit : weightedTrueHit s weight K F J E width h)
    (hcount : (∑ b ∈ s, F b) ≤ Δ) :
    weightedBufferedHit s weight K J E width h maxWeight Δ :=
  LambertDigits.Digits.Foundation.Resonant.bufferedHit_of_trueHit hhit
    (weightedCount_le_buffer s weight F maxWeight Δ hweight hcount)

/-- a true hit outside the retained core event forces
one of the two original exceptional events.
-/
theorem weighted_buffer_implication {ι : Type*} (s : Finset ι)
    (weight K F : ι → ℕ) (J E width h maxWeight Δ d D : ℕ)
    (hweight : ∀ b ∈ s, weight b ≤ maxWeight)
    (hhit : weightedTrueHit s weight K F J E width h)
    (hnot : ¬(weightedBufferedHit s weight K J E width h maxWeight Δ ∧ d ≤ D)) :
    Δ < (∑ b ∈ s, F b) ∨ D < d := by
  by_cases hcount : (∑ b ∈ s, F b) ≤ Δ
  · right
    exact Nat.lt_of_not_ge (fun hd => hnot
      ⟨weightedBufferedHit_of_trueHit s weight K F J E width h maxWeight Δ
        hweight hhit hcount, hd⟩)
  · left
    exact Nat.lt_of_not_ge hcount

/-- the sharp deterministic small-tail majorant
survives the replacement by weighted class counts without a new constant.
-/
theorem weighted_small_tail_majorant {ι : Type*} (s : Finset ι)
    (weight K F : ι → ℕ) {c u : ℝ} {J E width h maxWeight Δ : ℕ}
    (hc : 1 ≤ c) (hu : u ≤ c ^ h)
    (hweight : ∀ b ∈ s, weight b ≤ maxWeight)
    (hsmall : E + weightedCount s weight K + weightedCount s weight F +
      width + h < J)
    (hcount : (∑ b ∈ s, F b) ≤ Δ) :
    c ^ width *
      (u * c ^ (E + weightedCount s weight K + weightedCount s weight F) / c ^ J) ≤
        1 / c ^ (J - (E + weightedCount s weight K + h + width + maxWeight * Δ)) := by
  simpa only [one_mul] using
    (LambertDigits.Digits.Foundation.Resonant.small_tail_majorant
      (r := 1) (K := weightedCount s weight K) (F := weightedCount s weight F)
      (Δ := maxWeight * Δ) hc hu
      (by simpa only [one_mul] using hsmall)
      (weightedCount_le_buffer s weight F maxWeight Δ hweight hcount))

end LambertDigits.MultiValue.Model
