import LambertDigits.Pairs.FixedGap.MismatchDivisors
import LambertDigits.Pairs.FixedGap.SquareExceptions

/-! # The literal mark-mismatch union with the exponent equality retained -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:sg-mark-split (Equation C.16), an exact finite
cover at fixed y,k: small powers, growing-window squares and the genuine large-square exception. -/
theorem mismatchCountFiniteCover {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ) (y k h : ℕ) (u : ℝ) :
    ((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter (fun n =>
      markMismatch y k (n+h) ∧ exponentDifference d b n = m)).card ≤
      (∑ p ∈ (range (y+1)).filter Nat.Prime,
        divisorEqualityCount d b m (p ^ (k+1)) h u) +
      (∑ p ∈ (smallPrimes u).filter (fun p => y < p),
        divisorEqualityCount d b m (p ^ 2) h u) +
      (squareException u 1 0 h).card := by
  let N := Ioc ⌊u⌋₊ ⌊2*u⌋₊
  let F (D : ℕ) := N.filter (fun n => D ∣ n+h ∧ exponentDifference d b n = m)
  let Y := (range (y+1)).filter Nat.Prime
  let P := (smallPrimes u).filter (fun p => y < p)
  let A := Y.biUnion (fun p => F (p ^ (k+1)))
  let B := P.biUnion (fun p => F (p ^ 2))
  have hs : N.filter (fun n => markMismatch y k (n+h) ∧ exponentDifference d b n = m) ⊆
      (A ∪ B) ∪ squareException u 1 0 h := by
    intro n hn
    obtain ⟨hnN, hbad, heq⟩ := mem_filter.mp hn
    rcases hbad with hsmall | hsquare
    · obtain ⟨p, hp, hpy, hdiv⟩ := hsmall
      apply mem_union_left
      apply mem_union_left
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩,
        mem_filter.mpr ⟨hnN, hdiv, heq⟩⟩
    · obtain ⟨p, hp, hyp, hdiv⟩ := hsquare
      by_cases hpP : p ≤ primeCutoff u
      · apply mem_union_left
        apply mem_union_right
        exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_range.mpr (by omega), hp⟩, hyp⟩,
          mem_filter.mpr ⟨hnN, hdiv, heq⟩⟩
      · apply mem_union_right
        have hnClass : n ∈ initialClass u 1 0 :=
          mem_filter.mpr ⟨hnN, by simp [Nat.ModEq, Nat.mod_one]⟩
        exact mem_filter.mpr ⟨hnClass, p, hp, by omega, hdiv⟩
  have hA : A.card ≤ ∑ p ∈ Y, (F (p ^ (k+1))).card := card_biUnion_le
  have hB : B.card ≤ ∑ p ∈ P, (F (p ^ 2)).card := card_biUnion_le
  calc
    _ ≤ ((A ∪ B) ∪ squareException u 1 0 h).card := card_le_card hs
    _ ≤ (A ∪ B).card + (squareException u 1 0 h).card := card_union_le _ _
    _ ≤ (A.card+B.card) + (squareException u 1 0 h).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add hA hB) _

/-- Paper: eq:sg-mark-split (Equation C.16), the exact finite
cover after normalization by the real interval scale. -/
theorem mismatchMassFiniteCover {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (b : ℕ) (m : ℤ) (y k h : ℕ)
    {u : ℝ} (hu : 0 < u) :
    markMismatchMass d b m y k h u ≤
      (∑ p ∈ (range (y+1)).filter Nat.Prime,
        (divisorEqualityCount d b m (p ^ (k+1)) h u : ℝ) / u) +
      (∑ p ∈ (smallPrimes u).filter (fun p => y < p),
        (divisorEqualityCount d b m (p ^ 2) h u : ℝ) / u) +
      ((squareException u 1 0 h).card : ℝ) / u := by
  have hc :
      (((Ioc ⌊u⌋₊ ⌊2*u⌋₊).filter (fun n =>
        markMismatch y k (n+h) ∧ exponentDifference d b n = m)).card : ℝ) ≤
        (∑ p ∈ (range (y+1)).filter Nat.Prime,
          (divisorEqualityCount d b m (p ^ (k+1)) h u : ℝ)) +
        (∑ p ∈ (smallPrimes u).filter (fun p => y < p),
          (divisorEqualityCount d b m (p ^ 2) h u : ℝ)) +
        (squareException u 1 0 h).card := by
    exact_mod_cast mismatchCountFiniteCover d b m y k h u
  simpa only [markMismatchMass, add_div, sum_div] using div_le_div_of_nonneg_right hc hu.le

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.mismatchMassFiniteCover
