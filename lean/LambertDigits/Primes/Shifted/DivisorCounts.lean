import LambertDigits.Primes.Shifted.Definitions
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Exact divisor counts and their elementary level bounds

The level estimates retain the whole divisor count. The short-divisor
part is averaged by exact divisibility counting before applying Markov's
inequality.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Primes.Shifted

/-- `lem:rate-to-moment`: the count of all divisors below
one fixed cutoff.
-/
def smallDivisorCount (Y n : ℕ) : ℕ :=
  ((Icc 1 Y).filter (fun a => a ∣ n)).card

/-- `lem:rate-to-moment`: a positive natural level set of
the entire supported divisor tail.
-/
def tailLevelCount (S : Set ℕ) (R X k : ℕ) : ℕ :=
  ((Icc 1 X).filter (fun n => k ≤ divisorTailCount S R n)).card

/-- `lem:rate-to-moment`: indicator coefficients give
exactly the whole supported divisor count.
-/
theorem positiveDivisorTail_indicator (S : Set ℕ) (R n : ℕ) :
    LambertDigits.Divisors.positiveDivisorTail (indicatorCoefficients S) R n =
      (divisorTailCount S R n : ℝ) := by
  unfold LambertDigits.Divisors.positiveDivisorTail divisorTailCount
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  by_cases hs : a ∈ S <;> by_cases hR : R < a <;>
    simp [indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients, hs, hR]

/-- `lem:rate-to-moment`: exact average of the short-divisor
count over a positive prefix.
-/
theorem sum_smallDivisorCount (X Y : ℕ) :
    (∑ n ∈ Icc 1 X, smallDivisorCount Y n) =
      ∑ a ∈ Icc 1 Y, X / a := by
  simp only [smallDivisorCount, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← card_filter]
  exact LambertDigits.Averages.card_prefix_multiples X a

/-- `lem:rate-to-moment`: the short-divisor mean is at
most the elementary harmonic upper bound.
-/
theorem sum_smallDivisorCount_le (X Y : ℕ) :
    (∑ n ∈ Icc 1 X, (smallDivisorCount Y n : ℝ)) ≤
      (X : ℝ) * (1 + Real.log (Y : ℝ)) := by
  have heq : (∑ n ∈ Icc 1 X, (smallDivisorCount Y n : ℝ)) =
      ∑ a ∈ Icc 1 Y, ((X / a : ℕ) : ℝ) := by
    exact_mod_cast sum_smallDivisorCount X Y
  rw [heq]
  calc
    _ ≤ ∑ a ∈ Icc 1 Y, (X : ℝ) * (1 / (a : ℝ)) := by
      apply sum_le_sum
      intro a ha
      simpa only [one_div, div_eq_mul_inv, one_mul] using (Nat.cast_div_le (m := X) (n := a) (α := ℝ))
    _ = (X : ℝ) * (harmonic Y : ℝ) := by
      rw [← mul_sum, harmonic_eq_sum_Icc]
      simp [Rat.cast_sum, one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Y) (Nat.cast_nonneg X)

/-- `lem:rate-to-moment`: a tail vanishes at an integer
without any supported divisor beyond the given cutoff.
-/
theorem divisorTailCount_eq_zero_iff (S : Set ℕ) (R : ℕ) {n : ℕ}
    (hn : 0 < n) :
    divisorTailCount S R n = 0 ↔ ¬ ∃ a ∈ S, R < a ∧ a ∣ n := by
  simp only [divisorTailCount, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h hex
    obtain ⟨a, ha, hR, han⟩ := hex
    exact h (Nat.mem_divisors.mpr ⟨han, hn.ne'⟩) ⟨ha, hR⟩
  · intro h a ha hS
    exact h ⟨a, hS.1, hS.2, Nat.dvd_of_mem_divisors ha⟩

/-- `lem:rate-to-moment`: every positive tail level is
contained in the corresponding large-divisor event.
-/
theorem tailLevelCount_le_multiples (S : Set ℕ) (R X : ℕ) {k : ℕ}
    (hk : 0 < k) : tailLevelCount S R X k ≤ multiplesCount S X R := by
  apply card_le_card
  intro n hn
  obtain ⟨hn, hkf⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn, ?_⟩
  by_contra hnone
  have hz := (divisorTailCount_eq_zero_iff S R (mem_Icc.mp hn).1).mpr hnone
  omega

/-- `lem:rate-to-moment`: in the absence of a large
supported divisor, the whole tail is bounded by the short-divisor count.
-/
theorem divisorTailCount_le_small (S : Set ℕ) (R Y : ℕ) {n : ℕ}
    (_hn : 0 < n) (hlarge : ¬ ∃ a ∈ S, Y < a ∧ a ∣ n) :
    divisorTailCount S R n ≤ smallDivisorCount Y n := by
  apply card_le_card
  intro a ha
  obtain ⟨han, haS, hRa⟩ := mem_filter.mp ha
  have had : a ∣ n := Nat.dvd_of_mem_divisors han
  have haY : a ≤ Y := by
    by_contra h
    exact hlarge ⟨a, haS, by omega, had⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors han, haY⟩, had⟩

/-- `lem:rate-to-moment`: the finite natural Markov bound.
-/
theorem card_level_mul_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (s.filter (fun n => k ≤ f n)).card * k ≤ ∑ n ∈ s, f n := by
  calc
    _ = ∑ n ∈ s.filter (fun n => k ≤ f n), k := by simp
    _ ≤ ∑ n ∈ s.filter (fun n => k ≤ f n), f n :=
      sum_le_sum fun n hn => (mem_filter.mp hn).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)

/-- `lem:rate-to-moment`: splitting at any auxiliary cutoff
and applying Markov to the short divisors.
-/
theorem tailLevelCount_le_split (S : Set ℕ) (R X Y : ℕ) {k : ℕ}
    (hk : 0 < k) :
    (tailLevelCount S R X k : ℝ) ≤ (multiplesCount S X Y : ℝ) +
      (X : ℝ) * (1 + Real.log (Y : ℝ)) / (k : ℝ) := by
  let l := (Icc 1 X).filter (fun n => ∃ a ∈ S, Y < a ∧ a ∣ n)
  let t := (Icc 1 X).filter (fun n => k ≤ smallDivisorCount Y n)
  have hsub : (Icc 1 X).filter (fun n => k ≤ divisorTailCount S R n) ⊆ l ∪ t := by
    intro n hn
    obtain ⟨hn, hkf⟩ := mem_filter.mp hn
    by_cases hlarge : ∃ a ∈ S, Y < a ∧ a ∣ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, hlarge⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,
        hkf.trans (divisorTailCount_le_small S R Y (mem_Icc.mp hn).1 hlarge)⟩)
  have hcard : tailLevelCount S R X k ≤ multiplesCount S X Y + t.card :=
    (card_le_card hsub).trans (card_union_le l t)
  have ht := card_level_mul_le_sum (Icc 1 X) (smallDivisorCount Y) k
  have htr : (t.card : ℝ) * (k : ℝ) ≤
      ∑ n ∈ Icc 1 X, (smallDivisorCount Y n : ℝ) := by exact_mod_cast ht
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have htbound : (t.card : ℝ) ≤ (X : ℝ) * (1 + Real.log (Y : ℝ)) / k :=
    (le_div_iff₀ hkr).mpr (htr.trans (sum_smallDivisorCount_le X Y))
  have hcardr : (tailLevelCount S R X k : ℝ) ≤ (multiplesCount S X Y : ℝ) + t.card :=
    by exact_mod_cast hcard
  linarith

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.positiveDivisorTail_indicator
#print axioms LambertDigits.Primes.Shifted.sum_smallDivisorCount
#print axioms LambertDigits.Primes.Shifted.sum_smallDivisorCount_le
#print axioms LambertDigits.Primes.Shifted.divisorTailCount_eq_zero_iff
#print axioms LambertDigits.Primes.Shifted.tailLevelCount_le_multiples
#print axioms LambertDigits.Primes.Shifted.divisorTailCount_le_small
#print axioms LambertDigits.Primes.Shifted.card_level_mul_le_sum
#print axioms LambertDigits.Primes.Shifted.tailLevelCount_le_split
