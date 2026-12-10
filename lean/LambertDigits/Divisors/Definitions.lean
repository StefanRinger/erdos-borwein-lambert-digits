import LambertDigits.Foundations.Canonical.Pisot_Geometry.ArithmeticAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Moments of the whole positive divisor tail

The definitions retain the first positive coefficient. The value at zero
is unused. The control sequence expresses uniform decay over all prefixes,
with the fractional power outside the entire positive divisor sum.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-large-moment`: the whole positive divisor tail.
-/
def positiveDivisorTail (c : ℕ → ℤ) (R n : ℕ) : ℝ :=
  ∑ a ∈ n.divisors, if R < a then |(c a : ℝ)| else 0

/-- `thm:pisot-large-divisors`: a vanishing uniform fractional
moment bound for the whole positive divisor tails, on natural prefixes.
-/
def HasLargeDivisorMoment (c : ℕ → ℤ) (α : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∀ R N : ℕ, (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α)
      ≤ t R * (N : ℝ)

/-- `eq:pisot-large-moment`: the equivalent real-prefix formulation
of a vanishing uniform upper control.
-/
def HasLargeDivisorMomentReal (c : ℕ → ℤ) (α : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∀ R : ℕ, ∀ X : ℝ, 1 ≤ X →
      (∑ n ∈ Icc 1 ⌊X⌋₊, (positiveDivisorTail c R n) ^ α) ≤ t R * X

/-- `eq:pisot-large-moment`: positivity of every tail.
-/
theorem positiveDivisorTail_nonneg (c : ℕ → ℤ) (R n : ℕ) :
    0 ≤ positiveDivisorTail c R n := by
  apply sum_nonneg
  intro a ha
  split_ifs <;> positivity

/-- `eq:pisot-large-moment`: the zero argument contributes nothing.
-/
theorem positiveDivisorTail_zero_arg (c : ℕ → ℤ) (R : ℕ) :
    positiveDivisorTail c R 0 = 0 := by
  simp [positiveDivisorTail]

/-- `thm:pisot-large-divisors`: cutoff zero retains all positive divisors.
-/
theorem positiveDivisorTail_zero_cutoff (c : ℕ → ℤ) (n : ℕ) :
    positiveDivisorTail c 0 n = ∑ a ∈ n.divisors, |(c a : ℝ)| := by
  apply sum_congr rfl
  intro a ha
  exact if_pos (Nat.pos_of_mem_divisors ha)

/-- `thm:pisot-large-divisors`: absolute signed divisor sums are
bounded by the whole positive divisor sum.
-/
theorem abs_fullDivisorSum_le (c : ℕ → ℤ) (n : ℕ) :
    |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| ≤ positiveDivisorTail c 0 n := by
  rw [positiveDivisorTail_zero_cutoff]
  unfold LambertDigits.Pisot.Geometry.fullDivisorSum
  rw [Int.cast_sum]
  exact abs_sum_le_sum_abs _ _

/-- `thm:pisot-large-divisors`: the coefficient at n is one of
the nonnegative terms of its positive divisor sum.
-/
theorem abs_coefficient_le (c : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    |(c n : ℝ)| ≤ positiveDivisorTail c 0 n := by
  rw [positiveDivisorTail_zero_cutoff]
  apply single_le_sum (fun a ha => abs_nonneg (c a : ℝ))
  exact Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩

/-- `eq:pisot-large-moment`: increasing the cutoff decreases
the whole positive divisor tail.
-/
theorem positiveDivisorTail_antitone (c : ℕ → ℤ) {R S : ℕ}
    (hRS : R ≤ S) (n : ℕ) :
    positiveDivisorTail c S n ≤ positiveDivisorTail c R n := by
  apply sum_le_sum
  intro a ha
  by_cases hS : S < a
  · rw [if_pos hS, if_pos (lt_of_le_of_lt hRS hS)]
  · rw [if_neg hS]
    split_ifs <;> positivity

/-- `eq:pisot-large-moment`: every supplied control value is
nonnegative, including when the coefficient sequence is zero.
-/
theorem moment_control_nonneg {c : ℕ → ℤ} {α : ℝ} {t : ℕ → ℝ}
    (hmean : ∀ R N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t R * (N : ℝ))
    (R : ℕ) : 0 ≤ t R := by
  have hnonneg : 0 ≤ ∑ n ∈ Icc 1 1, (positiveDivisorTail c R n) ^ α :=
    sum_nonneg (fun n hn => Real.rpow_nonneg (positiveDivisorTail_nonneg c R n) α)
  simpa only [Nat.cast_one, mul_one] using hnonneg.trans (hmean R 1)

/-- `eq:pisot-large-moment`: natural and real prefix controls
are equivalent, with no change in the exponent.
-/
theorem hasLargeDivisorMoment_real_iff (c : ℕ → ℤ) (α : ℝ) :
    HasLargeDivisorMomentReal c α ↔ HasLargeDivisorMoment c α := by
  constructor
  · rintro ⟨t, ht, hmean⟩
    refine ⟨t, ht, ?_⟩
    intro R N
    by_cases hN : N = 0
    · subst N
      simp
    · simpa only [Nat.floor_natCast] using hmean R (N : ℝ)
        (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN))
  · rintro ⟨t, ht, hmean⟩
    refine ⟨t, ht, ?_⟩
    intro R X hX
    exact (hmean R ⌊X⌋₊).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith))
        (moment_control_nonneg hmean R))

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.positiveDivisorTail_nonneg
#print axioms LambertDigits.Divisors.positiveDivisorTail_zero_arg
#print axioms LambertDigits.Divisors.positiveDivisorTail_zero_cutoff
#print axioms LambertDigits.Divisors.abs_fullDivisorSum_le
#print axioms LambertDigits.Divisors.abs_coefficient_le
#print axioms LambertDigits.Divisors.positiveDivisorTail_antitone
#print axioms LambertDigits.Divisors.moment_control_nonneg
#print axioms LambertDigits.Divisors.hasLargeDivisorMoment_real_iff
