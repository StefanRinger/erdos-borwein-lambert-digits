import LambertDigits.Divisors.Moments

/-! # Exact fractional coefficient bounds

The exponent is kept exact for the sparse-support argument in
`thm:pisot-large-divisors`; no integer rounding of a growth exponent
is used in these estimates.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: the coefficient moment grows
at most linearly, with its exact original exponent.
-/
theorem coefficient_rpow_le_mul {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hc : HasLargeDivisorMoment c α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → |(c n : ℝ)| ^ α ≤ C * (n : ℝ) := by
  obtain ⟨t, ht, hmean⟩ := hc
  have ht0 : 0 ≤ t 0 := moment_control_nonneg hmean 0
  refine ⟨t 0 + 1, by linarith, ?_⟩
  intro n hn
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_coefficient_le c hn) hα).trans
    ((tail_moment_le_prefix hmean 0 hn).trans
      (mul_le_mul_of_nonneg_right (by linarith : t 0 ≤ t 0 + 1) (Nat.cast_nonneg n)))

/-- `thm:pisot-large-divisors`: taking a further positive
fractional power preserves the exact coefficient exponent.
-/
theorem coefficient_scaled_rpow_bound {c : ℕ → ℤ} {α θ : ℝ}
    (hα : 0 ≤ α) (hθ : 0 < θ) (hc : HasLargeDivisorMoment c α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → |(c n : ℝ)| ^ (α * θ) ≤ C * (n : ℝ) ^ θ := by
  obtain ⟨K, hK, hbound⟩ := coefficient_rpow_le_mul hα hc
  refine ⟨K ^ θ, Real.rpow_pos_of_pos hK θ, ?_⟩
  intro n hn
  calc
    |(c n : ℝ)| ^ (α * θ) = (|(c n : ℝ)| ^ α) ^ θ :=
      Real.rpow_mul (abs_nonneg _) α θ
    _ ≤ (K * (n : ℝ)) ^ θ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) α) (hbound n hn) hθ.le
    _ = _ := Real.mul_rpow hK.le (Nat.cast_nonneg n)

/-- `thm:pisot-large-divisors`: the exact quarter-moment bound
used to sum the weighted tail on the sparse support.
-/
theorem coefficient_quarter_moment_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hc : HasLargeDivisorMoment c α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |(c n : ℝ)| ^ (α / 4) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  simpa only [div_eq_mul_inv, one_mul] using
    coefficient_scaled_rpow_bound hα (show (0 : ℝ) < 1 / 4 by norm_num) hc

/-- `thm:pisot-large-divisors`: a positive divisor tail is
the real cast of a natural number.
-/
theorem positiveDivisorTail_natCast (c : ℕ → ℤ) (R n : ℕ) :
    positiveDivisorTail c R n =
      ((∑ a ∈ n.divisors, if R < a then (c a).natAbs else 0 : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  split_ifs <;> simp [Nat.cast_natAbs, Int.cast_abs]

/-- `thm:pisot-large-divisors`: a smaller positive exponent
is dominated pointwise because the whole tail is an integer.
-/
theorem positiveDivisorTail_rpow_mono_exponent (c : ℕ → ℤ)
    {η α : ℝ} (hη : 0 < η) (hηα : η ≤ α) (R n : ℕ) :
    (positiveDivisorTail c R n) ^ η ≤ (positiveDivisorTail c R n) ^ α := by
  rw [positiveDivisorTail_natCast]
  let k : ℕ := ∑ a ∈ n.divisors, if R < a then (c a).natAbs else 0
  change (k : ℝ) ^ η ≤ (k : ℝ) ^ α
  by_cases hk : k = 0
  · simp [hk, Real.zero_rpow hη.ne', Real.zero_rpow (lt_of_lt_of_le hη hηα).ne']
  · exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)) hηα

/-- `thm:pisot-large-divisors`: decreasing the exponent to any
positive value preserves the whole-tail moment condition.
-/
theorem HasLargeDivisorMoment.of_exponent_le {c : ℕ → ℤ} {η α : ℝ}
    (hc : HasLargeDivisorMoment c α) (hη : 0 < η) (hηα : η ≤ α) :
    HasLargeDivisorMoment c η := by
  obtain ⟨t, ht, hmean⟩ := hc
  refine ⟨t, ht, ?_⟩
  intro R N
  exact (sum_le_sum fun n hn =>
    positiveDivisorTail_rpow_mono_exponent c hη hηα R n).trans (hmean R N)

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.coefficient_rpow_le_mul
#print axioms LambertDigits.Divisors.coefficient_scaled_rpow_bound
#print axioms LambertDigits.Divisors.coefficient_quarter_moment_bound
#print axioms LambertDigits.Divisors.positiveDivisorTail_natCast
#print axioms LambertDigits.Divisors.positiveDivisorTail_rpow_mono_exponent
#print axioms LambertDigits.Divisors.HasLargeDivisorMoment.of_exponent_le
