import LambertDigits.Divisors.Moments
import LambertDigits.Applications.Classical.Definitions

/-! # Closure properties and the thin special case

These implications preserve moments of the whole positive tail. A
summable coefficient moment is used only as a sufficient special case.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: domination of coefficients gives
domination of whole positive divisor tails.
-/
theorem positiveDivisorTail_le_mul {c d : ℕ → ℤ} {K : ℝ}
    (hK : 0 ≤ K) (hcd : ∀ a : ℕ, 0 < a → |(d a : ℝ)| ≤ K * |(c a : ℝ)|)
    (R n : ℕ) : positiveDivisorTail d R n ≤ K * positiveDivisorTail c R n := by
  rw [positiveDivisorTail, positiveDivisorTail, mul_sum]
  apply sum_le_sum
  intro a ha
  by_cases hRa : R < a
  · rw [if_pos hRa, if_pos hRa]
    exact hcd a (Nat.pos_of_mem_divisors ha)
  · simp only [if_neg hRa, mul_zero, le_refl]

/-- `thm:pisot-large-divisors`: fixed coefficient domination
preserves the moment condition, with the original exponent.
-/
theorem HasLargeDivisorMoment.of_abs_le_mul {c d : ℕ → ℤ} {α K : ℝ}
    (hc : HasLargeDivisorMoment c α) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hcd : ∀ a : ℕ, 0 < a → |(d a : ℝ)| ≤ K * |(c a : ℝ)|) :
    HasLargeDivisorMoment d α := by
  obtain ⟨t, ht, hmean⟩ := hc
  refine ⟨fun R => K ^ α * t R, by simpa using ht.const_mul (K ^ α), ?_⟩
  intro R N
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (K * positiveDivisorTail c R n) ^ α :=
      sum_le_sum fun n hn => Real.rpow_le_rpow (positiveDivisorTail_nonneg d R n)
        (positiveDivisorTail_le_mul hK hcd R n) hα
    _ = K ^ α * ∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α := by
      simp_rw [Real.mul_rpow hK (positiveDivisorTail_nonneg c R _)]
      rw [mul_sum]
    _ ≤ K ^ α * (t R * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hmean R N) (Real.rpow_nonneg hK α)
    _ = _ := by ring

/-- `thm:pisot-large-divisors`: multiplication by any integer
preserves the moment condition.
-/
theorem HasLargeDivisorMoment.int_mul {c : ℕ → ℤ} {α : ℝ}
    (hc : HasLargeDivisorMoment c α) (hα : 0 ≤ α) (q : ℤ) :
    HasLargeDivisorMoment (fun a => q * c a) α := by
  apply hc.of_abs_le_mul hα (abs_nonneg (q : ℝ))
  intro a ha
  simp only [Int.cast_mul, abs_mul, le_refl]

/-- `thm:pisot-large-divisors`: triangle inequality for whole tails.
-/
theorem positiveDivisorTail_add_le (c d : ℕ → ℤ) (R n : ℕ) :
    positiveDivisorTail (fun a => c a + d a) R n ≤
      positiveDivisorTail c R n + positiveDivisorTail d R n := by
  rw [positiveDivisorTail, positiveDivisorTail, positiveDivisorTail, ← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  by_cases hRa : R < a
  · simp only [if_pos hRa, Int.cast_add]
    exact abs_add_le _ _
  · simp only [if_neg hRa, add_zero, le_refl]

/-- `thm:pisot-large-divisors`: adding two coefficient sequences
preserves any common fractional whole-tail moment.
-/
theorem HasLargeDivisorMoment.add {c d : ℕ → ℤ} {α : ℝ}
    (hc : HasLargeDivisorMoment c α) (hd : HasLargeDivisorMoment d α)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    HasLargeDivisorMoment (fun a => c a + d a) α := by
  obtain ⟨t, ht, hct⟩ := hc
  obtain ⟨u, hu, hdu⟩ := hd
  refine ⟨fun R => t R + u R, by simpa using ht.add hu, ?_⟩
  intro R N
  calc
    _ ≤ ∑ n ∈ Icc 1 N,
        ((positiveDivisorTail c R n) ^ α + (positiveDivisorTail d R n) ^ α) := by
      apply sum_le_sum
      intro n hn
      exact (Real.rpow_le_rpow (positiveDivisorTail_nonneg _ R n)
        (positiveDivisorTail_add_le c d R n) hα).trans
          (Real.rpow_add_le_add_rpow (positiveDivisorTail_nonneg c R n)
            (positiveDivisorTail_nonneg d R n) hα hα1)
    _ = (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) +
        (∑ n ∈ Icc 1 N, (positiveDivisorTail d R n) ^ α) := sum_add_distrib
    _ ≤ t R * (N : ℝ) + u R * (N : ℝ) := add_le_add (hct R N) (hdu R N)
    _ = _ := by ring

/-- `thm:pisot-large-divisors`: the positive tail is an absolute
divisor sum of truncated absolute integer coefficients.
-/
theorem positiveDivisorTail_eq_abs_divisorSum (c : ℕ → ℤ) (R n : ℕ) :
    positiveDivisorTail c R n =
      |(LambertDigits.Pisot.Geometry.fullDivisorSum
        (LambertDigits.Averages.divisorCoeffTail (fun a => |c a|) R) n : ℝ)| := by
  unfold LambertDigits.Pisot.Geometry.fullDivisorSum
  rw [Int.cast_sum, abs_of_nonneg (sum_nonneg (by
    intro a ha
    dsimp [LambertDigits.Averages.divisorCoeffTail]
    split_ifs <;> positivity))]
  apply sum_congr rfl
  intro a ha
  by_cases hRa : R < a <;>
    simp [LambertDigits.Averages.divisorCoeffTail, hRa]

/-- `thm:pisot-large-divisors`: a summable coefficient moment
is a sufficient special case of the whole-tail moment condition.
-/
theorem hasLargeDivisorMoment_of_coefficient_moment {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| ^ α / (a : ℝ))) :
    HasLargeDivisorMoment c α := by
  let d : ℕ → ℤ := fun a => |c a|
  have hd : Summable (fun a : ℕ => |(d a : ℝ)| ^ α / (a : ℝ)) := by
    simpa only [d, Int.cast_abs, abs_abs] using hc
  refine ⟨LambertDigits.Normality.Divergence.Converse.coefficientTailMass d α,
    LambertDigits.Normality.Divergence.Converse.coefficientTailMass_tendsto_zero hd, ?_⟩
  intro R N
  calc
    _ = ∑ n ∈ Icc 1 N,
        |(LambertDigits.Pisot.Geometry.fullDivisorSum (LambertDigits.Averages.divisorCoeffTail d R) n : ℝ)| ^ α := by
      apply sum_congr rfl
      intro n hn
      rw [positiveDivisorTail_eq_abs_divisorSum]
    _ ≤ (N : ℝ) * (∑' a : ℕ,
        |(LambertDigits.Averages.divisorCoeffTail d R a : ℝ)| ^ α / (a : ℝ)) :=
      LambertDigits.Normality.Divergence.Converse.sum_fullDivisorSum_rpow_le hα hα1
        (LambertDigits.Normality.Divergence.Converse.summable_divisorCoeffTail_moment hα hd R) N
    _ = _ := by rw [LambertDigits.Normality.Divergence.Converse.divisorCoeffTail_moment_eq d hα R, mul_comm]

/-- `thm:pisot-large-divisors`: the thin case is exactly the
available exponent one; no boundedness of coefficients is required.
-/
theorem hasLargeDivisorMoment_of_isThin {c : ℕ → ℤ}
    (hc : LambertDigits.Applications.Classical.IsThin c) : HasLargeDivisorMoment c 1 := by
  apply hasLargeDivisorMoment_of_coefficient_moment (by norm_num) le_rfl
  simpa only [LambertDigits.Applications.Classical.IsThin, Real.rpow_one] using hc

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.positiveDivisorTail_le_mul
#print axioms LambertDigits.Divisors.HasLargeDivisorMoment.of_abs_le_mul
#print axioms LambertDigits.Divisors.HasLargeDivisorMoment.int_mul
#print axioms LambertDigits.Divisors.positiveDivisorTail_add_le
#print axioms LambertDigits.Divisors.HasLargeDivisorMoment.add
#print axioms LambertDigits.Divisors.positiveDivisorTail_eq_abs_divisorSum
#print axioms LambertDigits.Divisors.hasLargeDivisorMoment_of_coefficient_moment
#print axioms LambertDigits.Divisors.hasLargeDivisorMoment_of_isThin
