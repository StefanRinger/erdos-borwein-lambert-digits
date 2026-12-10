import LambertDigits.Divisors.Definitions
import LambertDigits.Normality.Divergence.Converse.DivisorApproximation

/-! # Polynomial growth and literal periodic divisor approximants

The moment is applied to the whole positive tail. No summability condition
on the individual coefficient powers is introduced.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: a single positive term is bounded
by its complete prefix moment.
-/
theorem tail_moment_le_prefix {c : ℕ → ℤ} {α : ℝ} {t : ℕ → ℝ}
    (hmean : ∀ R N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t R * (N : ℝ))
    (R : ℕ) {n : ℕ} (hn : 0 < n) :
    (positiveDivisorTail c R n) ^ α ≤ t R * (n : ℝ) := by
  apply (single_le_sum (fun k hk =>
    Real.rpow_nonneg (positiveDivisorTail_nonneg c R k) α)
    (show n ∈ Icc 1 n from mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans
  exact hmean R n

/-- `thm:pisot-large-divisors`: the moment condition supplies a
positive polynomial bound for the whole positive divisor sum.
-/
theorem moment_polynomial_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hc : HasLargeDivisorMoment c α) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → positiveDivisorTail c 0 n ≤ C * (n : ℝ) ^ e := by
  obtain ⟨t, ht, hmean⟩ := hc
  have ht0 : 0 ≤ t 0 := moment_control_nonneg hmean 0
  let C : ℝ := (t 0 + 1) ^ α⁻¹
  let e : ℕ := ⌈α⁻¹⌉₊
  have hC : 0 < C := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨C, hC, e, ?_⟩
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpoint : (positiveDivisorTail c 0 n) ^ α ≤ (t 0 + 1) * (n : ℝ) :=
    (tail_moment_le_prefix hmean 0 hn).trans
      (mul_le_mul_of_nonneg_right (by linarith : t 0 ≤ t 0 + 1) (Nat.cast_nonneg n))
  have hroot : positiveDivisorTail c 0 n ≤ ((t 0 + 1) * (n : ℝ)) ^ α⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (positiveDivisorTail_nonneg c 0 n)
      (mul_nonneg (by linarith) (Nat.cast_nonneg n)) hα).2 hpoint
  calc
    positiveDivisorTail c 0 n ≤ ((t 0 + 1) * (n : ℝ)) ^ α⁻¹ := hroot
    _ = C * (n : ℝ) ^ α⁻¹ := by
      rw [Real.mul_rpow (by linarith : 0 ≤ t 0 + 1) (Nat.cast_nonneg n)]
    _ ≤ C * (n : ℝ) ^ (e : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnR (Nat.le_ceil α⁻¹)) hC.le
    _ = C * (n : ℝ) ^ e := by rw [Real.rpow_natCast]

/-- `thm:pisot-large-divisors`: the actual signed coefficient
sequence has a positive polynomial bound.
-/
theorem coefficient_polynomial_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hc : HasLargeDivisorMoment c α) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e := by
  obtain ⟨C, hC, e, hbound⟩ := moment_polynomial_bound hα hc
  exact ⟨C, hC, e, fun n hn => (abs_coefficient_le c hn).trans (hbound n hn)⟩

/-- `thm:pisot-large-divisors`: the actual signed divisor-sum
coefficients have a positive polynomial bound.
-/
theorem divisor_polynomial_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hc : HasLargeDivisorMoment c α) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| ≤ C * (n : ℝ) ^ e := by
  obtain ⟨C, hC, e, hbound⟩ := moment_polynomial_bound hα hc
  exact ⟨C, hC, e, fun n hn => (abs_fullDivisorSum_le c n).trans (hbound n hn)⟩

/-- `thm:pisot-large-divisors`: the signed tail sum is controlled
by the whole positive tail, before taking its fractional power.
-/
theorem abs_divisor_tail_le (c : ℕ → ℤ) (R n : ℕ) :
    |(LambertDigits.Pisot.Geometry.fullDivisorSum (LambertDigits.Averages.divisorCoeffTail c R) n : ℝ)|
      ≤ positiveDivisorTail c R n := by
  unfold LambertDigits.Pisot.Geometry.fullDivisorSum
  rw [Int.cast_sum]
  calc
    _ ≤ ∑ a ∈ n.divisors,
        |(LambertDigits.Averages.divisorCoeffTail c R a : ℝ)| := abs_sum_le_sum_abs _ _
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      by_cases h : R < a <;> simp [LambertDigits.Averages.divisorCoeffTail, h]

/-- `thm:pisot-large-divisors`: above a positive cutoff the actual
periodic approximation error is the full signed divisor tail.
-/
theorem cutoff_error_eq_divisor_tail (c : ℕ → ℤ) {R n : ℕ}
    (hR : 1 ≤ R) (hn : 0 < n) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c n - LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (n : ℤ) =
      LambertDigits.Pisot.Geometry.fullDivisorSum (LambertDigits.Averages.divisorCoeffTail c R) n := by
  have h1 : LambertDigits.Averages.divisorCoeffTail c R 1 = 0 := by
    simp [LambertDigits.Averages.divisorCoeffTail, not_lt_of_ge hR]
  rw [LambertDigits.Pisot.Geometry.fullDivisorSum_sub_periodicDivisorCutoff c hR hn.ne',
    LambertDigits.Pisot.Geometry.fullDivisorSum_eq_c1_add_lambertDivisorSum _ hn.ne', h1, zero_add]

/-- `thm:pisot-large-divisors`: the literal periodic error is
bounded by the whole positive divisor tail at every positive argument.
-/
theorem abs_cutoff_error_le (c : ℕ → ℤ) {R n : ℕ}
    (hR : 1 ≤ R) (hn : 0 < n) :
    |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
      LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (n : ℤ) : ℤ) : ℝ)| ≤
        positiveDivisorTail c R n := by
  rw [cutoff_error_eq_divisor_tail c hR hn]
  exact abs_divisor_tail_le c R n

/-- `thm:pisot-large-divisors`: exact input for the existing free
fractional periodic transfer, with the original exponent unchanged.
-/
theorem periodic_divisor_input {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hc : HasLargeDivisorMoment c α) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ R N : ℕ,
        (∑ n ∈ Icc 1 N,
          |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
            LambertDigits.Pisot.Geometry.periodicDivisorCutoff c (R+1) (n : ℤ) : ℤ) : ℝ)| ^ α)
          ≤ t R * (N : ℝ) := by
  obtain ⟨t, ht, hmean⟩ := hc
  refine ⟨fun R => t (R+1), ?_, ?_⟩
  · exact ht.comp (tendsto_add_atTop_nat 1)
  · intro R N
    apply (sum_le_sum (fun n hn =>
      Real.rpow_le_rpow (abs_nonneg _)
        (abs_cutoff_error_le c (by omega : 1 ≤ R+1)
          (by have := (mem_Icc.mp hn).1; omega)) hα.le)).trans
    exact hmean (R+1) N

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.tail_moment_le_prefix
#print axioms LambertDigits.Divisors.moment_polynomial_bound
#print axioms LambertDigits.Divisors.coefficient_polynomial_bound
#print axioms LambertDigits.Divisors.divisor_polynomial_bound
#print axioms LambertDigits.Divisors.abs_divisor_tail_le
#print axioms LambertDigits.Divisors.cutoff_error_eq_divisor_tail
#print axioms LambertDigits.Divisors.abs_cutoff_error_le
#print axioms LambertDigits.Divisors.periodic_divisor_input
