import LambertDigits.Pisot.Transfer.LambertIdentity
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

noncomputable section
open Finset
open scoped Classical BigOperators ArithmeticFunction.zeta
namespace LambertDigits.Foundations.Analytic

/-- Paper: rem:erdos257 (Remark 9.10), the exact signed Möbius divisor
sum supplying the nonthin rational Lambert example.
-/
theorem mobiusFullDivisorSum (n : ℕ) :
    LambertDigits.Pisot.Geometry.fullDivisorSum ArithmeticFunction.moebius n =
      if n = 1 then 1 else 0 := by
  unfold LambertDigits.Pisot.Geometry.fullDivisorSum
  rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius]
  rfl

/-- Paper: rem:erdos257 (Remark 9.10), the Möbius Lambert identity in
all real bases greater than one, with absolute convergence supplied by
the unchanged bounded-coefficient double-series theorem.
-/
theorem mobiusLambertIdentity {β : ℝ} (hβ : 1 < β) :
    (∑' j : ℕ+, (ArithmeticFunction.moebius (j : ℕ) : ℝ) /
      (β ^ (j : ℕ) - 1)) = β⁻¹ := by
  have hbound : ∀ n : ℕ, 1 ≤ n → |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    intro n _
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [← LambertDigits.Pisot.Transfer.betaSeries_fullDivisorSum_eq_lambert_of_bounded hβ hbound]
  unfold LambertDigits.Pisot.Geometry.betaSeries
  simp_rw [mobiusFullDivisorSum]
  rw [tsum_eq_single (1 : ℕ+)]
  · simp
  · intro j hj
    have hjn : (j : ℕ) ≠ 1 := by
      intro h
      apply hj
      exact Subtype.ext h
    simp [hjn]

/-- Paper: rem:erdos257 (Remark 9.10), the exact displayed signed series
for every positive integer a, retaining the positive index j=1.
-/
theorem mobiusBinaryMultipleIdentity {a : ℕ} (ha : 1 ≤ a) :
    (∑' j : ℕ+, (ArithmeticFunction.moebius (j : ℕ) : ℝ) /
      ((2 : ℝ) ^ (a * (j : ℕ)) - 1)) = (2 : ℝ) ^ (-(a : ℤ)) := by
  have hβ : (1 : ℝ) < 2 ^ a := one_lt_pow₀ (by norm_num) (by omega)
  simpa only [pow_mul, zpow_neg, zpow_natCast] using mobiusLambertIdentity hβ

/-- Paper: rem:erdos257 (Remark 9.10), Euler's exact divisor sum.
-/
theorem totientFullDivisorSum (n : ℕ) :
    LambertDigits.Pisot.Geometry.fullDivisorSum (fun a => (Nat.totient a : ℤ)) n = (n : ℤ) := by
  simp only [LambertDigits.Pisot.Geometry.fullDivisorSum, ← Nat.cast_sum, Nat.sum_totient]

/-- Paper: rem:erdos257 (Remark 9.10), the two displayed totient and
linear-coefficient series both equal two, without any thinness premise.
-/
theorem totientBinaryLambertIdentity :
    ((∑' a : ℕ+, (Nat.totient (a : ℕ) : ℝ) /
      ((2 : ℝ) ^ (a : ℕ) - 1)) =
       ∑' n : ℕ+, (n : ℝ) / (2 : ℝ) ^ (n : ℕ)) ∧
    ((∑' n : ℕ+, (n : ℝ) / (2 : ℝ) ^ (n : ℕ)) = 2) := by
  constructor
  · have hbound : ∀ n : ℕ, 1 ≤ n → |((Nat.totient n : ℤ) : ℝ)| ≤ 1 * (n : ℝ) := by
      intro n _
      rw [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ Nat.totient n from Nat.cast_nonneg _), one_mul]
      exact_mod_cast Nat.totient_le n
    have h := LambertDigits.Pisot.Transfer.betaSeries_fullDivisorSum_eq_lambert
      (by norm_num : (1 : ℝ) < 2) hbound
    simpa only [LambertDigits.Pisot.Geometry.betaSeries, totientFullDivisorSum, Int.cast_natCast] using h.symm
  · calc
      _ = ∑' n : ℕ, (n : ℝ) / (2 : ℝ) ^ n :=
        tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) (by simp)
      _ = ∑' n : ℕ, (n : ℝ) * ((1 / 2 : ℝ) ^ n) := by
        simp only [div_eq_mul_inv, one_div, inv_pow, one_mul]
      _ = 2 := by
        have h := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tsum_eq
        norm_num at h ⊢
        exact h

end LambertDigits.Foundations.Analytic
