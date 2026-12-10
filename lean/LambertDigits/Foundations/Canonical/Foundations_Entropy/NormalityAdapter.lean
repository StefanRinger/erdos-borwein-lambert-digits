import LambertDigits.Foundations.Canonical.Foundations_Entropy.NormalityDefinitions
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationAssembly

/-! # Adapter from the existing normality theorem to the required interface

The preparation proves ordinary normality of the actual real ω series.
Its cylinder predicate is identified here with the unchanged
`LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal`. The second adapter only removes the
summation convention shifted by one; ω(0)=0.

This supplies the normality example independently of the entropy framework.
-/

open Filter
open scoped Topology

namespace LambertDigits.Foundations.Entropy

/-- The original positively indexed series is the required sum over all ℕ. -/
theorem littleOmegaSeries_eq_tsum {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Averages.littleOmegaSeries B =
      ∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (B : ℝ) ^ n := by
  have hshift : Summable (fun n : ℕ =>
      (ArithmeticFunction.cardDistinctFactors (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)) := by
    simpa only [LambertDigits.Averages.littleOmega, Int.cast_natCast] using
      (LambertDigits.Averages.summable_littleOmegaSeries hB)
  have hsum : Summable (fun n : ℕ =>
      (ArithmeticFunction.cardDistinctFactors n : ℝ) / (B : ℝ) ^ n) :=
    (summable_nat_add_iff 1).mp hshift
  rw [hsum.tsum_eq_zero_add]
  simp only [LambertDigits.Averages.littleOmegaSeries, LambertDigits.Averages.additiveSeries,
    LambertDigits.Averages.littleOmega, Int.cast_natCast]
  simp

/-- Existing complete proof for the actual ω series, in every base. -/
theorem normality_omega_all_bases {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (B : ℝ) ^ n) := by
  rw [← littleOmegaSeries_eq_tsum hB]
  exact (is_normal_iff_preparation (by omega : 0 < B) _).mpr
    (LambertDigits.Averages.isNormal_littleOmegaSeries hB)

/-- The concrete special case required, through the existing proof.
-/
theorem example_omega_normal_preparation :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2
      (∑' n : ℕ, (ArithmeticFunction.cardDistinctFactors n : ℝ) / (2 : ℝ) ^ n) :=
  normality_omega_all_bases (by decide : 2 ≤ 2)

#print axioms littleOmegaSeries_eq_tsum
#print axioms normality_omega_all_bases
#print axioms example_omega_normal_preparation

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.littleOmegaSeries_eq_tsum
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.normality_omega_all_bases
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.example_omega_normal_preparation
