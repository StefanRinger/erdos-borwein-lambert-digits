import LambertDigits.NumberFields.Binary.Law.CaseIISignedPairs
import LambertDigits.NumberFields.Binary.Law.CaseIIArcKernels
import LambertDigits.NumberFields.Binary.Law.ComplexPeriodic
import LambertDigits.NumberFields.Binary.Law.Doubled.RationalOriginalKernel

/-! # The literal signed low arc as the actual rational source kernel

Both sides use the original unit class and the original exponent. The
conversion is a finite identity, including zero source normalizations.
-/
noncomputable section
open Finset LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law

/-- The original residue-class indicator as a bounded complex mark test. -/
def caseIIOriginalMark (c R γ : ℕ) (u : ℤ) : ℂ :=
  if u ≠ 0 ∧ u % ((c ^ 1) ^ R : ℕ) = γ then 1 else 0

theorem caseIIOriginalMark_norm (c R γ : ℕ) (u : ℤ) :
    ‖caseIIOriginalMark c R γ u‖ ≤ 1 := by
  unfold caseIIOriginalMark
  split_ifs <;> norm_num

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem caseIIOriginalMark_eq_indicator (R γ n : ℕ) :
    caseIIOriginalMark c R γ (d.unitMark n) =
      if originalClass d 1 R γ n then 1 else 0 := by
  unfold caseIIOriginalMark originalClass
  split_ifs <;> norm_num

/-- Case II: the exact signed low sum is the
original rational source kernel applied to the two actual signed marks.
-/
theorem caseIISignedLow_eq_rationalKernelSum (ht : t = 1) (R γ : ℕ) (X u : ℝ) :
    caseIISignedLowContribution d R γ X u =
      Doubled.originalRationalKernelSum d 1 0 X u (Icc 1 (H X))
        (complexPairTest (d.signedMarkedTest (caseIIOriginalMark c R γ))) := by
  cases ht
  have hdefect (b n : ℕ) :
      Doubled.originalRealDefect d b (((1 : ℝ) * b + (0 : ℤ)) / 1) n =
        (originalPairDefect d 1 n b : ℝ) := by
    unfold Doubled.originalRealDefect originalPairDefect
    push_cast
    ring
  unfold caseIISignedLowContribution Doubled.originalRationalKernelSum
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  unfold Doubled.originalRealKernelMean sourcesMean
  simp only [Nat.cast_one, Int.cast_zero, one_mul, add_zero, div_one] at hdefect
  simp only [Nat.cast_one, Int.cast_zero, one_mul, add_zero, div_one, hdefect,
    Doubled.doubleWidth, one_div]
  rw [div_eq_mul_inv, mul_comm _ (u : ℂ)⁻¹]
  congr 1
  rw [originalMarkedSources, sum_filter]
  apply sum_congr rfl
  intro n hn
  rw [complexPairTest, caseIISignedMarkedPair_eq,
    caseIIOriginalMark_eq_indicator, caseIIOriginalMark_eq_indicator]
  by_cases h₁ : originalClass d 1 R γ n <;>
    by_cases h₂ : originalClass d 1 R γ (n + b) <;> simp [h₁, h₂]

#print axioms caseIISignedLow_eq_rationalKernelSum
end LambertDigits.NumberFields.Binary.Law
