import LambertDigits.Pisot.Transfer.QuadraticLambert
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-! # The literal Fibonacci specialization of the quadratic recurrence -/

noncomputable section
open scoped goldenRatio

namespace LambertDigits.NumberFields.Quadratic

def fibonacciReciprocalSeries : ℝ :=
  ∑' n : ℕ+, (1 : ℝ) / (Nat.fib (n : ℕ) : ℝ)

theorem quadraticBeta_one_neg_one : LambertDigits.Pisot.Transfer.quadraticBeta 1 (-1) = φ := by
  norm_num [LambertDigits.Pisot.Transfer.quadraticBeta, LambertDigits.Pisot.Transfer.quadraticDiscriminant, Real.goldenRatio]

theorem quadraticU_one_neg_one (n : ℕ) :
    LambertDigits.Pisot.Transfer.quadraticU 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LambertDigits.Pisot.Transfer.quadraticU]
  | one => simp [LambertDigits.Pisot.Transfer.quadraticU]
  | more n ih0 ih1 =>
    rw [LambertDigits.Pisot.Transfer.quadraticU, ih0, ih1, Nat.fib_add_two]
    push_cast
    ring

theorem quadraticUSeries_one_neg_one :
    LambertDigits.Pisot.Transfer.quadraticUSeries 1 (-1) = fibonacciReciprocalSeries := by
  unfold LambertDigits.Pisot.Transfer.quadraticUSeries fibonacciReciprocalSeries
  apply tsum_congr
  intro n
  rw [quadraticU_one_neg_one]
  simp

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one
#print axioms LambertDigits.NumberFields.Quadratic.quadraticU_one_neg_one
#print axioms LambertDigits.NumberFields.Quadratic.quadraticUSeries_one_neg_one
