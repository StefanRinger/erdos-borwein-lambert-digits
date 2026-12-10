import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.RoughShiftEndpoints

/-! literal real-window bounds for weighted rough shifts.
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:rough, a real lower window bound including the manuscript's negative eta shift.
-/
lemma shiftedExponentialFloorBound (A Y : ℝ) (hA : 4 ≤ A)
    (hY : Real.exp (A - 1) ≤ Y) :
    Real.exp (A / 2) ≤ (⌊Y⌋₊ : ℝ) ∧ 2 ≤ Y := by
  have hfirst : 1 ≤ Real.exp (A / 2) := by
    linarith [Real.add_one_le_exp (A / 2)]
  have hsecond : 2 ≤ Real.exp (A / 2 - 1) := by
    linarith [Real.add_one_le_exp (A / 2 - 1)]
  have hdouble : 2 * Real.exp (A / 2) ≤ Real.exp (A - 1) := by
    calc
      _ ≤ Real.exp (A / 2) * Real.exp (A / 2 - 1) := by
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hsecond (Real.exp_pos (A / 2)).le
      _ = Real.exp (A - 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hfloor := Nat.lt_floor_add_one Y
  constructor <;> nlinarith

/-- Paper: as:rough, the physical window at the original real scale.
-/
lemma roughShiftPhysicalWindow (L x η Y : ℝ) (hL : 10 ≤ L)
    (hx : Real.exp (L ^ (1000 : ℝ)) ≤ x) (hη : η ≤ 1)
    (hY : x * Real.exp (-η) ≤ Y) :
    Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ (⌊Y⌋₊ : ℝ) ∧ 2 ≤ Y := by
  have hpow : L ≤ L ^ (1000 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L by linarith)
        (show (1 : ℝ) ≤ 1000 by norm_num)
  have he : Real.exp (L ^ (1000 : ℝ) - 1) ≤ Y := by
    calc
      _ ≤ Real.exp (L ^ (1000 : ℝ)) * Real.exp (-η) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ x * Real.exp (-η) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      _ ≤ Y := hY
  have hb := shiftedExponentialFloorBound (L ^ (1000 : ℝ)) Y (by linarith) he
  simpa only [div_eq_mul_inv, mul_comm, one_div, one_mul] using hb

#print axioms shiftedExponentialFloorBound
#print axioms roughShiftPhysicalWindow
end LambertDigits.Foundations.Analytic
