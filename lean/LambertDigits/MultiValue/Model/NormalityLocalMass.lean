import Mathlib.Order.Interval.Finset.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Integer counts in the half-open local windows

The half-open convention is essential.
The statements below hold for every translate, including a nonintegral translate.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.MultiValue.Model

/-- The integer points of `[x,x+length)`. -/
def halfOpenIntegerWindow (x length : ℝ) : Finset ℤ :=
  Ico ⌈x⌉ ⌈x + length⌉

/-- Exact membership in the half-open window. -/
@[simp] theorem mem_halfOpenIntegerWindow (x length : ℝ) (z : ℤ) :
    z ∈ halfOpenIntegerWindow x length ↔ x ≤ (z : ℝ) ∧ (z : ℝ) < x + length := by
  simp only [halfOpenIntegerWindow, mem_Ico, Int.ceil_le, Int.lt_ceil]

/-- Every translate of a nonnegative-length half-open interval contains at least
`floor length` integers.
-/
theorem halfOpenIntegerWindow_card_ge_floor (x length : ℝ) (hlength : 0 ≤ length) :
    (⌊length⌋ : ℝ) ≤ ((halfOpenIntegerWindow x length).card : ℝ) := by
  have hceil : ⌈x⌉ ≤ ⌈x + length⌉ := Int.ceil_mono (by linarith)
  have hcount : ((halfOpenIntegerWindow x length).card : ℤ) = ⌈x + length⌉ - ⌈x⌉ :=
    Int.card_Ico_of_le _ _ hceil
  have hlower : ⌈x⌉ + ⌊length⌋ ≤ ⌈x + length⌉ := by
    rw [← Int.ceil_add_intCast]
    exact Int.ceil_mono (by linarith [Int.floor_le length])
  have hcount_lower : ⌊length⌋ ≤ ((halfOpenIntegerWindow x length).card : ℤ) := by
    omega
  exact_mod_cast hcount_lower

/-- The lattice-point estimate.
The length-one case is included because the interval is half open.
-/
theorem halfOpenIntegerWindow_card_ge_half (x length : ℝ) (hlength : 1 ≤ length) :
    length / 2 ≤ ((halfOpenIntegerWindow x length).card : ℝ) := by
  exact (Int.div_two_lt_floor hlength).le.trans
    (halfOpenIntegerWindow_card_ge_floor x length (by linarith))

/-- Summing a uniform local lower bound over a half-open window gives
its length times half that bound.
-/
theorem halfOpenIntegerWindow_mass_lower (x length lower : ℝ) (weight : ℤ → ℝ)
    (hlength : 1 ≤ length) (hlower : 0 ≤ lower)
    (hweight : ∀ z ∈ halfOpenIntegerWindow x length, lower ≤ weight z) :
    (length / 2) * lower ≤ ∑ z ∈ halfOpenIntegerWindow x length, weight z := by
  have hsum := Finset.sum_le_sum hweight
  calc
    (length / 2) * lower ≤ ((halfOpenIntegerWindow x length).card : ℝ) * lower :=
      mul_le_mul_of_nonneg_right (halfOpenIntegerWindow_card_ge_half x length hlength) hlower
    _ = ∑ z ∈ halfOpenIntegerWindow x length, lower := by simp
    _ ≤ ∑ z ∈ halfOpenIntegerWindow x length, weight z := hsum

#print axioms halfOpenIntegerWindow_card_ge_floor
#print axioms halfOpenIntegerWindow_card_ge_half
#print axioms halfOpenIntegerWindow_mass_lower

end LambertDigits.MultiValue.Model
