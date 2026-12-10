import LambertDigits.Applications.Classical.RemainderQuotient
import LambertDigits.Digits.Foundation.BinaryObstruction.Series

/-! # Concrete Lambert series adapters for Corollary

The series retain the term at one and use actual absolute convergence.
A bounded indicator sequence is not assumed to be thin; the complement
identity therefore holds for every set.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology BigOperators

namespace LambertDigits.Applications.Classical

/-- The positive-index Lambert series of the constant coefficient one. -/
theorem lambertSeries_one_eq_erdosBorwein (B : ℕ) :
    lambertSeries B (fun _ => 1) = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B := by
  symm
  simpa only [lambertSeries, LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein, Int.cast_one] using
    (tsum_pnat_eq_tsum_of_eq_zero
      (f := fun a : ℕ => (1 : ℝ) / ((B : ℝ) ^ a - 1)) (by simp))

/-- Absolute convergence of the complete unit Lambert series, including `a = 1`. -/
theorem summable_unit_lambertSeries {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun a : ℕ => (1 : ℝ) / ((B : ℝ) ^ a - 1)) := by
  have hinj : Function.Injective (fun n : ℕ => (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)) := by
    intro m n h
    have := congrArg (fun a : ℕ+ => (a : ℕ)) h
    change m + 1 = n + 1 at this
    omega
  have hs := (LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms hB).comp_injective hinj
  exact (summable_nat_add_iff 1).mp hs

/-- A uniformly bounded signed coefficient sequence need not itself be thin. -/
theorem summable_lambertSeries_of_uniform_bound {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {C : ℝ} (hc : ∀ a, |(c a : ℝ)| ≤ C) :
    Summable (fun a : ℕ => (c a : ℝ) / ((B : ℝ) ^ a - 1)) := by
  apply ((summable_unit_lambertSeries hB).mul_left C).of_norm_bounded
  intro a
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (lambert_denominator_nonneg hB a)]
  simpa only [mul_one_div] using
    div_le_div_of_nonneg_right (hc a) (lambert_denominator_nonneg hB a)

theorem setCoefficients_abs_le_one (A : Set ℕ) (a : ℕ) :
    |(setCoefficients A a : ℝ)| ≤ 1 := by
  simp only [setCoefficients]
  split_ifs <;> norm_num

theorem summable_set_lambertSeries {B : ℕ} (hB : 2 ≤ B) (A : Set ℕ) :
    Summable (fun a : ℕ => (setCoefficients A a : ℝ) / ((B : ℝ) ^ a - 1)) :=
  summable_lambertSeries_of_uniform_bound hB (setCoefficients_abs_le_one A)

/-- The actual full series splits over a set and its complement. -/
theorem lambertSeries_set_add_compl {B : ℕ} (hB : 2 ≤ B) (A : Set ℕ) :
    lambertSeries B (setCoefficients A) + lambertSeries B (setCoefficients Aᶜ) =
      LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B := by
  rw [← lambertSeries_one_eq_erdosBorwein, lambertSeries, lambertSeries, lambertSeries,
    ← (summable_set_lambertSeries hB A).tsum_add (summable_set_lambertSeries hB Aᶜ)]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ A <;> simp [setCoefficients, ha]

/-- The complement expression used in the last sentence of Corollary.
-/
theorem lambertSeries_compl_eq_erdosBorwein_add_neg {B : ℕ} (hB : 2 ≤ B)
    (A : Set ℕ) :
    lambertSeries B (setCoefficients Aᶜ) = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B +
      lambertSeries B (fun a => -setCoefficients A a) := by
  rw [lambertSeries_neg]
  have h := lambertSeries_set_add_compl hB A
  linarith

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.lambertSeries_one_eq_erdosBorwein
#print axioms LambertDigits.Applications.Classical.summable_lambertSeries_of_uniform_bound
#print axioms LambertDigits.Applications.Classical.lambertSeries_set_add_compl
#print axioms LambertDigits.Applications.Classical.lambertSeries_compl_eq_erdosBorwein_add_neg
