import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProductRemainder
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential bounds for elementary symmetric sums

For the bandwise CRT comparison of Lemma, the elementary symmetric remainder
has an exponentially small expectation. A generating-function bound proves the
required estimate directly, without factorial estimates or Stirling's formula.
-/

open Finset

namespace LambertDigits.Averages

variable {ι : Type*}

/-- Elementary symmetric sums of nonnegative entries are nonnegative.
-/
theorem elementarySymmetric_nonneg (s : Finset ι) (x : ι → ℝ) (m : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ elementarySymmetric s x m := by
  unfold elementarySymmetric
  exact sum_nonneg fun t ht => prod_nonneg fun i hi =>
    hx i ((mem_powersetCard.mp ht).1 hi)

/-- Scaling every entry multiplies the degree-`m` symmetric sum by the `m`th power
of the scalar, as used in the generating-function proof of Lemma.
-/
theorem elementarySymmetric_mul (s : Finset ι) (x : ι → ℝ) (c : ℝ) (m : ℕ) :
    elementarySymmetric s (fun i => c * x i) m = c ^ m * elementarySymmetric s x m := by
  unfold elementarySymmetric
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]

/-- A nonnegative coefficient is bounded by the full generating product.
-/
theorem elementarySymmetric_le_prod_one_add (s : Finset ι) (x : ι → ℝ) (m : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    elementarySymmetric s x m ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  rw [prod_one_add, elementarySymmetric]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro t ht
    exact mem_powerset.mpr (mem_powersetCard.mp ht).1
  · intro t ht _
    exact prod_nonneg fun i hi => hx i (mem_powerset.mp ht hi)

/-- The generating product is at most the exponential of its linear budget.
-/
theorem prod_one_add_le_exp_sum (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (1 + x i)) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun i hi => by linarith [hx i hi]) fun i _ => ?_
  simpa only [add_comm] using Real.add_one_le_exp (x i)

/-- Generating-function bound for one symmetric coefficient, used in Lemma.
-/
theorem elementarySymmetric_le_exp_div_pow (s : Finset ι) (x : ι → ℝ) (m : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) {t : ℝ} (ht : 0 < t) :
    elementarySymmetric s x m ≤ Real.exp (t * ∑ i ∈ s, x i) / t ^ m := by
  have htx : ∀ i ∈ s, 0 ≤ t * x i := fun i hi => mul_nonneg ht.le (hx i hi)
  apply (le_div_iff₀ (pow_pos ht m)).mpr
  calc
    elementarySymmetric s x m * t ^ m =
        elementarySymmetric s (fun i => t * x i) m := by
      rw [elementarySymmetric_mul, mul_comm]
    _ ≤ ∏ i ∈ s, (1 + t * x i) :=
      elementarySymmetric_le_prod_one_add s _ m htx
    _ ≤ Real.exp (∑ i ∈ s, t * x i) := prod_one_add_le_exp_sum s _ htx
    _ = Real.exp (t * ∑ i ∈ s, x i) := by rw [mul_sum]

/-- The band tail estimate `e_m(x) ≤ 4⁻ᵐ` from Lemma. The generating parameter
`4 * exp 1` gives the paper's constant directly, without Stirling's formula.
-/
theorem elementarySymmetric_le_four_inv_pow (s : Finset ι) (x : ι → ℝ) (m : ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hm : 4 * Real.exp 1 * (∑ i ∈ s, x i) ≤ m) :
    elementarySymmetric s x m ≤ (4 : ℝ)⁻¹ ^ m := by
  have he : 0 < Real.exp (1 : ℝ) := Real.exp_pos _
  calc
    elementarySymmetric s x m ≤
        Real.exp (4 * Real.exp 1 * ∑ i ∈ s, x i) / (4 * Real.exp 1) ^ m :=
      elementarySymmetric_le_exp_div_pow s x m hx (by positivity)
    _ ≤ Real.exp (m : ℝ) / (4 * Real.exp 1) ^ m :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hm) (by positivity)
    _ = (4 : ℝ)⁻¹ ^ m := by
      rw [← mul_one (m : ℝ), Real.exp_nat_mul, ← div_pow]
      congr 1
      field_simp

end LambertDigits.Averages
