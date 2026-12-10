import LambertDigits.NumberFields.Quadratic.ChiFourGenerator
import LambertDigits.Pisot.Transfer.LambertIdentity

/-! # The convergent Lambert identity for the chi-four divisor sum

Absolute convergence of the actual two-variable series permits the
divisor-antidiagonal regrouping. The inner character generating function
then gives the positive reciprocal kernel used in the quadratic series.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic

theorem chi4AF_linear_bound (n : ℕ) (hn : 1 ≤ n) :
    |(chi4AF n : ℝ)| ≤ (1 : ℝ) * n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [one_mul] using (chi4AF_abs_le_one n).trans hnR

theorem summable_chi4_lambert_product {β : ℝ} (hβ : 1 < β) :
    Summable (fun z : ℕ+ × ℕ+ =>
      (chi4AF (z.2 : ℕ) : ℝ) * (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))) :=
  LambertDigits.Pisot.Transfer.summable_lambert_product hβ chi4AF_linear_bound

theorem summable_norm_chi4_lambert_product {β : ℝ} (hβ : 1 < β) :
    Summable (fun z : ℕ+ × ℕ+ =>
      ‖(chi4AF (z.2 : ℕ) : ℝ) * (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ))‖) :=
  (summable_chi4_lambert_product hβ).norm

theorem h_eq_fullDivisorSum : (h : ℕ → ℤ) = LambertDigits.Pisot.Geometry.fullDivisorSum chi4AF := by
  funext n
  exact h_eq_sum_divisors n

theorem inv_div_one_add_inv_sq {x : ℝ} (hx : 0 < x) :
    x⁻¹ / (1 + (x⁻¹) ^ 2) = 1 / (x + x⁻¹) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsum : x + x⁻¹ ≠ 0 := ne_of_gt (add_pos hx (inv_pos.mpr hx))
  have hden : 1 + (x⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp

theorem chi4_lambert_row {β : ℝ} (hβ : 1 < β) (a : ℕ+) :
    (∑' d : ℕ+, (chi4AF (d : ℕ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (d : ℕ))) =
      1 / (β ^ (a : ℕ) + (β ^ (a : ℕ))⁻¹) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hx : 1 < β ^ (a : ℕ) := one_lt_pow₀ hβ a.pos.ne'
  calc
    _ = ∑' d : ℕ+, (chi4AF (d : ℕ) : ℝ) *
        ((β ^ (a : ℕ))⁻¹) ^ (d : ℕ) := by
      apply tsum_congr
      intro d
      simp only [inv_pow, pow_mul]
    _ = (β ^ (a : ℕ))⁻¹ / (1 + ((β ^ (a : ℕ))⁻¹) ^ 2) :=
      tsum_chi4AF_mul_pow (inv_pos.mpr (pow_pos hβ0 _)) (inv_lt_one_of_one_lt₀ hx)
    _ = _ := inv_div_one_add_inv_sq (pow_pos hβ0 _)

/-- Exact kernel identity needed by the full negative-sign reciprocal sums. -/
theorem tsum_plusKernel_eq_h {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ+, 1 / (β ^ (n : ℕ) + (β ^ (n : ℕ))⁻¹)) =
      LambertDigits.Pisot.Geometry.betaSeries β h := by
  have hs := summable_chi4_lambert_product hβ
  calc
    _ = ∑' a : ℕ+, ∑' d : ℕ+,
        (chi4AF (d : ℕ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (d : ℕ)) :=
      (tsum_congr (chi4_lambert_row hβ)).symm
    _ = ∑' z : ℕ+ × ℕ+,
        (chi4AF (z.2 : ℕ) : ℝ) * (β⁻¹) ^ ((z.1 : ℕ) * (z.2 : ℕ)) :=
      hs.tsum_prod.symm
    _ = ∑' n : ℕ+, (LambertDigits.Pisot.Geometry.fullDivisorSum chi4AF (n : ℕ) : ℝ) *
        (β⁻¹) ^ (n : ℕ) :=
      LambertDigits.Pisot.Transfer.tsum_lambert_product_eq_divisor hβ chi4AF_linear_bound
    _ = LambertDigits.Pisot.Geometry.betaSeries β h := by
      rw [h_eq_fullDivisorSum]
      simp only [LambertDigits.Pisot.Geometry.betaSeries, div_eq_mul_inv, inv_pow]

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.summable_chi4_lambert_product
#print axioms LambertDigits.NumberFields.Quadratic.summable_norm_chi4_lambert_product
#print axioms LambertDigits.NumberFields.Quadratic.tsum_plusKernel_eq_h
