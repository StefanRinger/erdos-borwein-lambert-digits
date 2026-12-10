import LambertDigits.Rates.RankinCRT
import LambertDigits.Rates.MertensExplicit

/-!
# Comparing the lower Rankin Euler products

The products are retained jointly to compare the lower Rankin bounds.
-/

noncomputable section
open Finset Real

namespace LambertDigits.Rates

/-- Bernoulli's inequality controls a lower-parameter geometric factor. -/
theorem factorEulerProduct_le_mertens_rpow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (D : ℕ) :
    factorEulerProduct y D ≤ (primeEulerProduct D) ^ y := by
  have hnon : ∀ p ∈ D.primesLE, 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact inv_nonneg.mpr (by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr (by linarith))
  rw [primeEulerProduct, ← Real.finsetProd_rpow _ _ hnon y]
  apply prod_le_prod₀
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact inv_nonneg.mpr (by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr (by linarith))
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hb : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
    have h := rpow_one_add_le_one_add_mul_self
      (s := -(1 / (p : ℝ))) (by have := (div_le_one hp0).mpr (by linarith : (1 : ℝ) ≤ p); linarith)
      hy0 hy1
    have hbase : (1 - 1 / (p : ℝ)) ^ y ≤ 1 - y / p := by
      convert h using 1 <;> ring
    rw [Real.inv_rpow hb.le]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hb y) hbase

/-- The complete mean is the weighted Euler product divided by the
ordinary reciprocal Mertens product. -/
theorem rankinEulerProduct_eq_quotient (y : ℝ) (D : ℕ) :
    rankinEulerProduct y D = factorEulerProduct y D / primeEulerProduct D := by
  unfold rankinEulerProduct rankinLocalFactor factorEulerProduct primeEulerProduct
  simp only [div_eq_mul_inv, prod_mul_distrib]
  rw [← prod_inv_distrib]
  simp only [inv_inv]
  ring

/-- The precise lower-parameter mean retains the exponent `y - 1`. -/
theorem rankinEulerProduct_le_mertens_rpow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (D : ℕ) :
    rankinEulerProduct y D ≤ (primeEulerProduct D) ^ (y - 1) := by
  rw [rankinEulerProduct_eq_quotient, Real.rpow_sub_one (primeEulerProduct_pos D).ne']
  exact div_le_div_of_nonneg_right (factorEulerProduct_le_mertens_rpow hy0 hy1 D)
    (primeEulerProduct_pos D).le

/-- The divisor-sum Euler product and its conditional mean combine
without losing a logarithmic power. -/
theorem lowerRankinProductPair_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (D : ℕ) :
    factorEulerProduct y D * rankinEulerProduct y D ≤
      (primeEulerProduct D) ^ (2 * y - 1) := by
  have h0 := factorEulerProduct_le_mertens_rpow hy0 hy1 D
  have h1 := rankinEulerProduct_le_mertens_rpow hy0 hy1 D
  have h := mul_le_mul h0 h1 (rankinEulerProduct_pos (by linarith : y < 2) D).le
    (Real.rpow_nonneg (primeEulerProduct_pos D).le y)
  rw [← Real.rpow_add (primeEulerProduct_pos D)] at h
  convert h using 1 <;> ring

end LambertDigits.Rates
