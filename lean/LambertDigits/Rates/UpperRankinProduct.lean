import LambertDigits.Rates.RankinProducts
import LambertDigits.Rates.LogRemainder
import LambertDigits.Rates.ErdosNumerics

/-!
# The upper-parameter Rankin correction product

The odd-prime correction is bounded by an elementary telescoping series.
The factor at two is kept exactly.
-/

noncomputable section
open Finset Real

namespace LambertDigits.Rates

def rankinCorrection (z : ℝ) (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) ^ z / (1 - z / (p : ℝ))

def oddRankinCorrection (z : ℝ) (D : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE.erase 2, rankinCorrection z p

theorem rankinCorrection_pos {z : ℝ} (hz : z < 2) {p : ℕ} (hp : p.Prime) :
    0 < rankinCorrection z p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hb : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  exact div_pos (Real.rpow_pos_of_pos hb z)
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))

theorem oddRankinCorrection_pos {z : ℝ} (hz : z < 2) (D : ℕ) :
    0 < oddRankinCorrection z D :=
  prod_pos fun p hp => rankinCorrection_pos hz (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2)

/-- A uniform local correction bound over all odd primes. -/
theorem rankinCorrection_log_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 29 / 20)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Real.log (rankinCorrection z p) ≤
      ((29 / 20 : ℝ) ^ 2 / (2 * (1 - (29 / 20 : ℝ) / 3))) * ((p : ℝ) ^ 2)⁻¹ := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hbase : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  have hratio : z / (p : ℝ) ≤ (29 / 20 : ℝ) / 3 := by
    calc
      z / (p : ℝ) ≤ (29 / 20 : ℝ) / p := div_le_div_of_nonneg_right hz1 hp0.le
      _ ≤ (29 / 20 : ℝ) / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3
  have hlt : z / (p : ℝ) < 1 := by linarith
  have hrem := neg_log_one_sub_le_quadratic (div_nonneg hz0 hp0.le) hlt
  have hlog := Real.log_le_sub_one_of_pos hbase
  have hmul := mul_le_mul_of_nonneg_left hlog hz0
  have hmul' : z * Real.log (1 - 1 / (p : ℝ)) ≤ -(z / (p : ℝ)) := by
    convert hmul using 1 <;> ring
  have hlocal : Real.log (rankinCorrection z p) ≤
      (z / (p : ℝ)) ^ 2 / (2 * (1 - z / (p : ℝ))) := by
    rw [rankinCorrection, Real.log_div (Real.rpow_pos_of_pos hbase z).ne'
      (ne_of_gt (sub_pos.mpr hlt)), Real.log_rpow hbase]
    linarith
  have hfrac : (z / (p : ℝ)) ^ 2 / (2 * (1 - z / (p : ℝ))) ≤
      ((29 / 20 : ℝ) ^ 2 / (2 * (1 - (29 / 20 : ℝ) / 3))) * ((p : ℝ) ^ 2)⁻¹ := by
    rw [div_pow]
    calc
      (z ^ 2 / (p : ℝ) ^ 2) / (2 * (1 - z / (p : ℝ))) ≤
          (((29 / 20 : ℝ) ^ 2) / (p : ℝ) ^ 2) / (2 * (1 - (29 / 20 : ℝ) / 3)) := by
        gcongr
      _ = _ := by ring
  exact hlocal.trans hfrac

/-- The complete odd-prime correction needs no numerical prime tables. -/
theorem oddRankinCorrection_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 29 / 20) (D : ℕ) :
    oddRankinCorrection z D ≤ 177 / 100 := by
  have hz2 : z < 2 := by linarith
  apply (Real.log_le_log_iff (oddRankinCorrection_pos hz2 D) (by norm_num)).mp
  have hlog : Real.log (oddRankinCorrection z D) =
      ∑ p ∈ D.primesLE.erase 2, Real.log (rankinCorrection z p) := by
    rw [oddRankinCorrection, Real.log_prod]
    intro p hp
    exact (rankinCorrection_pos hz2 (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2)).ne'
  rw [hlog]
  calc
    _ ≤ ∑ p ∈ D.primesLE.erase 2,
        ((29 / 20 : ℝ) ^ 2 / (2 * (1 - (29 / 20 : ℝ) / 3))) * ((p : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro p hp
      exact rankinCorrection_log_le hz0 hz1
        (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2) (mem_erase.mp hp).1
    _ ≤ ((29 / 20 : ℝ) ^ 2 / (2 * (1 - (29 / 20 : ℝ) / 3))) * (1 / 4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (odd_prime_square_sum_le D) (by norm_num)
    _ ≤ _ := erdos_correction_log_lower

theorem rankinLocalFactor_eq_correction {z : ℝ} (hz : z < 2) {p : ℕ} (hp : p.Prime) :
    rankinLocalFactor z p = rankinCorrection z p * ((1 - 1 / (p : ℝ))⁻¹) ^ (z - 1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hb : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  rw [rankinLocalFactor, rankinCorrection, ← Real.rpow_neg_eq_inv_rpow,
    div_mul_eq_mul_div, ← Real.rpow_add hb]
  rw [show z + -(z - 1) = 1 by ring, Real.rpow_one]

/-- Separating the prime two gives the exact correction-product identity. -/
theorem rankinEulerProduct_eq_odd_correction {D : ℕ} (hD : 2 ≤ D)
    {z : ℝ} (hz : z < 2) :
    rankinEulerProduct z D =
      oddRankinCorrection z D / (2 - z) * (primeEulerProduct D / 2) ^ (z - 1) := by
  have htwo : 2 ∈ D.primesLE := Nat.mem_primesLE.mpr ⟨hD, Nat.prime_two⟩
  have hprod : (∏ p ∈ D.primesLE.erase 2, rankinLocalFactor z p) =
      oddRankinCorrection z D *
        (∏ p ∈ D.primesLE.erase 2, (1 - 1 / (p : ℝ))⁻¹) ^ (z - 1) := by
    have heq : (∏ p ∈ D.primesLE.erase 2, rankinLocalFactor z p) =
        ∏ p ∈ D.primesLE.erase 2,
          rankinCorrection z p * ((1 - 1 / (p : ℝ))⁻¹) ^ (z - 1) := by
      apply prod_congr rfl
      intro p hp
      exact rankinLocalFactor_eq_correction hz (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2)
    rw [heq, prod_mul_distrib]
    congr 1
    apply Real.finsetProd_rpow
    intro p hp
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2).two_le
    exact inv_nonneg.mpr (by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr (by linarith))
  have hpi : (∏ p ∈ D.primesLE.erase 2, (1 - 1 / (p : ℝ))⁻¹) = primeEulerProduct D / 2 := by
    unfold primeEulerProduct
    rw [← prod_erase_mul _ _ htwo]
    norm_num
  unfold rankinEulerProduct
  rw [← prod_erase_mul _ _ htwo, hprod, hpi]
  have hlocal : rankinLocalFactor z 2 = 1 / (2 - z) := by
    unfold rankinLocalFactor
    norm_num
    field_simp <;> ring
  rw [hlocal]
  ring

/-- A convenient form of the upper Rankin product bound. -/
theorem rankinEulerProduct_upper_bound {D : ℕ} (hD : 2 ≤ D)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 29 / 20) :
    rankinEulerProduct z D ≤
      ((177 / 100 : ℝ) * (2 : ℝ) ^ (1 - z) / (2 - z)) * (primeEulerProduct D) ^ (z - 1) := by
  have hz2 : z < 2 := by linarith
  rw [rankinEulerProduct_eq_odd_correction hD hz2]
  have h : oddRankinCorrection z D / (2 - z) * (primeEulerProduct D / 2) ^ (z - 1) ≤
      ((177 / 100 : ℝ) / (2 - z)) * (primeEulerProduct D / 2) ^ (z - 1) := by
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (oddRankinCorrection_le hz0 hz1 D) (by linarith))
      (Real.rpow_nonneg (div_nonneg (primeEulerProduct_pos D).le (by norm_num)) _)
  refine h.trans_eq ?_
  rw [Real.div_rpow (primeEulerProduct_pos D).le (by norm_num),
    show 1 - z = -(z - 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end LambertDigits.Rates
