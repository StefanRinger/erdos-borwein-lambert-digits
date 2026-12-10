import LambertDigits.Rates.ErdosExponent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Elementary correction-product estimates

The logarithmic remainder and a telescoping sum over odd integers
replace all numerical prime-table checks in the Erdős divisor-density bound.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace LambertDigits.Rates

/-- A second-order upper bound for the logarithmic geometric correction. -/
theorem neg_log_one_sub_le_quadratic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / (2 * (1 - x)) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
    (by simpa [abs_of_nonneg hx0] using hx1)
  have hg := hasSum_geometric_of_lt_one hx0 hx1
  have hsplit := hs.summable.sum_add_tsum_nat_add 1
  rw [hs.tsum_eq] at hsplit
  norm_num only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at hsplit
  have hpoint (n : ℕ) :
      x ^ (n + 1 + 1) / ((n + 1 : ℕ) + 1 : ℝ) ≤ (x ^ 2 / 2) * x ^ n := by
    have hden : (2 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h := div_le_div_of_nonneg_left (pow_nonneg hx0 (n + 1 + 1))
      (by norm_num : (0 : ℝ) < 2) hden
    convert h using 1 <;> ring
  have htail := Summable.tsum_le_tsum hpoint
    (hs.summable.comp_injective Nat.succ_injective)
    (Summable.mul_left (x ^ 2 / 2) hg.summable)
  rw [tsum_mul_left, hg.tsum_eq] at htail
  have hid : x ^ 2 / 2 * (1 - x)⁻¹ = x ^ 2 / (2 * (1 - x)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hid] at htail
  linarith

theorem reciprocal_difference_sum (N : ℕ) :
    (∑ j ∈ Icc 1 N, ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹)) = 1 - ((N : ℝ) + 1)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
      push_cast
      ring

/-- Reciprocal squares of odd integers have a short telescoping majorant. -/
theorem odd_integer_square_sum_le (N : ℕ) :
    (∑ j ∈ Icc 1 N, ((2 * (j : ℝ) + 1) ^ 2)⁻¹) ≤ 1 / 4 := by
  have hpoint : ∀ j ∈ Icc 1 N,
      ((2 * (j : ℝ) + 1) ^ 2)⁻¹ ≤ ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹) / 4 := by
    intro j hj
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (mem_Icc.mp hj).1
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hj2 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
    have hid : (j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹ = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
      field_simp
      ring
    rw [hid, div_div]
    simp only [one_div]
    exact (inv_le_inv₀ (sq_pos_of_pos hj2) (by positivity)).mpr (by nlinarith)
  have hsum := sum_le_sum hpoint
  rw [← sum_div, reciprocal_difference_sum] at hsum
  exact hsum.trans (by have := inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1); linarith)

/-- In particular the entire odd-prime correction is bounded by `1/4`. -/
theorem odd_prime_square_sum_le (D : ℕ) :
    (∑ p ∈ D.primesLE.erase 2, ((p : ℝ) ^ 2)⁻¹) ≤ 1 / 4 := by
  classical
  let S := D.primesLE.erase 2
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    exact (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2).eq_two_or_odd.resolve_left
      (mem_erase.mp hp).1
  have hinj : Set.InjOn (fun p : ℕ => p / 2) ↑S := by
    intro p hp q hq heq
    have hpodd := hodd p hp
    have hqodd := hodd q hq
    dsimp only at heq
    omega
  have heq : (∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹) =
      ∑ j ∈ S.image (fun p : ℕ => (p / 2 : ℕ)), ((2 * (j : ℝ) + 1) ^ 2)⁻¹ := by
    rw [sum_image hinj]
    apply sum_congr rfl
    intro p hp
    have hpodd := hodd p hp
    have hid : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show p = 2 * (p / 2) + 1 by omega)
    rw [← hid]
  have hsub : S.image (fun p => p / 2) ⊆ Icc 1 D := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have hp2 := (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2).two_le
    have hpD := Nat.le_of_mem_primesLE (mem_erase.mp hp).2
    exact mem_Icc.mpr ⟨by omega, (Nat.div_le_self p 2).trans hpD⟩
  change (∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹) ≤ _
  rw [heq]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (odd_integer_square_sum_le D)

end LambertDigits.Rates
