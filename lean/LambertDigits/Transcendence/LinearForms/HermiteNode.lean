import LambertDigits.Transcendence.LinearForms.HermiteNodeArithmetic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # The concrete node product on small Hermite circles

The nodes are
the odd natural numbers 1,3,…,2k−1. On the circle of radius 1/2 around
a node, every other distance is bounded below by (3/2)|j−l|. The already established numerical factorial chain supplies the constant 6.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

theorem hermite_odd_nodes_distance (j l : ℕ) :
    ‖((2 * j + 1 : ℕ) : ℂ) - ((2 * l + 1 : ℕ) : ℂ)‖ =
      2 * |(j : ℝ) - (l : ℝ)| := by
  have heq : ((2 * j + 1 : ℕ) : ℂ) - ((2 * l + 1 : ℕ) : ℂ) =
      ((2 * ((j : ℝ) - (l : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num

theorem nat_real_abs_sub_one_le (j l : ℕ) (hjl : j ≠ l) :
    1 ≤ |(j : ℝ) - (l : ℝ)| := by
  have hne : (j : ℤ) ≠ (l : ℤ) := by exact_mod_cast hjl
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)

/-- The distance to every other node is at least three halves of the index distance. -/
theorem hermite_small_circle_other_distance_lower (j l : ℕ) (hjl : j ≠ l)
    (w : ℂ) (hw : ‖w - ((2 * j + 1 : ℕ) : ℂ)‖ = (1 / 2 : ℝ)) :
    (3 / 2 : ℝ) * |(j : ℝ) - (l : ℝ)| ≤
      ‖w - ((2 * l + 1 : ℕ) : ℂ)‖ := by
  have hsep := nat_real_abs_sub_one_le j l hjl
  have ht := norm_add_le (((2 * j + 1 : ℕ) : ℂ) - w)
    (w - ((2 * l + 1 : ℕ) : ℂ))
  rw [sub_add_sub_cancel, hermite_odd_nodes_distance] at ht
  have hrev : ‖((2 * j + 1 : ℕ) : ℂ) - w‖ = (1 / 2 : ℝ) := by
    rw [show ((2 * j + 1 : ℕ) : ℂ) - w =
      -(w - ((2 * j + 1 : ℕ) : ℂ)) by ring, norm_neg, hw]
  rw [hrev] at ht
  linarith

theorem hermite_small_circle_distance_half (j l : ℕ) (w : ℂ)
    (hw : ‖w - ((2 * j + 1 : ℕ) : ℂ)‖ = (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖w - ((2 * l + 1 : ℕ) : ℂ)‖ := by
  by_cases h : j = l
  · simpa only [← h, hw] using (le_refl (1 / 2 : ℝ))
  · have hh := hermite_small_circle_other_distance_lower j l h w hw
    have hsep := nat_real_abs_sub_one_le j l h
    linarith

theorem hermite_left_factorial_product (j : ℕ) :
    (∏ l ∈ Finset.range j, (3 / 2 : ℝ) * ((j - l : ℕ) : ℝ)) =
      (3 / 2 : ℝ) ^ j * (j.factorial : ℝ) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]

theorem hermite_right_factorial_product (n : ℕ) :
    (∏ l ∈ Finset.range n, (3 / 2 : ℝ) * ((l + 1 : ℕ) : ℝ)) =
      (3 / 2 : ℝ) ^ n * (n.factorial : ℝ) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

/-- The complete geometric lower bound with the actual factorials. -/
theorem hermite_small_circle_range_factorial_lower_bound (k j : ℕ) (hj : j < k)
    (w : ℂ) (hw : ‖w - ((2 * j + 1 : ℕ) : ℂ)‖ = (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k - 1) *
      (j.factorial : ℝ) * ((k - 1 - j).factorial : ℝ) ≤
      ∏ l ∈ Finset.range k, ‖w - ((2 * l + 1 : ℕ) : ℂ)‖ := by
  have hleft : (3 / 2 : ℝ) ^ j * (j.factorial : ℝ) ≤
      ∏ l ∈ Finset.range j, ‖w - ((2 * l + 1 : ℕ) : ℂ)‖ := by
    rw [← hermite_left_factorial_product]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro l hl
    have hl : l < j := Finset.mem_range.mp hl
    have hh := hermite_small_circle_other_distance_lower j l (by omega) w hw
    have hlR : (l : ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt hl
    rw [abs_of_nonneg (sub_nonneg.mpr hlR), ← Nat.cast_sub (Nat.le_of_lt hl)] at hh
    exact hh
  have hright : (3 / 2 : ℝ) ^ (k - 1 - j) * ((k - 1 - j).factorial : ℝ) ≤
      ∏ l ∈ Finset.range (k - 1 - j),
        ‖w - ((2 * (j + 1 + l) + 1 : ℕ) : ℂ)‖ := by
    rw [← hermite_right_factorial_product]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro l _
    have hh := hermite_small_circle_other_distance_lower j (j + 1 + l) (by omega) w hw
    have hdiff : |(j : ℝ) - ((j + 1 + l : ℕ) : ℝ)| = ((l + 1 : ℕ) : ℝ) := by
      push_cast
      rw [show (j : ℝ) - ((j : ℝ) + 1 + (l : ℝ)) = -((l : ℝ) + 1) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    rwa [hdiff] at hh
  have hsplit : (∏ l ∈ Finset.range k, ‖w - ((2 * l + 1 : ℕ) : ℂ)‖) =
      ((∏ l ∈ Finset.range j, ‖w - ((2 * l + 1 : ℕ) : ℂ)‖) *
        ‖w - ((2 * j + 1 : ℕ) : ℂ)‖) *
      ∏ l ∈ Finset.range (k - 1 - j),
        ‖w - ((2 * (j + 1 + l) + 1 : ℕ) : ℂ)‖ := by
    have hk : k = (j + 1) + (k - 1 - j) := by omega
    conv_lhs => rw [hk, Finset.prod_range_add, Finset.prod_range_succ]
  have hpow : (3 / 2 : ℝ) ^ (k - 1) =
      (3 / 2 : ℝ) ^ j * (3 / 2 : ℝ) ^ (k - 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le (show j ≤ k - 1 by omega)]
  calc
    _ = ((3 / 2 : ℝ) ^ j * (j.factorial : ℝ)) * (1 / 2 : ℝ) *
        ((3 / 2 : ℝ) ^ (k - 1 - j) * ((k - 1 - j).factorial : ℝ)) := by
      rw [hpow]
      ring
    _ ≤ ((∏ l ∈ Finset.range j, ‖w - ((2 * l + 1 : ℕ) : ℂ)‖) * (1 / 2 : ℝ)) *
        (∏ l ∈ Finset.range (k - 1 - j),
          ‖w - ((2 * (j + 1 + l) + 1 : ℕ) : ℂ)‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hleft (by norm_num)) hright
        (by positivity) (by positivity)
    _ = _ := by rw [hsplit, hw]

theorem hermite_small_circle_factorial_lower_bound (k : ℕ) (j : Fin k)
    (w : ℂ) (hw : ‖w - ((2 * (j : ℕ) + 1 : ℕ) : ℂ)‖ = (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k - 1) *
      ((j : ℕ).factorial : ℝ) * ((k - 1 - (j : ℕ)).factorial : ℝ) ≤
      ∏ l : Fin k, ‖w - ((2 * (l : ℕ) + 1 : ℕ) : ℂ)‖ := by
  simpa only [Finset.prod_range] using
    hermite_small_circle_range_factorial_lower_bound k (j : ℕ) j.isLt w hw

/-- The complete small-circle bound, with unchanged constant six. -/
theorem hermite_small_circle_node_product_lower_bound (k : ℕ) (hk : 1 ≤ k)
    (j : Fin k) (w : ℂ)
    (hw : ‖w - ((2 * (j : ℕ) + 1 : ℕ) : ℂ)‖ = (1 / 2 : ℝ)) :
    ((k : ℝ) / 6) ^ k ≤ ∏ l : Fin k, ‖w - ((2 * (l : ℕ) + 1 : ℕ) : ℂ)‖ :=
  (hermite_factorial_product_lower_bound k (j : ℕ) hk j.isLt).trans
    (hermite_small_circle_factorial_lower_bound k j w hw)

theorem hermite_small_circle_product_pow_lower_bound (k h : ℕ) (hk : 1 ≤ k)
    (j : Fin k) (w : ℂ)
    (hw : ‖w - ((2 * (j : ℕ) + 1 : ℕ) : ℂ)‖ = (1 / 2 : ℝ)) :
    ((k : ℝ) / 6) ^ (k * h) ≤
      ‖∏ l : Fin k, (w - ((2 * (l : ℕ) + 1 : ℕ) : ℂ)) ^ h‖ := by
  rw [norm_prod]
  simp only [norm_pow]
  rw [Finset.prod_pow, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (hermite_small_circle_node_product_lower_bound k hk j w hw) h

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_odd_nodes_distance
#print axioms LambertDigits.Transcendence.LinearForms.nat_real_abs_sub_one_le
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_circle_other_distance_lower
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_circle_distance_half
#print axioms LambertDigits.Transcendence.LinearForms.hermite_left_factorial_product
#print axioms LambertDigits.Transcendence.LinearForms.hermite_right_factorial_product
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_circle_range_factorial_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_circle_factorial_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_circle_node_product_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.hermite_small_circle_product_pow_lower_bound
