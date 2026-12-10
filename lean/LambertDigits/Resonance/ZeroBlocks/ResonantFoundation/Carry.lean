import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The exact carry-free one-point sum

The strict inequality `f < 2*j` is preserved.  The geometric tail starts at
`f/2 + 1`, so the two possible values are exactly one third and two thirds.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def carryFreeUnit (f : ℕ) : ℝ :=
  ∑' j : ℕ, if f < 2 * j then (2 : ℝ) ^ f / (4 : ℝ) ^ j else 0

theorem carry_free_tail_term (f j : ℕ) :
    (if f < 2 * (j + (f / 2 + 1)) then
      (2 : ℝ) ^ f / (4 : ℝ) ^ (j + (f / 2 + 1)) else 0) =
      ((2 : ℝ) ^ f / (4 : ℝ) ^ (f / 2 + 1)) * (1 / 4 : ℝ) ^ j := by
  have hc : f < 2 * (j + (f / 2 + 1)) := by omega
  rw [if_pos hc, pow_add, div_pow]
  simp only [one_pow]
  field_simp

theorem carry_free_summable (f : ℕ) :
    Summable (fun j : ℕ => if f < 2 * j then (2 : ℝ) ^ f / (4 : ℝ) ^ j else 0) := by
  apply (summable_nat_add_iff (f / 2 + 1)).mp
  simp only [carry_free_tail_term]
  exact (summable_geometric_of_abs_lt_one (r := (1 / 4 : ℝ)) (by norm_num)).mul_left _

theorem carryFreeUnit_eq_remainder (f : ℕ) :
    carryFreeUnit f = (2 : ℝ) ^ (f % 2) / 3 := by
  have hprefix :
      (∑ j ∈ range (f / 2 + 1),
        if f < 2 * j then (2 : ℝ) ^ f / (4 : ℝ) ^ j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hc : ¬ f < 2 * j := by have hj' := mem_range.mp hj; omega
    simp [hc]
  have hsplit := (carry_free_summable f).sum_add_tsum_nat_add (f / 2 + 1)
  rw [hprefix, zero_add] at hsplit
  have hgeom : (∑' j : ℕ, (1 / 4 : ℝ) ^ j) = 4 / 3 := by
    rw [tsum_geometric_of_abs_lt_one (by norm_num)]
    norm_num
  have hpow : (2 : ℝ) ^ f = (4 : ℝ) ^ (f / 2) * (2 : ℝ) ^ (f % 2) := by
    calc
      (2 : ℝ) ^ f = (2 : ℝ) ^ (2 * (f / 2) + f % 2) := by
        congr 1
        omega
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  unfold carryFreeUnit
  rw [← hsplit]
  simp only [carry_free_tail_term]
  rw [tsum_mul_left, hgeom, hpow, pow_succ]
  field_simp

theorem neg_one_pow_eq_remainder (f : ℕ) :
    (-1 : ℝ) ^ f = (-1 : ℝ) ^ (f % 2) := by
  calc
    (-1 : ℝ) ^ f = (-1 : ℝ) ^ (f % 2 + 2 * (f / 2)) := by rw [Nat.mod_add_div]
    _ = _ := by simp [pow_add, pow_mul]

theorem carryFreeUnit_eq_parity (f : ℕ) :
    carryFreeUnit f = 1 / 2 - (1 / 6 : ℝ) * (-1 : ℝ) ^ f := by
  rw [carryFreeUnit_eq_remainder, neg_one_pow_eq_remainder]
  have hr : f % 2 = 0 ∨ f % 2 = 1 := by omega
  rcases hr with hr | hr <;> norm_num [hr]

theorem carryFreeUnit_bounds (f : ℕ) :
    (1 / 3 : ℝ) ≤ carryFreeUnit f ∧ carryFreeUnit f ≤ 2 / 3 := by
  rw [carryFreeUnit_eq_remainder]
  have hr : f % 2 = 0 ∨ f % 2 = 1 := by omega
  rcases hr with hr | hr <;> norm_num [hr]

theorem carryFreeUnit_shift (f k : ℕ) :
    carryFreeUnit (f + k) = 1 / 2 - (1 / 6 : ℝ) * (-1 : ℝ) ^ f * (-1 : ℝ) ^ k := by
  rw [carryFreeUnit_eq_parity, pow_add]
  ring

end LambertDigits.Digits.Foundation.Resonant
