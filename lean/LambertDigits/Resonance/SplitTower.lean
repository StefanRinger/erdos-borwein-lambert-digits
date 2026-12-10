import LambertDigits.Resonance.SplitPoisson

/-! # Scale and conditional capacity at each step of the two-class tower -/

noncomputable section
open Real
open LambertDigits.Digits.Foundation.PoissonCells

namespace LambertDigits.Resonance.Lattice.SplitPoisson

/-- The two means, window parameter and local Poisson lower constant. -/
structure Parameters where
  a : ℝ
  b : ℝ
  L : ℝ
  c : ℝ
  ha : 2 ≤ a
  hb : 2 ≤ b
  hab : 16 ≤ a + b
  hL : 2 ≤ L
  hc : 0 < c
  lower : ∀ z : ℕ, |(z : ℝ) - (a + b)| ≤ 4 * sqrt (a + b) →
    c / sqrt (a + b) ≤ poissonWeight (a + b) z

namespace Parameters

variable (D : Parameters)

def p : ℝ := D.a / (D.a + D.b)
def m : ℝ := min D.a D.b
def radius : ℝ := D.L * sqrt (2 * D.m)
def cap : ℝ := 13 / (D.c * sqrt D.m)

theorem left_pos : 0 < D.a := by linarith [D.ha]
theorem right_pos : 0 < D.b := by linarith [D.hb]
theorem min_pos : 0 < D.m := lt_min D.left_pos D.right_pos
theorem cap_pos : 0 < D.cap :=
  div_pos (by norm_num) (mul_pos D.hc (sqrt_pos.mpr D.min_pos))

theorem radius_nonneg : 0 ≤ D.radius :=
  mul_nonneg (by linarith [D.hL]) (sqrt_nonneg _)

theorem radius_ge : 1 ≤ D.radius := by
  have hm : 2 ≤ D.m := le_min D.ha D.hb
  have hs : 1 ≤ sqrt (2 * D.m) := by
    have h := sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * D.m by linarith)
    rwa [sqrt_one] at h
  exact one_le_mul_of_one_le_of_one_le (by linarith [D.hL]) hs

theorem retained_lower {z : ℕ}
    (hz : |(z : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b)) :
    1 / 2 ≤ retained D.p D.m D.L z := by
  have hL' : 1 / D.L ^ 2 ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [D.hL])
  have hL₀ : 0 < D.L := by linarith [D.hL]
  exact le_trans (by linarith : 1 / 2 ≤ 1 - 1 / D.L ^ 2)
    (central_retained D.left_pos D.right_pos D.hab hL₀ hz)

theorem joint_atom {z x : ℕ}
    (hz : |(z : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b))
    (hx : x ∈ window D.p D.m D.L z) :
    poissonWeight D.a x * poissonWeight D.b (z - x) ≤
      poissonWeight (D.a + D.b) z * retained D.p D.m D.L z * D.cap := by
  have hs := add_pos D.left_pos D.right_pos
  have hret := D.retained_lower hz
  have h : truncated D.p D.m D.L z x ≤ D.cap :=
    truncated_le D.ha D.hb D.hab D.hL D.hc hz (D.lower z hz) x
  rw [truncated, ite_eq_left hx, div_le_iff₀ (by linarith), mul_comm] at h
  have hx' := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
  rw [joint_eq hs hx', mul_assoc]
  exact mul_le_mul_of_nonneg_left h (poissonWeight_pos hs _).le

end Parameters
end LambertDigits.Resonance.Lattice.SplitPoisson
