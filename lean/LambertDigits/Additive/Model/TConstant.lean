import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! # The strictly positive excess constant of Component 3. -/

namespace LambertDigits.Additive.Model

theorem T_density_gt_one_sub_exp :
    1 - Real.exp (-1) < 7 / Real.pi ^ 2 := by
  have hp : 0 < (3.15 - Real.pi) * (3.15 + Real.pi) :=
    mul_pos (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_pos])
  have hpi : Real.pi ^ 2 < 10 := by nlinarith
  have hfrac : (7 / 10 : ℝ) < 7 / Real.pi ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith
  linarith [Real.exp_neg_one_gt_d9]

theorem T_surplus_pos : 0 < 7 / Real.pi ^ 2 - 1 + Real.exp (-1) := by
  linarith [T_density_gt_one_sub_exp]

#print axioms T_density_gt_one_sub_exp
#print axioms T_surplus_pos

end LambertDigits.Additive.Model
