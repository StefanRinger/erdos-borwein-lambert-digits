import LambertDigits.Pairs.EqualValues.Foundations
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single explicit real threshold for the kernel comparisons

The very coarse threshold exp(exp(1152)) serves only to obtain all required
inequalities simultaneously, without selecting a sequence of scales.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- The natural-number base-two logarithm of the rounded-down bound
is bounded by twice the real logarithm. -/
theorem natLog_floor_le_two_log {x : ℝ} (hx : 1 ≤ x) :
    (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hn : ⌊x⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr hx)
  have hp : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 ⌊x⌋₊)
    (hp.trans (Nat.floor_le hx0))
  rw [Real.log_pow] at hl
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hh := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
    norm_num at hh
    linarith
  have hprod := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (Nat.log 2 ⌊x⌋₊))
  linarith

/-- The extra one in epsScale does not affect the logarithmic bound. -/
theorem epsScale_le_log {x : ℝ} (hx : 1 < x)
    (hlam : 1 ≤ Real.log (Real.log x)) : epsScale x ≤ Real.log x := by
  have hs : Real.sqrt (Real.log (Real.log x)) ≤ Real.log (Real.log x) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hlam)
  have hl := Real.log_le_sub_one_of_pos (Real.log_pos hx)
  unfold epsScale
  linarith

/-- The third positive term of the exponential series suffices
to absorb the small sources. -/
theorem log_square_le_sqrt {x : ℝ} (hx : 0 < x)
    (hlog : 1152 ≤ Real.log x) : 24 * (Real.log x) ^ 2 ≤ Real.sqrt x := by
  have hhalf : 0 ≤ Real.log x / 2 := by linarith
  have he := Real.pow_div_factorial_le_exp (Real.log x / 2) hhalf 3
  norm_num [Nat.factorial] at he
  rw [Real.exp_half, Real.exp_log hx] at he
  have hcube : 0 ≤ (Real.log x - 1152) * (Real.log x) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hlog) (sq_nonneg _)
  nlinarith

/-- All size comparisons hold for every real argument above
the stated fixed threshold. -/
theorem analytic_thresholds {x : ℝ}
    (hx : Real.exp (Real.exp 1152) ≤ x) :
    1 < x ∧ 1 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧
      1 ≤ epsScale x ∧ epsScale x ≤ Real.log x ∧
      (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x ∧
      24 * (Real.log x) ^ 2 ≤ Real.sqrt x := by
  have hx1 : 1 < x :=
    (Real.one_lt_exp_iff.mpr (Real.exp_pos (1152 : ℝ))).trans_le hx
  have hl : Real.exp 1152 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos (Real.exp (1152 : ℝ))) hx
    simpa only [Real.log_exp] using hh
  have he := Real.add_one_le_exp (1152 : ℝ)
  have hlog : 1152 ≤ Real.log x := by linarith
  have hlam : 1152 ≤ Real.log (Real.log x) := by
    have hh := Real.log_le_log (Real.exp_pos (1152 : ℝ)) hl
    simpa only [Real.log_exp] using hh
  have hR : 1 ≤ epsScale x := by
    unfold epsScale
    linarith [Real.sqrt_nonneg (Real.log (Real.log x))]
  refine ⟨hx1, by linarith, by linarith, hR, ?_,
    natLog_floor_le_two_log hx1.le, log_square_le_sqrt (zero_lt_one.trans hx1) hlog⟩
  exact epsScale_le_log hx1 (by linarith)

#check @LambertDigits.Pairs.EqualValues.analytic_thresholds
#print axioms analytic_thresholds

end LambertDigits.Pairs.EqualValues
