import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Khale's region lies to the right of the critical line

The elementary bound log q ≥ 2/3 for q ≥ 3 suffices. The two real
powers in the second summand are nonnegative in the required height
range. The denominator is therefore at least seven, and in particular
greater than two. No statement about L-functions is used here.
-/

namespace LambertDigits.PrimeInputs.Transcendence

theorem khale_region_re_gt_half {q : ℕ} {s : ℂ} (hq : 3 ≤ q)
    (him : 10 ≤ |s.im|)
    (hregion : 1 - 1 / ((21 / 2 : ℝ) * Real.log (q : ℝ) +
      (123 / 2 : ℝ) * (Real.log |s.im|) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log |s.im|)) ^ (1 / 3 : ℝ)) ≤ s.re) :
    1 / 2 < s.re := by
  have hlogthree : (2 / 3 : ℝ) ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h
    exact h
  have hlogq : (2 / 3 : ℝ) ≤ Real.log (q : ℝ) :=
    hlogthree.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
  have hlogten : (1 : ℝ) ≤ Real.log 10 := by
    have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)
    norm_num at h
    linarith
  have hlogt : (1 : ℝ) ≤ Real.log |s.im| :=
    hlogten.trans (Real.log_le_log (by norm_num) him)
  have hlogt0 : 0 ≤ Real.log |s.im| := by linarith
  have hloglog : 0 ≤ Real.log (Real.log |s.im|) := Real.log_nonneg hlogt
  have hsecond : 0 ≤ (123 / 2 : ℝ) * (Real.log |s.im|) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log |s.im|)) ^ (1 / 3 : ℝ) := by
    positivity
  have hden : (2 : ℝ) < (21 / 2 : ℝ) * Real.log (q : ℝ) +
      (123 / 2 : ℝ) * (Real.log |s.im|) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log |s.im|)) ^ (1 / 3 : ℝ) := by
    nlinarith
  have hinv := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hden
  linarith

theorem khale_region_ne_one {s : ℂ} (him : 10 ≤ |s.im|) : s ≠ 1 := by
  intro hs
  subst s
  norm_num at him

end LambertDigits.PrimeInputs.Transcendence
