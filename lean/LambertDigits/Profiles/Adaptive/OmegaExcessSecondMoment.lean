import LambertDigits.Profiles.Adaptive.OmegaExcessMoment
import Mathlib.Tactic.IntervalCases

/-! # The bounded second moment of the repeated-prime excess -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: lem:window (Lemma F.31(b)), an elementary adapter from the proved
exponential moment to the second moment.
-/
theorem squareLeExponential (k : ℕ) :
    (k : ℝ) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have hkr : (5 : ℝ) ≤ k := by exact_mod_cast hk
      have hsq : 5 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          (sub_nonneg.mpr hkr)]
      have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc
        _ ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := hstep
        _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 16 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    · have hk' : k ≤ 4 := by omega
      interval_cases k <;> norm_num

/-- Paper: lem:window (Lemma F.31(b)), the bounded full-prefix excess moment.
-/
theorem omegaExcessSecondMoment (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (omegaExcess n : ℝ) ^ 2) ≤
      16 * (N : ℝ) * Real.exp 9 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, 16 * (3 / 2 : ℝ) ^ omegaExcess n :=
      sum_le_sum (fun n _ => squareLeExponential (omegaExcess n))
    _ = 16 * ∑ n ∈ Ioc 0 N, (3 / 2 : ℝ) ^ omegaExcess n := (mul_sum _ _ _).symm
    _ ≤ 16 * ((N : ℝ) * Real.exp 9) :=
      mul_le_mul_of_nonneg_left (omegaExcessExponentialMoment N) (by norm_num)
    _ = _ := by ring

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.squareLeExponential
#print axioms LambertDigits.Profiles.Adaptive.omegaExcessSecondMoment
