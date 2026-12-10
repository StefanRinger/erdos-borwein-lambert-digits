import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.CornerBudget

/-!
# Logarithmic variance and near-field entropy budgets

The explicit prime cutoff has logarithm `6 log D + O_M(1)`. Hence its variance
budget is `O_M(log D)`, and the near-field horizon `D³+D²` has entropy budget
`O_M(D³ log log D)`. Constants are defined before `D` and contain no modulus or
sample-size dependence.
-/

open Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- The cutoff coefficient is at least ten.
-/
theorem ten_le_subwindowCutoffCoefficient (A : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    10 ≤ subwindowCutoffCoefficient A M := by
  have h : 0 ≤ 48 * (A : ℝ) * (2 * Real.pi * M + 8) := by positivity
  unfold subwindowCutoffCoefficient
  linarith

/-- Exact logarithm of the degree-six cutoff.
-/
theorem log_subwindowPrimeCutoff (A : ℕ) {M : ℝ} (hM : 0 ≤ M) {D : ℕ} (hD : 0 < D) :
    log (subwindowPrimeCutoff A D M) = log (subwindowCutoffCoefficient A M) + 6 * log D := by
  have hU : 0 < subwindowCutoffCoefficient A M :=
    lt_of_lt_of_le (by norm_num) (ten_le_subwindowCutoffCoefficient A hM)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [subwindowPrimeCutoff, log_mul hU.ne' (pow_ne_zero 6 hd.ne'), log_pow]
  norm_num

/-- A coarse logarithmic bound for the iterated-log term suffices for the
variance growth.
-/
theorem log_log_nat_add_three_le {D : ℕ} (hD : 1 ≤ D) :
    log (log ((D : ℝ) + 3)) ≤ log 4 + log D := by
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  calc log (log ((D : ℝ) + 3)) ≤ log ((D : ℝ) + 3) :=
        log_le_self (log_nonneg (by linarith))
    _ ≤ log (4 * (D : ℝ)) := log_le_log (by linarith) (by linarith)
    _ = log 4 + log D := log_mul (by norm_num) (by linarith)

/-- The variance budget at the selected polynomial prime cutoff.
-/
noncomputable def subwindowVariance (A : ℕ) (Cvar M : ℝ) (D : ℕ) : ℝ :=
  remainderVarianceBudget Cvar M D (subwindowPrimeCutoff A D M)

/-- A uniform coefficient for the logarithmic variance bound.
-/
noncomputable def subwindowVarianceCoefficient (A : ℕ) (Cvar M : ℝ) : ℝ :=
  Cvar * M ^ 2 * (8 + |log (subwindowCutoffCoefficient A M)| + log 4)

/-- The variance coefficient is nonnegative.
-/
theorem subwindowVarianceCoefficient_nonneg (A : ℕ) {Cvar M : ℝ} (hC : 0 ≤ Cvar) :
    0 ≤ subwindowVarianceCoefficient A Cvar M := by
  have hlog : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  unfold subwindowVarianceCoefficient
  positivity

/-- The chosen variance budget is at most a fixed multiple of `log D`, with
the coefficient fixed before `D`.
-/
theorem subwindowVariance_le_log (A : ℕ) {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M)
    {D : ℕ} (hD : 1 ≤ D) (hlog : 1 ≤ log (D : ℝ)) :
    subwindowVariance A Cvar M D ≤ subwindowVarianceCoefficient A Cvar M * log D := by
  have hlogD := log_log_nat_add_three_le hD
  have hlog4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  have hU : log (subwindowCutoffCoefficient A M) ≤
      |log (subwindowCutoffCoefficient A M)| := le_abs_self _
  have hprod := mul_nonneg
    (show 0 ≤ 1 + |log (subwindowCutoffCoefficient A M)| + log 4 by positivity)
    (show 0 ≤ log (D : ℝ) - 1 by linarith)
  have h : 1 + log (subwindowPrimeCutoff A D M) + log (log ((D : ℝ) + 3)) ≤
      (8 + |log (subwindowCutoffCoefficient A M)| + log 4) * log D := by
    rw [log_subwindowPrimeCutoff A hM hD]
    nlinarith
  simpa only [subwindowVariance, remainderVarianceBudget, subwindowVarianceCoefficient,
    mul_assoc] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Cvar * M ^ 2)

/-- The near-field entropy budget for the simplified horizon `D³+D²`.
-/
noncomputable def subwindowNearBudget (A : ℕ) (Cvar M : ℝ) (D : ℕ) : ℝ :=
  ((D : ℝ) ^ 3 + (D : ℝ) ^ 2) * (logb 2 (subwindowVariance A Cvar M D + 1) / 2 + 6)

/-- A fixed coefficient for the `D³ log log D` near-field entropy bound.
-/
noncomputable def subwindowNearCoefficient (A : ℕ) (Cvar M : ℝ) : ℝ :=
  logb 2 (subwindowVarianceCoefficient A Cvar M + 1) + 1 / log 2 + 12

/-- The near-field coefficient is positive and fixed before `D`.
-/
theorem subwindowNearCoefficient_pos (A : ℕ) {Cvar M : ℝ} (hC : 0 ≤ Cvar) :
    0 < subwindowNearCoefficient A Cvar M := by
  have hV := subwindowVarianceCoefficient_nonneg (M := M) A hC
  have hlog : 0 ≤ logb 2 (subwindowVarianceCoefficient A Cvar M + 1) :=
    logb_nonneg (by norm_num) (by linarith)
  have hinv : 0 < 1 / log (2 : ℝ) := by positivity
  unfold subwindowNearCoefficient
  linarith

/-- The near entropy budget is at most `C D³ log log D` for a coefficient
depending only on the absolute scales and the prime bound.
-/
theorem subwindowNearBudget_le (A : ℕ) {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M)
    {D : ℕ} (hD : 2 ≤ D) (hlog : 1 ≤ log (D : ℝ)) (hloglog : 1 ≤ log (log (D : ℝ))) :
    subwindowNearBudget A Cvar M D ≤
      subwindowNearCoefficient A Cvar M * (D : ℝ) ^ 3 * log (log D) := by
  let C := subwindowVarianceCoefficient A Cvar M
  let V := subwindowVariance A Cvar M D
  have hC0 : 0 ≤ C := subwindowVarianceCoefficient_nonneg A hC
  have hV0 : 0 ≤ V := remainderVarianceBudget_nonneg hC hD
    (ten_le_subwindowPrimeCutoff (by omega) hM)
  have hV := subwindowVariance_le_log A hC hM (by omega : 1 ≤ D) hlog
  have hVp : V + 1 ≤ (C + 1) * log (D : ℝ) := by dsimp only [V, C]; nlinarith
  have hlogV : logb 2 (V + 1) ≤ logb 2 (C + 1) + log (log (D : ℝ)) / log 2 := by
    have h := log_le_log (by linarith : 0 < V + 1) hVp
    rw [log_mul (by linarith : C + 1 ≠ 0) (by linarith : log (D : ℝ) ≠ 0)] at h
    exact (div_le_div_of_nonneg_right h Sample.log_two_pos'.le).trans_eq (add_div _ _ _)
  have hlog0 : 0 ≤ logb 2 (V + 1) := logb_nonneg (by norm_num) (by linarith)
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hsquare : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 3 := by nlinarith
  have hnear : subwindowNearBudget A Cvar M D ≤
      (D : ℝ) ^ 3 * (logb 2 (V + 1) + 12) := by
    unfold subwindowNearBudget
    nlinarith [mul_le_mul_of_nonneg_right hsquare (show 0 ≤ logb 2 (V + 1) / 2 + 6 by
      linarith)]
  have hfixed : 0 ≤ logb 2 (C + 1) + 12 := by
    have h := logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : 1 ≤ C + 1)
    linarith
  have hcoef : logb 2 (V + 1) + 12 ≤
      subwindowNearCoefficient A Cvar M * log (log (D : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hloglog hfixed
    dsimp only [subwindowNearCoefficient]
    dsimp only [C] at hlogV h
    simp only [div_eq_mul_inv, one_mul] at hlogV ⊢
    nlinarith
  exact hnear.trans ((mul_le_mul_of_nonneg_left hcoef (by positivity)).trans_eq (by ring))

end LambertDigits.Averages
