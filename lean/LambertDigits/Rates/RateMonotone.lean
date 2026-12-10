import LambertDigits.Rates.RateLimits
import LambertDigits.Rates.MassTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! # Monotonicity of the corrected rate and the one-unit mass reserve -/

noncomputable section
open Real Filter
open scoped Topology

namespace LambertDigits.Rates

/-- A precise threshold on the logarithmic active mass for monotonicity. -/
def rateMonotonicityThreshold : ℝ := exp budgetExponent⁻¹

theorem rateMonotonicityThreshold_ge_one : 1 ≤ rateMonotonicityThreshold :=
  one_le_exp (inv_nonneg.mpr budgetExponent_pos.le)

/-- The exact optimized entropy budget is decreasing above its explicit
calculus threshold. -/
theorem budgetWeight_antitoneOn :
    AntitoneOn budgetWeight (Set.Ici rateMonotonicityThreshold) := by
  intro x hx y hy hxy
  have hx1 := rateMonotonicityThreshold_ge_one.trans hx
  have hy1 := rateMonotonicityThreshold_ge_one.trans hy
  have h := log_div_self_rpow_antitoneOn budgetExponent_pos hx hy hxy
  simpa only [budgetWeight, rpow_neg (by linarith : 0 ≤ x),
    rpow_neg (by linarith : 0 ≤ y), div_eq_mul_inv, mul_comm] using h

/-- The corrected single-word rate, including the logarithmic factor, is
decreasing on the same explicit range. -/
theorem wordRate_antitoneOn :
    AntitoneOn wordRate (Set.Ici rateMonotonicityThreshold) := by
  intro x hx y hy hxy
  have hx1 := rateMonotonicityThreshold_ge_one.trans hx
  have hy1 := rateMonotonicityThreshold_ge_one.trans hy
  rw [wordRate_eq_budget_root hx1, wordRate_eq_budget_root hy1]
  exact rpow_le_rpow (budgetWeight_nonneg hy1)
    (budgetWeight_antitoneOn hx hy hxy) (by norm_num)

/-- The mass variable printed in the ordinary-prefix rate. -/
def prefixNu (P : Set ℕ) (X : ℝ) : ℝ :=
  log (LambertDigits.Normality.Divergence.activeMass P X - 1)

theorem prefixNu_tendsto {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) :
    Tendsto (prefixNu P) atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (-1 : ℝ)
    (LambertDigits.Normality.Divergence.activeMass_tendsto_atTop hP)
  change Tendsto (fun X : ℝ => log (LambertDigits.Normality.Divergence.activeMass P X - 1)) atTop atTop
  simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_log_atTop.comp h

/-- Every square-root subscale has a no-larger word-rate majorant than the
one at `log(A(X)-1)`. -/
theorem wordRate_prefix_comparison_eventually {P : Set ℕ}
    (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) :
    ∀ᶠ X : ℝ in atTop,
      rateMonotonicityThreshold ≤ prefixNu P X ∧
      ∀ Y : ℝ, sqrt X ≤ Y → Y ≤ X →
        wordRate (log (LambertDigits.Normality.Divergence.activeMass P Y)) ≤ wordRate (prefixNu P X) := by
  filter_upwards [all_activeMass_sqrt_loss_eventually,
    (prefixNu_tendsto hP).eventually_ge_atTop rateMonotonicityThreshold]
    with X hmass hX
  refine ⟨hX, ?_⟩
  intro Y hY hYX
  have ha := (hmass P Y hY hYX).1
  have hpos : 0 < LambertDigits.Normality.Divergence.activeMass P X - 1 := by
    linarith [LambertDigits.Normality.Divergence.activeMass_ge_two P X]
  have hlog : prefixNu P X ≤ log (LambertDigits.Normality.Divergence.activeMass P Y) := log_le_log hpos ha
  exact wordRate_antitoneOn hX (hX.trans hlog) hlog

#print axioms wordRate_antitoneOn
#print axioms wordRate_prefix_comparison_eventually

end LambertDigits.Rates
