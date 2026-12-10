import LambertDigits.Rates.Effective.CoverageGain
import LambertDigits.Rates.Effective.Scales
import LambertDigits.Rates.RateMonotone

/-! # Explicit smallness thresholds for the uniform word transfer

`thm:rate`: the constants below are literal
terms in the supplied finite mean-budget constant. Every larger mass
satisfies the same tests.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- The mean budget is enlarged by a fixed numerical lower bound. -/
def wordBudgetConstant (C : ℝ) : ℝ := max 2 C

/-- An explicit logarithmic-mass threshold for word transfer and later
monotonicity. The factor `108` makes the entropy budget at most `1/216`. -/
def wordNuThreshold (C : ℝ) : ℝ :=
  max (exp 1) (max rateMonotonicityThreshold
    (weightedBudgetThreshold (108 * wordBudgetConstant C)))

/-- The uniform word coefficient at natural scales. -/
def naturalWordConstant (C : ℝ) : ℝ :=
  15 * (wordBudgetConstant C) ^ (1 / 3 : ℝ) + 2

/-- The uniform coefficient at real scales and for ordinary prefixes. -/
def effectiveWordConstant (C : ℝ) : ℝ := naturalWordConstant C + 2

/-- The arithmetic and mean-budget input thresholds are combined with
the explicit smallness threshold; no eventual witness is selected. -/
def wordMassThreshold (d : MStarDataDiv a) (B : ℕ) (C mass : ℝ) : ℝ :=
  max mass (max (arithmeticMassThreshold d B) (exp (wordNuThreshold C)))

theorem wordBudgetConstant_pos (C : ℝ) : 0 < wordBudgetConstant C := by
  have h : 2 ≤ wordBudgetConstant C := le_max_left _ _
  linarith

theorem naturalWordConstant_pos (C : ℝ) : 0 < naturalWordConstant C := by
  have h := wordBudgetConstant_pos C
  unfold naturalWordConstant
  positivity

theorem effectiveWordConstant_pos (C : ℝ) : 0 < effectiveWordConstant C := by
  unfold effectiveWordConstant
  linarith [naturalWordConstant_pos C]

theorem wordNuThreshold_ge_exp_one (C : ℝ) : exp 1 ≤ wordNuThreshold C :=
  le_max_left _ _

theorem wordNuThreshold_ge_monotonicity (C : ℝ) :
    rateMonotonicityThreshold ≤ wordNuThreshold C :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The literal mean budget is small at every logarithmic mass past
the displayed threshold. -/
theorem word_budget_small_at {C x : ℝ} (hx : wordNuThreshold C ≤ x) :
    wordBudgetConstant C * budgetWeight x ≤ (1 / 216 : ℝ) ∧
      budgetWeight x ≤ (1 / 4 : ℝ) := by
  have ht : weightedBudgetThreshold (108 * wordBudgetConstant C) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hh := (weighted_budget_le_half_at ht).2
  have hx1 : 1 ≤ x :=
    (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans
      ((wordNuThreshold_ge_exp_one C).trans hx)
  have hW := budgetWeight_nonneg hx1
  have hM : 2 ≤ wordBudgetConstant C := le_max_left _ _
  have hsmall : wordBudgetConstant C * budgetWeight x ≤ (1 / 216 : ℝ) := by
    nlinarith only [hh]
  exact ⟨hsmall, by nlinarith [mul_le_mul_of_nonneg_right hM hW]⟩

theorem nu_ge_wordThreshold (d : MStarDataDiv a) (B Y : ℕ) (C mass : ℝ)
    (hmass : wordMassThreshold d B C mass ≤ lambda d Y) :
    wordNuThreshold C ≤ nu d Y := by
  have hh : exp (wordNuThreshold C) ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have hlog := log_le_log (exp_pos (wordNuThreshold C)) hh
  simpa only [log_exp, nu, activeNu] using hlog

end LambertDigits.Rates.Effective
