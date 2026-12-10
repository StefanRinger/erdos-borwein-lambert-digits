import LambertDigits.Rates.Effective.LogLogTransfer
import LambertDigits.Rates.Effective.TotalMeanBudget
import LambertDigits.Rates.Effective.Input

/-! # The effective triple-logarithmic rate for the actual series

`cor:rate-loglog`: every constant is a displayed term in the local
growth data, the two finite-type constants, and the supplied lower mass
bound. The complete finite Q1--Q5 proof supplies the prefix estimate.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Rates.Effective
variable {a B : ℕ}

/-- The literal coefficient in `cor:rate-loglog`.
-/
def logLogDataConstant (e : CoefficientData a B) : ℝ :=
  logLogConstant (effectiveWordConstant (rateMeanBudgetConstant a B e.finiteType.kappa))

/-- The required prefix mass, before applying the supplied explicit
lower estimate for the active prime set. -/
def logLogDataMassThreshold (e : CoefficientData a B) : ℝ :=
  prefixMassThreshold e.coefficients B
    (rateMeanBudgetConstant a B e.finiteType.kappa)
    (rateMeanMassThreshold e.coefficients B e.finiteType.kappa e.finiteType.c0)

/-- The fully explicit scale threshold, including the supplied lower
mass coefficient, additive error and starting point. -/
def logLogDataThreshold (e : CoefficientData a B)
    (lower : ActiveMassLowerBound e.coefficients.P₀) : ℝ :=
  lower.rateThreshold (logLogDataMassThreshold e)

theorem logLogDataConstant_pos (e : CoefficientData a B) : 0 < logLogDataConstant e :=
  logLogConstant_pos (effectiveWordConstant_pos _).le

/-- The actual canonical digits satisfy the printed effective
triple-logarithmic rate at every scale past the displayed threshold. -/
theorem actual_series_loglog_rate_of_lower_bound (hB : 2 ≤ B)
    (e : CoefficientData a B) (lower : ActiveMassLowerBound e.coefficients.P₀)
    (n : ℕ) (hn : logLogDataThreshold e lower ≤ (n : ℝ))
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |prefixWordFrequency (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B
      (integerCoefficientSeries e.coefficients.coeff B)) r n w - 1 / (B : ℝ)^r| ≤
        logLogDataConstant e * tripleLogRate n := by
  apply prefix_loglog_rate_of_lower_bound _ e.coefficients.P₀
    (effectiveWordConstant_pos _).le lower ?_ n hn r hr w hw
  intro m hm k hk v hv
  exact prefix_word_rate_of_mass e.coefficients _ hB
    (fun j => LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt (by omega : 0 < B) _ j)
    (rateMeanBudgetConstant a B e.finiteType.kappa)
    (rateMeanMassThreshold e.coefficients B e.finiteType.kappa e.finiteType.c0)
    (mean_entropy_rate_of_mass e.coefficients hB e.finiteType.two_le_kappa
      e.finiteType.c0_pos e.finiteType.lower_bound) m hm k hk v hv

end LambertDigits.Rates.Effective
