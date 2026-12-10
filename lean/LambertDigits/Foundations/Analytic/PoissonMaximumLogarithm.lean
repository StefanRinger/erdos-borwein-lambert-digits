import LambertDigits.Foundations.Analytic.PoissonMaximumAtom
import LambertDigits.Resonance.Geometry.IndependentFoundation.Resonant.PoissonModeLower

/-! The logarithm of the maximum Poisson atom.
The lower mode estimate is supplied by the mode module and used by
LambertDigits.Foundations.Analytic.PoissonEstimates.poissonLocalAtom.
poissonWeight and `LambertDigits.Arithmetic.Model.poissonMass` have the same
formula. This module gives the scalar logarithmic consequences.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the actual maximum has the existing lower Stirling order. -/
theorem poissonMaximumAtomLowerEventually :
    ∀ᶠ μ : ℝ in atTop,
      (1 / (2 * Real.sqrt (2 * Real.pi))) / Real.sqrt μ ≤ poissonMaximumAtom μ := by
  filter_upwards [LambertDigits.Digits.Foundation.Resonant.poisson_mode_lower_eventually
    (by norm_num : (0 : ℝ) < 1 / 2)] with μ hmode
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)] at hmode
  change (1 - 1 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * Real.sqrt μ) ≤
    poissonMaximumAtom μ at hmode
  convert hmode using 1 <;> ring

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), two true atom bounds give a bounded logarithmic remainder,
also after multiplying the atom by any fixed positive factor. -/
theorem inverseAtomLogarithmDeviationBound {μ e lo hi a : ℝ}
    (hμ : 0 < μ) (hlo : 0 < lo) (hhi : 0 < hi) (ha : 0 < a)
    (hel : lo / Real.sqrt μ ≤ e) (heu : e ≤ hi / Real.sqrt μ) :
    |Real.log (1 / (a * e)) - Real.log μ / 2| ≤
      |Real.log a| + |Real.log lo| + |Real.log hi| := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have he : 0 < e := (div_pos hlo hs).trans_le hel
  have hl := Real.log_le_log (div_pos hlo hs) hel
  have hu := Real.log_le_log he heu
  rw [Real.log_div hlo.ne' hs.ne', Real.log_sqrt hμ.le] at hl
  rw [Real.log_div hhi.ne' hs.ne', Real.log_sqrt hμ.le] at hu
  rw [one_div, Real.log_inv, Real.log_mul ha.ne' he.ne']
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log a),
    neg_abs_le (Real.log lo), le_abs_self (Real.log lo),
    neg_abs_le (Real.log hi), le_abs_self (Real.log hi),
    abs_nonneg (Real.log a), abs_nonneg (Real.log lo), abs_nonneg (Real.log hi)]

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), log of the inverse actual maximum is half log(mu), up
to a bounded remainder, uniformly over all sufficiently large real means. -/
theorem poissonMaximumLogarithmEventuallyBounded (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ μ : ℝ in atTop,
      |Real.log (1 / (a * poissonMaximumAtom μ)) - Real.log μ / 2| ≤ B := by
  let lo : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi))
  refine ⟨|Real.log a| + |Real.log lo| + |Real.log 2|, by positivity, ?_⟩
  filter_upwards [poissonMaximumAtomLowerEventually, eventually_ge_atTop (2 : ℝ)]
    with μ hl hμ
  exact inverseAtomLogarithmDeviationBound (by linarith) (by dsimp [lo]; positivity)
    (by norm_num) ha hl (poissonMaximumAtomLePracticalCap hμ)

#print axioms poissonMaximumAtomLowerEventually
#print axioms inverseAtomLogarithmDeviationBound
#print axioms poissonMaximumLogarithmEventuallyBounded
end LambertDigits.Foundations.Analytic
