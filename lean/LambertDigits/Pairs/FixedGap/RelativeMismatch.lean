import LambertDigits.Pairs.FixedGap.MismatchBound
import LambertDigits.Pairs.FixedGap.ProgressionLaw

/-! # Relative truncation with the cuts fixed before the scale limit -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:sg-mark-split (Equation C.16), the corresponding statement proves the exact
relative mark cutoff estimate, with y,k fixed before u tends to infinity.
-/
theorem relativeMarkMismatchFromProgressions (hProgressions : UniformProgressionLaw) :
    RelativeMarkMismatch := by
  intro c t d b hb m y k _hS _hk h _hh ε hε
  obtain ⟨C, hC, hbudget⟩ := mismatchMassBudget hProgressions d b hb m y k h
  have hfour : Tendsto (fun u : ℝ => 2 / LambertDigits.Correlation.Interface.lam u ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambdaTendstoAtTop)
  have hrate : Tendsto
      (fun u => C*relativeErrorRate u*markCutoffError y k + 2/LambertDigits.Correlation.Interface.lam u^4)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_add] using
      ((relativeErrorRateTendsto.const_mul C).mul_const (markCutoffError y k)).add hfour
  filter_upwards [hbudget, centralMassReciprocalBound,
    lambdaTendstoAtTop.eventually_gt_atTop 0,
    hrate.eventually (ge_mem_nhds hε)] with u hbudgetu hp hlam herr
  have hlarge : 2 / LambertDigits.Correlation.Interface.lam u ^ 5 ≤
      centralMass u * (2/LambertDigits.Correlation.Interface.lam u^4) := by
    calc
      _ = (1/LambertDigits.Correlation.Interface.lam u) * (2/LambertDigits.Correlation.Interface.lam u^4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  calc
    markMismatchMass d b m y k h u ≤
        centralMass u*(1+C*relativeErrorRate u)*markCutoffError y k +
          2/LambertDigits.Correlation.Interface.lam u^5 := hbudgetu
    _ ≤ centralMass u*(1+C*relativeErrorRate u)*markCutoffError y k +
        centralMass u*(2/LambertDigits.Correlation.Interface.lam u^4) := add_le_add le_rfl hlarge
    _ = centralMass u*markCutoffError y k +
        centralMass u*(C*relativeErrorRate u*markCutoffError y k+2/LambertDigits.Correlation.Interface.lam u^4) := by ring
    _ ≤ centralMass u*markCutoffError y k + centralMass u*ε :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (centralMassPositive u).le)
    _ = centralMass u*(markCutoffError y k+ε) := by ring

/-- Paper: eq:sg-mark-split (Equation C.16), the relative
mark-cutoff estimate from the fully active AS theorem alone. -/
theorem relativeMarkMismatch (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) : RelativeMarkMismatch :=
  relativeMarkMismatchFromProgressions (uniformProgressionLaw hAS)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.relativeMarkMismatch
