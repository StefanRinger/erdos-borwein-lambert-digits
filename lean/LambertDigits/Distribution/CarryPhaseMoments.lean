import LambertDigits.Applications.Extensions.D4ParityBias
import LambertDigits.Applications.Extensions.D4FullMoment

/-! Closed assembly of both exact the corresponding statement(a) arithmetic providers.
-/
noncomputable section
open LambertDigits.Applications.Extensions
namespace LambertDigits.Distribution

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the actual full
source-phase masses after both arithmetic cutoffs have been removed.
-/
theorem d4ParityMassDifference :
    d4ParityMass 0 - d4ParityMass 1 ≤ -(1 / 9 : ℝ) := by
  simpa only [neg_div] using LambertDigits.Applications.Extensions.d4ParityMassDifferenceLe

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the full true
odd-mark moment, with summability explicit and the literal strict bound.
-/
theorem d4FullMarkMoment :
    Summable (fun u : ℕ => (u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1)) ∧
      0 ≤ d4MarkMoment ∧ d4MarkMoment < 1762 :=
  LambertDigits.Applications.Extensions.d4FullMarkMomentBound

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), discharge of
the named arithmetic moment contract used by the Fourier-tail step.
-/
theorem d4FullMarkMomentBound : D4FullMarkMomentBound d4MarkDensity :=
  LambertDigits.Applications.Extensions.d4FullMarkMomentBound

end LambertDigits.Distribution
