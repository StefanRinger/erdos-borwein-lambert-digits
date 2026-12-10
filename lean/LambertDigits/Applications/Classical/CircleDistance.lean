import LambertDigits.Applications.Classical.Definitions
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # The continuous circle test used in the proof of Corollary

Distance on the quotient circle is identified exactly with the existing
real definition `circDist`. No discontinuous choice of representatives
is built into the test on the circle.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace LambertDigits.Applications.Classical

/-- The distance between a point and its image under s iterations of doubling. -/
def circleShiftDistance (s : ℕ) (z : UnitAddCircle) : ℝ :=
  dist ((2 ^ s : ℕ) • z) z

/-- The same test in the existing real model of the circle law. -/
def realShiftIntegral (μ : Measure ℝ) (s : ℕ) : ℝ :=
  ∫ x, LambertDigits.Averages.circDist ((2 : ℝ) ^ s * x) x ∂μ

theorem dist_coe_eq_circDist (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = LambertDigits.Averages.circDist x y := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  rfl

theorem continuous_circleShiftDistance (s : ℕ) : Continuous (circleShiftDistance s) := by
  unfold circleShiftDistance
  exact (continuous_id.nsmul (2 ^ s)).dist continuous_id

theorem circleShiftDistance_coe (s : ℕ) (x : ℝ) :
    circleShiftDistance s (x : UnitAddCircle) =
      LambertDigits.Averages.circDist ((2 : ℝ) ^ s * x) x := by
  unfold circleShiftDistance
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, dist_coe_eq_circDist]
  norm_cast

end LambertDigits.Applications.Classical
