import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The genuine narrow smooth bump in the sharpness construction -/

noncomputable section
open Real Set MeasureTheory
open scoped Topology ContDiff

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The support is the
open interval of radius `δ` about the midpoint, with a smaller constant core.
-/
def sharpnessBumpData (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (1 / 2 : ℝ) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual bump has
unit Lebesgue mass, rather than merely an assumed normalization.
-/
def sharpnessBump (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  (sharpnessBumpData δ hδ).normed volume

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessBumpSmooth {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (sharpnessBump δ hδ) :=
  (sharpnessBumpData δ hδ).contDiff_normed

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessBumpNonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ sharpnessBump δ hδ x :=
  (sharpnessBumpData δ hδ).nonneg_normed x

/-- Paper: rem:profile-window-sharpness (Remark F.34). Positivity holds at
every interior point of the prescribed support, including the cosine zero.
-/
theorem sharpnessBumpPositive {δ x : ℝ} (hδ : 0 < δ)
    (hx : |x - 1 / 2| < δ) : 0 < sharpnessBump δ hδ x := by
  change 0 < (sharpnessBumpData δ hδ) x /
    ∫ y, (sharpnessBumpData δ hδ) y
  apply div_pos _ (ContDiffBump.integral_pos _)
  apply ContDiffBump.pos_of_mem_ball
  simpa only [Metric.mem_ball, Real.dist_eq, sharpnessBumpData] using hx

/-- Paper: rem:profile-window-sharpness (Remark F.34). Exact support control.
-/
theorem sharpnessBumpZero {δ x : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ |x - 1 / 2|) : sharpnessBump δ hδ x = 0 := by
  change (sharpnessBumpData δ hδ) x /
    (∫ y, (sharpnessBumpData δ hδ) y) = 0
  rw [ContDiffBump.zero_of_le_dist _ (by simpa [Real.dist_eq, sharpnessBumpData] using hx)]
  exact zero_div _

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessBumpIntegral {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, sharpnessBump δ hδ x = 1 :=
  (sharpnessBumpData δ hδ).integral_normed

/-- Paper: rem:profile-window-sharpness (Remark F.34). All the mass lies
strictly inside the unit cell whenever its prescribed radius is below one half.
-/
theorem sharpnessBumpCellIntegral {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 2) :
    ∫ x in (0 : ℝ)..1, sharpnessBump δ hδ x = 1 := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact sharpnessBumpIntegral hδ
  · intro x hx
    have habs : |x - 1 / 2| < δ := by
      by_contra h
      exact hx (sharpnessBumpZero hδ (not_lt.mp h))
    have hb := abs_lt.mp habs
    constructor <;> linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessBumpSmooth
#print axioms LambertDigits.Profiles.Adaptive.sharpnessBumpCellIntegral
