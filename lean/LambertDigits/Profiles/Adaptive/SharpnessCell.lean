import LambertDigits.Profiles.Adaptive.SharpnessBump
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The positive smooth cell with exactly prescribed integer mass -/

noncomputable section
open Real Set MeasureTheory
open scoped Topology ContDiff

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The common background
agrees to every order at all integer cell boundaries.
-/
def sharpnessBackground (y : ℝ) : ℝ := (1 / 4 : ℝ) * cos (π * y) ^ 2

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
def sharpnessCellVelocity (A δ : ℝ) (hδ : 0 < δ) (y : ℝ) : ℝ :=
  sharpnessBackground y + (A - 1 / 8) * sharpnessBump δ hδ y

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessBackgroundSmooth : ContDiff ℝ ∞ sharpnessBackground := by
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).cos.pow 2)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessBackgroundNonneg (y : ℝ) : 0 ≤ sharpnessBackground y := by
  unfold sharpnessBackground
  positivity

/-- Paper: rem:profile-window-sharpness (Remark F.34). The background
contributes exactly one eighth of the mass in a unit cell.
-/
theorem sharpnessBackgroundCellIntegral :
    ∫ y in (0 : ℝ)..1, sharpnessBackground y = 1 / 8 := by
  unfold sharpnessBackground
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => cos x ^ 2) pi_ne_zero]
  simp only [mul_zero, mul_one, integral_cos_sq, cos_pi, sin_pi, cos_zero, sin_zero,
    mul_zero, sub_zero, zero_add, smul_eq_mul]
  field_simp
  <;> ring

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCellVelocitySmooth (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (sharpnessCellVelocity A δ hδ) :=
  sharpnessBackgroundSmooth.add (contDiff_const.mul (sharpnessBumpSmooth hδ))

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCellVelocityNonneg {A δ : ℝ} (hA : 1 / 8 ≤ A)
    (hδ : 0 < δ) (y : ℝ) : 0 ≤ sharpnessCellVelocity A δ hδ y := by
  exact add_nonneg (sharpnessBackgroundNonneg y)
    (mul_nonneg (sub_nonneg.mpr hA) (sharpnessBumpNonneg hδ y))

/-- Paper: rem:profile-window-sharpness (Remark F.34). The only zero of
the background in the unit cell is covered by the strictly positive bump.
-/
theorem sharpnessCellVelocityPositive {A δ y : ℝ} (hA : 1 / 8 < A)
    (hδ : 0 < δ) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < sharpnessCellVelocity A δ hδ y := by
  unfold sharpnessCellVelocity
  by_cases heq : y = 1 / 2
  · apply add_pos_of_nonneg_of_pos (sharpnessBackgroundNonneg y)
    apply mul_pos (sub_pos.mpr hA) (sharpnessBumpPositive hδ _)
    simpa [heq] using hδ
  · have hcos : cos (π * y) ≠ 0 := by
      rcases lt_or_gt_of_ne heq with hleft | hright
      · apply (cos_pos_of_mem_Ioo _).ne'
        constructor
        · nlinarith [pi_pos, mul_nonneg pi_pos.le hy.1]
        · nlinarith [mul_pos pi_pos (sub_pos.mpr hleft)]
      · apply (cos_neg_of_pi_div_two_lt_of_lt _ _).ne
        · nlinarith [mul_pos pi_pos (sub_pos.mpr hright)]
        · nlinarith [pi_pos, mul_nonneg pi_pos.le (sub_nonneg.mpr hy.2)]
    apply add_pos_of_pos_of_nonneg _
      (mul_nonneg (sub_nonneg.mpr hA.le) (sharpnessBumpNonneg hδ y))
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hcos)

/-- Paper: rem:profile-window-sharpness (Remark F.34). The prescribed mass
is proved for the actual normalized smooth function.
-/
theorem sharpnessCellVelocityIntegral (A : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ < 1 / 2) :
    ∫ y in (0 : ℝ)..1, sharpnessCellVelocity A δ hδ y = A := by
  unfold sharpnessCellVelocity
  have hb : Continuous (fun y : ℝ => (A - 1 / 8) * sharpnessBump δ hδ y) :=
    continuous_const.mul (sharpnessBumpSmooth hδ).continuous
  rw [intervalIntegral.integral_add
    (sharpnessBackgroundSmooth.continuous.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, sharpnessBackgroundCellIntegral,
    sharpnessBumpCellIntegral hδ hsmall]
  ring

/-- Paper: rem:profile-window-sharpness (Remark F.34). A cell begins at a
half-integer and ends at that half-integer plus the prescribed mass.
-/
def sharpnessCellPrimitive (A δ : ℝ) (hδ : 0 < δ) (y : ℝ) : ℝ :=
  1 / 2 + ∫ u in (0 : ℝ)..y, sharpnessCellVelocity A δ hδ u

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCellPrimitiveHasDeriv (A : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    HasDerivAt (sharpnessCellPrimitive A δ hδ)
      (sharpnessCellVelocity A δ hδ y) y := by
  have hc := (sharpnessCellVelocitySmooth A hδ).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCellPrimitiveSmooth (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (sharpnessCellPrimitive A δ hδ) := by
  apply contDiff_infty_iff_deriv.mpr
  constructor
  · intro y
    exact (sharpnessCellPrimitiveHasDeriv A hδ y).differentiableAt
  · have hd : deriv (sharpnessCellPrimitive A δ hδ) =
        sharpnessCellVelocity A δ hδ := by
      funext y
      exact (sharpnessCellPrimitiveHasDeriv A hδ y).deriv
    rw [hd]
    exact sharpnessCellVelocitySmooth A hδ

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCellPrimitiveEndpoints (A : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ < 1 / 2) :
    sharpnessCellPrimitive A δ hδ 0 = 1 / 2 ∧
      sharpnessCellPrimitive A δ hδ 1 = A + 1 / 2 := by
  constructor
  · simp [sharpnessCellPrimitive]
  · rw [sharpnessCellPrimitive, sharpnessCellVelocityIntegral A hδ hsmall]
    ring

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessCellVelocityPositive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessCellVelocityIntegral
#print axioms LambertDigits.Profiles.Adaptive.sharpnessCellPrimitiveSmooth
