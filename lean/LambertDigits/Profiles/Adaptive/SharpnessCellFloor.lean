import LambertDigits.Profiles.Adaptive.SharpnessCell
import Mathlib.Algebra.Order.Floor.Ring

/-! # Exact floor coding outside the midpoint bump -/

noncomputable section
open Real Set MeasureTheory
open scoped Topology ContDiff

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The background
primitive stays between zero and one eighth throughout a unit cell.
-/
theorem sharpnessBackgroundPartialBounds {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∫ u in (0 : ℝ)..y, sharpnessBackground u ∧
      (∫ u in (0 : ℝ)..y, sharpnessBackground u) ≤ 1 / 8 := by
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall hy.1 sharpnessBackgroundNonneg
  · rw [← sharpnessBackgroundCellIntegral]
    exact intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Filter.Eventually.of_forall sharpnessBackgroundNonneg)
      (sharpnessBackgroundSmooth.continuous.intervalIntegrable _ _)

/-- Paper: rem:profile-window-sharpness (Remark F.34). Before the bump,
its actual integral is exactly zero.
-/
theorem sharpnessBumpPartialLeft {δ y : ℝ} (hδ : 0 < δ)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2 - δ) :
    ∫ u in (0 : ℝ)..y, sharpnessBump δ hδ u = 0 := by
  calc
    _ = ∫ _u in (0 : ℝ)..y, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hy0] at hu
      apply sharpnessBumpZero hδ
      have hle : u - 1 / 2 ≤ 0 := by linarith [hu.2]
      rw [abs_of_nonpos hle]
      linarith [hu.2]
    _ = 0 := by simp

/-- Paper: rem:profile-window-sharpness (Remark F.34). After the bump,
its actual integral is exactly one.
-/
theorem sharpnessBumpPartialRight {δ y : ℝ} (hδ : 0 < δ)
    (hsmall : δ < 1 / 2) (hy : 1 / 2 + δ ≤ y) :
    ∫ u in (0 : ℝ)..y, sharpnessBump δ hδ u = 1 := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact sharpnessBumpIntegral hδ
  · intro u hu
    have habs : |u - 1 / 2| < δ := by
      by_contra h
      exact hu (sharpnessBumpZero hδ (not_lt.mp h))
    have hb := abs_lt.mp habs
    constructor <;> linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). Exact separation of
the fixed background and the normalized bump.
-/
theorem sharpnessCellPrimitiveSplit (A : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    sharpnessCellPrimitive A δ hδ y =
      1 / 2 + (∫ u in (0 : ℝ)..y, sharpnessBackground u) +
        (A - 1 / 8) * ∫ u in (0 : ℝ)..y, sharpnessBump δ hδ u := by
  unfold sharpnessCellPrimitive sharpnessCellVelocity
  have hb : Continuous (fun u : ℝ => (A - 1 / 8) * sharpnessBump δ hδ u) :=
    continuous_const.mul (sharpnessBumpSmooth hδ).continuous
  rw [intervalIntegral.integral_add
    (sharpnessBackgroundSmooth.continuous.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

/-- Paper: rem:profile-window-sharpness (Remark F.34). The left side of
the midpoint bump has floor zero in the half-integer normalization.
-/
theorem sharpnessCellFloorLeft (A : ℤ) {δ y : ℝ} (hδ : 0 < δ)
    (hy : y ∈ Icc (0 : ℝ) 1) (hleft : y ≤ 1 / 2 - δ) :
    ⌊sharpnessCellPrimitive (A : ℝ) δ hδ y⌋ = 0 := by
  have hb := sharpnessBackgroundPartialBounds hy
  rw [sharpnessCellPrimitiveSplit, sharpnessBumpPartialLeft hδ hy.1 hleft]
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor <;> linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The right side of
the midpoint bump has floor exactly the prescribed integer mass.
-/
theorem sharpnessCellFloorRight (A : ℤ) {δ y : ℝ} (hδ : 0 < δ)
    (hsmall : δ < 1 / 2) (hy : y ∈ Icc (0 : ℝ) 1)
    (hright : 1 / 2 + δ ≤ y) :
    ⌊sharpnessCellPrimitive (A : ℝ) δ hδ y⌋ = A := by
  have hb := sharpnessBackgroundPartialBounds hy
  rw [sharpnessCellPrimitiveSplit, sharpnessBumpPartialRight hδ hsmall hright]
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The exact reference
profile coding on one cell; no floor identity is assumed.
-/
theorem sharpnessCellFloorOutside (A : ℤ) {δ y : ℝ} (hδ : 0 < δ)
    (hsmall : δ < 1 / 2) (hy : y ∈ Icc (0 : ℝ) 1)
    (hout : δ ≤ |y - 1 / 2|) :
    ⌊sharpnessCellPrimitive (A : ℝ) δ hδ y⌋ = A * ⌊y + 1 / 2⌋ := by
  rcases le_total y (1 / 2) with hleft | hright
  · have hdist : y ≤ 1 / 2 - δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hleft)] at hout
      linarith
    rw [sharpnessCellFloorLeft A hδ hy hdist]
    have hf : ⌊y + 1 / 2⌋ = (0 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      constructor <;> norm_num <;> linarith [hy.1]
    rw [hf, mul_zero]
  · have hdist : 1 / 2 + δ ≤ y := by
      rw [abs_of_nonneg (sub_nonneg.mpr hright)] at hout
      linarith
    rw [sharpnessCellFloorRight A hδ hsmall hy hdist]
    have hf : ⌊y + 1 / 2⌋ = (1 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      constructor <;> norm_num <;> linarith [hy.2]
    rw [hf, mul_one]

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessCellFloorOutside
