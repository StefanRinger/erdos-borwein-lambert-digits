import LambertDigits.Profiles.Adaptive.SharpnessPrimitive

/-! # A whole midpoint bump forces a genuine primitive increment -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual global
velocity dominates each one of its nonnegative cell bumps.
-/
theorem sharpnessVelocityGeBump {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    sharpnessBumpTerm A δ hδ n y ≤ sharpnessVelocity A δ hδ y := by
  by_cases hcell : y ∈ Icc (n : ℝ) ((n : ℝ) + 1)
  · have hu : y - (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hcell.1, hcell.2]
    have he : y = (n : ℝ) + (y - n) := by ring
    conv_rhs => rw [he, sharpnessVelocityOnCell hδ hsmall n hu]
    unfold sharpnessBumpTerm sharpnessCellVelocity
    linarith [sharpnessBackgroundNonneg (y - n)]
  · rw [sharpnessBumpTermZero hδ hsmall n]
    · exact (sharpnessVelocityPositive hδ hsmall hA hy).le
    · simp only [mem_Icc, not_and_or, not_le] at hcell
      exact hcell.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)

/-- Paper: rem:profile-window-sharpness (Remark F.34). Any interval
covering the prescribed bump receives its exact normalized mass.
-/
theorem sharpnessBumpTermIntegral {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (n : ℕ) {a b : ℝ} (ha : a ≤ (n : ℝ) + 1 / 2 - δ n)
    (hb : (n : ℝ) + 1 / 2 + δ n ≤ b) :
    ∫ y in a..b, sharpnessBumpTerm A δ hδ n y = A n - 1 / 8 := by
  unfold sharpnessBumpTerm
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_integral_of_support_subset]
  · rw [integral_sub_right_eq_self, sharpnessBumpIntegral, mul_one]
  · intro y hy
    have habs : |y - (n : ℝ) - 1 / 2| < δ n := by
      by_contra h
      exact hy (sharpnessBumpZero (hδ n) (not_lt.mp h))
    have h := abs_lt.mp habs
    constructor <;> linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). A whole bump
inside an interval gives the mass lower bound used for divergent root increments.
-/
theorem sharpnessPrimitiveIncrementLower {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    (n : ℕ) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ (n : ℝ) + 1 / 2 - δ n)
    (hb : (n : ℝ) + 1 / 2 + δ n ≤ b) :
    A n - 1 / 8 ≤ sharpnessPrimitive A δ hδ b - sharpnessPrimitive A δ hδ a := by
  have hab : a ≤ b := by linarith [hδ n]
  have hc := (sharpnessVelocitySmooth A δ hδ hsmall).continuous
  have he := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) b) (hc.intervalIntegrable (0 : ℝ) a)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab
    ((sharpnessBumpTermSmooth A δ hδ n).continuous.intervalIntegrable a b)
    (hc.intervalIntegrable a b)
    (fun y hy => sharpnessVelocityGeBump hδ hsmall hA n (ha0.trans hy.1))
  rw [sharpnessBumpTermIntegral hδ n ha hb] at hm
  unfold sharpnessPrimitive
  linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessPrimitiveIncrementLower
