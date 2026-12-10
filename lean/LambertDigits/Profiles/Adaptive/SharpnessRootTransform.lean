import LambertDigits.Profiles.Adaptive.SharpnessIncrement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The actual root-coordinate profile and its divergent increments -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The literal
coordinate substitution used in the construction.
-/
def sharpnessRootProfile (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (x : ℝ) : ℝ :=
  sharpnessPrimitive A δ hδ (4 * sqrt x)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessRootProfileHasDeriv (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sharpnessRootProfile A δ hδ)
      (sharpnessVelocity A δ hδ (4 * sqrt x) * (4 * (1 / (2 * sqrt x)))) x :=
  (sharpnessPrimitiveHasDeriv A δ hδ hsmall _).comp x
    ((hasDerivAt_sqrt hx.ne').const_mul 4)

/-- Paper: rem:profile-window-sharpness (Remark F.34). Smoothness on
the actual positive real domain requires no assumption at the square-root origin.
-/
theorem sharpnessRootProfileSmooth (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) :
    ContDiffOn ℝ ∞ (sharpnessRootProfile A δ hδ) (Ioi (0 : ℝ)) := by
  intro x hx
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ => sqrt y) x := contDiffAt_sqrt hx.ne'
  exact ((sharpnessPrimitiveSmooth A δ hδ hsmall).contDiffAt.comp x
    (contDiffAt_const.mul hs)).contDiffWithinAt

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
root-coordinate profile has positive derivative on its positive domain.
-/
theorem sharpnessRootProfileDerivativePositive {A δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 / 8 < A n) {x : ℝ} (hx : 0 < x) :
    0 < deriv (sharpnessRootProfile A δ hδ) x := by
  rw [(sharpnessRootProfileHasDeriv A δ hδ hsmall hx).deriv]
  apply mul_pos (sharpnessVelocityPositive hδ hsmall hA (by positivity))
  positivity

/-- Paper: rem:profile-window-sharpness (Remark F.34). The linear
majorant is independent of every future stage once A(n)≤n+C is imposed.
-/
theorem sharpnessRootProfileLinearBound {A δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 / 8 < A n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, A n ≤ n + C) {x : ℝ} (hx : 1 ≤ x) :
    |sharpnessRootProfile A δ hδ x| ≤ (26 + 5 * C) * x := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hs : 1 ≤ sqrt x := by simpa using sqrt_le_sqrt hx
  have hsq := sq_sqrt hx0
  have hlo := sharpnessPrimitiveLower hδ hsmall hA
    (show 0 ≤ 4 * sqrt x by positivity)
  have hhi := sharpnessPrimitiveUpper hδ hsmall hA hC hbound
    (show 0 ≤ 4 * sqrt x by positivity)
  unfold sharpnessRootProfile
  rw [abs_of_nonneg (by linarith)]
  have hmul : (4 * sqrt x + 1) * (4 * sqrt x + 1 + C) ≤ 5 * (5 + C) * x := by
    calc
      _ ≤ (5 * sqrt x) * ((5 + C) * sqrt x) := by
        apply mul_le_mul
        · linarith
        · nlinarith [mul_nonneg hC (sub_nonneg.mpr hs)]
        · positivity
        · positivity
      _ = 5 * (5 + C) * (sqrt x) ^ 2 := by ring
      _ = _ := by rw [hsq]
  nlinarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). A root-length
x interval has enough y length to cover one whole narrow midpoint bump.
-/
theorem sharpnessRootWindowLength {x : ℝ} (hx : 1 ≤ x) :
    4 * sqrt x + 3 / 2 ≤ 4 * sqrt (x + sqrt x) := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hs : 1 ≤ sqrt x := by simpa using sqrt_le_sqrt hx
  have ht : 0 ≤ x + sqrt x := by positivity
  have hsq := sq_sqrt hx0
  have hsq' := sq_sqrt ht
  have hp := sqrt_nonneg (x + sqrt x)
  nlinarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The selected
cell index tends to infinity with the original real x scale.
-/
def sharpnessRootCell (x : ℝ) : ℕ := ⌈4 * sqrt x - 1 / 4⌉₊

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessRootCellTendsto : Tendsto sharpnessRootCell atTop atTop := by
  change Tendsto (fun x : ℝ => ⌈4 * sqrt x - 1 / 4⌉₊) atTop atTop
  apply tendsto_nat_ceil_atTop.comp
  have h := tendsto_atTop_add_const_right atTop (- (1 / 4 : ℝ))
    (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  simpa only [sub_eq_add_neg] using h

/-- Paper: rem:profile-window-sharpness (Remark F.34). Exact mass
lower bound for each real root interval, with the actual chosen cell.
-/
theorem sharpnessRootIncrementLower {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n ≤ 1 / 4) (hA : ∀ n, 1 / 8 < A n)
    {x : ℝ} (hx : 1 ≤ x) :
    A (sharpnessRootCell x) - 1 / 8 ≤
      sharpnessRootProfile A δ hδ (x + sqrt x) - sharpnessRootProfile A δ hδ x := by
  have hs : 1 ≤ sqrt x := by simpa using sqrt_le_sqrt hx
  have hnlo := Nat.le_ceil (4 * sqrt x - 1 / 4)
  have hnhi := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * sqrt x - 1 / 4)).le
  have hwin := sharpnessRootWindowLength hx
  have hd := hsmall (sharpnessRootCell x)
  dsimp [sharpnessRootCell] at hd
  apply sharpnessPrimitiveIncrementLower hδ (fun n => by linarith [hsmall n])
    hA (sharpnessRootCell x) (by positivity)
  · dsimp [sharpnessRootCell] at hnlo ⊢
    linarith
  · dsimp [sharpnessRootCell] at hnhi ⊢
    linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). Divergent cell
masses force divergent root increments without any assumption on their derivatives.
-/
theorem sharpnessRootIncrementsDiverge {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n ≤ 1 / 4) (hA : ∀ n, 1 / 8 < A n)
    (hdiv : Tendsto A atTop atTop) :
    Tendsto (fun x : ℝ => sharpnessRootProfile A δ hδ (x + sqrt x) -
      sharpnessRootProfile A δ hδ x) atTop atTop := by
  have hd : Tendsto (fun x : ℝ => A (sharpnessRootCell x) - 1 / 8) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atTop_add_const_right atTop (- (1 / 8 : ℝ)) (hdiv.comp sharpnessRootCellTendsto)
  apply tendsto_atTop_mono' atTop _ hd
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact sharpnessRootIncrementLower hδ hsmall hA hx

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessRootProfileLinearBound
#print axioms LambertDigits.Profiles.Adaptive.sharpnessRootIncrementsDiverge
