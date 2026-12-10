import LambertDigits.Profiles.Adaptive.SharpnessStageCoding
import LambertDigits.Profiles.Adaptive.WindowTailMaximum
import LambertDigits.Profiles.Adaptive.ProfileWeyl

/-! # The constructed integer coefficients and their genuine tails -/

noncomputable section
open Real Set Filter
open scoped Topology BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
integer coefficients of the constructed root-coordinate profile.
-/
def sharpnessCoefficients (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (h : ℕ) : ℤ :=
  ⌊sharpnessRootProfile (fun i => (A i : ℝ)) δ hδ (h : ℝ)⌋

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCoefficientsZero (A : ℕ → ℤ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) :
    sharpnessCoefficients A δ hδ 0 = 0 := by
  norm_num [sharpnessCoefficients, sharpnessRootProfile, sharpnessPrimitive]

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCoefficientsNonneg (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 ≤ A n) (h : ℕ) : 0 ≤ sharpnessCoefficients A δ hδ h := by
  apply Int.floor_nonneg.mpr
  have ha : ∀ n, (1 / 8 : ℝ) < A n := by
    intro n
    have hn : (1 : ℝ) ≤ A n := by exact_mod_cast hA n
    linarith
  have hlo := sharpnessPrimitiveLower hδ hsmall ha
    (show 0 ≤ 4 * sqrt (h : ℝ) by positivity)
  change 0 ≤ sharpnessPrimitive (fun i => (A i : ℝ)) δ hδ (4 * sqrt (h : ℝ))
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The coefficient
bound holds uniformly at all natural arguments, including zero.
-/
theorem sharpnessCoefficientsLinearBound (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 ≤ A n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (A n : ℝ) ≤ n + C) (h : ℕ) :
    |(sharpnessCoefficients A δ hδ h : ℝ)| ≤ (26 + 5 * C) * h := by
  by_cases hh : h = 0
  · subst h
    rw [sharpnessCoefficientsZero]
    norm_num
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh)
  have ha : ∀ n, (1 / 8 : ℝ) < A n := by
    intro n
    have hn : (1 : ℝ) ≤ A n := by exact_mod_cast hA n
    linarith
  have hhi := sharpnessRootProfileLinearBound hδ hsmall ha hC hbound hhR
  rw [abs_of_nonneg (by exact_mod_cast sharpnessCoefficientsNonneg A δ hδ hsmall hA h)]
  exact (Int.floor_le _).trans ((le_abs_self _).trans hhi)

/-- Paper: rem:profile-window-sharpness (Remark F.34). The existing
the corresponding statement(d) majorant is supplied without a regular root-window hypothesis.
-/
theorem sharpnessCoefficientsExponentialBound (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 ≤ A n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (A n : ℝ) ≤ n + C) (h : ℕ) :
    |(sharpnessCoefficients A δ hδ h : ℝ)| ≤ (26 + 5 * C) * (2 : ℝ) ^ h := by
  have hp : (h : ℝ) ≤ (2 : ℝ) ^ h := by
    induction h with
    | zero => norm_num
    | succ h ih =>
      have hone : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith
  exact (sharpnessCoefficientsLinearBound A δ hδ hsmall hA hC hbound h).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))

/-- Paper: rem:profile-window-sharpness (Remark F.34). All actual series
tails are absolutely convergent, with one bound independent of future stages.
-/
theorem sharpnessCoefficientSeriesSummable (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 ≤ A n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (A n : ℝ) ≤ n + C)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) (m : ℕ) :
    Summable (fun j : ℕ => (sharpnessCoefficients A δ hδ (f (m + j + 1)) : ℝ) /
      (B : ℝ) ^ (j + 1)) :=
  Window.profileTailSeriesSummable hf (by positivity)
    (sharpnessCoefficientsExponentialBound A δ hδ hsmall hA hC hbound) hB m

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
constructed far tail tends to zero through every real scale by the closed the corresponding statement(d).
-/
theorem sharpnessCoefficientTailDecay (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 ≤ A n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (A n : ℝ) ≤ n + C)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℝ => Window.profileTailMean B f (sharpnessCoefficients A δ hδ)
      Y (Window.length B Y)) atTop (𝓝 0) :=
  Window.profileTailWindowLimit hf (by positivity)
    (sharpnessCoefficientsExponentialBound A δ hδ hsmall hA hC hbound) hB

/-- Paper: rem:profile-window-sharpness (Remark F.34). The true series
orbit is identified modulo integers from the genuine growth bound alone.
-/
theorem profileOrbitPhaseOfGrowth {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h, |(ψ h : ℝ)| ≤ C * (2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (q : ℤ) (m : ℕ) :
    LambertDigits.Digits.Laws.phaseChar ((q : ℝ) * profileOrbit B f ψ m) =
      LambertDigits.Digits.Laws.phaseChar ((q : ℝ) * ((B : ℝ)^m * profileSeries B f ψ)) := by
  have hs := Window.profileTailSeriesSummable hf hC hψ hB 0
  simp only [Nat.zero_add] at hs
  have he := LambertDigits.Averages.fract_pow_mul_additiveSeries_eq
    (B := B) (f := fun n => ψ (f n)) (by omega : B ≠ 0) hs m
  change Int.fract ((B : ℝ)^m * profileSeries B f ψ) = Int.fract (profileOrbit B f ψ m) at he
  calc
    _ = LambertDigits.Digits.Laws.phaseChar ((q : ℝ) * Int.fract (profileOrbit B f ψ m)) :=
      (LambertDigits.Digits.Laws.phaseChar_int_mul_fract q _).symm
    _ = LambertDigits.Digits.Laws.phaseChar ((q : ℝ) * Int.fract ((B : ℝ)^m * profileSeries B f ψ)) := by rw [he]
    _ = _ := LambertDigits.Digits.Laws.phaseChar_int_mul_fract q _

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessCoefficientTailDecay
#print axioms LambertDigits.Profiles.Adaptive.profileOrbitPhaseOfGrowth
