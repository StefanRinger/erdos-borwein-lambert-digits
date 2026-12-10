import LambertDigits.Profiles.Adaptive.SharpnessStageNonNormality

/-! # Every base and both factor counters for the one actual smooth profile -/

noncomputable section
open Real Filter
open scoped Topology Classical

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The genuine
reference gap is fixed by the base and factor count, independently of every
occurrence of that pair in the single stage schedule.
-/
def sharpnessPairGap (B : ℕ) (f : ℕ → ℕ) : ℝ :=
  if h : 2 ≤ B ∧ IsFactorCount f then sharpnessReferenceGap h.1 h.2 else 0

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessPairGapEq {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : IsFactorCount f) :
    sharpnessPairGap B f = sharpnessReferenceGap hB hf := by
  rw [sharpnessPairGap, dif_pos ⟨hB,hf⟩]

/-- Paper: rem:profile-window-sharpness (Remark F.34). The chosen
integer coefficients are nonnormal for every actual base and both actual
factor counters, with no unproved diagonal or arithmetic input.
-/
theorem sharpnessChosenCoefficientsNotNormal (lower : ℕ → ℕ)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f
      (sharpnessCoefficients (sharpnessChosenIntegers lower) (sharpnessChosenRadii lower)
        (sharpnessChosenRadiusPositive lower))) := by
  apply sharpnessDiagonalNotNormal
    (fun B f => profileSeries B f
      (sharpnessCoefficients (sharpnessChosenIntegers lower) (sharpnessChosenRadii lower)
        (sharpnessChosenRadiusPositive lower)))
    sharpnessPairGap (sharpnessChosenSamples lower) sharpnessStageError
    (fun k => by linarith [(sharpnessChosenGood lower k).scaleLarge])
    (sharpnessChosenSamplesLarge lower) sharpnessStageErrorTendsto
    ?_ ?_ f hf B hB
  · intro B hB f hf
    rw [sharpnessPairGapEq hB hf]
    exact (sharpnessReferenceGapSpec hB hf).1
  · intro k
    rw [sharpnessPairGapEq (sharpnessStageBaseLower k) (sharpnessStageCountValid k)]
    exact sharpnessChosenStageNormLower lower k

/-- Paper: rem:profile-window-sharpness (Remark F.34). The literal
floors of the single constructed smooth profile give the required simultaneous
nonnormality in every base for omega and Omega.
-/
theorem sharpnessChosenNotNormal (lower : ℕ → ℕ)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f
      (fun n => ⌊sharpnessActualProfile (sharpnessChosenStarts lower) (n : ℝ)⌋)) := by
  rw [sharpnessActualCoefficients]
  exact sharpnessChosenCoefficientsNotNormal lower hf hB

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessChosenNotNormal
