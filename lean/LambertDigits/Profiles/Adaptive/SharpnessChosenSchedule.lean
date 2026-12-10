import LambertDigits.Profiles.Adaptive.SharpnessScaleSelection
import LambertDigits.Profiles.Adaptive.SharpnessStageMass

/-! # One actual infinite cell sequence with all diagonal sample conditions -/

noncomputable section
open Real Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The only free
input consists of lower thresholds for the derivative comparison.
-/
def sharpnessChosenRecords (lower : ℕ → ℕ) : ℕ → SharpnessStageRecord :=
  sharpnessStageRecords sharpnessStageAmplitude
    (fun k => max (lower k) (sharpnessStageAmplitude k))
    (fun Y => ⌈8 * sqrt (LambertDigits.Arithmetic.Model.PaperParameter.lambda Y)⌉₊)
    SharpnessGoodScale sharpnessGoodScaleExists

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
def sharpnessChosenStarts (lower : ℕ → ℕ) (k : ℕ) : ℕ :=
  (sharpnessChosenRecords lower k).start

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
def sharpnessChosenSamples (lower : ℕ → ℕ) (k : ℕ) : ℝ :=
  (sharpnessChosenRecords lower k).sample

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
integer cell masses are specified before constructing the smooth primitive.
-/
def sharpnessChosenMass (lower : ℕ → ℕ) : ℕ → ℕ :=
  sharpnessStageValues (sharpnessChosenStarts lower) sharpnessStageAmplitude

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
def sharpnessChosenIntegers (lower : ℕ → ℕ) (n : ℕ) : ℤ :=
  sharpnessChosenMass lower n

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
def sharpnessChosenRadii (lower : ℕ → ℕ) : ℕ → ℝ :=
  sharpnessStageValues (sharpnessChosenStarts lower) Sharpness.midpointStageRadius

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenStartsStrictMono (lower : ℕ → ℕ) :
    StrictMono (sharpnessChosenStarts lower) :=
  sharpnessStageRecordsStrictMono _ _ _ _ _

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenStartsGap (lower : ℕ → ℕ) (k : ℕ) :
    sharpnessChosenStarts lower k + 4 ≤ sharpnessChosenStarts lower (k+1) :=
  sharpnessStageRecordsGap _ _ _ _ _ k

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenStartsLower (lower : ℕ → ℕ) (k : ℕ) :
    lower k ≤ sharpnessChosenStarts lower k ∧
      sharpnessStageAmplitude k ≤ sharpnessChosenStarts lower k := by
  have h := sharpnessStageRecordsLower sharpnessStageAmplitude
    (fun k => max (lower k) (sharpnessStageAmplitude k))
    (fun Y => ⌈8 * sqrt (LambertDigits.Arithmetic.Model.PaperParameter.lambda Y)⌉₊)
    SharpnessGoodScale sharpnessGoodScaleExists k
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
next stage begins strictly beyond the complete common source band.
-/
theorem sharpnessChosenBandUpper (lower : ℕ → ℕ) (k : ℕ) :
    8 * sqrt (LambertDigits.Arithmetic.Model.PaperParameter.lambda (sharpnessChosenSamples lower k)) <
      (sharpnessChosenStarts lower (k+1) : ℝ) := by
  have h := sharpnessStageRecordsAfterSample sharpnessStageAmplitude
    (fun k => max (lower k) (sharpnessStageAmplitude k))
    (fun Y => ⌈8 * sqrt (LambertDigits.Arithmetic.Model.PaperParameter.lambda Y)⌉₊)
    SharpnessGoodScale sharpnessGoodScaleExists k
  exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenMassPositive (lower : ℕ → ℕ) (n : ℕ) :
    1 ≤ sharpnessChosenIntegers lower n := by
  change (1 : ℤ) ≤ (sharpnessStageAmplitude (sharpnessStageIndex (sharpnessChosenStarts lower) n) : ℕ)
  unfold sharpnessStageAmplitude
  exact_mod_cast (one_le_pow₀ (show 1 ≤ sharpnessStageBase
    (sharpnessStageIndex (sharpnessChosenStarts lower) n) from
      (by omega : 1 ≤ 2).trans (sharpnessStageBaseLower _)))

/-- Paper: rem:profile-window-sharpness (Remark F.34). The finite
beginning costs exactly the fixed initial amplitude two, independently of all
later thresholds and scales.
-/
theorem sharpnessChosenMassUpper (lower : ℕ → ℕ) (n : ℕ) :
    (sharpnessChosenIntegers lower n : ℝ) ≤ (n : ℝ) + 2 := by
  have h := sharpnessStageMassLinearBound (sharpnessChosenStarts lower)
    sharpnessStageAmplitude (fun k _ => (sharpnessChosenStartsLower lower k).2) n
  have hz : sharpnessStageAmplitude 0 = 2 := by
    norm_num [sharpnessStageAmplitude, sharpnessStageBase]
  rw [hz] at h
  change (sharpnessChosenMass lower n : ℝ) ≤ (n : ℝ) + 2
  exact_mod_cast h

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenRadiusPositive (lower : ℕ → ℕ) (n : ℕ) :
    0 < sharpnessChosenRadii lower n :=
  (Sharpness.midpointStageRadiusBounds _).1

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenRadiusSmall (lower : ℕ → ℕ) (n : ℕ) :
    sharpnessChosenRadii lower n ≤ 1/4 :=
  (Sharpness.midpointStageRadiusBounds _).2

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenMassOnStage (lower : ℕ → ℕ) {k n : ℕ}
    (hl : sharpnessChosenStarts lower k ≤ n)
    (hu : n < sharpnessChosenStarts lower (k+1)) :
    sharpnessChosenIntegers lower n = (sharpnessStageBase k : ℤ)^(k+1) := by
  have h := sharpnessStageValuesOnStage sharpnessStageAmplitude
    (sharpnessChosenStartsStrictMono lower) hl hu
  change sharpnessChosenMass lower n = sharpnessStageAmplitude k at h
  unfold sharpnessChosenIntegers
  rw [h, sharpnessStageAmplitude, Nat.cast_pow]

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenRadiusOnStage (lower : ℕ → ℕ) {k n : ℕ}
    (hl : sharpnessChosenStarts lower k ≤ n)
    (hu : n < sharpnessChosenStarts lower (k+1)) :
    sharpnessChosenRadii lower n = Sharpness.midpointStageRadius k :=
  sharpnessStageValuesOnStage _ (sharpnessChosenStartsStrictMono lower) hl hu

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenMassTendsto (lower : ℕ → ℕ) :
    Tendsto (fun n => (sharpnessChosenIntegers lower n : ℝ)) atTop atTop :=
  sharpnessStageValuesTendsto (sharpnessChosenStartsStrictMono lower)
    sharpnessStageAmplitudeTendsto

/-- Paper: rem:profile-window-sharpness (Remark F.34). Every chosen
scale retains all genuine estimates with its actual final finite cell prefix.
-/
theorem sharpnessChosenGood (lower : ℕ → ℕ) (k : ℕ) :
    SharpnessGoodScale k (sharpnessChosenStarts lower k)
      (∑ i ∈ range (sharpnessChosenStarts lower k), sharpnessChosenMass lower i)
      (sharpnessChosenSamples lower k) :=
  sharpnessStageRecordsActualGood _ _ _ _ _ k

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessChosenSamplesLarge (lower : ℕ → ℕ) (k : ℕ) :
    (k : ℝ) ≤ sharpnessChosenSamples lower k :=
  (sharpnessStageRecordsSampleSpec _ _ _ _ _ k).1

/-- Paper: rem:profile-window-sharpness (Remark F.34). The signed
center appearing in the exact floor identity is the actual recorded center
already used when selecting the scale.
-/
theorem sharpnessChosenCenter (lower : ℕ → ℕ) (k : ℕ) :
    sharpnessStageCenter (sharpnessChosenIntegers lower) (sharpnessChosenStarts lower k)
      ((sharpnessStageBase k : ℤ)^(k+1)) =
    sharpnessRecordedCenter k (sharpnessChosenStarts lower k)
      (∑ i ∈ range (sharpnessChosenStarts lower k), sharpnessChosenMass lower i) := by
  simp only [sharpnessStageCenter, sharpnessChosenIntegers, sharpnessRecordedCenter,
    sharpnessStageAmplitude, Nat.cast_sum, Nat.cast_pow]

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessChosenGood
#print axioms LambertDigits.Profiles.Adaptive.sharpnessChosenMassTendsto
