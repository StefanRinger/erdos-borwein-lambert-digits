import LambertDigits.Profiles.Adaptive.SharpnessEnumeration
import LambertDigits.Profiles.Adaptive.SharpnessWeyl
import LambertDigits.Profiles.Adaptive.SharpnessUniformTail
import LambertDigits.Profiles.Adaptive.SharpnessMidpointStages

/-! # Fixed reference data and vanishing costs before choosing each stage scale -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), a fixed positive
reference gap depends only on the repeated base/factor-count pair.
-/
def sharpnessReferenceGap {B : ℕ} (hB : 2 ≤ B) {f : ℕ→ℕ} (hf : IsFactorCount f) : ℝ :=
  Classical.choose (sharpnessReferenceExceptionalScales hf hB)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the chosen
reference gap is positive and survives beyond every prescribed scale.
-/
theorem sharpnessReferenceGapSpec {B : ℕ} (hB : 2 ≤ B) {f : ℕ→ℕ} (hf : IsFactorCount f) :
    0<sharpnessReferenceGap hB hf ∧ ∀X : ℝ,∃Y : ℝ,∃hY : 2 ≤ Y,
      X ≤ Y ∧ sharpnessReferenceGap hB hf ≤
        ‖(Window.sourceSample Y hY).complexMean
          (fun n=>phaseChar ((B : ℝ)^n*profileSeries B f sharpnessReference))‖ :=
  Classical.choose_spec (sharpnessReferenceExceptionalScales hf hB)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the reference
has one fixed exponential coefficient bound before all stage choices.
-/
theorem sharpnessReferenceGrowthExists :
    ∃D : ℝ,0<D ∧ ∀h : ℕ,|(sharpnessReference h : ℝ)| ≤ D*(2 : ℝ)^h := by
  obtain ⟨N,G,s,hK,_⟩ := sharpnessReferenceData
  exact hK.exponentialGrowth

/-- Paper: rem:profile-window-sharpness (Remark F.34), the fixed
reference coefficient bound used by the future-independent tail envelope.
-/
def sharpnessReferenceGrowth : ℝ := Classical.choose sharpnessReferenceGrowthExists

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessReferenceGrowthSpec : 0<sharpnessReferenceGrowth ∧
    ∀h : ℕ,|(sharpnessReference h : ℝ)| ≤ sharpnessReferenceGrowth*(2 : ℝ)^h :=
  Classical.choose_spec sharpnessReferenceGrowthExists

/-- Paper: rem:profile-window-sharpness (Remark F.34), the recorded
finite history determines the exact signed centering before Y is chosen.
-/
def sharpnessRecordedCenter (k start historyMass : ℕ) : ℤ :=
  (historyMass : ℤ)-(sharpnessStageAmplitude k : ℤ)*(start : ℤ)

/-- Paper: rem:profile-window-sharpness (Remark F.34), actual window
lengths diverge and require no constructed-profile data.
-/
theorem sharpnessWindowLengthTendsto {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (Window.length B) atTop atTop :=
  tendsto_atTop.mpr (fun r=>fixedOffsetsEventually hB r)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the original
source cardinality diverges on every real scale.
-/
theorem sharpnessSourceCardTendsto :
    Tendsto (fun Y : ℝ=>((Window.source Y).card : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_
    ((Tendsto.atTop_div_const (by norm_num : (0 : ℝ)<2) tendsto_id))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
  exact Window.sourceCardLower hY

/-- Paper: rem:profile-window-sharpness (Remark F.34), arbitrary
fixed historyMass centering has a vanishing genuine window-tail cost.
-/
theorem sharpnessCenterTailTendsto {B : ℕ} (hB : 2 ≤ B) (z : ℤ) :
    Tendsto (fun Y : ℝ=>|(z : ℝ)|/(B : ℝ)^(Window.length B Y)) atTop (𝓝 0) := by
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ)<B by exact_mod_cast (show 1<B by omega))).comp
      (sharpnessWindowLengthTendsto hB)
  simpa only [Function.comp_def] using hpow.const_div_atTop |(z : ℝ)|

/-- Paper: rem:profile-window-sharpness (Remark F.34), the exact
finite shift of the original arithmetic source has vanishing boundary cost.
-/
theorem sharpnessOrbitShiftTendsto (k : ℕ) :
    Tendsto (fun Y : ℝ=>2*((k : ℝ)+1)/((Window.source Y).card : ℝ)) atTop (𝓝 0) :=
  sharpnessSourceCardTendsto.const_div_atTop _

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessReferenceGapSpec
#print axioms LambertDigits.Profiles.Adaptive.sharpnessCenterTailTendsto
