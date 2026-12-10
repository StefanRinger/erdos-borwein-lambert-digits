import LambertDigits.Profiles.Adaptive.SharpnessScaleParameters
import LambertDigits.Profiles.Adaptive.SharpnessStageOccupancy
import LambertDigits.Profiles.Adaptive.SharpnessStageEvents

/-! # Actual exceptional scales chosen before all future stages -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws
open LambertDigits.Arithmetic.Model.PaperParameter (lambda)
open LambertDigits.Arithmetic.Model.ModelImport (Offset)
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), every finite
condition required of Y_k after its true start and integer historyMass are known.
No constructed coefficient sequence or future stage occurs in these fields.
-/
structure SharpnessGoodScale (k start historyMass : ℕ) (Y : ℝ) : Prop where
  scaleLarge : 10 ≤ Y
  windowLong : 2*(k+1) ≤ Window.length (sharpnessStageBase k) Y
  referenceLower :
    sharpnessReferenceGap (sharpnessStageBaseLower k) (sharpnessStageCountValid k) ≤
      ‖(Window.sourceSample Y (by linarith [scaleLarge])).complexMean
        (fun n=>phaseChar ((sharpnessStageBase k : ℝ)^n*
          profileSeries (sharpnessStageBase k) (sharpnessStageCount k) sharpnessReference))‖
  rootLower : 2*(start : ℝ)<4*sqrt (lambda Y)
  sourceStage : ∀n : ℕ,Window.commonEvent (sharpnessStageBase k) (sharpnessStageCount k) 1 Y n →
    ∀j : Offset (Window.offsets (sharpnessStageBase k) Y),
      (start : ℝ) ≤ 4*sqrt (sharpnessStageCount k (n+j.val) : ℝ) ∧
      4*sqrt (sharpnessStageCount k (n+j.val) : ℝ)<8*sqrt (lambda Y)
  goodLoss : 1-sampleEvent (Window.sourceSample Y (by linarith [scaleLarge]))
    (sharpnessGoodEvent (sharpnessStageCount k)
      (Window.commonEvent (sharpnessStageBase k) (sharpnessStageCount k) 1 Y)
      (Sharpness.midpointStageRadius k) (2*(k+1))) ≤
      Sharpness.midpointStageError k+2/((k : ℝ)+1)
  constructedTail : uniformProfileTailEnvelope (sharpnessStageBase k) 36 Y ≤ 1/((k : ℝ)+1)
  referenceTail : (sharpnessStageAmplitude k : ℝ)*
    uniformProfileTailEnvelope (sharpnessStageBase k) sharpnessReferenceGrowth Y ≤ 1/((k : ℝ)+1)
  centerTail : |(sharpnessRecordedCenter k start historyMass : ℝ)|/
    (sharpnessStageBase k : ℝ)^(Window.length (sharpnessStageBase k) Y) ≤ 1/((k : ℝ)+1)
  orbitShift : 2*((k : ℝ)+1)/((Window.source Y).card : ℝ) ≤ 1/((k : ℝ)+1)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
exceptional-reference scales meet all finitely many true source, tail and
history conditions. Every later stage remains completely unspecified.
-/
theorem sharpnessGoodScaleExists (k start historyMass : ℕ) (X : ℝ) :
    ∃Y : ℝ,X ≤ Y ∧ SharpnessGoodScale k start historyMass Y := by
  have hB := sharpnessStageBaseLower k
  have hf := sharpnessStageCountValid k
  let ε : ℝ := 1/((k : ℝ)+1)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hrefTail : Tendsto (fun Y : ℝ=>(sharpnessStageAmplitude k : ℝ)*
      uniformProfileTailEnvelope (sharpnessStageBase k) sharpnessReferenceGrowth Y)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (uniformProfileTailEnvelopeTendsto hB sharpnessReferenceGrowth).const_mul
        (sharpnessStageAmplitude k : ℝ)
  have hregular : ∀ᶠY : ℝ in atTop,∀hY : 2 ≤ Y,
      sharpnessReferenceGap hB hf ≤
        ‖(Window.sourceSample Y hY).complexMean (fun n=>phaseChar ((sharpnessStageBase k : ℝ)^n*
          profileSeries (sharpnessStageBase k) (sharpnessStageCount k) sharpnessReference))‖ →
      SharpnessGoodScale k start historyMass Y := by
    filter_upwards [eventually_ge_atTop (10 : ℝ),fixedOffsetsEventually hB (2*(k+1)),
      Sharpness.commonEventRootBandEventually (B:=sharpnessStageBase k) hf start,
      Sharpness.midpointStageEventEventually hB hf k,
      Window.commonMassBounds hB hf (by norm_num : (0 : ℝ)<1),
      (Window.commonLossTendsto (sharpnessStageBase k) (by norm_num : (0 : ℝ)<1)).eventually (ge_mem_nhds hε),
      (uniformProfileTailEnvelopeTendsto hB 36).eventually (ge_mem_nhds hε),
      hrefTail.eventually (ge_mem_nhds hε),
      (sharpnessCenterTailTendsto hB (sharpnessRecordedCenter k start historyMass)).eventually (ge_mem_nhds hε),
      (sharpnessOrbitShiftTendsto k).eventually (ge_mem_nhds hε)]
      with Y hlarge hlong hband hmid hmass hcommon htail href hcenter hshift
    intro hY hRef
    obtain ⟨hYm,hmid⟩ := hmid
    refine ⟨hlarge,hlong,hRef,hband.1,hband.2,?_,htail,href,hcenter,hshift⟩
    have hg := sharpnessGoodEventLoss (Window.sourceSample Y hY) (sharpnessStageCount k)
      (Window.commonEvent (sharpnessStageBase k) (sharpnessStageCount k) 1 Y)
      (Sharpness.midpointStageRadius k) (2*(k+1))
    have he : sampleEvent (Window.sourceSample Y hY)
        (Window.commonEvent (sharpnessStageBase k) (sharpnessStageCount k) 1 Y) =
        Window.commonMass (sharpnessStageBase k) (sharpnessStageCount k) 1 Y :=
      sampleEventUniform (Window.source Y) (Window.sourceNonempty hY) _
    rw [he] at hg
    have hm := hmid (1/2)
    have hε0 := hε.le
    dsimp only [ε] at hcommon hε0
    rw [show 2/((k : ℝ)+1)=2*(1/((k : ℝ)+1)) by ring]
    linarith [hmass.1]
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hregular
  obtain ⟨Y,hY,hlarge,hRef⟩ := (sharpnessReferenceGapSpec hB hf).2 (max X Y₀)
  refine ⟨Y,(le_max_left _ _).trans hlarge,?_⟩
  exact hY₀ Y ((le_max_right _ _).trans hlarge) hY hRef

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessGoodScaleExists
