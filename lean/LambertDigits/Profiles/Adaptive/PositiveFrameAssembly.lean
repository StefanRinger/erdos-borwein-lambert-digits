import LambertDigits.Profiles.Adaptive.PositiveFrameFamily
import LambertDigits.Profiles.Adaptive.PositiveFrameAtoms
import LambertDigits.Profiles.Adaptive.PositiveFrameSource
import LambertDigits.Profiles.Adaptive.PositiveFrameGain
import LambertDigits.Profiles.Adaptive.PositiveFrameRecovery

/-! # The complete literal frame instance for Proposition
-/
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy PositiveFramework
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), all hypotheses of the general
itinerary frame, on the one genuine coupled arithmetic source at every scale.
No atom, entropy, remainder, recovery or gain condition remains as an assumption.
-/
theorem positiveFrameHypotheses
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    (positiveFrameFamily ψ f B c Γ s).Assumptions (Measure.dirac ()) Set.univ := by
  let F := positiveFrameFamily ψ f B c Γ s
  have hscale := positiveFrameFamilyScaleEventually hK hs hB f
  have hint := positiveFrameFamilyIntegrability ψ f B c Γ s (Measure.dirac ())
  have hrest : Tendsto (fun Y => (F.scale Y).meanRemainderEntropy /
      ((F.scale Y).M * (F.scale Y).ell : ℝ)) atTop (𝓝 0) := by
    apply (fullRestAPCostTendsto hK hs hB hf).congr'
    filter_upwards [hscale,readScaleEventually hK hs] with Y hY hN
    obtain ⟨C,hC⟩ := hY
    dsimp only [F]
    rw [hC]
    exact (positiveFrameRestCost ψ f B c Γ s Y hN C).symm
  have hrecovery : Tendsto (fun Y => (F.scale Y).reconstructionCost
      (Measure.dirac ()) F.a / ((F.scale Y).M * (F.scale Y).ell : ℝ)) atTop (𝓝 0) := by
    apply (normalizedRecoveryCostTendsto hf hK hs hB).congr'
    filter_upwards [hscale,readScaleEventually hK hs,primeWindowAboveDilation hK hs]
      with Y hY hN hP
    obtain ⟨C,hC⟩ := hY
    dsimp only [F]
    rw [hC]
    exact (positiveFrameRecoveryCost (ψ := ψ) (c := c) (Γ := Γ) hf hN hP C).symm
  refine {
    unbounded := ?_
    h_pos := positiveFrameFamilyEntropyRatePositive ψ f hB c Γ s
    alphabetNames := positiveFrameFamilyAlphabet ψ f hB c Γ s
    alphabet_card := positiveFrameFamilyAlphabetCard ψ f B c Γ s
    alphabet_rate := positiveFrameFamilyAlphabetRate ψ f B c Γ s
    D_tendsto := ?_
    ell_tendsto := ?_
    ellSmall := ?_
    modulusSmall := ?_
    errorZero := ?_
    gainErrorZero := ?_
    laws := ?_
    sourceUniform := ?_
    modelFinite := ?_
    coupling := ?_
    remainderFinite := ?_
    remainderSmall := ?_
    modelAlphabet := ?_
    reconstruct := ?_
    gain_nonneg := ?_
    atomBound := ?_
    gain := ?_
    names_measurable := hint.1
    modelMeasurable := Filter.Eventually.of_forall hint.2.1
    trueMeasurable := Filter.Eventually.of_forall hint.2.2.1
    costMeasurable := Filter.Eventually.of_forall hint.2.2.2 }
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using (inferInstance : (atTop : Filter ℝ).NeBot)
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using positiveFrameFamilyDilationTendsto hK hs f B
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using positiveFrameFamilyLengthTendsto ψ f B c Γ s
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using positiveFrameFamilyLengthSmall ψ f B c Γ s
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using positiveFrameFamilyModulusSmall hK hs f B
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using positiveFrameFamilyErrorTendsto ψ f B c Γ s
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using positiveFrameFamilyGainErrorTendsto hK hs f hB
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale] with Y hY
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact positiveFrameScaleLaws ψ f B c Γ s Y C
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale] with Y hY
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact positiveFrameSourceLaw ψ f B c Γ s Y C
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale] with Y hY
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact positiveFrameScaleModelFiniteEntropy ψ f B c Γ s Y C
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale] with Y hY
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact positiveFrameCouplingError ψ f B c Γ s Y C
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale] with Y hY
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact positiveFrameScaleFiniteRest ψ f B c Γ s Y C
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using hrest
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale] with Y hY
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact positiveFrameScaleModelAlphabet ψ f hB c Γ s Y C
  · simpa only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
      using hrecovery
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale,positiveFrameScaleGainNonnegEventually hK hs f B] with Y hY hg
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact hg C
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale,positiveFrameScaleAtomBoundEventually hK hs f hB] with Y hY ha
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    exact ha C
  · simp only [FrameworkData.scalesFilter,Filter.principal_univ,inf_top_eq]
    filter_upwards [hscale,positiveFrameGainLowerEventually hK hs hB hf] with Y hY hg
    obtain ⟨C,hC⟩ := hY
    rw [hC]
    simpa only [positiveFrameFamily,positiveFrameScale,FrameworkScale.M,Nat.cast_mul,
      mul_comm,mul_left_comm,mul_assoc] using hg C

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.positiveFrameHypotheses
