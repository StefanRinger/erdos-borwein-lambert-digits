import LambertDigits.Resonance.Natural.GeneralNatural
import LambertDigits.Resonance.Natural.PureData
import LambertDigits.Binary.ExactPhasesNormalization
import LambertDigits.Binary.PureModel
import LambertDigits.Foundations.Canonical.Binary.ProxyCircle

/-! # Natural resonance laws with the actual probability models

Final text  Theorem, Theorem, and Corollary.
The ordinary correlation input is exactly `LambertDigits.Correlation.Interface.FullyActiveCorrelationBound`.
The existing model construction, atomlessness, Fourier formula, pure-model
agreement, and exact uniform-sampling adapter are reused unchanged.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace LambertDigits.Resonance.Natural
open LambertDigits.Binary LambertDigits.Digits.Laws LambertDigits.Binary.FiniteEncoding

/-- Paper: eq:res-circle-model (Equation 3.12), thm:res-digits
    (Theorem 3.6). Bundling of the existing pure Poisson measure. -/
def pureModelProbability {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) : ProbabilityMeasure UnitAddCircle :=
  ⟨pureCircleMeasure (r := r) s ψ, by
    rw [pureCircleMeasure_eq_poissonCircleLaw]
    infer_instance⟩

/-- Paper: thm:res-digits (Theorem 3.6), the existing pure law as a finite measure. -/
def pureModelLaw {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) : FiniteMeasure UnitAddCircle :=
  (pureModelProbability (r := r) s ψ).toFiniteMeasure

/-- Paper: thm:res-general (Theorem 3.11), pure-law agreement.
-/
theorem proxyLaw_eq_pureModelLaw {c r t : ℕ}
    {d : GeneralLocalData (c ^ t)} (s : PureLocalData d)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    proxyCircleLaw (r := r) d ψ = pureModelLaw (r := r) s ψ := by
  apply Subtype.ext
  exact proxyCircleMeasure_eq_pureCircleMeasure s hc hr ht ψ

/-- Paper: thm:res-general (Theorem 3.11), nonnormality.
-/
theorem generalNotNormal_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) := by
  intro hn
  have hq : 0 < phasePeriod r t := phasePeriod_pos (r := r) ht
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  have hcircle := (generalNaturalConclusion_of_theoremAS hAS d hc hr ht).1 0 hq
  have hf : Tendsto
      (phaseFourierScaleMean (c ^ r) (phasePeriod r t) 0
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) 1) atTop
      (𝓝 (circleFourier (proxyCircleMeasure (r := r) d 0) 1)) := by
    apply (circleFourier_tendsto_of_weak hcircle (1 : ℤ)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact circleFourier_phaseEmpirical (c ^ r) (phasePeriod r t) 0
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) hY 1
  have hz := normal_fourier_phase_scale hB hn hq 0
    (show (1 : ℤ) ≠ 0 by decide)
  exact (proxyCircleMeasure_fourier_ne_zero d hc hr ht 0 1)
    (tendsto_nhds_unique hf hz)

/-- Paper: thm:res-digits (Theorem 3.6(i)). -/
theorem pureCircle_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : GeneralLocalData (c ^ t)) (s : PureLocalData d)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t) :
    Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
      (𝓝 (pureModelProbability (r := r) s ψ)) := by
  apply uniformPhaseEmpirical_tendsto
  change Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
    (𝓝 (pureModelLaw (r := r) s ψ))
  rw [← proxyLaw_eq_pureModelLaw s hc hr ht ψ]
  exact (generalNaturalConclusion_of_theoremAS hAS d hc hr ht).1 ψ hψ

/-- Paper: thm:res-digits (Theorem 3.6(ii)). -/
theorem pureModel_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : GeneralLocalData (c ^ t)) (s : PureLocalData d)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (∀ ψ : ℕ, ψ < phasePeriod r t →
      IsProbabilityMeasure (pureCircleMeasure (r := r) s ψ) ∧
      NullSingletonClass (pureCircleMeasure (r := r) s ψ) ∧
      circleFourier (pureCircleMeasure (r := r) s ψ) 1 ≠ 0) ∧
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) := by
  refine ⟨?_, generalNotNormal_from_AS hAS d hc hr ht⟩
  intro ψ hψ
  rw [← proxyCircleMeasure_eq_pureCircleMeasure s hc hr ht ψ]
  exact ⟨inferInstance, proxyCircleMeasure_nullSingletonClass d hc hr ht ψ,
    proxyCircleMeasure_fourier_ne_zero d hc hr ht ψ 1⟩

/-- Paper: thm:res-digits (Theorem 3.6(iii)). -/
theorem pureWords_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : GeneralLocalData (c ^ t)) (s : PureLocalData d)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (pureModelLaw (r := r) s ψ))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ))) ∧
    (∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (wordNaturalFrequency (c ^ r)
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 ((∑ ψ : Fin (phasePeriod r t),
          (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
            (pureModelLaw (r := r) s ψ.val))
            (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
              (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
                (phasePeriod r t : ℝ)))) := by
  have hnat := generalNaturalConclusion_of_theoremAS hAS d hc hr ht
  have hLaw : ∀ ψ : ℕ,
      proxyCircleLaw (r := r) d ψ = pureModelLaw (r := r) s ψ :=
    fun ψ => proxyLaw_eq_pureModelLaw s hc hr ht ψ
  constructor
  · intro ψ hψ L v hv
    simpa only [hLaw] using hnat.2.1 ψ hψ L v
  · intro L v hv
    simpa only [hLaw] using hnat.2.2 L v

/-- Paper: thm:res-general (Theorem 3.11).
-/
theorem generalResonance_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (∀ ψ : ℕ, ψ < phasePeriod r t →
      IsProbabilityMeasure (proxyCircleMeasure (r := r) d ψ) ∧
      NullSingletonClass (proxyCircleMeasure (r := r) d ψ) ∧
      circleFourier (proxyCircleMeasure (r := r) d ψ) 1 ≠ 0) ∧
    (∀ ψ : ℕ, ψ < phasePeriod r t →
      Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
        (𝓝 (⟨proxyCircleMeasure (r := r) d ψ, inferInstance⟩ :
          ProbabilityMeasure UnitAddCircle))) ∧
    LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d ∧
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) ∧
    (∀ s : PureLocalData d, ∀ ψ : ℕ, ψ < phasePeriod r t →
      proxyCircleMeasure (r := r) d ψ = pureCircleMeasure (r := r) s ψ ∧
      signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ) =
        signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (pureModelLaw (r := r) s ψ)) := by
  have hnat := generalNaturalConclusion_of_theoremAS hAS d hc hr ht
  refine ⟨?_, ?_, hnat, generalNotNormal_from_AS hAS d hc hr ht, ?_⟩
  · intro ψ hψ
    exact ⟨inferInstance, proxyCircleMeasure_nullSingletonClass d hc hr ht ψ,
      proxyCircleMeasure_fourier_ne_zero d hc hr ht ψ 1⟩
  · intro ψ hψ
    exact uniformPhaseEmpirical_tendsto (hnat.1 ψ hψ)
  · intro s ψ hψ
    exact ⟨proxyCircleMeasure_eq_pureCircleMeasure s hc hr ht ψ,
      congrArg (signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff))
        (proxyLaw_eq_pureModelLaw s hc hr ht ψ)⟩

/-- Paper: cor:res-general-natural-conditional (Corollary 3.12),
the original all-scale positive-excess criterion with its stated scope.
-/
theorem generalNatural_of_allScaleExcess
    {c r t : ℕ} [NeZero c] (d : GeneralLocalData (c ^ t))
    (tags : ∀ P k : ℕ, PrimeTags (ValuationActiveTag P.primesLE d.S₀ k) c)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hex : LambertDigits.Certificates.PaperAllScaleExcess (r := r) d tags) :
    LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d :=
  LambertDigits.Certificates.general_natural_corollary d tags hc hr ht hex

/-- Paper: thm:res-digits (Theorem 3.6(i)), the literal raw data of Definition.
-/
theorem pureCircleFromRaw_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t) :
    Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
      (𝓝 (pureModelProbability (r := r) d.toPureLocalData ψ)) := by
  have hcoeff : d.toGeneralLocalData.coeff = d.coeff :=
    funext d.toGeneral_coeff
  simpa only [hcoeff] using
    pureCircle_from_AS hAS d.toGeneralLocalData d.toPureLocalData
    d.two_le_c hr d.one_le_t ψ hψ

/-- Paper: thm:res-digits (Theorem 3.6(ii)), the literal raw data of Definition.
-/
theorem pureModelFromRaw_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r) :
    (∀ ψ : ℕ, ψ < phasePeriod r t →
      IsProbabilityMeasure (pureCircleMeasure (r := r) d.toPureLocalData ψ) ∧
      NullSingletonClass (pureCircleMeasure (r := r) d.toPureLocalData ψ) ∧
      circleFourier (pureCircleMeasure (r := r) d.toPureLocalData ψ) 1 ≠ 0) ∧
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) := by
  have hcoeff : d.toGeneralLocalData.coeff = d.coeff :=
    funext d.toGeneral_coeff
  simpa only [hcoeff] using
    pureModel_from_AS hAS d.toGeneralLocalData d.toPureLocalData
    d.two_le_c hr d.one_le_t

/-- Paper: thm:res-digits (Theorem 3.6(iii)), the literal raw data of Definition.
-/
theorem pureWordsFromRaw_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r) :
    (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (pureModelLaw (r := r) d.toPureLocalData ψ))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ))) ∧
    (∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (wordNaturalFrequency (c ^ r)
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 ((∑ ψ : Fin (phasePeriod r t),
          (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
            (pureModelLaw (r := r) d.toPureLocalData ψ.val))
            (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
              (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
                (phasePeriod r t : ℝ)))) := by
  have hcoeff : d.toGeneralLocalData.coeff = d.coeff :=
    funext d.toGeneral_coeff
  simpa only [hcoeff] using
    pureWords_from_AS hAS d.toGeneralLocalData d.toPureLocalData
    d.two_le_c hr d.one_le_t

#print axioms proxyLaw_eq_pureModelLaw
#print axioms generalNotNormal_from_AS
#print axioms pureCircle_from_AS
#print axioms pureModel_from_AS
#print axioms pureWords_from_AS
#print axioms generalResonance_from_AS
#print axioms generalNatural_of_allScaleExcess

#print axioms pureCircleFromRaw_from_AS
#print axioms pureModelFromRaw_from_AS
#print axioms pureWordsFromRaw_from_AS

end LambertDigits.Resonance.Natural
