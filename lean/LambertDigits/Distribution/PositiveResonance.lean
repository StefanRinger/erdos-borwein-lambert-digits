import LambertDigits.Foundations.Analytic.ResonantWordPositivity
import LambertDigits.Distribution.Resonance
import LambertDigits.Distribution.Applications

/-! # Positive natural word frequencies in every resonant phase

These are new strengthened heads beside the unchanged endpoints.
The original measures, coefficient sequences and real scale filters are
retained; the only additional conclusions are full support and positivity.
-/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Finset
open scoped Topology BigOperators NNReal

namespace LambertDigits.Distribution
open LambertDigits.Resonance.Natural LambertDigits.Foundations.Analytic LambertDigits.Binary LambertDigits.Digits.Laws LambertDigits.Resonance.ZeroBlocks

/-- Paper  lem:res-full-support (Lemma 3.7), the actual pure measure
in eq:res-circle-model (Equation 3.12) charges every nonempty open set.
-/
theorem pureModelFullSupport {c r t : ℕ} (d : PureLocalFactors c t)
    (hr : 1 ≤ r) (ψ : ℕ) :
    IsOpenPosMeasure (pureCircleMeasure (r := r) d.toPureLocalData ψ) :=
  pureCircleOpenPos d.toPureLocalData d.two_le_c hr d.one_le_t ψ

/-- Paper  lem:res-full-support (Lemma 3.7) and thm:res-general
(Theorem 3.11), full support of the actual general model in every phase.
-/
theorem generalModelFullSupport {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    IsOpenPosMeasure (proxyCircleMeasure (r := r) d ψ) :=
  proxyCircleMeasure_isOpenPosMeasure d hc hr ht ψ

/-- Paper  lem:res-full-support (Lemma 3.7) and thm:res-digits
(Theorem 3.6(iii)), positive phase-conditioned and unrestricted natural
frequencies of every word of the original pure series.
-/
theorem pureWordsFromRawPositive {c r t : ℕ} (d : PureLocalFactors c t)
    (hr : 1 ≤ r) :
    (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
        (seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
          (pureModelLaw (r := r) d.toPureLocalData ψ))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
      0 < (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
          (pureModelLaw (r := r) d.toPureLocalData ψ))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
    (∀ L v : ℕ, v < (c ^ r) ^ L →
      Tendsto (wordNaturalFrequency (c ^ r) (seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 ((∑ ψ : Fin (phasePeriod r t),
          (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
            (pureModelLaw (r := r) d.toPureLocalData ψ.val))
            (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
              (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
                (phasePeriod r t : ℝ))) ∧
      0 < (∑ ψ : Fin (phasePeriod r t),
          (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
            (pureModelLaw (r := r) d.toPureLocalData ψ.val))
            (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
              (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
                (phasePeriod r t : ℝ)) := by
  obtain ⟨hphase, hmean⟩ := pureWordsFromRaw d hr
  constructor
  · intro ψ hψ L v hv
    exact ⟨hphase ψ hψ L v hv,
      pureSignedWordMassPositive d.toPureLocalData d.two_le_c hr d.one_le_t ψ _ L v hv⟩
  · intro L v hv
    exact ⟨hmean L v hv,
      pureMeanSignedWordMassPositive d.toPureLocalData d.two_le_c hr d.one_le_t _ L v hv⟩

/-- Paper  thm:res-general (Theorem 3.11), the unchanged natural
conclusion with positive actual word masses in every phase and in the mean.
-/
theorem generalNaturalConclusionPositive {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    PositiveGeneralNaturalConclusion (r := r) d :=
  positiveGeneralNaturalConclusion d hc hr ht (generalNaturalConclusion d hc hr ht)

/-- Paper  thm:res-general (Theorem 3.11), the complete resonance law
with the additional positive word frequencies in its final assertion.
-/
theorem generalResonancePositive :
    ∀ {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t),
    (∀ ψ : ℕ, ψ < phasePeriod r t →
      IsProbabilityMeasure (proxyCircleMeasure (r := r) d ψ) ∧
      NullSingletonClass (proxyCircleMeasure (r := r) d ψ) ∧
      circleFourier (proxyCircleMeasure (r := r) d ψ) 1 ≠ 0) ∧
    (∀ ψ : ℕ, ψ < phasePeriod r t →
      Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
        (seriesValue (c ^ r) d.coeff)) atTop
        (𝓝 (⟨proxyCircleMeasure (r := r) d ψ, inferInstance⟩ :
          ProbabilityMeasure UnitAddCircle))) ∧
    PositiveGeneralNaturalConclusion (r := r) d ∧
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r) (seriesValue (c ^ r) d.coeff)) ∧
    (∀ s : PureLocalData d, ∀ ψ : ℕ, ψ < phasePeriod r t →
      proxyCircleMeasure (r := r) d ψ = pureCircleMeasure (r := r) s ψ ∧
      signedCircleLaw (seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ) =
        signedCircleLaw (seriesValue (c ^ r) d.coeff)
          (pureModelLaw (r := r) s ψ)) := by
  intro c r t d hc hr ht
  obtain ⟨hmodel, hcircle, hwords, hnormal, hpure⟩ := generalResonance d hc hr ht
  exact ⟨hmodel, hcircle, positiveGeneralNaturalConclusion d hc hr ht hwords,
    hnormal, hpure⟩

/-- Paper  thm:res-general (Theorem 3.11), every phase-conditioned
natural word frequency has its strictly positive original model value.
-/
theorem generalPhaseWordPositive {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t) (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
      (seriesValue (c ^ r) d.coeff) L v) atTop
      (𝓝 (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
        (proxyCircleLaw (r := r) d ψ))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
    0 < (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
        (proxyCircleLaw (r := r) d ψ))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  have h := generalNaturalConclusionPositive d hc hr ht
  exact ⟨h.1.2.1 ψ hψ L v, h.2.1 ψ hψ L v hv⟩

/-- Paper  thm:res-general (Theorem 3.11), the unrestricted natural
word frequency is the strictly positive unchanged equal phase average.
-/
theorem generalWordPositive {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    Tendsto (wordNaturalFrequency (c ^ r) (seriesValue (c ^ r) d.coeff) L v) atTop
      (𝓝 ((∑ ψ : Fin (phasePeriod r t),
        (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ.val))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
              (phasePeriod r t : ℝ))) ∧
    0 < (∑ ψ : Fin (phasePeriod r t),
        (((signedCircleLaw (seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ.val))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
              (phasePeriod r t : ℝ) := by
  have h := generalNaturalConclusionPositive d hc hr ht
  exact ⟨h.1.2.2 L v, h.2.2 L v hv⟩

/-- Paper  thm:main-multiplicative (Main Theorem), all assertions
including positivity of every word in every dependent base. The natural law uses the same witness data and the same original coefficients.
-/
theorem mainMultiplicativePositive {a B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : IsM a g) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
      LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) ∧
    Tendsto (supportProportion g) atTop (𝓝 (supportDensity g)) ∧
    0 < supportDensity g ∧ supportDensity g ≤ 1 ∧
    (¬LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B →
      (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent B (seriesValue B g) L)) ∧
      (supportDensity g < Real.log (B : ℝ) →
        ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g)) ∧
      (3 ≤ B → ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g)) ∧
      ∃ c r t : ℕ, 2 ≤ c ∧ 1 ≤ r ∧ 1 ≤ t ∧ a = c ^ t ∧ B = c ^ r ∧
        ∃ d : GeneralLocalData (c ^ t),
          (∀ n : ℕ, 0 < n → g n = d.coeff n) ∧
          PositiveGeneralNaturalConclusion (r := r) d) := by
  obtain ⟨hclass, hsupport, hpos, hle, hdep⟩ := mainMultiplicative hB hg
  refine ⟨hclass, hsupport, hpos, hle, ?_⟩
  intro hdependent
  obtain ⟨hzero, hsmall, hthree, c, r, t, hc, hr, ht, ha, hbase,
    d, hcoeff, hwords⟩ := hdep hdependent
  exact ⟨hzero, hsmall, hthree, c, r, t, hc, hr, ht, ha, hbase, d, hcoeff,
    positiveGeneralNaturalConclusion d hc hr ht hwords⟩

/-- Paper  thm:main-multiplicative (Main Theorem), every valid word
of the actual original number has a positive natural frequency in a
dependent base. The equality of the original and witness series values
is discharged explicitly by `seriesValue_congr`.
-/
theorem mainMultiplicativeWordPositive {a B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : IsM a g)
    (hdependent : ¬LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B)
    (L v : ℕ) (hv : v < B ^ L) :
    ∃ p : ℝ, 0 < p ∧
      Tendsto (wordNaturalFrequency B (seriesValue B g) L v) atTop (𝓝 p) := by
  obtain ⟨_hclass, _hsupport, _hpos, _hle, hdep⟩ := mainMultiplicativePositive hB hg
  obtain ⟨_hzero, _hsmall, _hthree, c, r, t, _hc, _hr, _ht, _ha, hbase,
    d, hcoeff, hwords⟩ := hdep hdependent
  have hv' : v < (c ^ r) ^ L := by simpa only [hbase] using hv
  refine ⟨_, hwords.2.2 L v hv', ?_⟩
  rw [hbase, seriesValue_congr (c ^ r) hcoeff]
  exact hwords.1.2.2 L v

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.pureModelFullSupport
#print axioms LambertDigits.Distribution.generalModelFullSupport
#print axioms LambertDigits.Distribution.pureWordsFromRawPositive
#print axioms LambertDigits.Distribution.generalNaturalConclusionPositive
#print axioms LambertDigits.Distribution.generalResonancePositive
#print axioms LambertDigits.Distribution.generalPhaseWordPositive
#print axioms LambertDigits.Distribution.generalWordPositive
#print axioms LambertDigits.Distribution.mainMultiplicativePositive
#print axioms LambertDigits.Distribution.mainMultiplicativeWordPositive
