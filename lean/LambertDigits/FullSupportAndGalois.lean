import LambertDigits.PartialPureRawData
import LambertDigits.FullSupportVocabulary
import LambertDigits.MainTheorems
import LambertDigits.Resonance

/-! # Full support, positive resonance and complete Galois laws -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal ENNReal NumberField
universe u
namespace LambertDigits

/-- Lemma 3.7 (lem:res-full-support). A single positive-rate small Poisson
jump gives the stated positive quantitative arc bound, and every pure
phase law has full support and positive natural word masses. -/
theorem poisson_circle_full_support :
    (∀ {ι : Type*} [Countable ι] (rate : ι → ℝ≥0) (jump : ι → ℝ),
      Summable (fun i : ι => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖) →
      ∀ a length : ℝ, 0 < length → length ≤ 1 →
      ∀ i : ι, 0 < rate i → 0 < |jump i| → |jump i| < length →
        poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊ ≤
          (poissonCircleLaw rate jump).real (openCircleArc a length) ∧
        0 < poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊) ∧
    (∀ {c r t : ℕ} (d : PureLocalFactors c t), 1 ≤ r →
      (∀ ψ : ℕ, ψ < phasePeriod r t →
        (∀ a length : ℝ, 0 < length → length ≤ 1 →
          0 < (pureCircleMeasure (r := r) (pureFactorization d) ψ).real
            (openCircleArc a length)) ∧
        (∀ L v : ℕ, v < (c ^ r) ^ L →
          0 < pureWordMass (r := r) d ψ L v ∧
          Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
            (integerSeries (c ^ r) (pureCoefficients d)) L v) atTop
            (𝓝 (pureWordMass (r := r) d ψ L v)))) ∧
      (∀ L v : ℕ, v < (c ^ r) ^ L →
        0 < (∑ ψ : Fin (phasePeriod r t), pureWordMass (r := r) d ψ.val L v) /
          (phasePeriod r t : ℝ) ∧
        Tendsto (wordNaturalFrequency (c ^ r) (integerSeries (c ^ r) (pureCoefficients d)) L v)
          atTop (𝓝 ((∑ ψ : Fin (phasePeriod r t), pureWordMass (r := r) d ψ.val L v) /
            (phasePeriod r t : ℝ))))) := by
  constructor
  · intro ι _ rate jump hmoment a length _hlength hlengthOne i hrate hjump hsmall
    exact LambertDigits.Distribution.poissonArcLowerBound rate jump hmoment i hrate hjump hsmall
      hlengthOne a
  · intro c r t d hr
    obtain ⟨hphase, hmean⟩ := LambertDigits.Distribution.pureWordsFromRawPositive (r := r) d hr
    constructor
    · intro ψ hψ
      constructor
      · intro a length hlength _hlengthOne
        rcases LambertDigits.Distribution.pureModelFullSupport (r := r) d hr ψ with ⟨hopen⟩
        letI : IsProbabilityMeasure (pureCircleMeasure (r := r) (pureFactorization d) ψ) :=
          ((LambertDigits.Distribution.pureModelFromRaw (r := r) d hr).1 ψ hψ).1
        have hne : (openCircleArc a length).Nonempty := by
          refine ⟨((a + length / 2 : ℝ) : UnitAddCircle), a + length / 2, ?_, rfl⟩
          constructor <;> linarith
        exact ENNReal.toReal_pos
          (hopen _ (LambertDigits.Foundations.Analytic.openCircleArcIsOpen a length) hne) (measure_ne_top _ _)
      · intro L v hv
        exact ⟨(hphase ψ hψ L v hv).2, (hphase ψ hψ L v hv).1⟩
    · intro L v hv
      exact ⟨(hmean L v hv).2, (hmean L v hv).1⟩

/-- Theorem 3.11 (thm:res-general). General local factors have the atomless
circle law, positive natural conditional and unrestricted word frequencies,
nonnormality and exact agreement with every pure factorization. -/
theorem general_resonance_digit_laws :
    (∀ {c r t : ℕ} (d : GeneralLocalFactors (c ^ t))
        (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t),
        (∀ ψ : ℕ, ψ < phasePeriod r t →
          IsProbabilityMeasure (generalCircleMeasure (r := r) d ψ) ∧
          NullSingletonClass (generalCircleMeasure (r := r) d ψ) ∧
          circleFourier (generalCircleMeasure (r := r) d ψ) 1 ≠ 0) ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t →
          Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
            (integerSeries (c ^ r) (generalCoefficients d))) atTop
            (𝓝 (⟨generalCircleMeasure (r := r) d ψ, inferInstance⟩ :
              ProbabilityMeasure UnitAddCircle))) ∧
        generalNaturalConclusion (r := r) d ∧
        (¬ isNormal (c ^ r)
          (integerSeries (c ^ r) (generalCoefficients d))) ∧
        (∀ s : PureFactorization d, ∀ ψ : ℕ, ψ < phasePeriod r t →
          generalCircleMeasure (r := r) d ψ = pureCircleMeasure (r := r) s ψ ∧
          signedCircleLaw (integerSeries (c ^ r) (generalCoefficients d))
              (generalCircleLaw (r := r) d ψ) =
            signedCircleLaw (integerSeries (c ^ r) (generalCoefficients d))
              (pureModelLaw (r := r) s ψ))) ∧
    (∀ {c r t : ℕ} (d : GeneralLocalFactors (c ^ t)),
      2 ≤ c → 1 ≤ r → 1 ≤ t → generalWordFrequenciesPositive (r := r) d) := by
  constructor
  · exact @LambertDigits.Distribution.generalResonance
  · intro c r t d hc hr ht
    exact (LambertDigits.Distribution.generalNaturalConclusionPositive d hc hr ht).2

/-- Theorem C (thm:main-multiplicative). Integer-base normality is classified by multiplicative independence, with real-scale zero-block bounds and positive natural word frequencies in every resonant phase. -/
theorem multiplicative_normality_and_positive_resonance :
    ∀ {a B : ℕ},
  (2 : ℕ) ≤ B →
    ∀ {g : ℕ → ℤ},
      isUniformMultiplicative a g →
        (isNormal B (integerSeries B g) ↔
            isMultiplicativelyIndependent a B) ∧
          Filter.Tendsto (supportProportion g) Filter.atTop (nhds (supportDensity g)) ∧
            (0 : ℝ) < supportDensity g ∧
              supportDensity g ≤ (1 : ℝ) ∧
                (¬isMultiplicativelyIndependent a B →
                  (∀ (ε : ℝ),
                      (0 : ℝ) < ε →
                        ∃ (Lε : ℕ),
                          ∀ (L : ℕ),
                            Lε ≤ L →
                              Real.exp (-(supportDensity g + ε) * (↑L : ℝ)) ≤
                                realLowerDyadicFrequency
                                  (oneSidedZeroBlock B (integerSeries B g) L)) ∧
                    (supportDensity g < Real.log (↑B : ℝ) →
                        ¬isNormal B (integerSeries B g)) ∧
                      ((3 : ℕ) ≤ B → ¬isNormal B (integerSeries B g)) ∧
                        ∃ (c : ℕ) (r : ℕ) (t : ℕ),
                          (2 : ℕ) ≤ c ∧
                            (1 : ℕ) ≤ r ∧
                              (1 : ℕ) ≤ t ∧
                                a = c ^ t ∧
                                  B = c ^ r ∧
                                    ∃ (d : GeneralLocalFactors (c ^ t)),
                                      (∀ (n : ℕ), (0 : ℕ) < n → g n = generalCoefficients d n) ∧ (generalNaturalConclusion (r := r) d ∧
                                        generalWordFrequenciesPositive (r := r) d)) := by
  simpa only [realLowerDyadicFrequency, LambertDigits.Resonance.ZeroBlocks.realLowerFrequency_eq,
    LambertDigits.Foundations.Analytic.PositiveGeneralNaturalConclusion, generalWordFrequenciesPositive] using
    @LambertDigits.Distribution.mainMultiplicativePositive

/-- Corollary G.6 (cor:galois-ternary). Every quadratic ideal Lambert
series in a power-of-three base has the original positive counting,
circle, and natural word laws, with the Gaussian unit-density enclosure. -/
theorem quadratic_ideal_lambert_digit_laws
    (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 2) (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws (quadraticIdealData K hdegree) r ∧
    (∀ R : ℕ, 0 < R → JointCountingLaw (quadraticIdealData K hdegree) r R atTop) ∧
    Tendsto (phaseEmpirical (3 ^ r) 1 0
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ))) atTop
      (𝓝 (partialCircleLaw (quadraticIdealData K hdegree) r 0)) ∧
    (IsProbabilityMeasure (partialCircleMeasure (quadraticIdealData K hdegree) r 0) ∧
      NullSingletonClass (partialCircleMeasure (quadraticIdealData K hdegree) r 0) ∧
      circleFourier (partialCircleMeasure (quadraticIdealData K hdegree) r 0) 1 ≠ 0) ∧
    (∀ u : ℤ,
      Tendsto (predicateProportion (fun n =>
        (ordCompl[3] (idealDivisorCoefficient K n) : ℤ) = u))
        atTop (𝓝 (quadraticUnitDensity K u))) ∧
    (∀ (ψ j : ℕ) (ρ : Fin r) (u : ℤ),
      partialRate (quadraticIdealData K hdegree) r ψ (j, ρ, u) =
        if 0 < u ∧ Nat.Coprime u.natAbs 3 then
          Real.toNNReal (quadraticUnitDensity K u / (r : ℝ)) else 0) ∧
    (∀ L v : ℕ, v < (3 ^ r) ^ L →
      partialWordMass (quadraticIdealData K hdegree) r 0 L v =
        quadraticModelWordMass K hdegree r L v ∧
      0 < quadraticModelWordMass K hdegree r L v ∧
      Tendsto (wordNaturalFrequency (3 ^ r)
        (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (quadraticModelWordMass K hdegree r L v))) ∧
    (51471917 : ℝ) / 10 ^ 8 < gaussianUnitDensity 1 ∧
    gaussianUnitDensity 1 < (51471918 : ℝ) / 10 ^ 8 := by
  refine ⟨LambertDigits.Distribution.quadraticOriginalNaturalLaws K hdegree r hr,
    LambertDigits.Distribution.quadraticOriginalJointCounting K hdegree r hr,
    LambertDigits.Distribution.quadraticCircleEveryScale K hdegree r hr,
    LambertDigits.Distribution.quadraticModelProperties K hdegree r hr,
    LambertDigits.Distribution.quadraticUnitProportionTendsto K hdegree,
    LambertDigits.Distribution.quadraticPoissonRateExact K hdegree r, ?_,
    LambertDigits.Distribution.gaussianUnitDensityOneInterval⟩
  intro L v hv
  exact ⟨LambertDigits.Distribution.quadraticNaturalWordMass K hdegree r hr L v,
    LambertDigits.Distribution.quadraticWordNatural K hdegree r hr L v hv⟩

/-- Packaged-data form of Corollary G.7 (cor:galois-pure-resonance). Every actual locally pure
Galois ideal series, including degree two and all prime-base dependent
specializations, has its original positive natural laws. -/
theorem pure_galois_lambert_digit_laws_packaged
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    (∀ {c t : ℕ} (d : PartialPureData c t)
      (hdegree : Module.finrank ℚ K + 1 = c ^ t),
      partialFactors d = galoisLocalFactors K c t hdegree →
      ∀ r : ℕ, 0 < r →
        OriginalNaturalLaws d r ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t →
          Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
            (𝓝 (partialCircleLaw d r ψ))) ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
          0 < partialWordMass d r ψ L v ∧
          Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
            (𝓝 (partialWordMass d r ψ L v)))) ∧
    (∀ (c t : ℕ) (hc : Nat.Prime c) (ht : 1 ≤ t)
      (hdegree : Module.finrank ℚ K + 1 = c ^ t),
      ∀ r : ℕ, 0 < r →
        OriginalNaturalLaws (galoisPrimeData K c t hc ht hdegree) r ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t →
          Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
            (𝓝 (partialCircleLaw (galoisPrimeData K c t hc ht hdegree) r ψ))) ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
          0 < partialWordMass (galoisPrimeData K c t hc ht hdegree) r ψ L v ∧
          Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
            (𝓝 (partialWordMass (galoisPrimeData K c t hc ht hdegree) r ψ L v)))) := by
  constructor
  · intro c t d hdegree hactual r hr
    exact ⟨LambertDigits.Distribution.galoisPureNaturalLawsAllDegrees K d hdegree hactual r hr,
      LambertDigits.Distribution.galoisPureCirclePhaseAllDegrees K d hdegree hactual r hr,
      LambertDigits.Distribution.galoisPurePhaseWordNaturalAllDegrees K d hdegree hactual r hr⟩
  · intro c t hc ht hdegree r hr
    exact ⟨LambertDigits.Distribution.galoisPrimeNaturalLawsAllDegrees K c t hc ht hdegree r hr,
      LambertDigits.Distribution.galoisPrimeCirclePhaseAllDegrees K c t hc ht hdegree r hr,
      LambertDigits.Distribution.galoisPrimePhaseWordNaturalAllDegrees K c t hc ht hdegree r hr⟩

/-- Corollary G.7 (cor:galois-pure-resonance). Every actual locally pure
Galois ideal series, including degree two and all prime-base dependent
specializations, has its original positive natural laws.
The partial data are the raw assumptions of Definition and `eq:partial-data`; the constructor derives all exponential witnesses.
-/
theorem pure_galois_lambert_digit_laws
    (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    (∀ {c t : ℕ} (d : PartialPureRawData c t)
      (hdegree : Module.finrank ℚ K + 1 = c ^ t),
      d.factors = PartialLocalRawFactors.ofPackaged
        (galoisLocalFactors K c t hdegree) →
      ∀ r : ℕ, 0 < r →
        OriginalNaturalLaws d.toPartialPureData r ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t →
          Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
            (𝓝 (partialCircleLaw d.toPartialPureData r ψ))) ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
          0 < partialWordMass d.toPartialPureData r ψ L v ∧
          Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
            (𝓝 (partialWordMass d.toPartialPureData r ψ L v)))) ∧
    (∀ (c t : ℕ) (hc : Nat.Prime c) (ht : 1 ≤ t)
      (hdegree : Module.finrank ℚ K + 1 = c ^ t),
      ∀ r : ℕ, 0 < r →
        OriginalNaturalLaws (galoisPrimeData K c t hc ht hdegree) r ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t →
          Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
            (𝓝 (partialCircleLaw (galoisPrimeData K c t hc ht hdegree) r ψ))) ∧
        (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
          0 < partialWordMass (galoisPrimeData K c t hc ht hdegree) r ψ L v ∧
          Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
            (idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
            (𝓝 (partialWordMass (galoisPrimeData K c t hc ht hdegree) r ψ L v)))) := by
  refine ⟨?_, (pure_galois_lambert_digit_laws_packaged K).2⟩
  intro c t d hdegree hactual r hr
  let dg := d.toPartialPureDataWithFactors
    (galoisLocalFactors K c t hdegree) hactual.symm
  have hlaws := (pure_galois_lambert_digit_laws_packaged K).1
    dg hdegree rfl r hr
  refine ⟨(d.withFactors_OriginalNaturalLaws
    (galoisLocalFactors K c t hdegree) hactual.symm r).mp hlaws.1, ?_, ?_⟩
  · simpa only [dg, PartialPureRawData.withFactors_partialCircleLaw] using hlaws.2.1
  · simpa only [dg, PartialPureRawData.withFactors_partialWordMass] using hlaws.2.2

end LambertDigits
