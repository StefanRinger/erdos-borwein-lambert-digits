import LambertDigits.ResonanceVocabulary
import LambertDigits.Counting
import LambertDigits.SourcePairs
import LambertDigits.CollisionCriteria
import LambertDigits.PartialActivity

/-! # Resonant heights and digit laws

Each proof only assembles
existing endpoints. The new full-support lemma and the positive completion
of general resonance are kept in FullSupportAndGalois.lean.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal ENNReal
namespace LambertDigits

/-- Theorem 3.6 (thm:res-digits). Pure local factors have the real-scale circle law, atomless nonuniform models and natural conditional and unrestricted digit laws. -/
theorem pure_resonance_digit_laws :
    (∀ {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r)
        (ψ : ℕ) (hψ : ψ < phasePeriod r t),
        Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
          (integerSeries (c ^ r) (pureCoefficients d))) atTop
          (𝓝 (pureModelProbability (r := r) (pureFactorization d) ψ))) ∧
    (∀ {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r),
        (∀ ψ : ℕ, ψ < phasePeriod r t →
          IsProbabilityMeasure (pureCircleMeasure (r := r) (pureFactorization d) ψ) ∧
          NullSingletonClass (pureCircleMeasure (r := r) (pureFactorization d) ψ) ∧
          circleFourier (pureCircleMeasure (r := r) (pureFactorization d) ψ) 1 ≠ 0) ∧
        ¬ isNormal (c ^ r)
          (integerSeries (c ^ r) (pureCoefficients d))) ∧
    (∀ {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r),
        (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
          Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
            (integerSeries (c ^ r) (pureCoefficients d)) L v) atTop
            (𝓝 (((signedCircleLaw (integerSeries (c ^ r) (pureCoefficients d))
              (pureModelLaw (r := r) (pureFactorization d) ψ))
              (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
                (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ))) ∧
        (∀ L v : ℕ, v < (c ^ r) ^ L →
          Tendsto (wordNaturalFrequency (c ^ r)
            (integerSeries (c ^ r) (pureCoefficients d)) L v) atTop
            (𝓝 ((∑ ψ : Fin (phasePeriod r t),
              (((signedCircleLaw (integerSeries (c ^ r) (pureCoefficients d))
                (pureModelLaw (r := r) (pureFactorization d) ψ.val))
                (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
                  (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
                    (phasePeriod r t : ℝ))))) := by
  exact ⟨@LambertDigits.Distribution.pureCircleFromRaw, @LambertDigits.Distribution.pureModelFromRaw,
    @LambertDigits.Distribution.pureWordsFromRaw⟩

/-- Theorem 3.8 (thm:binhit). Each of the three binary height maps separately has its joint dyadic and natural Poisson laws at every fixed injective height pattern. -/
theorem binary_height_poisson_laws :
    (∀ {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho),
        Tendsto (dyadicVectorDistribution
          (shiftedCounts
            (fun m => (omegaMinusSources m).card) rho)) atTop
          (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
        Tendsto (prefixVectorDistribution
          (shiftedCounts
            (fun m => (omegaMinusSources m).card) rho)) atTop
          (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
        ∀ v : Fin r → ℕ,
          Tendsto (naturalFrequency (fun m =>
            shiftedCounts
              (fun n => (omegaMinusSources n).card) rho m = v)) atTop
            (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ)))) ∧
    (∀ {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho),
        Tendsto (dyadicVectorDistribution
          (shiftedCounts omegaPlusCount rho)) atTop
          (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
        Tendsto (prefixVectorDistribution
          (shiftedCounts omegaPlusCount rho)) atTop
          (𝓝 (poissonVectorDistribution (fun _ : Fin r => 1))) ∧
        ∀ v : Fin r → ℕ,
          Tendsto (naturalFrequency (fun m =>
            shiftedCounts omegaPlusCount rho m = v)) atTop
            (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ)))) ∧
    (∀ (R : ℕ) (hR : 1 ≤ R) {r : ℕ}
        (rho : Fin r → ℤ) (hrho : Function.Injective rho),
        Tendsto (dyadicVectorDistribution
          (divisorPatternCounts R rho)) atTop
          (𝓝 (poissonVectorDistribution
            (divisorPatternRates divisorMarkDensity
              divisorMarkDensitySpec R hR r))) ∧
        Tendsto (prefixVectorDistribution (divisorPatternCounts R rho)) atTop
          (𝓝 (poissonVectorDistribution
            (divisorPatternRates divisorMarkDensity
              divisorMarkDensitySpec R hR r))) ∧
        ∀ v : Fin r → OddResidue R → ℕ,
          Tendsto (naturalFrequency
            (divisorPatternEvent R rho v)) atTop
            (𝓝 (divisorPatternMass divisorMarkDensity R v))) := by
  exact ⟨@LambertDigits.Distribution.binaryHitting_minus, @LambertDigits.Distribution.binaryHitting_plus,
    @LambertDigits.Distribution.binaryHitting_tau⟩

/-- Corollary 3.9 (cor:bindigits). Both binary Lambert series have positive natural word probabilities, atomless laws, nonnormality and the stated zero-digit enclosures. -/
theorem binary_lambert_digit_laws :
    (¬isNormal 2 (lambertValue 2)) ∧
        (¬isNormal 2 binaryPrimeFactorSeries) ∧
        NullSingletonClass divisorBinaryLaw ∧
        NullSingletonClass unmarkedBinaryLaw ∧
        (∀ R v : ℕ, v < 2 ^ R →
          (0 < divisorBinaryLaw.real
              (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
            Tendsto (naturalWordFrequency 2 R (lambertValue 2) v)
              atTop (𝓝 (divisorBinaryLaw.real
                (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))) ∧
            Tendsto (dyadicWordFrequency 2 R (lambertValue 2) v)
              atTop (𝓝 (divisorBinaryLaw.real
                (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R))))) ∧
          (0 < unmarkedBinaryLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)) ∧
            Tendsto (naturalWordFrequency 2 R binaryPrimeFactorSeries v) atTop
              (𝓝 (unmarkedBinaryLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))) ∧
            Tendsto (dyadicWordFrequency 2 R binaryPrimeFactorSeries v) atTop
              (𝓝 (unmarkedBinaryLaw.real (Set.Ico ((v : ℝ) / (2 : ℝ) ^ R) (((v : ℝ) + 1) / (2 : ℝ) ^ R)))))) ∧
        ((50754291 / 10 ^ 8 : ℝ) ≤ divisorZeroProbability ∧
          divisorZeroProbability ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
        ((5140071734829 / 10 ^ 13 : ℝ) ≤ primeFactorZeroProbability ∧
          primeFactorZeroProbability ≤ (5140071734830 / 10 ^ 13 : ℝ)) := by
  
  exact LambertDigits.Distribution.mainBinary

/-- Theorem 3.11 (thm:res-general). The established general-local core gives circle and natural digit laws, nonnormality and agreement with pure models. -/
theorem general_resonance_core :
    ∀ {c r t : ℕ} (d : GeneralLocalFactors (c ^ t))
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
              (pureModelLaw (r := r) s ψ)) := by
  
  exact @LambertDigits.Distribution.generalResonance

/-- Corollary 3.12 (cor:res-general-natural-conditional). General fully active local factors have the conditional and unrestricted natural word laws, with the finite-encoding excess already discharged. -/
theorem general_local_natural_frequencies :
    ∀ {c r t : ℕ} (d : GeneralLocalFactors (c ^ t))
        (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t),
        generalNaturalConclusion (r := r) d := by
  
  exact @LambertDigits.Distribution.generalNaturalConclusion

/-- Corollary 3.13 (cor:res-phase-diagram). Fully active extended multiplicative data admit a primitive base, the exact normality classification in every integer base and the reflected natural laws in every excluded base. -/
theorem fully_active_base_classification :
    (∀ {a : ℕ} {g : ℕ → ℤ} (hg : isFullyActiveMultiplicative a g),
        ∃ c t : ℕ, 2 ≤ c ∧ 1 ≤ t ∧ isPrimitiveBase c ∧ a = c ^ t ∧
          ∀ B : ℕ, 2 ≤ B →
            (isNormal B (integerSeries B g) ↔
              ¬ ∃ r : ℕ, 1 ≤ r ∧ B = c ^ r)) ∧
    (∀ {c t B : ℕ} (hc : 2 ≤ c) (ht : 1 ≤ t)
        (hprimitive : isPrimitiveBase c) (hB : 2 ≤ B)
        {g : ℕ → ℤ} (hg : isFullyActiveMultiplicative (c ^ t) g),
        isNormal B (integerSeries B g) ↔
          ¬ ∃ r : ℕ, 1 ≤ r ∧ B = c ^ r) ∧
    (∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
        (d : ActiveMultiplicativeData (c ^ t)) (hactive : allPrimesActive d)
        {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = (activeCoefficients d) n)
        (ψ : ℕ) (hψ : ψ < phasePeriod r t) (L v : ℕ) (hv : v < (c ^ r) ^ L),
        Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
          (integerSeries (c ^ r) g) L v) atTop
          (𝓝 (((signedCircleLaw (integerSeries (c ^ r) g)
            (generalCircleLaw (r := r) (generalDataOfAllActive d hactive) ψ))
            (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
              (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ))) ∧
    (∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
        (d : ActiveMultiplicativeData (c ^ t)) (hactive : allPrimesActive d)
        {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = (activeCoefficients d) n)
        (L v : ℕ) (hv : v < (c ^ r) ^ L),
        Tendsto (wordNaturalFrequency (c ^ r) (integerSeries (c ^ r) g) L v) atTop
          (𝓝 ((∑ ψ : Fin (phasePeriod r t),
            (((signedCircleLaw (integerSeries (c ^ r) g)
              (generalCircleLaw (r := r) (generalDataOfAllActive d hactive) ψ.val))
              (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
                (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
                  (phasePeriod r t : ℝ)))) := by
  
  exact ⟨@LambertDigits.Distribution.allActivePhaseDiagram_exists, @LambertDigits.Distribution.allActivePhaseDiagram,
    @LambertDigits.Distribution.allActiveExcludedPhaseWord, @LambertDigits.Distribution.allActiveExcludedWord⟩

/-- Corollary 3.14 (cor:res-omega-powers). Every positive power of either prime-factor count has the same positive binary word law, nonnormality and zero-digit certificate, also in each original phase. -/
theorem prime_factor_power_digit_laws :
    (∀ (t : ℕ) (ht : 1 ≤ t),
        (∀ m : Bool, ¬ isNormal 2 (primeFactorPowerSeries t m)) ∧
        (∀ L v : ℕ, v < 2 ^ L →
          0 < binaryWordMass unmarkedBinaryLaw L v ∧
          ∀ m : Bool, Tendsto (wordNaturalFrequency 2 (primeFactorPowerSeries t m) L v) atTop
            (𝓝 (binaryWordMass unmarkedBinaryLaw L v))) ∧
        (∀ m : Bool, Tendsto (wordNaturalFrequency 2 (primeFactorPowerSeries t m) 1 0) atTop
          (𝓝 primeFactorZeroProbability)) ∧
        (5140071734829 / 10 ^ 13 : ℝ) ≤ primeFactorZeroProbability ∧
        primeFactorZeroProbability ≤ (5140071734830 / 10 ^ 13 : ℝ)) ∧
    (∀ (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) (hψ : ψ < t)
        (L v : ℕ) (hv : v < 2 ^ L),
        Tendsto (phaseWordNaturalFrequency 2 t ψ (primeFactorPowerSeries t m) L v) atTop
          (𝓝 (binaryWordMass unmarkedBinaryLaw L v))) := by
  
  exact ⟨LambertDigits.Distribution.primeFactorPowers, LambertDigits.Distribution.primeFactorPhaseWord⟩

/-- Corollary 3.15 (cor:res-plus-lambert). The plus Lambert series has an atomless signed compound-Poisson law with positive natural frequencies for every binary word and is nonnormal. -/
theorem plus_lambert_positive_digit_laws :
    (¬ isNormal 2 plusLambertValue) ∧
        IsProbabilityMeasure (plusLambertCircleLaw : Measure UnitAddCircle) ∧
        NullSingletonClass (plusLambertCircleLaw : Measure UnitAddCircle) ∧
        ∀ L v : ℕ, v < 2 ^ L →
          Tendsto (wordNaturalFrequency 2 plusLambertValue L v) atTop
            (𝓝 ((plusLambertCircleLaw
              (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
                (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
          0 < ((plusLambertCircleLaw
            (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
              (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  
  exact LambertDigits.Distribution.plusLambert

/-- Corollary 3.16 (cor:pisot-lambert-complete). The Lambert series is normal in a Pisot base exactly when the base is not a positive power of two, with ordinary normality stated explicitly for integer bases. -/
theorem pisot_lambert_normal_iff :
    (∀ β : ℝ, isPisot β →
      (isBetaNormal β (lambertValueReal β) ↔ ¬ isPositivePowerOfTwo β)) ∧
    (∀ B : ℕ, 2 ≤ B →
      (isNormal B (lambertValueReal (B : ℝ)) ↔ ¬ isPositivePowerOfTwo (B : ℝ))) := by
  
  exact ⟨LambertDigits.Distribution.pisotLambertClassification, LambertDigits.Distribution.pisotLambertIntegerClassification⟩

/-- Corollary 3.18 (cor:bailey-crandall). The Bailey-Crandall sequence has the rotated Lambert limiting law and the certified interval frequency, and is not equidistributed. -/
theorem bailey_crandall_limiting_law :
    (¬ isEquidistributedModOne baileyCrandallSequence) ∧
    Tendsto (sequenceNaturalCircleEmpirical baileyCrandallSequence) atTop
      (𝓝 baileyCrandallCircleLaw) ∧
    Tendsto baileyCrandallIntervalFrequency atTop (𝓝 divisorZeroProbability) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ divisorZeroProbability ∧
    divisorZeroProbability ≤ (50754579 / 10 ^ 8 : ℝ) := by
  exact LambertDigits.Distribution.baileyCrandallCorollary

end LambertDigits
