import LambertDigits.Distribution.FullyActive
import LambertDigits.Resonance.Natural

/-! Closed natural resonance endpoints. Every statement below is the
unchanged general theorem with its single AS premise supplied by the correlation theorem. -/
noncomputable section
open Filter MeasureTheory LambertDigits.Resonance.Natural LambertDigits.Binary LambertDigits.Digits.Laws LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Binary.FiniteEncoding LambertDigits.Binary.PrimeFactorPowers
open scoped Topology BigOperators NNReal
namespace LambertDigits.Distribution

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section),
the fully active natural input follows from Theorem AS.
-/
theorem correlationInputNat :
    ∀ A : ℝ, CorrelationInputNat {p : ℕ | p.Prime} A :=
  @LambertDigits.Resonance.Natural.correlationInputNat_of_theoremAS theoremAS_fullyActive

/-- Paper: thm:res-digits (Theorem 3.6(i)), the literal raw data of Definition.
-/
theorem pureCircleFromRaw :
    ∀ {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t),
    Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
      (𝓝 (pureModelProbability (r := r) d.toPureLocalData ψ)) :=
  @LambertDigits.Resonance.Natural.pureCircleFromRaw_from_AS theoremAS_fullyActive

/-- Paper: thm:res-digits (Theorem 3.6(ii)), the literal raw data of Definition.
-/
theorem pureModelFromRaw :
    ∀ {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r),
    (∀ ψ : ℕ, ψ < phasePeriod r t →
      IsProbabilityMeasure (pureCircleMeasure (r := r) d.toPureLocalData ψ) ∧
      NullSingletonClass (pureCircleMeasure (r := r) d.toPureLocalData ψ) ∧
      circleFourier (pureCircleMeasure (r := r) d.toPureLocalData ψ) 1 ≠ 0) ∧
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) :=
  @LambertDigits.Resonance.Natural.pureModelFromRaw_from_AS theoremAS_fullyActive

/-- Paper: thm:res-digits (Theorem 3.6(iii)), the literal raw data of Definition.
-/
theorem pureWordsFromRaw :
    ∀ {c r t : ℕ} (d : PureLocalFactors c t) (hr : 1 ≤ r),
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
                (phasePeriod r t : ℝ)))) :=
  @LambertDigits.Resonance.Natural.pureWordsFromRaw_from_AS theoremAS_fullyActive

/-- Paper: thm:res-general (Theorem 3.11).
-/
theorem generalResonance :
    ∀ {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t),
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
          (pureModelLaw (r := r) s ψ)) :=
  @LambertDigits.Resonance.Natural.generalResonance_from_AS theoremAS_fullyActive

/-- Paper: thm:res-general (Theorem 3.11) and
cor:res-general-natural-conditional (Corollary 3.12),
the circle law and natural words on all scales.
-/
theorem generalNaturalConclusion :
    ∀ {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t),
    LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d :=
  @LambertDigits.Resonance.Natural.generalNaturalConclusion_of_theoremAS theoremAS_fullyActive

/-- Paper: thm:binhit (Theorem 3.8), the minus map.
-/
theorem binaryHitting_minus :
    ∀ {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho),
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift
        (fun m => (LambertDigits.Digits.Laws.sourcesMinus m).card) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift
        (fun m => (LambertDigits.Digits.Laws.sourcesMinus m).card) rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift
          (fun n => (LambertDigits.Digits.Laws.sourcesMinus n).card) rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  @LambertDigits.Resonance.Natural.binaryHitting_minus theoremAS_fullyActive

/-- Paper: thm:binhit (Theorem 3.8), the plus map.
-/
theorem binaryHitting_plus :
    ∀ {r : ℕ} (rho : Fin r → ℤ) (hrho : Function.Injective rho),
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift LambertDigits.Arithmetic.Model.Hplus rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    Tendsto (prefixVectorDistribution
      (LambertDigits.Poisson.Hits.countAtShift LambertDigits.Arithmetic.Model.Hplus rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin r => 1))) ∧
    ∀ v : Fin r → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m =>
        LambertDigits.Poisson.Hits.countAtShift LambertDigits.Arithmetic.Model.Hplus rho m = v)) atTop
        (𝓝 (∏ i, Real.exp (-1) / (Nat.factorial (v i) : ℝ))) :=
  @LambertDigits.Resonance.Natural.binaryHitting_plus theoremAS_fullyActive

/-- Paper: thm:binhit (Theorem 3.8), all selected tau heights and actual marks.
-/
theorem binaryHitting_tau :
    ∀ (R : ℕ) (hR : 1 ≤ R) {r : ℕ}
    (rho : Fin r → ℤ) (hrho : Function.Injective rho),
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution
      (LambertDigits.Poisson.Hits.tauPatternsHits R rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution
        (LambertDigits.Poisson.Hits.tauPatternsIntensity LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR r))) ∧
    Tendsto (prefixVectorDistribution (LambertDigits.Poisson.Hits.tauPatternsHits R rho)) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution
        (LambertDigits.Poisson.Hits.tauPatternsIntensity LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR r))) ∧
    ∀ v : Fin r → LambertDigits.Digits.Laws.OddResidue R → ℕ,
      Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal
        (LambertDigits.Poisson.Hits.tauPatternsEvent R rho v)) atTop
        (𝓝 (LambertDigits.Poisson.Hits.tauPatternsMass LambertDigits.Digits.Laws.elementaryMarkDensity R v)) :=
  @LambertDigits.Resonance.Natural.binaryHitting_tau theoremAS_fullyActive

/-- Paper: cor:res-phase-diagram (Corollary 3.13), every integer base.
-/
theorem allActivePhaseDiagram :
    ∀ {c t B : ℕ} (hc : 2 ≤ c) (ht : 1 ≤ t)
    (hprimitive : IsPrimitiveBase c) (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : IsMAllActive (c ^ t) g),
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ B = c ^ r :=
  @LambertDigits.Resonance.Natural.allActivePhaseDiagram_from_AS theoremAS_fullyActive

/-- Paper: cor:res-phase-diagram (Corollary 3.13), every excluded base.
-/
theorem allActiveNatural :
    ∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ t)) (hactive : AllPrimesActive d),
    LambertDigits.Certificates.GeneralNaturalConclusion (r := r)
      (generalDataOfAllActive d hactive) :=
  @LambertDigits.Resonance.Natural.allActiveNatural_from_AS theoremAS_fullyActive

/-- Paper: cor:res-phase-diagram (Corollary 3.13), original coefficients and phase.
-/
theorem allActiveExcludedPhaseWord :
    ∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ t)) (hactive : AllPrimesActive d)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (ψ : ℕ) (hψ : ψ < phasePeriod r t) (L v : ℕ) (hv : v < (c ^ r) ^ L),
    Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
      (seriesValue (c ^ r) g) L v) atTop
      (𝓝 (((signedCircleLaw (seriesValue (c ^ r) g)
        (proxyCircleLaw (r := r) (generalDataOfAllActive d hactive) ψ))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) :=
  @LambertDigits.Resonance.Natural.allActiveExcludedPhaseWord_from_AS theoremAS_fullyActive

/-- Paper: cor:res-phase-diagram (Corollary 3.13), unrestricted original words.
-/
theorem allActiveExcludedWord :
    ∀ {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarData (c ^ t)) (hactive : AllPrimesActive d)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (L v : ℕ) (hv : v < (c ^ r) ^ L),
    Tendsto (wordNaturalFrequency (c ^ r) (seriesValue (c ^ r) g) L v) atTop
      (𝓝 ((∑ ψ : Fin (phasePeriod r t),
        (((signedCircleLaw (seriesValue (c ^ r) g)
          (proxyCircleLaw (r := r) (generalDataOfAllActive d hactive) ψ.val))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
              (phasePeriod r t : ℝ))) :=
  @LambertDigits.Resonance.Natural.allActiveExcludedWord_from_AS theoremAS_fullyActive

/-- Paper: cor:res-phase-diagram (Corollary 3.13), existence of the primitive base.
-/
theorem allActivePhaseDiagram_exists :
    ∀ {a : ℕ} {g : ℕ → ℤ} (hg : IsMAllActive a g),
    ∃ c t : ℕ, 2 ≤ c ∧ 1 ≤ t ∧ IsPrimitiveBase c ∧ a = c ^ t ∧
      ∀ B : ℕ, 2 ≤ B →
        (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔
          ¬ ∃ r : ℕ, 1 ≤ r ∧ B = c ^ r) :=
  @LambertDigits.Resonance.Natural.allActivePhaseDiagram_exists_from_AS theoremAS_fullyActive

/-- Paper: cor:res-omega-powers (Corollary 3.14), nonnormality of either series.
-/
theorem primeFactorNotNormal :
    ∀ (t : ℕ) (ht : 1 ≤ t) (m : Bool),
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (number t m) :=
  @LambertDigits.Resonance.Natural.primeFactorNotNormal_from_AS theoremAS_fullyActive

/-- Paper: cor:res-omega-powers (Corollary 3.14), every original phase.
-/
theorem primeFactorPhaseWord :
    ∀ (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) (hψ : ψ < t)
    (L v : ℕ) (hv : v < 2 ^ L),
    Tendsto (phaseWordNaturalFrequency 2 t ψ (number t m) L v) atTop
      (𝓝 (binaryWordMass unmarkedCircleLaw L v)) :=
  @LambertDigits.Resonance.Natural.primeFactorPhaseWord_from_AS theoremAS_fullyActive

/-- Paper: cor:res-omega-powers (Corollary 3.14), unrestricted natural words.
-/
theorem primeFactorWord :
    ∀ (t : ℕ) (ht : 1 ≤ t) (m : Bool) (L v : ℕ) (hv : v < 2 ^ L),
    Tendsto (wordNaturalFrequency 2 (number t m) L v) atTop
      (𝓝 (binaryWordMass unmarkedCircleLaw L v)) ∧
    0 < binaryWordMass unmarkedCircleLaw L v :=
  @LambertDigits.Resonance.Natural.primeFactorWord_from_AS theoremAS_fullyActive

/-- Paper: cor:res-omega-powers (Corollary 3.14), the existing numerical certificate.
-/
theorem primeFactorZero :
    ∀ (t : ℕ) (ht : 1 ≤ t) (m : Bool),
    Tendsto (wordNaturalFrequency 2 (number t m) 1 0) atTop
      (𝓝 LambertDigits.Certificates.pZeroQTwo) ∧
    (5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
    LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) :=
  @LambertDigits.Resonance.Natural.primeFactorZero_from_AS theoremAS_fullyActive

/-- Paper: cor:res-omega-powers (Corollary 3.14), both prime-factor counts.
The boolean `false` denotes omega and `true` denotes Omega.
-/
theorem primeFactorPowers :
    ∀ (t : ℕ) (ht : 1 ≤ t),
    (∀ m : Bool, ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (number t m)) ∧
    (∀ L v : ℕ, v < 2 ^ L →
      0 < binaryWordMass unmarkedCircleLaw L v ∧
      ∀ m : Bool, Tendsto (wordNaturalFrequency 2 (number t m) L v) atTop
        (𝓝 (binaryWordMass unmarkedCircleLaw L v))) ∧
    (∀ m : Bool, Tendsto (wordNaturalFrequency 2 (number t m) 1 0) atTop
      (𝓝 LambertDigits.Certificates.pZeroQTwo)) ∧
    (5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
    LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) :=
  @LambertDigits.Resonance.Natural.primeFactorPowers_from_AS theoremAS_fullyActive

/-- Paper: cor:res-plus-lambert (Corollary 3.15), the original series.
-/
theorem plusLambertNotNormal :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 plusLambertValue :=
  @LambertDigits.Resonance.Natural.plusLambertNotNormal_from_AS theoremAS_fullyActive

/-- Paper: cor:res-plus-lambert (Corollary 3.15), natural word frequencies.
-/
theorem plusLambertWord :
    ∀ (L v : ℕ) (hv : v < 2 ^ L),
    Tendsto (wordNaturalFrequency 2 plusLambertValue L v) atTop
      (𝓝 ((plusLambertCircleLaw
        (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
          (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ)) :=
  @LambertDigits.Resonance.Natural.plusLambertWord_from_AS theoremAS_fullyActive

/-- Paper: cor:res-plus-lambert (Corollary 3.15), the full natural conclusion.
-/
theorem plusLambert :
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 plusLambertValue) ∧
    IsProbabilityMeasure (plusLambertCircleLaw : Measure UnitAddCircle) ∧
    NullSingletonClass (plusLambertCircleLaw : Measure UnitAddCircle) ∧
    ∀ L v : ℕ, v < 2 ^ L →
      Tendsto (wordNaturalFrequency 2 plusLambertValue L v) atTop
        (𝓝 ((plusLambertCircleLaw
          (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
            (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
      0 < ((plusLambertCircleLaw
        (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
          (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ) :=
  @LambertDigits.Resonance.Natural.plusLambert_from_AS theoremAS_fullyActive

#print axioms LambertDigits.Distribution.correlationInputNat
#print axioms LambertDigits.Distribution.pureCircleFromRaw
#print axioms LambertDigits.Distribution.pureModelFromRaw
#print axioms LambertDigits.Distribution.pureWordsFromRaw
#print axioms LambertDigits.Distribution.generalResonance
#print axioms LambertDigits.Distribution.generalNaturalConclusion
#print axioms LambertDigits.Distribution.binaryHitting_minus
#print axioms LambertDigits.Distribution.binaryHitting_plus
#print axioms LambertDigits.Distribution.binaryHitting_tau
#print axioms LambertDigits.Distribution.allActivePhaseDiagram
#print axioms LambertDigits.Distribution.allActiveNatural
#print axioms LambertDigits.Distribution.allActiveExcludedPhaseWord
#print axioms LambertDigits.Distribution.allActiveExcludedWord
#print axioms LambertDigits.Distribution.allActivePhaseDiagram_exists
#print axioms LambertDigits.Distribution.primeFactorNotNormal
#print axioms LambertDigits.Distribution.primeFactorPhaseWord
#print axioms LambertDigits.Distribution.primeFactorWord
#print axioms LambertDigits.Distribution.primeFactorZero
#print axioms LambertDigits.Distribution.primeFactorPowers
#print axioms LambertDigits.Distribution.plusLambertNotNormal
#print axioms LambertDigits.Distribution.plusLambertWord
#print axioms LambertDigits.Distribution.plusLambert

end LambertDigits.Distribution
