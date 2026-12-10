import LambertDigits.Basic

/-! # Resonance vocabulary for the Lambert-series paper

Abbreviations preserve the
original definitions and their exact quantifier and normalization conventions.
The internal names on their right-hand sides are implementation details.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical Topology NNReal ENNReal
namespace LambertDigits

/-- The raw c-pure local factors, including signed marks, zeros, exceptional factors at valuation zero, linear exponent growth and polynomial unit growth.
-/
abbrev PureLocalFactors := @LambertDigits.Resonance.Natural.PureLocalFactors

/-- The original coefficient product g(n) of the raw pure local factors (Definition and equation (3.2)).
-/
abbrev pureCoefficients := @LambertDigits.Resonance.Natural.PureLocalFactors.coeff

/-- The pure exponent and unit-mark data, with the exponential packaging bound derived from the raw assumptions.
-/
abbrev pureFactorization := @LambertDigits.Resonance.Natural.PureLocalFactors.toPureLocalData

/-- The fully active general local factors: ordinary G_p(0)=1 and G_p(1)=a, nonzero exceptional H_p(0), signed higher values and fixed exponential growth.
-/
abbrev GeneralLocalFactors := @LambertDigits.Binary.GeneralLocalData

/-- The original signed coefficient product for general local factors.
-/
abbrev generalCoefficients := @LambertDigits.Binary.GeneralLocalData.coeff

/-- A c-power exponent and a unit mark for every local value, with the pure growth conditions and all exceptional factors retained.
-/
abbrev PureFactorization := @LambertDigits.Binary.PureLocalData

/-- The position phase period t/gcd(r,t), denoted t-prime.
-/
abbrev phasePeriod := @LambertDigits.Binary.phasePeriod

/-- The natural frequency of a word in the absolute-value digit expansion, conditioned on a position phase and normalized by t-prime/X.
-/
abbrev phaseWordNaturalFrequency := @LambertDigits.Binary.phaseWordNaturalFrequency

/-- The unrestricted natural frequency of a word in the absolute-value digit expansion, with a real prefix cutoff.
-/
abbrev wordNaturalFrequency := @LambertDigits.Binary.wordNaturalFrequency

/-- The exactly uniform probability law of the fractional parts B^m alpha on a dyadic interval of real scale, restricted to one position phase.
-/
abbrev uniformPhaseEmpirical := @LambertDigits.Binary.uniformPhaseEmpirical

/-- The phase-conditioned empirical finite circle measure normalized by t-prime/Y on the real dyadic interval (Y,2Y].
-/
abbrev phaseEmpirical := @LambertDigits.Binary.phaseEmpirical

/-- The image of a half-open interval [a,b) in the circle, used for word cylinders I_w.
-/
abbrev circleCylinder := @LambertDigits.Digits.Laws.circleCylinder

/-- The Fourier coefficient of a measure on the unit circle at an integer frequency.
-/
abbrev circleFourier := @LambertDigits.Digits.Laws.circleFourier

/-- The digit measure obtained by reflecting the circle law exactly when the original series value is negative.
-/
abbrev signedCircleLaw := @LambertDigits.Digits.Laws.signedCircleLaw

/-- The Poisson circle measure mu_psi built from exact integer unit marks and their phase densities (equation (3.12)). -/
abbrev pureCircleMeasure := @LambertDigits.Binary.pureCircleMeasure

/-- The pure Poisson circle law as a finite measure with its original phase.
-/
abbrev pureModelLaw := @LambertDigits.Resonance.Natural.pureModelLaw

/-- The pure Poisson circle law as a probability measure with its original phase.
-/
abbrev pureModelProbability := @LambertDigits.Resonance.Natural.pureModelProbability

/-- The Poisson circle measure for general local factors, retaining actual rational type weights after finite encodings.
-/
abbrev generalCircleMeasure := @LambertDigits.Binary.proxyCircleMeasure

/-- The general Poisson circle law as a finite measure, with the original phase and signed series convention.
-/
abbrev generalCircleLaw := @LambertDigits.Binary.proxyCircleLaw

/-- The three original general-local conclusions: the real-scale circle law, natural word frequencies in every phase and their unrestricted equal phase average; this predicate does not assert positivity.
-/
abbrev generalNaturalConclusion := @LambertDigits.Certificates.GeneralNaturalConclusion

/-- Partially active local factors with a prime set of positive Mertens density, ordinary first values a or 1, nonzero exceptional initial factors and an exponential growth witness (equation (3.1)). -/
abbrev PartialLocalFactors := @LambertDigits.NumberFields.Galois.PartiallyActiveFactors

/-- Partially active pure data: the local-factor record, exact exponent and unit-mark decomposition, linear exponent growth and polynomial mark growth.
-/
abbrev PartialPureData := @LambertDigits.NumberFields.Galois.PartiallyActiveData

/-- The local factors carried by a partially active pure dataset.
-/
abbrev partialFactors := @LambertDigits.NumberFields.Galois.PartiallyActiveData.factors

/-- The original coefficient product of partially active pure data (equation (3.2)). -/
abbrev partialCoefficients {c t : ℕ} (d : PartialPureData c t) : ℕ → ℤ :=
  d.factors.coeff

/-- The active prime set P_0 outside the finite exceptional set.
-/
abbrev activePrimeSet {c t : ℕ} (d : PartialPureData c t) : Set ℕ :=
  d.factors.P₀

/-- The positive Mertens density kappa_0 of the active prime set.
-/
abbrev activeDensity {c t : ℕ} (d : PartialPureData c t) : ℝ :=
  d.factors.κ₀

/-- The full original exponent kappa(n), including exceptional valuation-zero terms (equation (3.2)). -/
abbrev partialExponent := @LambertDigits.NumberFields.Galois.PartiallyActiveData.exponent

/-- The signed original unit mark U(n), with local zeros and exceptional valuation-zero factors retained (equation (3.2)). -/
abbrev partialUnitMark := @LambertDigits.NumberFields.Galois.PartiallyActiveData.unitMark

/-- The natural density pi-infinity_(u,phi) of an exact unit mark and original source phase.
-/
abbrev partialMarkDensity := @LambertDigits.NumberFields.Galois.PartiallyActiveData.markDensity

/-- The density pi_(gamma,phi) of an original unit residue class and source phase.
-/
abbrev partialClassDensity := @LambertDigits.NumberFields.Galois.PartiallyActiveData.classDensity

/-- The density delta of the nonzero original coefficients in partially active data.
-/
abbrev partialSupportDensity := @LambertDigits.NumberFields.Galois.PartiallyActiveData.supportDensity

/-- The Poisson intensity of a column, subcell and exact signed unit mark (equation (3.12)). -/
abbrev partialRate := @LambertDigits.NumberFields.Galois.PartiallyActiveData.rate

/-- The original Poisson circle measure for partially active pure data.
-/
abbrev partialCircleMeasure := @LambertDigits.NumberFields.Galois.PartiallyActiveData.circleMeasure

/-- The original Poisson circle law as a finite measure for partially active pure data.
-/
abbrev partialCircleLaw := @LambertDigits.NumberFields.Galois.PartiallyActiveData.circleLaw

/-- The phase-conditioned cylinder mass after the exact sign reflection for the original partially active series.
-/
abbrev partialWordMass := @LambertDigits.NumberFields.Galois.PartiallyActiveData.naturalWordMass

/-- The original phase-conditioned circle limit along all real dyadic scales.
-/
abbrev partialAllScaleLaw := @LambertDigits.NumberFields.Galois.PartiallyActiveData.allScaleLaw

/-- The natural word limits in every original position phase, including sign reflection.
-/
abbrev partialPhaseWordLaw := @LambertDigits.NumberFields.Galois.PartiallyActiveData.naturalWordLaw

/-- The unrestricted natural word limits equal to the average of all original phase masses.
-/
abbrev partialWordLaw := @LambertDigits.NumberFields.Galois.PartiallyActiveData.unrestrictedNaturalWordLaw

/-- The complete original partially active conclusion: joint counts, real circle limits, positive conditional and unrestricted natural word frequencies, atomlessness, a nonzero first Fourier coefficient and nonnormality.
-/
abbrev OriginalNaturalLaws := @LambertDigits.Partial.OriginalNaturalLaws

/-- The original marked Poisson counting law on a prescribed real-scale filter, with independent cells in each phase and their equal phase mixture.
-/
abbrev JointCountingLaw := @LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw

/-- The three marked counting conclusions: collision and void lower bounds, joint Poisson limits under positive excess, and the weaker signed-mean criterion on the same real scale set.
-/
abbrev arithmeticCountingConclusion := @LambertDigits.Pairs.Arithmetic.ArithmeticCountingInterface

/-- The original pure local factors viewed as partially active data with every ordinary prime active, preserving all coefficients and marks.
-/
abbrev fullyActiveData := @LambertDigits.Pairs.Arithmetic.fullyActiveData

/-- The full dilation average Ex_R of positive parts of original unit-class collision errors (equation (3.6)). -/
abbrev partialPaperExcess := @LambertDigits.NumberFields.Galois.PartiallyActiveData.paperExcess

/-- The finite unit residue classes modulo B^R used in the original collision counts (equation (3.5)). -/
abbrev partialUnitClasses := @LambertDigits.NumberFields.Galois.PartiallyActiveData.unitClasses

/-- The unordered original source-pair collision count C_gamma(u), divided by the real source scale u (equation (3.5)). -/
abbrev partialCollision := @LambertDigits.NumberFields.Galois.PartiallyActiveData.collision

/-- The original collision constant Gamma_gamma=t/(2r) times the sum of squared source-phase densities (equation (3.4)). -/
abbrev partialCollisionConstant := @LambertDigits.NumberFields.Galois.PartiallyActiveData.collisionConstant

/-- The sum over unit classes of original unordered source pairs 1<=n<n-prime<=X.
-/
abbrev partialCumulativePairs := @LambertDigits.NumberFields.Galois.PartiallyActiveData.totalCumulativePairs

/-- The sum of the original unit-class collision constants.
-/
abbrev partialTotalCollisionConstant := @LambertDigits.NumberFields.Galois.PartiallyActiveData.totalCollisionConstant

/-- The classwise natural source-pair limits N_(2,gamma)(X)/X -> Gamma_gamma on real scales.
-/
abbrev partialClassCumulativeLimits := @LambertDigits.NumberFields.Galois.PartiallyActiveData.ClassCumulativeLimits

/-- The classwise dyadic source-pair limits C_gamma(u) -> Gamma_gamma on real scales.
-/
abbrev partialClassDyadicLimits := @LambertDigits.NumberFields.Galois.PartiallyActiveData.ClassDyadicLimits

/-- The full or near integer dilation family (1-eta)D(Y)<d<=D(Y).
-/
abbrev dilationIndices := @LambertDigits.Arithmetic.Model.PaperArray.words

/-- The size of the dilation family, providing its exact averaging denominator.
-/
abbrev dilationCount := @LambertDigits.Arithmetic.Model.PaperArray.M

/-- The paper dilation parameter D(Y) of the arithmetic counting construction.
-/
abbrev dilationScale := @LambertDigits.Arithmetic.Model.PaperParameter.D

/-- The scale parameter lambda(X)=log(log X), used in the half-activity distance criterion.
-/
abbrev logLogScale := @LambertDigits.Correlation.Interface.lam

/-- The active-prime mismatch Delta_A(X) from the minus set of every relevant real character, minimized over the paper character range.
-/
abbrev activeCharacterDistance := @LambertDigits.Correlation.Interface.halfMismatch

/-- The number of positive integers m<=X satisfying a predicate, with real cutoff X.
-/
abbrev prefixCount := @LambertDigits.Arithmetic.Model.prefixCount

/-- The number of integers Y<m<=2Y satisfying a predicate, with real scale Y.
-/
abbrev dyadicCount := @LambertDigits.Arithmetic.Model.dyadicCount

/-- The positive-prefix proportion of a predicate with natural cutoff, used to define local source densities.
-/
abbrev predicateProportion := @LambertDigits.Resonance.ZeroBlocks.predicateProportion

/-- The exact test for an original nonzero unit residue and source phase.
-/
abbrev partialResiduePredicate := @LambertDigits.NumberFields.Galois.PartiallyActiveData.residueMarkPredicate

/-- The original signed unit mark and exponent-minus-rn source phase label (equation (3.3)). -/
abbrev partialMarkLabel := @LambertDigits.NumberFields.Galois.PartiallyActiveData.literalMarkLabel

/-- The uniform empirical distribution of a finite count vector on the positive prefix 1<=m<=X, with a real cutoff.
-/
abbrev prefixVectorDistribution := @LambertDigits.Resonance.Natural.prefixVectorDistribution

/-- The uniform empirical distribution of a finite count vector on the real dyadic interval (Y,2Y].
-/
abbrev dyadicVectorDistribution := @LambertDigits.Poisson.Hits.scalesVectorDistribution

/-- The law of independent Poisson coordinates, embedded in a finite real Euclidean space.
-/
abbrev poissonVectorDistribution := @LambertDigits.Probability.poissonVectorDistribution

/-- The count vector at a finite list of integer offsets from the sampled height.
-/
abbrev shiftedCounts := @LambertDigits.Poisson.Hits.countAtShift

/-- The finite set of positive sources n with n-omega(n)=m.
-/
abbrev omegaMinusSources := @LambertDigits.Digits.Laws.sourcesMinus

/-- The number of positive sources n with n+omega(n)=m.
-/
abbrev omegaPlusCount := @LambertDigits.Arithmetic.Model.Hplus

/-- The odd residue classes modulo 2^R used to distinguish divisor unit marks.
-/
abbrev OddResidue := @LambertDigits.Digits.Laws.OddResidue

/-- The canonical elementary density of the odd part of tau(n), used in the binary compound-Poisson law.
-/
abbrev divisorMarkDensity := @LambertDigits.Digits.Laws.elementaryMarkDensity

/-- The established specification of the canonical divisor-mark density; it is supplied internally and is not an extra hypothesis.
-/
abbrev divisorMarkDensitySpec := @LambertDigits.Digits.Laws.elementaryMarkDensity_spec

/-- The actual counts at selected divisor heights and odd residue marks.
-/
abbrev divisorPatternCounts := @LambertDigits.Poisson.Hits.tauPatternsHits

/-- The intensity vector for selected divisor heights and odd residue marks.
-/
abbrev divisorPatternRates := @LambertDigits.Poisson.Hits.tauPatternsIntensity

/-- The event that every selected divisor height and odd mark has its prescribed count.
-/
abbrev divisorPatternEvent := @LambertDigits.Poisson.Hits.tauPatternsEvent

/-- The product-Poisson atom probability for selected divisor heights and odd mark classes.
-/
abbrev divisorPatternMass := @LambertDigits.Poisson.Hits.tauPatternsMass

/-- The normalized dyadic count of unordered equal-source pairs for n+f(n).
-/
abbrev plusCollision := @LambertDigits.Additive.Model.C_f

/-- The full dilation mean of positive collision excess for n+f(n).
-/
abbrev plusCollisionExcess := @LambertDigits.Additive.Model.excessF

/-- The near or full dilation mean of the collision count for n+f(n).
-/
abbrev plusCollisionMean := @LambertDigits.Additive.Model.TameModel.dilationCollisionMean_f

/-- The cumulative unordered source-pair count for n+f(n), before any target-height restriction.
-/
abbrev plusCumulativePairs := @LambertDigits.Pairs.Arithmetic.tamePlusCumulativePairs

/-- The normalized dyadic count of unordered equal-source pairs for the integer height n-f(n).
-/
abbrev minusCollision := @LambertDigits.Pairs.Arithmetic.additiveMinusCollision

/-- The actual finite preimage count of the integer height n-f(n) at a natural target.
-/
abbrev minusRepresentationCount := @LambertDigits.Pairs.Arithmetic.additiveMinusCount

/-- The full dilation mean of positive collision excess for n-f(n).
-/
abbrev minusCollisionExcess := @LambertDigits.Pairs.Arithmetic.additiveMinusExcess

/-- The cumulative unordered source-pair count for n-f(n).
-/
abbrev minusCumulativePairs := @LambertDigits.Pairs.Arithmetic.additiveMinusPairs

/-- The condition that no positive original source has integer height n-f(n)=m.
-/
abbrev minusEmptyHeight := @LambertDigits.Pairs.Arithmetic.additiveMinusEmpty

/-- The signed full mean collision excess for n+f(n), with positive parts omitted.
-/
abbrev plusSignedExcess := @LambertDigits.Pairs.Arithmetic.tamePlusSignedExcess

/-- The signed full mean collision excess for n-f(n), with positive parts omitted.
-/
abbrev minusSignedExcess := @LambertDigits.Pairs.Arithmetic.tameMinusSignedExcess

/-- The epsilon-form empty-height lower bound at every real dyadic scale for n+f(n).
-/
abbrev plusDyadicVoidLower := @LambertDigits.Additive.Model.dyadicLowerBound

/-- The epsilon-form natural empty-height lower bound for n+f(n) at every real prefix scale.
-/
abbrev plusNaturalVoidLower := @LambertDigits.Additive.Model.globalLowerBound

/-- The original full positive collision-excess mean for n+omega(n).
-/
abbrev omegaPlusExcess := @LambertDigits.Sieve.Shared.excessPlus

/-- The original full positive collision-excess mean for n-omega(n).
-/
abbrev omegaMinusExcess := @LambertDigits.Sieve.Shared.excessMinus

/-- The cumulative upper-pair criterion for n+omega(n), in the extended-real limsup form.
-/
abbrev omegaPlusUpperCriterion := @LambertDigits.Pairs.Logarithmic.upperPairBound

/-- The extended-real cumulative limsup upper-pair criterion for n-omega(n).
-/
abbrev omegaMinusUpperCriterion := @LambertDigits.Pairs.Arithmetic.OmegaMinusUpperCriterion

/-- The original cumulative unordered source-pair count for n+omega(n).
-/
abbrev omegaPlusPairs := @LambertDigits.Pairs.Arithmetic.omegaPlusPairs

/-- The original cumulative unordered source-pair count for n-omega(n).
-/
abbrev omegaMinusPairs := @LambertDigits.Pairs.Arithmetic.omegaMinusPairs

/-- The original dyadic source-pair collision ratio for n+omega(n).
-/
abbrev omegaPlusCollision := @LambertDigits.Arithmetic.Model.Cplus

/-- The original dyadic source-pair collision ratio for n-omega(n).
-/
abbrev omegaMinusCollision := @LambertDigits.Arithmetic.Model.Cminus

/-- The finite original preimage counter for n-omega(n), used in count-word laws.
-/
abbrev omegaMinusCount := @LambertDigits.Pairs.Arithmetic.omegaMinusCount

/-- Natural and dyadic joint Poisson laws for count words at every injective integer pattern; these are count values, not base digits.
-/
abbrev countWordLaws := @LambertDigits.Pairs.Arithmetic.UnmarkedNaturalWordLaws

/-- The condition that an integer base is not a proper perfect power.
-/
abbrev isPrimitiveBase := @LambertDigits.Binary.IsPrimitiveBase

/-- Membership in the fully active portion of the class M_a-star, with every ordinary prime active.
-/
abbrev isFullyActiveMultiplicative := @LambertDigits.Binary.IsMAllActive

/-- The local-factor data for the extended multiplicative class M_a-star, including its exceptional prime set and active-prime density.
-/
abbrev ActiveMultiplicativeData := @LambertDigits.Resonance.ZeroBlocks.MStarData

/-- The condition that every prime outside the finite exceptional set is active.
-/
abbrev allPrimesActive := @LambertDigits.Binary.AllPrimesActive

/-- The original coefficient product in the class M_a-star.
-/
abbrev activeCoefficients := @LambertDigits.Resonance.ZeroBlocks.MStarData.coeff

/-- The original fully active M_a-star data viewed as general local factors, preserving every coefficient.
-/
abbrev generalDataOfAllActive := @LambertDigits.Binary.generalDataOfAllActive

/-- The series sum 2^(t*f(n)-n), where false selects f=omega and true selects f=Omega.
-/
abbrev primeFactorPowerSeries := @LambertDigits.Binary.PrimeFactorPowers.number

/-- The mass of a binary word cylinder under a real-valued circle law.
-/
abbrev binaryWordMass := @LambertDigits.Digits.Laws.binaryWordMass

/-- The plus Lambert value L_+(2)=sum_(n>=1) 1/(2^n+1).
-/
abbrev plusLambertValue := @LambertDigits.Binary.plusLambertValue

/-- The atomless signed compound-Poisson circle law of L_+(2).
-/
abbrev plusLambertCircleLaw := @LambertDigits.Binary.plusLambertCircleLaw

/-- The condition beta=2^j for a positive natural exponent j.
-/
abbrev isPositivePowerOfTwo := @LambertDigits.Pisot.Transfer.IsPositivePowerOfTwo

/-- The sequence x_d=frac(sum_(1<=k<=d) (2^d-1)/(2^k-1)).
-/
abbrev baileyCrandallSequence := @LambertDigits.Digits.Laws.baileyCrandall

/-- Ordinary uniform distribution of a real sequence modulo one, tested on every interval in [0,1].
-/
abbrev isEquidistributedModOne := @LambertDigits.Digits.Laws.IsEquidistributedModOne

/-- The natural empirical circle law of a sequence with a real positive-prefix cutoff.
-/
abbrev sequenceNaturalCircleEmpirical := @LambertDigits.Applications.Natural.sequenceNaturalCircleEmpiricalReal

/-- The rotation by -E(2) of the divisor compound-Poisson circle law.
-/
abbrev baileyCrandallCircleLaw := @LambertDigits.Certificates.baileyCrandallCircleLaw

/-- The natural frequency of x_d in [2-E(2),5/2-E(2)), with a real prefix cutoff.
-/
abbrev baileyCrandallIntervalFrequency := @LambertDigits.Applications.Natural.baileyNaturalIntervalFrequency

/-- Strict positivity of every valid general-local word mass in each phase
and of its unrestricted phase average, in the general local theorem.
-/
def generalWordFrequenciesPositive {c r t : ℕ} (d : GeneralLocalFactors (c ^ t)) : Prop :=
  (∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ, v < (c ^ r) ^ L →
    0 < (((signedCircleLaw (integerSeries (c ^ r) (generalCoefficients d))
      (generalCircleLaw (r := r) d ψ))
      (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
        (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
  (∀ L v : ℕ, v < (c ^ r) ^ L →
    0 < (∑ ψ : Fin (phasePeriod r t),
      (((signedCircleLaw (integerSeries (c ^ r) (generalCoefficients d))
        (generalCircleLaw (r := r) d ψ.val))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
            (phasePeriod r t : ℝ))

/-- The non-half-activity alternative or the eventual half-activity
character-distance lower bound with one fixed A>=1.
-/
def admissibleActivity {c t : ℕ} (C_AS : ℝ) (d : PartialPureData c t) : Prop :=
  activeDensity d ≠ (1 / 2 : ℝ) ∨
    (activeDensity d = (1 / 2 : ℝ) ∧ ∃ A : ℝ, 1 ≤ A ∧
      ∀ᶠ X : ℝ in atTop,
        C_AS * Real.log (logLogScale X) ≤ activeCharacterDistance (activePrimeSet d) A X)

/-- The original joint counting, real-scale circle and both natural word
laws supplied by the collision criterion.
-/
def partialNaturalConclusion {c t : ℕ} (d : PartialPureData c t) (r : ℕ) : Prop :=
  (∀ R : ℕ, 0 < R → JointCountingLaw d r R atTop) ∧
    partialAllScaleLaw d r ∧ partialPhaseWordLaw d r ∧ partialWordLaw d r

/-- The exact absolute class-error limit, absolute full dilation mean and
positive excess limit for fixed original data and resolution.
-/
def sourcePairLimits {c t : ℕ} (d : PartialPureData c t) (r R : ℕ) : Prop :=
  Tendsto (fun u : ℝ => ∑ γ ∈ partialUnitClasses d r R,
    |partialCollision d r R γ u - partialCollisionConstant d r R γ|) atTop (𝓝 0) ∧
  Tendsto (fun Y : ℝ =>
    (∑ a ∈ dilationIndices Y (1 / 2 : ℝ),
      ∑ γ ∈ partialUnitClasses d r R,
        |partialCollision d r R γ ((dilationScale Y : ℝ) * Y / a) -
          partialCollisionConstant d r R γ|) /
      (dilationCount Y (1 / 2 : ℝ) : ℝ)) atTop (𝓝 0) ∧
  Tendsto (partialPaperExcess d r R) atTop (𝓝 0)

/-- The original local source densities, their exact unit-class decomposition,
positive support mass, finite first mark moment and real prefix moment bound
(Lemma, extended by Theorem).
-/
def localDensityConclusion {c t : ℕ} (d : PartialPureData c t) (r : ℕ) : Prop :=
  (∀ u φ : ℤ,
    Tendsto (predicateProportion (fun n : ℕ =>
      partialUnitMark d n = u ∧
        ((partialExponent d n : ℤ) - (r : ℤ) * n) % t = φ % t))
      atTop (𝓝 (partialMarkDensity d r u φ))) ∧
  (∀ R γ φ : ℕ,
    Tendsto (predicateProportion (fun n : ℕ =>
      partialResiduePredicate d r R γ φ (partialMarkLabel d r n)))
      atTop (𝓝 (partialClassDensity d r R γ φ))) ∧
  (∀ R γ φ : ℕ, φ < t →
    partialClassDensity d r R γ φ =
      ∑' u : ℤ, if u ≠ 0 ∧ u.natAbs.Coprime c ∧
          u % ((c ^ r) ^ R : ℕ) = (γ : ℤ)
        then partialMarkDensity d r u φ else 0) ∧
  partialSupportDensity d =
    (∑ φ ∈ Finset.range t, ∑' u : ℤ,
      if u ≠ 0 then partialMarkDensity d r u φ else 0) ∧
  0 < partialSupportDensity d ∧
  Summable (fun z : Fin t × ℤ =>
    |(z.2 : ℝ)| * partialMarkDensity d r z.2 z.1.val) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, |(partialUnitMark d n : ℝ)|) ≤ C * x

end LambertDigits
