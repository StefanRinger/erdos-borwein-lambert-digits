import LambertDigits.Pairs.FixedGap.Endpoints
import LambertDigits.Pairs.FixedGap.PrimeCountRates
import LambertDigits.Pairs.FixedGap.TauConstants
import LambertDigits.Pairs.FixedGap.TauConclusions
import LambertDigits.Distribution.FullyActive

/-! # Closed progression endpoints for the single-gap theorem -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Distribution

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the complete genuine
uniform progression law, with fully active AS discharged. -/
theorem uniformProgressionLaw : LambertDigits.Pairs.FixedGap.UniformProgressionLaw :=
  LambertDigits.Pairs.FixedGap.uniformProgressionLaw theoremAS_fullyActive

/-- Paper: lem:sg-progressions (Lemma C.2), the literal complete
progression law at every sufficiently large real scale, including 0≤D≤1. -/
theorem progressionLocalLaw
    {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      ∀ W : ℕ, 1 ≤ W → W ∣ LambertDigits.Pairs.FixedGap.modelPeriod u →
        (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ (25 : ℕ) → ∀ s : ℤ,
          0 ≤ LambertDigits.Pairs.FixedGap.classFactor d b m s W u ∧
            LambertDigits.Pairs.FixedGap.classFactor d b m s W u ≤ 1 ∧
          |(W : ℝ) * LambertDigits.Pairs.FixedGap.progressionMass d b m s W u -
            LambertDigits.Pairs.FixedGap.centralMass u * LambertDigits.Pairs.FixedGap.classFactor d b m s W u| ≤
              C * LambertDigits.Pairs.FixedGap.centralMass u * LambertDigits.Pairs.FixedGap.relativeErrorRate u :=
  LambertDigits.Pairs.FixedGap.progressionLocalLaw theoremAS_fullyActive d b hb m

/-- Paper: eq:sg-mark-split (Equation C.16), the proved relative
mark mismatch, with the original fixed-cut order and fully active AS discharged. -/
theorem relativeMarkMismatch : LambertDigits.Pairs.FixedGap.RelativeMarkMismatch :=
  LambertDigits.Pairs.FixedGap.relativeMarkMismatch theoremAS_fullyActive

/-- Paper: cor:single-gap (Corollary 4.7), the exact natural phase
density exists for every signed m and arbitrary mark set S, at every real scale. -/
theorem singleGapPhaseDensity {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) :
    ∃ κ : ℝ, LambertDigits.Pairs.FixedGap.HasPhaseDensity d b m S κ :=
  LambertDigits.Pairs.FixedGap.phaseDensityExists d b m S

/-- Paper: cor:single-gap (Corollary 4.7), the complete literal marked
law on every real dyadic interval; fully active AS is discharged. -/
theorem singleGapDyadicLaw {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) (S : Set (ℤ × ℤ)) :
    ∃ κ : ℝ, LambertDigits.Pairs.FixedGap.HasPhaseDensity d b m S κ ∧
      Tendsto (LambertDigits.Pairs.FixedGap.normalizedDyadicCount d b m S) atTop (𝓝 κ) :=
  LambertDigits.Pairs.FixedGap.markedDyadicAssembly uniformProgressionLaw relativeMarkMismatch d b hb m S

/-- Paper: cor:single-gap (Corollary 4.7), eq:single-gap (Equation 4.6).
The literal natural phase density and the exact marked prefix asymptotic
share the same constant on all real scales, with no analytical premise. -/
theorem singleGapOnEveryRealScale {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) (S : Set (ℤ × ℤ)) :
    ∃ κ : ℝ, LambertDigits.Pairs.FixedGap.HasPhaseDensity d b m S κ ∧
      Tendsto (LambertDigits.Pairs.FixedGap.normalizedPrefixCount d b m S) atTop (𝓝 κ) :=
  LambertDigits.Pairs.FixedGap.singleGapOnEveryRealScale theoremAS_fullyActive d b hb m S

/-- Paper: cor:single-gap (Corollary 4.7), the ω equality prefix
count with the explicit relative rate and fully active AS discharged. -/
theorem omegaEqualPrefixRate (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*Real.sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun n => LambertDigits.Digits.Laws.omega n=LambertDigits.Digits.Laws.omega (n+b))).card : ℝ)-1| ≤
            C*LambertDigits.Pairs.FixedGap.relativeErrorRate x :=
  LambertDigits.Pairs.FixedGap.omegaEqualPrefixRate theoremAS_fullyActive b hb

/-- Paper: cor:single-gap (Corollary 4.7), the Ω equality prefix
count with the explicit relative rate and fully active AS discharged. -/
theorem bigOmegaEqualPrefixRate (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(2*Real.sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun n => ArithmeticFunction.cardFactors n=ArithmeticFunction.cardFactors (n+b))).card : ℝ)-1| ≤
            C*LambertDigits.Pairs.FixedGap.relativeErrorRate x :=
  LambertDigits.Pairs.FixedGap.bigOmegaEqualPrefixRate theoremAS_fullyActive b hb

/-- Paper: cor:single-gap (Corollary 4.7), the actual τ odd-ratio
density constant, defined independently of the binary exponent. -/
theorem tauRatioConstantDensity (a a' : ℕ) :
    Tendsto (fun x : ℝ =>
      (((Finset.Ioc 0 ⌊x⌋₊).filter
        (fun n => a'*LambertDigits.Digits.Laws.markU (n+1)=a*LambertDigits.Digits.Laws.markU n)).card : ℝ)/x)
      atTop (𝓝 (LambertDigits.Pairs.FixedGap.tauRatioConstant a a')) :=
  LambertDigits.Pairs.FixedGap.tauRatioConstantDensity a a'

/-- Paper: cor:single-gap (Corollary 4.7), the literal τ equality
prefix limit. The separate positivity assertion is not included in this head. -/
theorem tauEqualityPrefixLimit :
    Tendsto (fun x : ℝ => (2*Real.sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
      (((Finset.Ioc 0 ⌊x⌋₊).filter
        (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.tau n=LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1))).card : ℝ))
      atTop (𝓝 (LambertDigits.Pairs.FixedGap.tauRatioConstant 1 1)) :=
  LambertDigits.Pairs.FixedGap.tauEqualityPrefixLimit theoremAS_fullyActive

/-- Paper: cor:single-gap (Corollary 4.7), the complete τ equality
asymptotic with its strictly positive actual natural-density constant. -/
theorem tauEqualityLaw :
    0 < LambertDigits.Pairs.FixedGap.tauEqualityConstant ∧
      Tendsto (fun x : ℝ => (2*Real.sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun n => LambertDigits.Digits.Foundation.BinaryObstruction.tau n=LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1))).card : ℝ))
        atTop (𝓝 LambertDigits.Pairs.FixedGap.tauEqualityConstant) :=
  LambertDigits.Pairs.FixedGap.tauEqualityLaw theoremAS_fullyActive

/-- Paper: cor:single-gap (Corollary 4.7), the complete τ ratio
asymptotic for every signed binary exponent and coprime odd numerator
and denominator, with positive actual density independent of that exponent. -/
theorem tauRatioLaw {a a' : ℕ} (ha : Odd a) (ha' : Odd a')
    (hcop : Nat.Coprime a a') (m : ℤ) :
    0 < LambertDigits.Pairs.FixedGap.tauRatioConstant a a' ∧
      Tendsto (fun x : ℝ => (2*Real.sqrt (Real.pi*LambertDigits.Correlation.Interface.lam x)/x)*
        (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n =>
          (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n+1) : ℝ)=
            (2 : ℝ)^m*(a : ℝ)/(a' : ℝ)*(LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ))).card : ℝ))
        atTop (𝓝 (LambertDigits.Pairs.FixedGap.tauRatioConstant a a')) :=
  LambertDigits.Pairs.FixedGap.tauRatioLaw theoremAS_fullyActive ha ha' hcop m

end LambertDigits.Distribution

#check @LambertDigits.Distribution.uniformProgressionLaw
#print axioms LambertDigits.Distribution.uniformProgressionLaw
#check @LambertDigits.Distribution.progressionLocalLaw
#print axioms LambertDigits.Distribution.progressionLocalLaw

#check @LambertDigits.Distribution.relativeMarkMismatch
#print axioms LambertDigits.Distribution.relativeMarkMismatch
#check @LambertDigits.Distribution.singleGapPhaseDensity
#print axioms LambertDigits.Distribution.singleGapPhaseDensity

#check @LambertDigits.Distribution.singleGapDyadicLaw
#print axioms LambertDigits.Distribution.singleGapDyadicLaw

#check @LambertDigits.Distribution.singleGapOnEveryRealScale
#print axioms LambertDigits.Distribution.singleGapOnEveryRealScale

#check @LambertDigits.Distribution.omegaEqualPrefixRate
#print axioms LambertDigits.Distribution.omegaEqualPrefixRate
#check @LambertDigits.Distribution.bigOmegaEqualPrefixRate
#print axioms LambertDigits.Distribution.bigOmegaEqualPrefixRate
#check @LambertDigits.Distribution.tauRatioConstantDensity
#print axioms LambertDigits.Distribution.tauRatioConstantDensity
#check @LambertDigits.Distribution.tauEqualityPrefixLimit
#print axioms LambertDigits.Distribution.tauEqualityPrefixLimit

#check @LambertDigits.Distribution.tauEqualityLaw
#print axioms LambertDigits.Distribution.tauEqualityLaw
#check @LambertDigits.Distribution.tauRatioLaw
#print axioms LambertDigits.Distribution.tauRatioLaw
