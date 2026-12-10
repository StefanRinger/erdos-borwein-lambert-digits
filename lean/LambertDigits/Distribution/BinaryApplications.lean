import LambertDigits.Distribution.FullyActive
import LambertDigits.Applications.Natural.MainBinary
import LambertDigits.Distribution.PisotApplications
import LambertDigits.Applications.Natural.BaileyEndpoints

/-! # Closed sharp binary applications and Main Theorem
-/
noncomputable section
open Filter MeasureTheory Finset
open LambertDigits.Digits.Laws LambertDigits.Certificates LambertDigits.Applications.Classical
open scoped Classical Topology NumberField
universe u
namespace LambertDigits.Distribution
variable {K : Type u} [Field K] [NumberField K]

/-- Paper: thm:main-binary (Main Theorem). Closed source: `LambertDigits.Applications.Natural.mainBinary`.
-/
theorem mainBinary :
    (¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) ∧
    (¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 qTwo) ∧
    NullSingletonClass (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec) ∧
    NullSingletonClass unmarkedCircleLaw ∧
    (∀ R v : ℕ, v < 2 ^ R →
      (0 < (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
          (binaryWordInterval R v) ∧
        Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          atTop (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
            (binaryWordInterval R v))) ∧
        Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          atTop (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
            (binaryWordInterval R v)))) ∧
      (0 < unmarkedCircleLaw.real (binaryWordInterval R v) ∧
        Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R qTwo v) atTop
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R qTwo v) atTop
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))))) ∧
    ((50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
      LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ)) :=
  LambertDigits.Applications.Natural.mainBinary theoremAS_fullyActive

/-- Paper: prop:zero-digit-certificates (Proposition D.1). Closed source: `LambertDigits.Applications.Natural.erdosBorweinZeroDigitCertificate`.
-/
theorem erdosBorweinZeroDigitCertificate :
    Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroErdosBorwein) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
    LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) :=
  LambertDigits.Applications.Natural.erdosBorweinZeroDigitCertificate theoremAS_fullyActive

/-- Paper: prop:zero-digit-certificates (Proposition D.1). Closed source: `LambertDigits.Applications.Natural.qTwoZeroDigitCertificate`.
-/
theorem qTwoZeroDigitCertificate :
    Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 LambertDigits.Digits.Laws.qTwo 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroQTwo) ∧
    (5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
    LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) :=
  LambertDigits.Applications.Natural.qTwoZeroDigitCertificate theoremAS_fullyActive

/-- Paper: prop:zero-digit-certificates (Proposition D.1). Closed source: `LambertDigits.Applications.Natural.zeroDigitProbabilityCertificates`.
-/
theorem zeroDigitProbabilityCertificates :
    ((50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
      LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
      LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ)) ∧
    (1 / 2 : ℝ) < LambertDigits.Certificates.pZeroErdosBorwein :=
  LambertDigits.Applications.Natural.zeroDigitProbabilityCertificates

/-- Paper: cor:bailey-crandall (Corollary 3.18). Closed source: `LambertDigits.Applications.Natural.baileyCrandallCorollary`.
-/
theorem baileyCrandallCorollary :
    (¬ IsEquidistributedModOne baileyCrandall) ∧
    Tendsto (LambertDigits.Applications.Natural.sequenceNaturalCircleEmpiricalReal baileyCrandall) atTop
      (𝓝 baileyCrandallCircleLaw) ∧
    Tendsto LambertDigits.Applications.Natural.baileyNaturalIntervalFrequency atTop (𝓝 pZeroErdosBorwein) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ pZeroErdosBorwein ∧
    pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) :=
  LambertDigits.Applications.Natural.baileyCrandallCorollary theoremAS_fullyActive

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.mainBinary
#print axioms LambertDigits.Distribution.erdosBorweinZeroDigitCertificate
#print axioms LambertDigits.Distribution.qTwoZeroDigitCertificate
#print axioms LambertDigits.Distribution.zeroDigitProbabilityCertificates
#print axioms LambertDigits.Distribution.baileyCrandallCorollary
