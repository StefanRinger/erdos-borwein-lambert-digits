import LambertDigits.Foundations.Analytic.RealRemainderConsequences

/-! final assembly of the complete literal real-source the corresponding statement,
including arbitrary signed read sets and both normalized joint-entropy limits.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence LambertDigits.Foundations.Analytic
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: lem:Frest (Lemma F.3).
-/
theorem realActiveRemainderEntropy {a : ℕ} (d : MStarDataDiv a) :
    ∃ C4 Ccap : ℝ, 0 < C4 ∧ 0 < Ccap ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y,
      RealRemainderEntropyAt d (d.activeSampleSize Y) (d.activeDilation Y)
        (d.activeWindowPrimes Y) hN (d.activeNu Y) C4 Ccap :=
  LambertDigits.Foundations.Analytic.realActiveRemainderEntropy d

/-- Paper: lem:Frest (Lemma F.3).
-/
theorem realAdditiveRemainderEntropy :
    ∃ C4 Ccap : ℝ, 0 < C4 ∧ 0 < Ccap ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y) : ℝ) ≤ LambertDigits.Arithmetic.Model.PaperParameter.N Y,
      RealRemainderEntropyAt additiveRecordData (LambertDigits.Arithmetic.Model.PaperParameter.N Y)
        (LambertDigits.Arithmetic.Model.PaperParameter.D Y) (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y) hN
        (LambertDigits.Arithmetic.Model.PaperParameter.nu Y) C4 Ccap :=
  LambertDigits.Foundations.Analytic.realAdditiveRemainderEntropy

/-- Paper: lem:Frest (Lemma F.3).
-/
theorem realActiveJointRemainderLittleO {a : ℕ} (d : MStarDataDiv a)
    (T : ℝ → Finset ℤ) (capacity : ℝ → ℝ)
    (hOffsets : ∀ᶠ Y : ℝ in atTop, ∀ t ∈ T Y, |(t : ℝ)| ≤ sqrt (d.activeSampleSize Y))
    (hCapacity : ∀ᶠ Y : ℝ in atTop, 0 < capacity Y)
    (hCard : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ((T Y).card : ℝ) ≤ K * capacity Y) :
    Tendsto (fun Y : ℝ => realJointRemainderEntropyBits d (d.activeSampleSize Y)
      (d.activeDilation Y) (d.activeWindowPrimes Y) (T Y) / capacity Y) atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.realActiveJointRemainderLittleO d T capacity hOffsets hCapacity hCard

/-- Paper: lem:Frest (Lemma F.3).
-/
theorem realAdditiveJointRemainderLittleO (T : ℝ → Finset ℤ) (capacity : ℝ → ℝ)
    (hOffsets : ∀ᶠ Y : ℝ in atTop, ∀ t ∈ T Y, |(t : ℝ)| ≤ sqrt (LambertDigits.Arithmetic.Model.PaperParameter.N Y))
    (hCapacity : ∀ᶠ Y : ℝ in atTop, 0 < capacity Y)
    (hCard : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ((T Y).card : ℝ) ≤ K * capacity Y) :
    Tendsto (fun Y : ℝ => realJointRemainderEntropyBits additiveRecordData
      (LambertDigits.Arithmetic.Model.PaperParameter.N Y) (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
      (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y) (T Y) / capacity Y) atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.realAdditiveJointRemainderLittleO T capacity hOffsets hCapacity hCard

end LambertDigits.Distribution
