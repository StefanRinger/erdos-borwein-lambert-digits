import LambertDigits.Foundations.Analytic.RealRemainderLimit
import LambertDigits.Foundations.Analytic.RealActiveRemainder
import LambertDigits.Foundations.Analytic.RealAdditiveRemainder
import LambertDigits.Foundations.Analytic.RealReadDensity

/-! the o(M ell) conclusion for both literal real frames.
The capacity is arbitrary, so the caller may substitute exactly M*ell.
The full signed square-root window and the actual joint record are kept.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the actual multiplicative joint
remainder has vanishing entropy divided by every admissible paper capacity. -/
theorem realActiveJointRemainderLittleO {a : ℕ} (d : MStarDataDiv a)
    (T : ℝ → Finset ℤ) (capacity : ℝ → ℝ)
    (hOffsets : ∀ᶠ Y : ℝ in atTop, ∀ t ∈ T Y, |(t : ℝ)| ≤ sqrt (d.activeSampleSize Y))
    (hCapacity : ∀ᶠ Y : ℝ in atTop, 0 < capacity Y)
    (hCard : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ((T Y).card : ℝ) ≤ K * capacity Y) :
    Tendsto (fun Y : ℝ => realJointRemainderEntropyBits d (d.activeSampleSize Y)
      (d.activeDilation Y) (d.activeWindowPrimes Y) (T Y) / capacity Y) atTop (𝓝 0) := by
  obtain ⟨C4, Ccap, hC4, hCcap, hBound⟩ := realActiveRemainderEntropy d
  exact realJointRemainderRatioTendstoZero d d.activeSampleSize d.activeDilation
    d.activeWindowPrimes d.activeNu T capacity hC4.le hCcap.le hBound hOffsets hCapacity hCard
    (d.activeNu_tendsto.eventually_ge_atTop 1) (realActiveReadDensityLogNuTendsto d)
    d.activeDilation_tendsto

/-- Paper: lem:Frest (Lemma F.3), the actual additive dummy-payload
joint remainder has the same vanishing normalized entropy over all real scales. -/
theorem realAdditiveJointRemainderLittleO (T : ℝ → Finset ℤ) (capacity : ℝ → ℝ)
    (hOffsets : ∀ᶠ Y : ℝ in atTop, ∀ t ∈ T Y, |(t : ℝ)| ≤ sqrt (LambertDigits.Arithmetic.Model.PaperParameter.N Y))
    (hCapacity : ∀ᶠ Y : ℝ in atTop, 0 < capacity Y)
    (hCard : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ((T Y).card : ℝ) ≤ K * capacity Y) :
    Tendsto (fun Y : ℝ => realJointRemainderEntropyBits additiveRecordData
      (LambertDigits.Arithmetic.Model.PaperParameter.N Y) (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
      (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y) (T Y) / capacity Y) atTop (𝓝 0) := by
  obtain ⟨C4, Ccap, hC4, hCcap, hBound⟩ := realAdditiveRemainderEntropy
  exact realJointRemainderRatioTendstoZero additiveRecordData LambertDigits.Arithmetic.Model.PaperParameter.N
    LambertDigits.Arithmetic.Model.PaperParameter.D LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet LambertDigits.Arithmetic.Model.PaperParameter.nu
    T capacity hC4.le hCcap.le hBound hOffsets hCapacity hCard
    (LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1) realAdditiveReadDensityLogNuTendsto
    LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto

end LambertDigits.Foundations.Analytic
