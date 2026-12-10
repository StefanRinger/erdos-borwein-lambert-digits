import LambertDigits.Foundations.Analytic.RealRemainderConclusion
import LambertDigits.Foundations.Analytic.RealEntropyBoundary
import LambertDigits.Foundations.Analytic.RealScaleGrowth
import LambertDigits.Foundations.Analytic.RealActiveStatistics

/-! literal real active-frame the corresponding statement closure.
Every finite signed offset set is quantified after one common threshold;
no normality or remainder-entropy assumption remains.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), both actual remainder entropy bounds
at every sufficiently large real multiplicative output scale. -/
theorem realActiveRemainderEntropy {a : ℕ} (d : MStarDataDiv a) :
    ∃ C4 Ccap : ℝ, 0 < C4 ∧ 0 < Ccap ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y,
      RealRemainderEntropyAt d (d.activeSampleSize Y) (d.activeDilation Y)
        (d.activeWindowPrimes Y) hN (d.activeNu Y) C4 Ccap := by
  obtain ⟨C, hC, hOutside⟩ := realActiveOmittedPrimeStatistics
  obtain ⟨hC4, hCcap⟩ := realRemainderConstantsPos d hC
  refine ⟨realRemainderLogConstant d C, realRemainderCapConstant, hC4, hCcap, ?_⟩
  have hQ := realActiveFrameModulusLeRpow d (1 / 4) (by norm_num)
  have hrep := realRepeatedMomentTendstoZero d.activeSampleSize
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) d.activeDilation
    d.activeSampleSize_tendsto hQ d.activeDilation_tendsto
  have hsmall := realSmallMomentTendstoOne d.activeSampleSize
    (fun Y => LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) d.activeSampleSize_tendsto hQ
  filter_upwards [hOutside d, d.activeSampleSize_tendsto.eventually_ge_atTop 4,
    d.activeDilation_tendsto.eventually_ge_atTop 2,
    d.activeDilation_tendsto.eventually_ge_atTop (d.S₀.sup id),
    d.activeNu_tendsto.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp d.activeNu_tendsto).eventually_ge_atTop 1,
    hrep.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hsmall.eventually_le_const (by norm_num : (1 : ℝ) < 2)]
      with Y hOut hNlarge hD hS hnu hlognu hrepeated hsmallY
  obtain ⟨hN, hOut⟩ := hOut
  refine ⟨hN, realRemainderEntropyAtOfOutside d (d.activeWindowPrimes Y)
    hN hNlarge hD ?_ hC hnu hlognu hrepeated hsmallY (realActiveVarianceCenter d Y) hOut⟩
  exact fun p hp => (Finset.le_sup (f := id) hp).trans hS

end LambertDigits.Foundations.Analytic
