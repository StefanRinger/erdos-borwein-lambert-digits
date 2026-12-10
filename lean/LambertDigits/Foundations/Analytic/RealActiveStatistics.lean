import LambertDigits.Foundations.Analytic.RealOutsideStatistics
import LambertDigits.Foundations.Analytic.RealActiveCenter

/-! real active statistics. Final real active-frame closure for F.2.
The source is `uniformOn(probe N Q s)` with N:Real; the constant is absolute
and the actual common rounded center precedes every residue and shift.
-/
noncomputable section
open Finset Filter Real
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), all five literal omitted-prime
statistics over the original real source, with one absolute constant before
all active data, no density hypothesis, and every real scale eventually.
The actual active window, frame modulus, and rounded center are unchanged. -/
theorem realActiveOmittedPrimeStatistics :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℕ} (d : MStarDataDiv a),
      ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤ d.activeSampleSize Y,
      RealOutsideStatisticsAt (D := d.activeDilation Y) d (d.activeWindowPrimes Y)
        (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN
        (d.activeNu Y) C (realActiveVarianceCenter d Y) := by
  obtain ⟨C₀, hC₀, hmean⟩ := realActiveOutsideCenterUniform
  refine ⟨2 * C₀ + 30, by positivity, ?_⟩
  intro a d
  filter_upwards [hmean d, realActiveSampleAdmissible d,
    realActiveVarianceCutSize d, realActiveVariancePrimeBoundary d,
    d.activeNu_tendsto.eventually_ge_atTop (C₀ + 1)]
      with Y hσ hN hsize hboundary hν
  refine ⟨hN, ?_⟩
  have hh := realOutsideStatisticsAtOfFinite d (d.activeWindowPrimes Y)
    (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN
    (realFrameModulusPrimeSupport (d.activeDilation Y)) hsize
    (d.activeNu Y) C₀ hC₀ hν hσ hboundary
  simpa only [realActiveVariancePrimes, realActiveVarianceMean,
    realActiveVarianceCenter] using hh

end LambertDigits.Foundations.Analytic
