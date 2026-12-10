import LambertDigits.Rates.Effective.MultiValueStatisticsFinite
import LambertDigits.MultiValue.Model.WindowMass
import LambertDigits.Foundations.Analytic.RealActiveStatistics

/-! # The complete real-scale omitted-prime statistics for every class -/

noncomputable section
open Finset Filter Real LambertDigits.Foundations.Analytic
open LambertDigits.MultiValue.Model.Exponential.PaperVariance
open LambertDigits.Normality.Divergence.Exponential.PaperVariance (roundedCenter roundedCenter_error)
open scoped Classical Topology BigOperators

namespace LambertDigits.Rates.Effective

variable {rank : ℕ} {a : Fin rank → ℕ}

/-- `lem:rest`, the exact omitted primes of
one class up to the cube root of the common real source scale.
-/
def multiValueRealVariancePrimes (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (Y : ℝ) (b : Fin rank) : Finset ℕ :=
  truncatedOutsidePrimes d b (d.activeDilation Y) (d.classWindowPrimes Y)
    (realVarianceCut (d.activeSampleSize Y))

/-- `lem:rest`, the class mean is fixed
before every residue and every signed offset.
-/
def multiValueRealVarianceMean (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (Y : ℝ) (b : Fin rank) : ℝ :=
  outsideMean d b (d.activeDilation Y) (d.classWindowPrimes Y)
    (realVarianceCut (d.activeSampleSize Y))

/-- `lem:rest`, the printed nearest integer
to the actual class-specific truncated reciprocal mean.
-/
def multiValueRealVarianceCenter (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (Y : ℝ) (b : Fin rank) : ℤ :=
  roundedCenter (multiValueRealVarianceMean d Y b)

/-- `lem:rest`, the class omitted set lies
in the omitted set of the union, with every common cutoff preserved.
-/
theorem multiValueRealVariancePrimes_subset_union
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (Y : ℝ) (b : Fin rank) :
    multiValueRealVariancePrimes d Y b ⊆ realActiveVariancePrimes d.majorantModel Y := by
  intro p hp
  obtain ⟨hprime, hD, hC, hclass, hnot⟩ :=
    (mem_truncatedOutsidePrimes d b (d.activeDilation Y) (d.classWindowPrimes Y)
      (realVarianceCut (d.activeSampleSize Y)) p).mp hp
  apply (LambertDigits.Normality.Divergence.Exponential.PaperVariance.mem_truncatedOutsidePrimes
    d.majorantModel (d.activeDilation Y) (d.activeWindowPrimes Y)
      (realVarianceCut (d.activeSampleSize Y)) p).mpr
  refine ⟨hprime, hD, hC, ⟨b, hclass⟩, ?_⟩
  intro hwindow
  exact hnot (mem_filter.mpr ⟨hwindow, hclass⟩)

/-- `lem:rest`, the common union bound
controls every class mean, without any individual density hypothesis.
-/
theorem multiValueRealVarianceMean_le_union
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (Y : ℝ) (b : Fin rank) :
    multiValueRealVarianceMean d Y b ≤ realActiveVarianceMean d.majorantModel Y :=
  sum_le_sum_of_subset_of_nonneg (multiValueRealVariancePrimes_subset_union d Y b)
    (fun _ _ _ => by positivity)

/-- `lem:rest`, the actual class center
has the exact half-unit rounding error at every real scale.
-/
theorem multiValueRealVarianceCenter_error
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (Y : ℝ) (b : Fin rank) :
    |multiValueRealVarianceMean d Y b - (multiValueRealVarianceCenter d Y b : ℝ)| ≤
      1 / 2 := roundedCenter_error _

/-- `lem:rest`, `lem:var` (the corresponding statement), all five
literal estimates hold at every sufficiently large real scale, uniformly
in every class, residue and signed square-root offset. One absolute constant
precedes all multi-value data; each center is the printed rounded class mean.
-/
theorem multiValue_real_omitted_prime_statistics :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {rank : ℕ} {a : Fin rank → ℕ}
      (d : LambertDigits.MultiValue.Model.MultiValueData a), ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) ≤
        d.activeSampleSize Y,
      ∀ b : Fin rank,
        MultiValueRealOutsideStatisticsAt (D := d.activeDilation Y) d b
          (d.classWindowPrimes Y)
          (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN
          (d.activeNu Y) C (multiValueRealVarianceCenter d Y b) := by
  obtain ⟨C₀, hC₀, hmean⟩ := realActiveOutsideCenterUniform
  refine ⟨2 * C₀ + 30, by positivity, ?_⟩
  intro rank a d
  filter_upwards [hmean d.majorantModel, realActiveSampleAdmissible d.majorantModel,
    realActiveVarianceCutSize d.majorantModel,
    realActiveVariancePrimeBoundary d.majorantModel,
    d.majorantModel.activeNu_tendsto.eventually_ge_atTop (C₀ + 1)]
      with Y hσ hN hsize hboundary hν
  refine ⟨hN, ?_⟩
  intro b
  have hσclass := (multiValueRealVarianceMean_le_union d Y b).trans hσ
  have hcard : ((multiValueRealVariancePrimes d Y b).card : ℝ) ≤
      (realActiveVariancePrimes d.majorantModel Y).card := by
    exact_mod_cast card_le_card (multiValueRealVariancePrimes_subset_union d Y b)
  have hboundaryclass : 24 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ) *
      (multiValueRealVariancePrimes d Y b).card ^ 2 / d.activeSampleSize Y ≤ 1 := by
    apply le_trans _ hboundary
    have hQ : (0 : ℝ) ≤ LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) :=
      Nat.cast_nonneg _
    have hN0 : 0 ≤ d.activeSampleSize Y := (by positivity :
      (0 : ℝ) ≤ 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y) : ℝ)).trans hN
    gcongr
  exact multiValueRealOutsideStatisticsAtOfFinite d b (d.classWindowPrimes Y)
    (LambertDigits.Foundations.Entropy.framework_modulus_pos (d.activeDilation Y)) hN
    (realFrameModulusPrimeSupport (d.activeDilation Y)) hsize
    (d.activeNu Y) C₀ hC₀ hν hσclass hboundaryclass

#print axioms multiValueRealVariancePrimes_subset_union
#print axioms multiValueRealVarianceMean_le_union
#print axioms multiValueRealVarianceCenter_error
#print axioms multiValue_real_omitted_prime_statistics

end LambertDigits.Rates.Effective
