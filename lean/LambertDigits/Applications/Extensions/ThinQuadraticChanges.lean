import LambertDigits.Applications.Extensions.ThinQuadraticKernels
import LambertDigits.Applications.Extensions.PrimeIndexArithmetic
import LambertDigits.Pisot.Twist.Definitions

/-! Thin changes of the actual U/V sums. No prime
or parity condition is imposed on either index set in the transfer lemmas. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist
open scoped BigOperators Classical Topology symmDiff
namespace LambertDigits.Applications.Extensions

/-- Paper: cor:prime-index (Corollary 9.18), subtraction of two literal
subset series is the signed original-index perturbation.
-/
theorem indicatorSeriesSubEqWeighted (v : ℕ+ → ℝ) (hv : Summable v)
    (A P : Set ℕ) :
    (∑' a : ℕ+, if (a : ℕ) ∈ A then v a else 0) -
      (∑' a : ℕ+, if (a : ℕ) ∈ P then v a else 0) =
        ∑' a : ℕ+, (indexDifference A P (a : ℕ) : ℝ) * v a := by
  have hA : Summable (fun a : ℕ+ => if (a : ℕ) ∈ A then v a else 0) := by
    apply hv.norm.of_norm_bounded
    intro a
    by_cases ha : (a : ℕ) ∈ A <;> simp [ha]
  have hP : Summable (fun a : ℕ+ => if (a : ℕ) ∈ P then v a else 0) := by
    apply hv.norm.of_norm_bounded
    intro a
    by_cases ha : (a : ℕ) ∈ P <;> simp [ha]
  rw [← hA.tsum_sub hP]
  apply tsum_congr
  intro a
  by_cases ha : (a : ℕ) ∈ A <;> by_cases hp : (a : ℕ) ∈ P <;>
    simp [indexDifference, integerSetIndicator, ha, hp]

/-- Paper: cor:prime-index (Corollary 9.18), exact difference of the
original U sums, retaining every changed even index.
-/
theorem quadraticUIndexDifference {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A P : Set ℕ) :
    primeUSeries k ε A - primeUSeries k ε P =
      ∑' a : ℕ+, (indexDifference A P (a : ℕ) : ℝ) *
        ((1 : ℝ) / (quadraticU k ε (a : ℕ) : ℝ)) :=
  indicatorSeriesSubEqWeighted _ (quadraticUReciprocalSummable hp) A P

/-- Paper: cor:prime-index (Corollary 9.18), exact difference of the
original V sums with the same arbitrary natural index sets.
-/
theorem quadraticVIndexDifference {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A P : Set ℕ) :
    primeVSeries k ε A - primeVSeries k ε P =
      ∑' a : ℕ+, (indexDifference A P (a : ℕ) : ℝ) *
        ((1 : ℝ) / (quadraticV k ε (a : ℕ) : ℝ)) :=
  indicatorSeriesSubEqWeighted _ (quadraticVReciprocalSummable hp) A P

/-- Paper: cor:prime-index (Corollary 9.18), thin U perturbations are
mean-periodic after the exact integral matrix that multiplies by gamma.
-/
theorem thinQuadraticWeightedUMeanPeriodic {k ε : ℤ} (hp : QuadraticParameters k ε)
    (c : ℕ → ℤ) (hcBound : ∀ a : ℕ, |(c a : ℝ)| ≤ 1)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (∑' a : ℕ+, (c (a : ℕ) : ℝ) * ((1 : ℝ) / (quadraticU k ε (a : ℕ) : ℝ)))
      (pisotDegree (quadraticBeta k ε))) := by
  have hβ := quadraticBeta_isPisot hp
  let c₀ := restrictCoefficient ((negativeOddIndices ε)ᶜ) c
  let c₁ := restrictCoefficient (negativeOddIndices ε) c
  have h₀ := thinPeriodicKernelSeriesMeanPeriodic hβ c₀ chiOdd
    (restrictCoefficientBound _ c hcBound) (restrictCoefficientThin _ c hc)
    chiOdd_abs_le_one 2 (by decide) chiOdd_periodic
  have h₁ := thinPeriodicKernelSeriesMeanPeriodic hβ c₁ chiFour
    (restrictCoefficientBound _ c hcBound) (restrictCoefficientThin _ c hc)
    chiFour_abs_le_one 4 (by decide) chiFour_periodic
  have hsum : MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (periodicKernelSeries (quadraticBeta k ε) c₀ chiOdd +
        periodicKernelSeries (quadraticBeta k ε) c₁ chiFour)
      (pisotDegree (quadraticBeta k ε))) := by
    rw [torusPowerOrbit_add]
    exact h₀.add h₁
  rw [quadraticWeightedUIdentity hp c hcBound]
  exact meanPeriodicApproximation_quadratic_scale hp _ hsum

/-- Paper: cor:prime-index (Corollary 9.18), the two true V kernels
give a mean-periodic perturbation for both recurrence signs.
-/
theorem thinQuadraticWeightedVMeanPeriodic {k ε : ℤ} (hp : QuadraticParameters k ε)
    (c : ℕ → ℤ) (hcBound : ∀ a : ℕ, |(c a : ℝ)| ≤ 1)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (∑' a : ℕ+, (c (a : ℕ) : ℝ) * ((1 : ℝ) / (quadraticV k ε (a : ℕ) : ℝ)))
      (pisotDegree (quadraticBeta k ε))) := by
  have hβ := quadraticBeta_isPisot hp
  let c₀ := restrictCoefficient ((negativeOddIndices ε)ᶜ) c
  let c₁ := restrictCoefficient (negativeOddIndices ε) c
  have h₀ := thinPeriodicKernelSeriesMeanPeriodic hβ c₀ chiFour
    (restrictCoefficientBound _ c hcBound) (restrictCoefficientThin _ c hc)
    chiFour_abs_le_one 4 (by decide) chiFour_periodic
  have h₁ := thinPeriodicKernelSeriesMeanPeriodic hβ c₁ chiOdd
    (restrictCoefficientBound _ c hcBound) (restrictCoefficientThin _ c hc)
    chiOdd_abs_le_one 2 (by decide) chiOdd_periodic
  rw [quadraticWeightedVIdentity hp c hcBound, torusPowerOrbit_add]
  exact h₀.add h₁

/-- Paper: cor:prime-index (Corollary 9.18), the entire thin index
change of the original U sum has a mean-periodic actual power orbit.
-/
theorem thinUIndexDifferenceMeanPeriodic {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (primeUSeries k ε A - primeUSeries k ε P) (pisotDegree (quadraticBeta k ε))) := by
  rw [quadraticUIndexDifference hp A P]
  exact thinQuadraticWeightedUMeanPeriodic hp (indexDifference A P)
    (indexDifferenceBound A P) (indexDifferenceThin A P hthin)

/-- Paper: cor:prime-index (Corollary 9.18), the corresponding complete
thin perturbation statement for the original V sum.
-/
theorem thinVIndexDifferenceMeanPeriodic {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (primeVSeries k ε A - primeVSeries k ε P) (pisotDegree (quadraticBeta k ε))) := by
  rw [quadraticVIndexDifference hp A P]
  exact thinQuadraticWeightedVMeanPeriodic hp (indexDifference A P)
    (indexDifferenceBound A P) (indexDifferenceThin A P hthin)

/-- Paper: cor:prime-index (Corollary 9.18), thin original U-index
changes preserve Haar genericity in both directions.
-/
theorem thinUIndexHaarTransfer {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    HaarGeneric (torusPowerOrbit (quadraticBeta k ε)
      (primeUSeries k ε A) (pisotDegree (quadraticBeta k ε))) ↔
    HaarGeneric (torusPowerOrbit (quadraticBeta k ε)
      (primeUSeries k ε P) (pisotDegree (quadraticBeta k ε))) := by
  have ht := haarGeneric_torusPowerOrbit_add_iff (t := primeUSeries k ε P)
    (quadraticBeta_isPisot hp) (thinUIndexDifferenceMeanPeriodic hp A P hthin)
  have he : primeUSeries k ε P + (primeUSeries k ε A - primeUSeries k ε P) =
      primeUSeries k ε A := by ring
  rwa [he] at ht

/-- Paper: cor:prime-index (Corollary 9.18), the same two-sided
transfer for every thin change of the original V indices.
-/
theorem thinVIndexHaarTransfer {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    HaarGeneric (torusPowerOrbit (quadraticBeta k ε)
      (primeVSeries k ε A) (pisotDegree (quadraticBeta k ε))) ↔
    HaarGeneric (torusPowerOrbit (quadraticBeta k ε)
      (primeVSeries k ε P) (pisotDegree (quadraticBeta k ε))) := by
  have ht := haarGeneric_torusPowerOrbit_add_iff (t := primeVSeries k ε P)
    (quadraticBeta_isPisot hp) (thinVIndexDifferenceMeanPeriodic hp A P hthin)
  have he : primeVSeries k ε P + (primeVSeries k ε A - primeVSeries k ε P) =
      primeVSeries k ε A := by ring
  rwa [he] at ht

end LambertDigits.Applications.Extensions
