import LambertDigits.Applications.Extensions.PeriodicTwists
import LambertDigits.Pisot.Twist.PrimeArithmetic
import LambertDigits.Pisot.Twist.PrimeLambert
import LambertDigits.Pisot.Twist.TorusTransports
import LambertDigits.Pisot.Transfer.QuadraticScaling

/-! Only the pure zero-perturbation, negative-direction
and integer-matrix transport blocks from `LambertDigits.Pisot.Twist.PrimeTorus` and `LambertDigits.Pisot.Twist.PrimeIndex`.
-/
noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages
namespace LambertDigits.Pisot.Twist

/-- Paper: cor:prime-index (Corollary 9.18), pure original-series transport.
-/
theorem twistSeries_zero_thin (β : ℝ) (χ : ℤ → ℤ) (f : ℕ → ℤ)
    (π : ℤ → ℤ) :
    twistSeries β χ f (fun _ => 0) π =
      betaSeries β (fun n => χ (n : ℤ) * f n + π (n : ℤ)) := by
  unfold twistSeries
  apply congrArg (betaSeries β)
  funext n
  simp [twistCoefficients, fullDivisorSum]

/-- Paper: cor:prime-index (Corollary 9.18), pure original-series transport.
-/
theorem twistSeries_zero_perturbations (β : ℝ) (χ : ℤ → ℤ) (f : ℕ → ℤ) :
    twistSeries β χ f (fun _ => 0) (fun _ => 0) =
      betaSeries β (fun n => χ (n : ℤ) * f n) := by
  simp [twistSeries_zero_thin]

/-- Paper: cor:prime-index (Corollary 9.18), pure original-series transport.
-/
theorem primeMinusSeries_meanPeriodic_of_not_divergent
    {β : ℝ} (hβ : IsPisot β) (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime)
    (hnd : ¬ PrimeReciprocalDivergence A) :
    MeanPeriodicApproximation
      (torusPowerOrbit β (primeMinusSeries β A) (pisotDegree β)) := by
  have hn : ¬ ActivePrimeDivergence (primeOddCount A) :=
    fun h => hnd ((primeOddCount_active_iff A hA).mp h)
  have ht := meanPeriodicApproximation_twist_of_not_active β hβ (primeOddCount A)
    (primeOddCount_additive A) ⟨1, primeOddCount_primePowerBound A⟩
    (fun _ => 0) (by simp) chiOdd (fun _ => 0) 2 (by decide)
    chiOdd_periodic (fun _ => rfl) hn
  change MeanPeriodicApproximation (torusPowerOrbit β
    (twistSeries β chiOdd (primeOddCount A) (fun _ => 0) (fun _ => 0))
    (pisotDegree β)) at ht
  rwa [twistSeries_zero_perturbations, ← primeMinusSeries_eq_betaSeries hβ.1 A hA] at ht

/-- Paper: cor:prime-index (Corollary 9.18), pure original-series transport.
-/
theorem primePlusKernelSeries_meanPeriodic_of_not_divergent
    {β : ℝ} (hβ : IsPisot β) (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime)
    (hnd : ¬ PrimeReciprocalDivergence A) :
    MeanPeriodicApproximation
      (torusPowerOrbit β (primePlusKernelSeries β A) (pisotDegree β)) := by
  have hn : ¬ ActivePrimeDivergence (primeFourFunction A) :=
    fun h => hnd ((primeFourFunction_active_iff A hA).mp h)
  have ht := meanPeriodicApproximation_twist_of_not_active β hβ (primeFourFunction A)
    (primeFourFunction_additive A) ⟨1, primeFourFunction_primePowerBound A⟩
    (fun _ => 0) (by simp) chiFour (fun _ => 0) 4 (by decide)
    chiFour_periodic (fun _ => rfl) hn
  change MeanPeriodicApproximation (torusPowerOrbit β
    (twistSeries β chiFour (primeFourFunction A) (fun _ => 0) (fun _ => 0))
    (pisotDegree β)) at ht
  rwa [twistSeries_zero_perturbations,
    ← primePlusKernelSeries_eq_betaSeries hβ.1 A hA] at ht

/-- Paper: cor:prime-index (Corollary 9.18), pure original-series transport.
-/
theorem meanPeriodicApproximation_quadratic_scale {k ε : ℤ}
    (hp : QuadraticParameters k ε) (t : ℝ)
    (ht : MeanPeriodicApproximation
      (torusPowerOrbit (quadraticBeta k ε) t (pisotDegree (quadraticBeta k ε)))) :
    MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (Real.sqrt (quadraticDiscriminant k ε) * t) (pisotDegree (quadraticBeta k ε))) := by
  rw [quadraticBeta_degree hp] at ht ⊢
  have hm := meanPeriodicApproximation_integerTorusEndomorphism
    (quadraticScaleMatrix k ε) ht
  simpa only [integerTorusEndomorphism_torusPowerOrbit (quadraticScaleMatrix k ε)
    (quadraticBeta k ε) (Real.sqrt (quadraticDiscriminant k ε))
    (quadraticScaleMatrix_powerVector hp)] using hm

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.twistSeries_zero_thin
#print axioms LambertDigits.Pisot.Twist.twistSeries_zero_perturbations
#print axioms LambertDigits.Pisot.Twist.primeMinusSeries_meanPeriodic_of_not_divergent
#print axioms LambertDigits.Pisot.Twist.primePlusKernelSeries_meanPeriodic_of_not_divergent
#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_quadratic_scale
