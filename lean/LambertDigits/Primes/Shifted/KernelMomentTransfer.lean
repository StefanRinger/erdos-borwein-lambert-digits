import LambertDigits.Primes.Shifted.FibonacciIdentities
import LambertDigits.Divisors.GenericTransfer
import LambertDigits.Applications.Extensions.PrimeIndexArithmetic

/-! # Periodic quotient kernels under whole-tail moments

The existing periodic Lambert cutoffs and quadratic scaling matrix are
used with the fractional moment of the entire discarded divisor tail.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Applications.Extensions LambertDigits.Divisors
open scoped Classical BigOperators Topology goldenRatio

namespace LambertDigits.Primes.Shifted

/-- The true quotient-kernel cutoff error is bounded by the whole
positive divisor tail of the original index coefficients. -/
theorem abs_lambertConvolution_cutoff_le (c : ℕ → ℤ) (g : ℤ → ℤ)
    (hg : ∀ z : ℤ, |(g z : ℝ)| ≤ 1) {R n : ℕ} (hR : 1 ≤ R) (hn : 0 < n) :
    |((lambertConvolution c (fun j => g (j : ℤ)) n-periodicLambertCutoff c g R n : ℤ) : ℝ)| ≤
      positiveDivisorTail c R n := by
  rw [lambertConvolutionSubCutoff c g hR hn.ne', LambertDigits.Averages.lambertDivisorSum, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold positiveDivisorTail
  apply sum_le_sum
  intro a ha
  by_cases hRa : R<a
  · have ha2 : 2 ≤ a := by omega
    simp only [if_pos ha2, LambertDigits.Averages.divisorCoeffTail, if_pos hRa, Int.cast_mul, abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg ((n/a : ℕ) : ℤ)) (abs_nonneg (c a : ℝ))
  · simp [LambertDigits.Averages.divisorCoeffTail, hRa]

/-- `cor:pisot-prime-shifts`: every bounded periodic quotient kernel
has mean-periodic actual Pisot orbit under the printed tail moment. -/
theorem periodicKernelSeries_moment_meanPeriodic {β α : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (g : ℤ → ℤ)
    (hcBound : ∀ a : ℕ, |(c a : ℝ)| ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hgBound : ∀ z : ℤ, |(g z : ℝ)| ≤ 1)
    (k : ℕ) (hk : 0 < k) (hg : Function.Periodic g (k : ℤ)) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (periodicKernelSeries β c g) (pisotDegree β)) := by
  obtain ⟨t, ht, hmean⟩ := hc
  have hpoly : ∃ C : ℝ, 0<C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0<n → |(lambertConvolution c (fun j => g (j : ℤ)) n : ℝ)| ≤ C*(n : ℝ)^e := by
    refine ⟨1, by norm_num, 1, ?_⟩
    intro n hn
    simpa using (lambertConvolution_abs_le c (fun j => g (j : ℤ)) hcBound (fun j => hgBound j) n)
  have hp (R : ℕ) : 0<k*(R+1).factorial ∧
      Function.Periodic (periodicLambertCutoff c g (R+1)) ((k*(R+1).factorial : ℕ) : ℤ) :=
    ⟨Nat.mul_pos hk (Nat.factorial_pos _), periodicLambertCutoffPeriodic c hg (R+1)⟩
  have happrox := betaSeries_fractional_transfer hβ
    (lambertConvolution c (fun j => g (j : ℤ))) hpoly hα hα1
    (fun R => periodicLambertCutoff c g (R+1)) (fun R => k*(R+1).factorial) hp
    (fun R => t (R+1)) (ht.comp (tendsto_add_atTop_nat 1)) (fun R N => ?_)
  · rw [periodicKernelSeriesEqBeta hβ.1 c g hcBound hgBound]
    exact happrox.1
  · apply (sum_le_sum (fun n hn => Real.rpow_le_rpow (abs_nonneg _)
      (abs_lambertConvolution_cutoff_le c g hgBound (by omega : 1≤R+1)
        (mem_Icc.mp hn).1) hα.le)).trans
    exact hmean (R+1) N

/-- Restricting signed coefficients to an arbitrary index subset preserves
the entire moment condition. -/
theorem HasLargeDivisorMoment.restrict {c : ℕ → ℤ} {α : ℝ}
    (hc : HasLargeDivisorMoment c α) (hα : 0 ≤ α) (A : Set ℕ) :
    HasLargeDivisorMoment (restrictCoefficient A c) α := by
  apply hc.of_abs_le_mul hα zero_le_one
  intro n hn
  by_cases h : n ∈ A
  · simp [restrictCoefficient, h]
  · simp only [restrictCoefficient, if_neg h, Int.cast_zero, abs_zero, one_mul]
    exact abs_nonneg _

/-- `cor:pisot-prime-shifts`: all bounded signed U-index moment
perturbations have mean-periodic actual orbit, after the exact quadratic
integer-matrix scaling from the existing formalization. -/
theorem quadraticWeightedU_moment_meanPeriodic {k ε : ℤ} (hp : QuadraticParameters k ε)
    (c : ℕ → ℤ) (hcBound : ∀ a : ℕ, |(c a : ℝ)| ≤ 1)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α) :
    MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (∑' a : ℕ+, (c (a : ℕ) : ℝ)*((1 : ℝ)/(quadraticU k ε (a : ℕ) : ℝ)))
      (pisotDegree (quadraticBeta k ε))) := by
  have hβ := quadraticBeta_isPisot hp
  let c₀ := restrictCoefficient ((negativeOddIndices ε)ᶜ) c
  let c₁ := restrictCoefficient (negativeOddIndices ε) c
  have h₀ := periodicKernelSeries_moment_meanPeriodic hβ c₀ chiOdd
    (restrictCoefficientBound _ c hcBound) hα hα1 (HasLargeDivisorMoment.restrict hc hα.le _)
    chiOdd_abs_le_one 2 (by decide) chiOdd_periodic
  have h₁ := periodicKernelSeries_moment_meanPeriodic hβ c₁ chiFour
    (restrictCoefficientBound _ c hcBound) hα hα1 (HasLargeDivisorMoment.restrict hc hα.le _)
    chiFour_abs_le_one 4 (by decide) chiFour_periodic
  have hsum : MeanPeriodicApproximation (torusPowerOrbit (quadraticBeta k ε)
      (periodicKernelSeries (quadraticBeta k ε) c₀ chiOdd +
        periodicKernelSeries (quadraticBeta k ε) c₁ chiFour)
      (pisotDegree (quadraticBeta k ε))) := by
    rw [torusPowerOrbit_add]
    exact h₀.add h₁
  rw [quadraticWeightedUIdentity hp c hcBound]
  exact meanPeriodicApproximation_quadratic_scale hp _ hsum

/-- `cor:pisot-prime-shifts`: every Fibonacci index set satisfying
the whole-tail moment has a mean-periodic orbit in the golden base. -/
theorem fibonacciValue_moment_meanPeriodic (A : Set ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) :
    MeanPeriodicApproximation (torusPowerOrbit φ (fibonacciValue A) (pisotDegree φ)) := by
  have hp : QuadraticParameters 1 (-1) := Or.inl ⟨rfl, by norm_num⟩
  have hh := quadraticWeightedU_moment_meanPeriodic hp (indicatorCoefficients A)
    (indicatorCoefficients_abs_le_one A) hα hα1 hc
  rw [quadraticBeta_degree hp] at hh
  rw [goldenRatio_pisotDegree]
  simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, LambertDigits.NumberFields.Quadratic.quadraticU_one_neg_one,
    fibonacciValue, fibonacciPrimeSeries,
    Int.cast_natCast, indicatorCoefficients, LambertDigits.Applications.Classical.setCoefficients,
    Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul] using hh

/-- `cor:pisot-prime-shifts`: the golden Fibonacci moment subsum
is not normal, including arbitrary mixtures of the two parity classes. -/
theorem fibonacciValue_moment_not_normal (A : Set ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment (indicatorCoefficients A) α) :
    ¬ IsBetaNormal φ (fibonacciValue A) := by
  intro hn
  exact not_haarGeneric_of_powerOrbit_meanPeriodic goldenRatio_isPisot
    (fibonacciValue_moment_meanPeriodic A hα hα1 hc)
    ((LambertDigits.Pisot.Parry.lemma_9_2_ii goldenRatio_isPisot _).mp hn)

#print axioms abs_lambertConvolution_cutoff_le
#print axioms periodicKernelSeries_moment_meanPeriodic
#print axioms HasLargeDivisorMoment.restrict
#print axioms quadraticWeightedU_moment_meanPeriodic
#print axioms fibonacciValue_moment_meanPeriodic
#print axioms fibonacciValue_moment_not_normal

end LambertDigits.Primes.Shifted
