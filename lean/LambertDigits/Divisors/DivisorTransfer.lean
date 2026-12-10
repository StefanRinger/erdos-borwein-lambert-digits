import LambertDigits.Divisors.GenericTransfer
import LambertDigits.Divisors.Moments
import LambertDigits.Divisors.PolynomialLambert

/-! # The literal large-divisor moment and the Pisot orbit

The existing free periodic transfer is applied to the full divisor sum.
The resulting scalar value is the genuine Lambert series.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: the whole positive tail moment
gives periodic approximation, nonnormality, and addition invariance for
the actual signed Lambert value, in every Pisot base including integers.
-/
theorem lambertValue_moment_transfer {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) :
    MeanPeriodicApproximation
        (torusPowerOrbit β (lambertValue β c) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (lambertValue β c) ∧
      ∀ x : ℝ, IsBetaNormal β (x + lambertValue β c) ↔ IsBetaNormal β x := by
  obtain ⟨t, ht, hmean⟩ := periodic_divisor_input hα hc
  have hh := betaSeries_fractional_transfer hβ (fullDivisorSum c)
    (divisor_polynomial_bound hα hc) hα hα1
    (fun R => periodicDivisorCutoff c (R+1)) (fun R => (R+1).factorial)
    (LambertDigits.Normality.Divergence.Converse.periodicDivisorApproximation_periodic c) t ht hmean
  obtain ⟨C, hC, e, hbound⟩ := coefficient_polynomial_bound hα hc
  rwa [betaSeries_fullDivisorSum_eq_lambertValue hβ.1 hbound] at hh

/-- `thm:pisot-large-divisors`: any periodic integer multiplier
preserves the complete analytic conclusions. The unit and support
coprimality hypotheses are only needed for the separate field exclusion.
-/
theorem twisted_moment_transfer {β α : ℝ} (hβ : IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (hχ : Function.Periodic χ (d : ℤ)) :
    MeanPeriodicApproximation (torusPowerOrbit β
        (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) (pisotDegree β)) ∧
      ¬ IsBetaNormal β (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) ∧
      ∀ x : ℝ,
        IsBetaNormal β (x + betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) ↔
          IsBetaNormal β x := by
  obtain ⟨t, ht, hmean⟩ := periodic_divisor_input hα hc
  exact twisted_betaSeries_fractional_transfer hβ (fullDivisorSum c)
    (divisor_polynomial_bound hα hc) hα hα1
    (fun R => periodicDivisorCutoff c (R+1)) (fun R => (R+1).factorial)
    (LambertDigits.Normality.Divergence.Converse.periodicDivisorApproximation_periodic c) t ht hmean
    χ d hd hχ

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.lambertValue_moment_transfer
#print axioms LambertDigits.Divisors.twisted_moment_transfer
