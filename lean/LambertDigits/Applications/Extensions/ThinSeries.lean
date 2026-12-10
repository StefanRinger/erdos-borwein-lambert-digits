import LambertDigits.Applications.Classical.Approximation
import LambertDigits.Applications.Classical.BaseAdicConsequences
import LambertDigits.Thin.RationalityCriterion

/-! # Thin Lambert series

Arbitrary-sign irrationality uses LambertDigits.Thin.
No EventuallyOneSign premise is used.
-/

noncomputable section
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Extensions
open LambertDigits.Applications.Classical

/-- Paper: prop:badic (Proposition 9.5(i)), the strict estimate at every
sufficiently large integer denominator exponent. -/
theorem thinSeriesApproximation {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ)) :
    ∀ η : ℝ, 0 < η → ∃ h₀ : ℕ, 1 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h → ∀ p : ℤ,
        (B : ℝ) ^ (-(1 + η) * (h : ℝ)) <
          |lambertSeries B c - (p : ℝ) / (B : ℝ) ^ h| :=
  proposition_9_7_i hB c hc hx

/-- Paper: prop:badic (Proposition 9.5(i)), exclusion of a finite
base-B expansion. -/
theorem thinSeriesNotBadicRational {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ)) :
    ¬ IsBadicRational B (lambertSeries B c) :=
  not_isBadicRational_of_bound hB (proposition_9_7_i hB c hc hx)

/-- Paper: prop:badic (Proposition 9.5(i)), the reduced denominator
of a rational value is coprime to the base.
-/
theorem thinSeriesRationalDenominator {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (r : ℚ) (hr : lambertSeries B c = (r : ℝ)) :
    r.den.Coprime B := by
  apply den_coprime_of_scaled_bounds hB r
  intro m hm
  have hx : lambertSeries B (fun a => m * c a) = (m : ℝ) * (r : ℝ) := by
    rw [lambertSeries_int_mul, hr]
  rw [← hx]
  exact proposition_9_7_i hB (fun a => m * c a) (hc.int_mul m)
    (fun z => by simpa only [hx] using hm z)

/-- Paper: prop:badic (Proposition 9.5(ii)), arbitrary signs and
arbitrary integer coefficients subject only to thinness. -/
theorem thinSeriesIrrational {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) :
    Irrational (lambertSeries B c) :=
  LambertDigits.Thin.prop_9_7_ii hB c hc hinf

/-- Paper: prop:badic (paragraph after Proposition), the actual
supremum defining the base-B approximation exponent equals one.
-/
theorem thinSeriesApproximationExponent {B : ℕ} (hB : 2 ≤ B) (c : ℕ → ℤ)
    (hc : IsThin c) (hx : ∀ z : ℤ, lambertSeries B c ≠ (z : ℝ)) :
    badicApproximationExponent B (lambertSeries B c) = 1 :=
  badicApproximationExponent_eq_one_of_bound hB (proposition_9_7_i hB c hc hx)

/-- Paper: prop:badic (paragraph after Proposition), thinness of
the actual divisor coefficients follows from the additive hypotheses.
-/
alias thinDivisorCoefficients :=
  LambertDigits.Thin.isThin_of_additive_thin_divisor_representation

/-- Paper: prop:badic (paragraph after Proposition), rationality
is equivalent to finite support of any actual divisor representation.
-/
alias thinPerturbationRationalIffFinite :=
  LambertDigits.Thin.rational_thin_perturbation_iff_finite_support

/-- Paper: prop:badic (paragraph after Proposition), the canonical
prime-power divisor coefficients plus the thin perturbation.
-/
alias thinPerturbationRationalIffFiniteCanonical :=
  LambertDigits.Thin.rational_thin_perturbation_iff_finite_canonical_support

/-- Paper: prop:badic (paragraph after Proposition), the equivalent
irrationality criterion uses the actual infinite divisor support.
-/
alias thinPerturbationIrrationalIffInfinite :=
  LambertDigits.Thin.irrational_thin_perturbation_iff_infinite_support

end LambertDigits.Applications.Extensions
