import LambertDigits.Certificates.E2FiniteMasses
import LambertDigits.Certificates.E2CalculationData

/-!
# Rational certificate coefficients below the actual model masses

Only finite sums and products are transported from `ℚ` to `ℝ`.
The connection to the measure follows from the independently
established lower-weight lemmas.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LambertDigits.Certificates

noncomputable section

theorem e2FinitePoissonCoefficient_le_mass (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (C M y : ℕ) (e : ℚ) (w : Fin (C + 1) → ℚ)
    (hw0 : ∀ s, 0 ≤ w s) (hw : ∀ s, (w s : ℝ) ≤ ν.real {s.val})
    (he : (e : ℝ) ≤ Real.exp (-1)) :
    (e2FinitePoissonCoefficient C M e w y : ℝ) ≤
      (LambertDigits.Digits.Laws.compoundPoissonLaw ν).real {y} := by
  have h := compoundPoissonLaw_singleton_lower_of_weights ν C M y
    (fun s => (w s : ℝ)) (fun s => by exact_mod_cast hw0 s) hw (e : ℝ) he
  simpa only [e2FinitePoissonCoefficient, e2FiniteSumCoefficient,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_prod, Rat.cast_zero] using h

theorem e2FiniteCarryEvenCoefficient_le_probability (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (C J : ℕ) (w : Fin (C + 1) → ℚ)
    (hw0 : ∀ s, 0 ≤ w s) (hw : ∀ s, (w s : ℝ) ≤ ρ.real {s.val}) :
    (e2FiniteCarryEvenCoefficient C J w : ℝ) ≤ prefixCarryEvenProbability ρ J := by
  have h := prefixCarryEvenProbability_lower_of_column_weights ρ J C
    (fun s => (w s : ℝ)) (fun s => by exact_mod_cast hw0 s) hw
  simpa only [e2FiniteCarryEvenCoefficient, Rat.cast_sum,
    apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_prod, Rat.cast_zero] using h

theorem probability_le_one_sub_e2FiniteCarryOddCoefficient (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (C J : ℕ) (w : Fin (C + 1) → ℚ)
    (hw0 : ∀ s, 0 ≤ w s) (hw : ∀ s, (w s : ℝ) ≤ ρ.real {s.val}) :
    prefixCarryEvenProbability ρ J ≤ 1 - (e2FiniteCarryOddCoefficient C J w : ℝ) := by
  have h := prefixCarryEvenProbability_upper_of_column_odd_weights ρ J C
    (fun s => (w s : ℝ)) (fun s => by exact_mod_cast hw0 s) hw
  simpa only [e2FiniteCarryOddCoefficient, Rat.cast_sum,
    apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_prod, Rat.cast_zero] using h

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.e2FinitePoissonCoefficient_le_mass
#print axioms LambertDigits.Certificates.e2FinitePoissonCoefficient_le_mass
#check @LambertDigits.Certificates.e2FiniteCarryEvenCoefficient_le_probability
#print axioms LambertDigits.Certificates.e2FiniteCarryEvenCoefficient_le_probability
#check @LambertDigits.Certificates.probability_le_one_sub_e2FiniteCarryOddCoefficient
#print axioms LambertDigits.Certificates.probability_le_one_sub_e2FiniteCarryOddCoefficient
