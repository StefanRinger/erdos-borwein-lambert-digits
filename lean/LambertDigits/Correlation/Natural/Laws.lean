import LambertDigits.Correlation.Natural.Dilation
import LambertDigits.Correlation.Natural.WordLaws

/-! Natural binary laws with the full Correlation theorem as the sole analytic input.
-/

noncomputable section
open Filter MeasureTheory LambertDigits.Digits.Laws
open scoped Topology Classical

namespace LambertDigits.Correlation.Natural

/-- The all-scale hitting tests for E(2) and Q₂ follow directly from Correlation.
-/
theorem hitting_laws_nat_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    (∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) atTop
        (𝓝 (poissonTau elementaryMarkDensity R θ))) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) atTop (𝓝 (poissonMinus R θ))) :=
  hitting_laws_nat_from_excess (excess_minus_from_theorem_as hAS)
    (excess_tau_from_theorem_as hAS)

/-- The natural prefix frequency of every binary word in E(2), together
with the lower and upper cylinder probabilities. -/
theorem erdosBorwein_word_law_nat (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤
      (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ∧
    (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real (binaryWordInterval R v) ≤
      binaryParityUpper ^ R :=
  erdos_borwein_word_law_nat_from_excess (excess_tau_from_theorem_as hAS) R v hv

/-- The natural prefix frequency of every binary word in Q₂. -/
theorem qTwo_word_law_nat (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (natWordFrequencyReal 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
    unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R :=
  q_two_word_law_nat_from_excess (excess_minus_from_theorem_as hAS) R v hv

/-- The same E(2) law with positions `0 ≤ m < N`, as in the original
normality notion. The difference from the real prefix is explicitly controlled. -/
theorem erdosBorwein_word_law_nat_range (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v)).card : ℝ) / N)
      atTop (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) :=
  erdos_borwein_word_law_nat_range_from_excess
    (excess_tau_from_theorem_as hAS) R v hv

/-- The Q₂ law in that same original prefix convention. -/
theorem qTwo_word_law_nat_range (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (R v : ℕ) (hv : v < 2 ^ R) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R qTwo m = v)).card : ℝ) / N)
      atTop (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) :=
  q_two_word_law_nat_range_from_excess (excess_minus_from_theorem_as hAS) R v hv

theorem erdos_borwein_scales_word_laws_nat (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (R v : ℕ) :
    Tendsto (scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) ∧
    Tendsto (uniformScaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
      (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v))) :=
  erdos_borwein_scales_word_laws_nat_from_excess (excess_tau_from_theorem_as hAS) R v

theorem q_two_scales_word_laws_nat (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) (R v : ℕ) :
    Tendsto (scaleWordFrequency 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    Tendsto (uniformScaleWordFrequency 2 R qTwo v) atTop
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) :=
  q_two_scales_word_laws_nat_from_excess (excess_minus_from_theorem_as hAS) R v

#check @erdosBorwein_word_law_nat
#check @qTwo_word_law_nat
#print axioms hitting_laws_nat_from_theorem_as
#print axioms erdosBorwein_word_law_nat
#print axioms qTwo_word_law_nat
#print axioms erdosBorwein_word_law_nat_range
#print axioms qTwo_word_law_nat_range
#print axioms erdos_borwein_scales_word_laws_nat
#print axioms q_two_scales_word_laws_nat

end LambertDigits.Correlation.Natural
