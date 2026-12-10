import LambertDigits.Correlation.Natural.Laws
import LambertDigits.Correlation.Natural.MainTheorem

/-! The complete Theorem bundle and certified natural zero-digit frequencies.
The natural word laws in the laws module do not need this additional
import wrapper for the numerical results and Theorem.
-/

noncomputable section
open Filter MeasureTheory LambertDigits.Digits.Laws
open scoped Topology Classical

namespace LambertDigits.Correlation.Natural

/-- The complete Theorem through the direct all-scale hitting route.
This connection does not need the separate H* adapter.
-/
theorem theorem_a_from_theorem_as_direct (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) : LambertDigits.Correlation.Scale.theoremAStatement := by
  have h := hitting_laws_scales_from_excess
    (excess_minus_from_theorem_as hAS) (excess_tau_from_theorem_as hAS)
  exact LambertDigits.Correlation.Scale.theorem_a_from_hitting_laws h.1 h.2
    LambertDigits.Certificates.erdosBorwein_zero_probability_interval LambertDigits.Certificates.qTwo_zero_probability_interval

/-- The natural laws including positive cylinder masses, together
with the complete theorem.
-/
theorem theorem_a_nat_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    LambertDigits.Correlation.Scale.theoremAStatement ∧
    (∀ R v : ℕ, v < 2 ^ R →
      Tendsto (natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
        (𝓝 ((tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
          (binaryWordInterval R v))) ∧
      0 < (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (binaryWordInterval R v)) ∧
    (∀ R v : ℕ, v < 2 ^ R →
      Tendsto (natWordFrequencyReal 2 R qTwo v) atTop
        (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
      0 < unmarkedCircleLaw.real (binaryWordInterval R v)) := by
  refine ⟨theorem_a_from_theorem_as hAS, ?_, ?_⟩
  · intro R v hv
    have h := erdosBorwein_word_law_nat hAS R v hv
    exact ⟨h.1, (pow_pos binaryParityLower_pos R).trans_le h.2.1⟩
  · intro R v hv
    have h := qTwo_word_law_nat hAS R v hv
    exact ⟨h.1, (pow_pos binaryParityLower_pos R).trans_le h.2.1⟩

/-- The certified zero-digit probability of E(2) is now a natural
frequency; the certificate calculations are unchanged. -/
theorem erdosBorwein_zero_frequency_nat (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (natWordFrequencyReal 2 1 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) 0)
      atTop (𝓝 LambertDigits.Certificates.pZeroErdosBorwein) ∧
    (50754291 / 10 ^ 8 : ℝ) ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧
    LambertDigits.Certificates.pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ) := by
  refine ⟨?_, LambertDigits.Certificates.erdosBorwein_zero_probability_interval⟩
  simpa [LambertDigits.Certificates.pZeroErdosBorwein, binaryWordInterval] using
    (erdosBorwein_word_law_nat hAS 1 0 (by decide)).1

/-- The corresponding statement for Q₂. -/
theorem qTwo_zero_frequency_nat (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (natWordFrequencyReal 2 1 qTwo 0) atTop (𝓝 LambertDigits.Certificates.pZeroQTwo) ∧
    (5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
    LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) := by
  refine ⟨?_, LambertDigits.Certificates.qTwo_zero_probability_interval⟩
  simpa [LambertDigits.Certificates.pZeroQTwo, binaryWordInterval] using
    (qTwo_word_law_nat hAS 1 0 (by decide)).1

#check @theorem_a_from_theorem_as
#print axioms theorem_a_from_theorem_as
#print axioms theorem_a_from_theorem_as_direct
#print axioms theorem_a_nat_from_theorem_as
#print axioms erdosBorwein_zero_frequency_nat
#print axioms qTwo_zero_frequency_nat

end LambertDigits.Correlation.Natural
