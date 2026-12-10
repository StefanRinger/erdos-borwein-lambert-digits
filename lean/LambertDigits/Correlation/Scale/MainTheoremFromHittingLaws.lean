import LambertDigits.Digits.Laws.WordEndpoints
import LambertDigits.Certificates.BasicData

noncomputable section
open Filter MeasureTheory LambertDigits.Digits.Laws LambertDigits.Certificates
open scoped Topology

namespace LambertDigits.Correlation.Scale

def theoremAStatement : Prop :=
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) ∧
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 LambertDigits.Digits.Laws.qTwo) ∧
    (∀ R v : ℕ, v < 2 ^ R →
      Tendsto (LambertDigits.Digits.Laws.logWordFrequencyReal 2 R
          (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) atTop
        (𝓝 ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
          (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
      0 < (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
        (LambertDigits.Digits.Laws.binaryWordInterval R v)) ∧
    (∀ R v : ℕ, v < 2 ^ R →
      Tendsto (LambertDigits.Digits.Laws.logWordFrequencyReal 2 R LambertDigits.Digits.Laws.qTwo v) atTop
        (𝓝 (LambertDigits.Digits.Laws.unmarkedCircleLaw.real
          (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
      0 < LambertDigits.Digits.Laws.unmarkedCircleLaw.real
        (LambertDigits.Digits.Laws.binaryWordInterval R v)) ∧
    NullSingletonClass (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity
      LambertDigits.Digits.Laws.elementaryMarkDensity_spec) ∧
    NullSingletonClass LambertDigits.Digits.Laws.unmarkedCircleLaw ∧
    ((50754291 / 10 ^ 8 : ℝ) ≤ pZeroErdosBorwein ∧
      pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ)) ∧
    ((5140071734829 / 10 ^ 13 : ℝ) ≤ pZeroQTwo ∧
      pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ))

/-- The conjunction in Theorem with explicit inputs for the hit-count laws
and the two numerical interval proofs.
-/
theorem theorem_a_from_hitting_laws
    (hTau : hitLawTauScales elementaryMarkDensity)
    (hMinus : hitLawMinusScales)
    (hE : (50754291 / 10 ^ 8 : ℝ) ≤ pZeroErdosBorwein ∧
      pZeroErdosBorwein ≤ (50754579 / 10 ^ 8 : ℝ))
    (hQ : (5140071734829 / 10 ^ 13 : ℝ) ≤ pZeroQTwo ∧
      pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ)) :
    theoremAStatement := by
  have hTauLog := hit_law_tau_scales_imp_log elementaryMarkDensity hTau
  have hMinusLog := hit_law_minus_scales_imp_log hMinus
  refine ⟨LambertDigits.Digits.Laws.erdosBorwein_two_not_normal elementaryMarkDensity_spec hTauLog,
    LambertDigits.Digits.Laws.qTwo_not_normal hMinusLog, ?_, ?_,
    LambertDigits.Digits.Laws.tauCircleLaw_nullSingletonClass elementaryMarkDensity elementaryMarkDensity_spec,
    LambertDigits.Digits.Laws.unmarkedCircleLaw_nullSingletonClass, hE, hQ⟩
  · intro R v hv
    obtain ⟨hlim, hlo, _⟩ := erdosBorwein_two_log_word_law elementaryMarkDensity_spec hTauLog R v hv
    exact ⟨hlim, (pow_pos binaryParityLower_pos R).trans_le hlo⟩
  · intro R v hv
    obtain ⟨hlim, hlo, _⟩ := qTwo_log_word_law hMinusLog R v hv
    exact ⟨hlim, (pow_pos binaryParityLower_pos R).trans_le hlo⟩

#print theoremAStatement
#check @theorem_a_from_hitting_laws
#print axioms theoremAStatement
#print axioms theorem_a_from_hitting_laws

end LambertDigits.Correlation.Scale
