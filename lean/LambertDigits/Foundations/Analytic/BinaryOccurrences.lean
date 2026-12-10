import LambertDigits.Foundations.Analytic.NaturalOccurrences
import LambertDigits.Distribution.Main

/-! Literal applications of Remark to both
numbers in Corollary, using their closed natural prefix laws.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: rem:log-positive-occurrence (Remark 3.17), every binary word
occurs arbitrarily late in the actual Erdos--Borwein number E(2).
-/
theorem erdosBorweinWordArbitrarilyLate (R v : ℕ) (hv : v < 2 ^ R) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) n = v := by
  have hw := LambertDigits.Distribution.erdosBorwein_word_law_nat R v hv
  have hp := (pow_pos LambertDigits.Digits.Laws.binaryParityLower_pos R).trans_le hw.2.1
  have h := arbitrarilyLateOfPositiveNaturalFrequency
    (A := {n | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) n = v}) hp hw.1
  intro N
  obtain ⟨n, hn, hN⟩ := h N
  exact ⟨n, hN, hn⟩

/-- Paper: rem:log-positive-occurrence (Remark 3.17), every binary word
occurs arbitrarily late in the actual number Q_2.
-/
theorem qTwoWordArbitrarilyLate (R v : ℕ) (hv : v < 2 ^ R) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R LambertDigits.Digits.Laws.qTwo n = v := by
  have hw := LambertDigits.Distribution.qTwo_word_law_nat R v hv
  have hp := (pow_pos LambertDigits.Digits.Laws.binaryParityLower_pos R).trans_le hw.2.1
  have h := arbitrarilyLateOfPositiveNaturalFrequency
    (A := {n | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R LambertDigits.Digits.Laws.qTwo n = v}) hp hw.1
  intro N
  obtain ⟨n, hn, hN⟩ := h N
  exact ⟨n, hN, hn⟩

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.erdosBorweinWordArbitrarilyLate
#print axioms LambertDigits.Foundations.Analytic.qTwoWordArbitrarilyLate
