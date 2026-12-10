import LambertDigits.Foundations.Entropy.RoughnessChain

/-! The exact finite CRT rough-chain moments from Lemma.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Foundations.Entropy.Roughness

variable {Q : ℕ} (hQ : 0 < Q) (P : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime) (hprod : (∏ p ∈ P, p) ∣ Q)

include hQ hP hprod

/-- Paper: lem:chain (Lemma F.8), the exact expectation of the original
rough chain under the uniform full residue sample. -/
theorem roughChainMean (K : ℕ) :
    (∑ n ∈ range Q, (roughProgressionCount P (range K) 1 n : ℝ)) / (Q : ℝ) =
      K * rho P :=
  chain_expectation hQ P hP hprod K

/-- Paper: lem:chain (Lemma F.8), variance about the same exact mean. -/
theorem roughChainVariance (K : ℕ) :
    (∑ n ∈ range Q,
      ((roughProgressionCount P (range K) 1 n : ℝ) - K * rho P) ^ 2) / (Q : ℝ) ≤
      K * rho P :=
  chain_variance hQ P hP hprod K

/-- Paper: lem:chain (Lemma F.8), the literal empty-chain probability
bound with numerator one. -/
theorem roughChainEmpty {K : ℕ} (hK : 0 < K) :
    (((range Q).filter fun n => roughProgressionCount P (range K) 1 n = 0).card : ℝ) /
      (Q : ℝ) ≤ 1 / ((K : ℝ) * rho P) :=
  chain_no_site hQ P hP hprod hK

/-- Paper: lem:chain (Lemma F.8), the original three-fifths lower tail
with the stated constant seven. -/
theorem roughChainSmall {K : ℕ} (hK : 0 < K) :
    (((range Q).filter fun n => (roughProgressionCount P (range K) 1 n : ℝ) <
      (3 / 5 : ℝ) * ((K : ℝ) * rho P)).card : ℝ) / (Q : ℝ) ≤
      7 / ((K : ℝ) * rho P) :=
  chain_few_positions hQ P hP hprod hK

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.roughChainMean
#print axioms LambertDigits.Foundations.Analytic.roughChainVariance
#print axioms LambertDigits.Foundations.Analytic.roughChainEmpty
#print axioms LambertDigits.Foundations.Analytic.roughChainSmall
