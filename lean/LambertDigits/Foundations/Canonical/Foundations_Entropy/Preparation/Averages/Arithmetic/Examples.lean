import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Definitions
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # Active-prime hypotheses for Ω and ω

The divergence hypotheses for the two named constants in Theorem follow from
Mathlib's theorem on prime reciprocals. These statements establish hypotheses only;
they do not assert logarithmic normality or irrationality before the main argument.
-/

namespace LambertDigits.Averages

/-- The reciprocal sequence restricted to primes where `f` is nonzero.
-/
noncomputable def activePrimeReciprocals (f : ℕ → ℤ) : ℕ → ℝ :=
  {p : ℕ | p.Prime ∧ f p ≠ 0}.indicator fun p => (1 : ℝ) / p

/-- The paper's divergence hypothesis, expressed using the unconditional summation filter. -/
def HasDivergentActivePrimes (f : ℕ → ℤ) : Prop :=
  ¬ Summable (activePrimeReciprocals f)

/-- If every prime is active, the reciprocal sequence is the full prime-reciprocal sequence. -/
theorem activePrimeReciprocals_eq_of_prime_ne_zero {f : ℕ → ℤ}
    (hf : ∀ p : ℕ, p.Prime → f p ≠ 0) :
    activePrimeReciprocals f = {p : ℕ | p.Prime}.indicator (fun p => (1 : ℝ) / p) := by
  have hs : {p : ℕ | p.Prime ∧ f p ≠ 0} = {p : ℕ | p.Prime} :=
    Set.ext fun p => ⟨And.left, fun hp => ⟨hp, hf p hp⟩⟩
  simp only [activePrimeReciprocals, hs]

/-- Every function nonzero at all primes satisfies the divergence hypothesis. -/
theorem hasDivergentActivePrimes_of_prime_ne_zero {f : ℕ → ℤ}
    (hf : ∀ p : ℕ, p.Prime → f p ≠ 0) : HasDivergentActivePrimes f := by
  unfold HasDivergentActivePrimes
  rw [activePrimeReciprocals_eq_of_prime_ne_zero hf]
  exact not_summable_one_div_on_primes

/-- Ω satisfies the active-prime divergence hypothesis of Theorem.
-/
theorem bigOmega_hasDivergentActivePrimes : HasDivergentActivePrimes bigOmega := by
  apply hasDivergentActivePrimes_of_prime_ne_zero
  intro p hp
  simp [bigOmega, ArithmeticFunction.cardFactors_apply_prime hp]

/-- ω satisfies the active-prime divergence hypothesis of Theorem.
-/
theorem littleOmega_hasDivergentActivePrimes : HasDivergentActivePrimes littleOmega := by
  apply hasDivergentActivePrimes_of_prime_ne_zero
  intro p hp
  simp [littleOmega, ArithmeticFunction.cardDistinctFactors_apply_prime hp]

end LambertDigits.Averages
