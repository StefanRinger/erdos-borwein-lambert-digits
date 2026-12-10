import LambertDigits.Normality.Divergence.ActiveProfile
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.SieveProducts

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:active-mean (Lemma F.4), nonnegative active profile bound. -/
theorem activeProfileMeanBound (S : Set ℕ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, primeProfile (activeWeight S) n) ≤
      (N : ℝ) * Real.exp
        ((∑ p ∈ N.primesLE,
          if p ∈ S then 1 / (2 * (p : ℝ)) else 0) + 9) := by
  let ell : ℕ → ℝ := fun p =>
    if p ∈ S then 1 / (2 * (p : ℝ)) else 0
  have hEuler :
      (∏ p ∈ N.primesLE,
        ∑ v ∈ range ((Nat.factorial N).factorization p + 1),
          activeCorrectionWeight S p v / (p : ℝ) ^ v) ≤
      Real.exp ((∑ p ∈ N.primesLE, ell p) + 9) := by
    calc
      _ ≤ ∏ p ∈ N.primesLE,
          Real.exp (ell p + 9 / (p : ℝ) ^ 2) := by
        apply prod_le_prod₀
        · intro p _
          exact sum_nonneg (fun v _ =>
            div_nonneg (activeCorrectionWeight_nonneg S p v)
              (pow_nonneg (Nat.cast_nonneg p) v))
        · intro p hp
          have hpp := (Nat.prime_of_mem_primesLE hp).two_le
          calc
            _ ≤ 1 + ell p + 9 / (p : ℝ) ^ 2 :=
              activeCorrection_localFactor_le S p hpp _
            _ ≤ _ := by
              have he := Real.add_one_le_exp (ell p + 9 / (p : ℝ) ^ 2)
              linarith
      _ = Real.exp (∑ p ∈ N.primesLE,
          (ell p + 9 / (p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hsq := LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.reciprocal_square_sum_le_one
          N.primesLE (fun p hp => (Nat.prime_of_mem_primesLE hp).two_le)
        have hsplit :
            (∑ p ∈ N.primesLE, (ell p + 9 / (p : ℝ) ^ 2)) =
            (∑ p ∈ N.primesLE, ell p) +
              9 * (∑ p ∈ N.primesLE, 1 / (p : ℝ) ^ 2) := by
          rw [sum_add_distrib, mul_sum]
          congr 1
          apply sum_congr rfl
          intro p _
          ring
        rw [hsplit]
        linarith
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,
        (primeProfile (activeCorrectionWeight S) * ArithmeticFunction.zeta) n :=
      sum_le_sum (fun n _ => activeProfile_le_convolution S n)
    _ ≤ (N : ℝ) *
        ∏ p ∈ N.primesLE,
          ∑ v ∈ range ((Nat.factorial N).factorization p + 1),
            primeProfile (activeCorrectionWeight S) (p ^ v) / (p : ℝ) ^ v :=
      convolutionMean_le_factorialEuler
        (primeProfile_isMultiplicative _)
        (primeProfile_nonneg _ (activeCorrectionWeight_nonneg S)) N
    _ = (N : ℝ) *
        ∏ p ∈ N.primesLE,
          ∑ v ∈ range ((Nat.factorial N).factorization p + 1),
            activeCorrectionWeight S p v / (p : ℝ) ^ v := by
      congr 1
      apply prod_congr rfl
      intro p hp
      apply sum_congr rfl
      intro v _
      rw [primeProfile_prime_pow _ (activeCorrectionWeight_zero S)
        (Nat.prime_of_mem_primesLE hp)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hEuler (Nat.cast_nonneg N)

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.activeProfileMeanBound
#print axioms LambertDigits.Normality.Divergence.activeProfileMeanBound
