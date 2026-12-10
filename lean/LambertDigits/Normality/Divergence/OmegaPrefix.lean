import LambertDigits.Normality.Divergence.OmegaEuler
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.SieveProducts

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaTwoFactor_one_le (N : ℕ) : 1 ≤ omegaTwoFactor N := by
  have hlog : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  unfold omegaTwoFactor
  linarith

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaTwoFactor_product_le (N : ℕ) :
    (∏ p ∈ N.primesLE, if p = 2 then omegaTwoFactor N else 1) ≤
      omegaTwoFactor N := by
  rw [prod_ite_eq']
  split_ifs
  · exact le_rfl
  · exact omegaTwoFactor_one_le N

/-- Paper: lem:active-mean (Lemma F.4), finite Euler-product stage. -/
theorem omegaPrefix_le_exp (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (2 : ℝ) ^ ArithmeticFunction.cardFactors n) ≤
      (N : ℝ) * omegaTwoFactor N *
        Real.exp ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) + 6) := by
  have hEuler :
      (∏ p ∈ N.primesLE,
        ∑ v ∈ range ((Nat.factorial N).factorization p + 1),
          truncatedOmegaWeight N p v / (p : ℝ) ^ v) ≤
      omegaTwoFactor N *
        Real.exp ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) + 6) := by
    calc
      _ ≤ ∏ p ∈ N.primesLE,
          ((if p = 2 then omegaTwoFactor N else 1) *
            Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)) := by
        apply prod_le_prod₀
        · intro p _
          exact sum_nonneg (fun v _ =>
            div_nonneg (truncatedOmegaWeight_nonneg N p v)
              (pow_nonneg (Nat.cast_nonneg p) v))
        · intro p hp
          exact truncatedOmegaLocalFactor_le N p _ (Nat.prime_of_mem_primesLE hp)
      _ = (∏ p ∈ N.primesLE, if p = 2 then omegaTwoFactor N else 1) *
          ∏ p ∈ N.primesLE,
            Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) := prod_mul_distrib
      _ ≤ omegaTwoFactor N *
          ∏ p ∈ N.primesLE,
            Real.exp (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (omegaTwoFactor_product_le N)
          (prod_nonneg (fun _ _ => (Real.exp_pos _).le))
      _ = omegaTwoFactor N *
          Real.exp (∑ p ∈ N.primesLE,
            (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)) := by
        rw [Real.exp_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (omegaTwoFactor_nonneg N)
        apply Real.exp_le_exp.mpr
        have hsq := LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.reciprocal_square_sum_le_one
          N.primesLE (fun p hp => (Nat.prime_of_mem_primesLE hp).two_le)
        have hsplit :
            (∑ p ∈ N.primesLE, (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2)) =
            (∑ p ∈ N.primesLE, 1 / (p : ℝ)) +
              6 * (∑ p ∈ N.primesLE, 1 / (p : ℝ) ^ 2) := by
          rw [sum_add_distrib, mul_sum]
          congr 1
          apply sum_congr rfl
          intro p _
          ring
        rw [hsplit]
        linarith
  rw [omegaPrefix_eq_truncatedConvolution]
  calc
    _ ≤ (N : ℝ) *
        ∏ p ∈ N.primesLE,
          ∑ v ∈ range ((Nat.factorial N).factorization p + 1),
            primeProfile (truncatedOmegaWeight N) (p ^ v) / (p : ℝ) ^ v :=
      convolutionMean_le_factorialEuler
        (primeProfile_isMultiplicative _)
        (primeProfile_nonneg _ (truncatedOmegaWeight_nonneg N)) N
    _ = (N : ℝ) *
        ∏ p ∈ N.primesLE,
          ∑ v ∈ range ((Nat.factorial N).factorization p + 1),
            truncatedOmegaWeight N p v / (p : ℝ) ^ v := by
      congr 1
      apply prod_congr rfl
      intro p hp
      apply sum_congr rfl
      intro v _
      rw [primeProfile_prime_pow _ (truncatedOmegaWeight_zero N)
        (Nat.prime_of_mem_primesLE hp)]
    _ ≤ (N : ℝ) * (omegaTwoFactor N *
        Real.exp ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) + 6)) :=
      mul_le_mul_of_nonneg_left hEuler (Nat.cast_nonneg N)
    _ = _ := by ring

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.omegaTwoFactor_one_le
#print axioms LambertDigits.Normality.Divergence.omegaTwoFactor_one_le
#check LambertDigits.Normality.Divergence.omegaTwoFactor_product_le
#print axioms LambertDigits.Normality.Divergence.omegaTwoFactor_product_le
#check LambertDigits.Normality.Divergence.omegaPrefix_le_exp
#print axioms LambertDigits.Normality.Divergence.omegaPrefix_le_exp
