import LambertDigits.Foundations.Analytic.RealAPDivisibility
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ArithmeticExcessTail

/-! reuse the sample-generic prime-power
expansions at the literal real AP sample, with no change of N or signed t.
Adapted from the multiplicative arithmetic moment module.
-/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the exact signed valuation expansion on the original real sample. -/
theorem realAPSignedExcessExpectationLe {N : ℝ} {Q : ℕ} (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (s : Fin Q) (X : ℕ) (t : ℤ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime Q p)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).actualExcessExpectation
      (fun n => signedArithmeticValue n t) P ≤
      (∑ pr ∈ boundedPrimePowerPairs P (Nat.log 2 X) X, 1 / (pr.1 ^ pr.2 : ℝ)) +
        2 * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / (probe N Q s).card := by
  let S := realAPSample N Q s hQ hN
  have hn : ∀ n ∈ S.s, signedArithmeticValue n t ≠ 0 := by
    intro n hn
    have hp := hnt n hn
    have hc := signed_arithmetic_value_cast hp.le
    omega
  rw [S.actualExcessExpectation_eq_boundedPrimePower_sum
    (fun n => signedArithmeticValue n t) P X hprime hn hX]
  have hsum := sum_le_sum (s := boundedPrimePowerPairs P (Nat.log 2 X) X)
    (fun pr hpr => realAPSignedDivisibilityMassLeCoprime hQ hN
      (pow_pos (hprime pr.1 ((mem_boundedPrimePowerPairs P _ _ _ _).mp hpr).1).pos _)
      ((hcop pr.1 ((mem_boundedPrimePowerPairs P _ _ _ _).mp hpr).1).pow_right pr.2)
      s t (fun n hn => (hnt n hn).le))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_pow] at hsum
  have hcard : ((boundedPrimePowerPairs P (Nat.log 2 X) X).card : ℝ) ≤
      (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) := by
    exact_mod_cast boundedPrimePowerPairs_card_le P (Nat.log 2 X) X hprime
  have he := mul_le_mul_of_nonneg_right hcard
    (show (0 : ℝ) ≤ 2 / (probe N Q s).card by positivity)
  exact hsum.trans (add_le_add le_rfl (he.trans_eq (by ring)))

/-- Paper: lem:Frest (Lemma F.3), the exact signed valuation expansion on the original real sample. -/
theorem realAPSmallPrimePowerTailLe {N : ℝ} {Q p : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hp : p.Prime) (s : Fin Q) (r : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 ≤ (n : ℤ) + t) :
    (realAPSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) (p ^ (Q.factorization p + r)) ≤
      1 / (p : ℝ) ^ r + 2 / (probe N Q s).card := by
  have hh := realAPSignedDivisibilityMassLe hQ hN
    (pow_pos hp.pos (Q.factorization p + r)) s t hnt
  rw [gcd_prime_power_add_factorization hQ.ne' hp] at hh
  have hratio : ((p ^ Q.factorization p : ℕ) : ℝ) /
      ((p ^ (Q.factorization p + r) : ℕ) : ℝ) = 1 / (p : ℝ) ^ r := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_add]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  rw [hratio] at hh
  exact hh

/-- Paper: lem:Frest (Lemma F.3), the exact signed valuation expansion on the original real sample. -/
theorem realAPValuationResidualExpectationLe {N : ℝ} {Q p : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hp : p.Prime) (s : Fin Q) (X : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      (((signedArithmeticValue n t).factorization p - Q.factorization p : ℕ) : ℝ)) ≤
      1 / ((p : ℝ) - 1) + 2 * (Nat.log 2 X : ℝ) / (probe N Q s).card := by
  let S := realAPSample N Q s hQ hN
  have hn : ∀ n ∈ S.s, signedArithmeticValue n t ≠ 0 := by
    intro n hn
    have hp := hnt n hn
    have hc := signed_arithmetic_value_cast hp.le
    omega
  have hcap : ∀ n ∈ S.s, (signedArithmeticValue n t).factorization p ≤ Nat.log 2 X :=
    fun n hn' => factorization_le_log_two hp (hn n hn') (hX n hn')
  rw [S.valuationResidualExpectation_eq_tail_sum
    (fun n => signedArithmeticValue n t) hp (Q.factorization p) (Nat.log 2 X) hn hcap]
  have hh := sum_le_sum (s := Icc 1 (Nat.log 2 X))
    (fun r _ => realAPSmallPrimePowerTailLe hQ hN hp s r t
      (fun n hn => (hnt n hn).le))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hh
  calc
    _ ≤ (∑ r ∈ Icc 1 (Nat.log 2 X), 1 / (p : ℝ) ^ r) +
        (Nat.log 2 X : ℝ) * (2 / (probe N Q s).card) := hh
    _ ≤ 1 / ((p : ℝ) - 1) + (Nat.log 2 X : ℝ) * (2 / (probe N Q s).card) :=
      add_le_add (finite_reciprocal_geometric_le hp _) le_rfl
    _ = _ := by ring

/-- Paper: lem:Frest (Lemma F.3), the real small-prime residual budget. -/
def realSmallResidualMomentBound (N : ℝ) (Q X : ℕ) : ℝ :=
  1 + 4 * (Q : ℝ) * (Nat.log 2 X : ℝ) / N

/-- Paper: lem:Frest (Lemma F.3), the real small-prime residual budget is positive. -/
theorem realSmallResidualMomentBoundPos {N : ℝ} (hN : 0 ≤ N) (Q X : ℕ) :
    0 < realSmallResidualMomentBound N Q X := by
  unfold realSmallResidualMomentBound
  positivity

/-- Paper: lem:Frest (Lemma F.3), the original signed residual has its uniform real-source budget. -/
theorem realAPValuationResidualExpectationLeUniform {N : ℝ} {Q p : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hp : p.Prime)
    (s : Fin Q) (X : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      (((signedArithmeticValue n t).factorization p - Q.factorization p : ℕ) : ℝ)) ≤
      realSmallResidualMomentBound N Q X := by
  have hh := realAPValuationResidualExpectationLe hQ hN hp s X t hnt hX
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hrec : 1 / ((p : ℝ) - 1) ≤ 1 :=
    (div_le_one (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left (realAPInvCardLe hQ hN s)
    (show (0 : ℝ) ≤ 2 * (Nat.log 2 X : ℝ) by positivity)
  exact hh.trans (add_le_add hrec (by convert hbound using 1 <;> ring))

end LambertDigits.Foundations.Analytic
