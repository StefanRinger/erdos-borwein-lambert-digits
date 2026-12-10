import LambertDigits.Foundations.Analytic.RealPrimeMoments
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteMixture

/-! Actual finite prime moments on a real
AP source. N is never replaced by its floor or by a natural scale. -/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the uniform law on exactly
one original residue class in the real interval (N,2N]. -/
def realAPSample (N : ℝ) (Q : ℕ) (s : Fin Q) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) : Sample ℕ :=
  Sample.uniformOn (probe N Q s) (LambertDigits.Arithmetic.Model.initial_class_nonempty hQ hN)

/-- Paper: lem:rest, lem:var (Lemma F.2), exact expectation on the
original finite real source, normalized by its actual cardinality. -/
theorem realAPSampleExpectation (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (f : ℕ → ℝ) :
    (realAPSample N Q s hQ hN).expectation f =
      (∑ n ∈ probe N Q s, f n) / (probe N Q s).card :=
  Sample.uniformOn_expectation _ _ f

/-- Paper: lem:rest, lem:var (Lemma F.2), this sample has exactly
the original single-class mean; it is not the mixture over all classes. -/
theorem realAPSampleExpectationClassMean (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (f : ℕ → ℝ) :
    (realAPSample N Q s hQ hN).expectation f =
      LambertDigits.Arithmetic.Model.classesMean N Q s.val f :=
  realAPSampleExpectation N Q s hQ hN f

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual single signed
divisibility indicator has its exact finite count probability. -/
theorem realAPSamplePrimeIndicator (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (p : ℕ) (t : ℤ) :
    (realAPSample N Q s hQ hN).expectation
      (fun n => if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) =
      (((probe N Q s).filter fun n : ℕ => (p : ℤ) ∣ (n : ℤ) + t).card : ℝ) /
        (probe N Q s).card := by
  rw [realAPSampleExpectation]
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Paper: lem:rest, lem:var (Lemma F.2), both signs use the same
actual integer n+t and the same original AP normalization. -/
theorem realAPSamplePrimePairIndicator (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (p q : ℕ) (t : ℤ) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      (if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) *
      (if (q : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0)) =
      (((probe N Q s).filter fun n : ℕ =>
        (p : ℤ) ∣ (n : ℤ) + t ∧ (q : ℤ) ∣ (n : ℤ) + t).card : ℝ) /
        (probe N Q s).card := by
  rw [realAPSampleExpectation]
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl
  intro n hn
  by_cases hp : (p : ℤ) ∣ (n : ℤ) + t <;>
    by_cases hq : (q : ℤ) ∣ (n : ℤ) + t <;> simp [hp, hq]

/-- Paper: lem:rest, lem:var (Lemma F.2), the full absolute
single-prime error, before any finite prime-set summation. -/
theorem realSignedPrimeProbabilityError {N : ℝ} {Q p : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hp : p.Prime) (hpQ : p.Coprime Q) (s : Fin Q) (t : ℤ) :
    |(((probe N Q s).filter fun n : ℕ => (p : ℤ) ∣ (n : ℤ) + t).card : ℝ) /
      (probe N Q s).card - 1 / (p : ℝ)| ≤ 4 * Q / N := by
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  apply progression_normalization_nat N Q p _ _ hQ hN hp.pos
  · simpa only [div_div] using
      LambertDigits.Pisot.Transfer.real_signed_prime_count_error hN0 hQ hp hpQ s t
  · exact (sample_card_error_sharp N Q s hN0 hQ).le

/-- Paper: lem:rest, lem:var (Lemma F.2), the real cast of the
literal finite signed prime count is the sum of its actual indicators. -/
theorem realSignedPrimeCountCast (U : Finset ℕ) (n : ℕ) (t : ℤ) :
    (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) =
      ∑ p ∈ U, if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0 := by
  simp only [LambertDigits.Pisot.Transfer.integerDivisorCount, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Paper: lem:rest, lem:var (Lemma F.2), exact finite summation of
the one-prime counts on the unchanged real source. -/
theorem realSignedPrimeCountMean (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (t : ℤ)
    (U : Finset ℕ) (hprime : ∀ p ∈ U, p.Prime) :
    (realAPSample N Q s hQ hN).expectation
      (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ)) =
      ∑ p ∈ U, (((probe N Q s).filter fun n : ℕ =>
        (p : ℤ) ∣ (n : ℤ) + t).card : ℝ) / (probe N Q s).card := by
  rw [realAPSampleExpectation, LambertDigits.Pisot.Transfer.sum_integer_divisor_count _ _ hprime t,
    sum_div]

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual mean differs
from the common reciprocal center by at most 4Q|U|/N, uniformly in s,t. -/
theorem realSignedPrimeCountMeanError {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (U : Finset ℕ) (hprime : ∀ p ∈ U, p.Prime)
    (hcop : ∀ p ∈ U, p.Coprime Q) :
    |(realAPSample N Q s hQ hN).expectation
        (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ)) -
      (∑ p ∈ U, 1 / (p : ℝ))| ≤ 4 * Q * (U.card : ℝ) / N := by
  rw [realSignedPrimeCountMean _ _ _ _ _ _ U hprime, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ U, |(((probe N Q s).filter fun n : ℕ =>
        (p : ℤ) ∣ (n : ℤ) + t).card : ℝ) / (probe N Q s).card - 1 / (p : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ U, 4 * (Q : ℝ) / N :=
      sum_le_sum (fun p hp =>
        realSignedPrimeProbabilityError hQ hN (hprime p hp) (hcop p hp) s t)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end LambertDigits.Foundations.Analytic
