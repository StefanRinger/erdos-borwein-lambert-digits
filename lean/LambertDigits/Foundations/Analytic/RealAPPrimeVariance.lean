import LambertDigits.Foundations.Analytic.RealAPPrimeMeans
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APVariance

/-! Finite pair summation on the literal
real AP sample. The general expectation algebra is reused from the AP-variance module;
its natural-source CRT inputs are replaced by the already proved real
one- and two-prime counts, on the same integer n+t. -/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the diagonal and off-diagonal
actual pair events have one uniform bound on the same real source. -/
theorem realSignedPrimeIndicatorPairLe {N : ℝ} {Q p q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (hp : p.Prime) (hq : q.Prime) (hpQ : p.Coprime Q) (hqQ : q.Coprime Q) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      (if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) *
      (if (q : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0)) ≤
      (if p = q then 1 / (p : ℝ) else 0) +
        1 / ((p * q : ℕ) : ℝ) + 4 * Q / N := by
  by_cases hpq : p = q
  · subst q
    have he : (realAPSample N Q s hQ hN).expectation (fun n =>
        (if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) *
        (if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0)) =
        (realAPSample N Q s hQ hN).expectation
          (fun n => if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) := by
      unfold Sample.expectation
      apply sum_congr rfl
      intro n hn
      by_cases h : (p : ℤ) ∣ (n : ℤ) + t <;> simp [h]
    rw [he, realAPSamplePrimeIndicator, if_pos rfl]
    have h := (abs_le.mp (realSignedPrimeProbabilityError hQ hN hp hpQ s t)).2
    have hnonneg : (0 : ℝ) ≤ 1 / ((p * p : ℕ) : ℝ) := by positivity
    linarith
  · rw [realAPSamplePrimePairIndicator, if_neg hpq, zero_add]
    have h :=
      (abs_le.mp (realSignedPrimePairProbabilityError hQ hN hp hq hpq hpQ hqQ s t)).2
    linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), summing every actual prime
pair gives the full second moment, without independent replacement variables. -/
theorem realSignedPrimeCountSecondMoment {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (U : Finset ℕ) (hprime : ∀ p ∈ U, p.Prime)
    (hcop : ∀ p ∈ U, p.Coprime Q) :
    (realAPSample N Q s hQ hN).expectation
      (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) ^ 2) ≤
      (∑ p ∈ U, 1 / (p : ℝ)) + (∑ p ∈ U, 1 / (p : ℝ)) ^ 2 +
        4 * Q * (U.card : ℝ) ^ 2 / N := by
  let S := realAPSample N Q s hQ hN
  have hpoint (n : ℕ) : (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) ^ 2 =
      ∑ p ∈ U, ∑ q ∈ U,
        (if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) *
        (if (q : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) := by
    rw [realSignedPrimeCountCast, pow_two, sum_mul_sum]
  have he : S.expectation (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) ^ 2) =
      ∑ p ∈ U, ∑ q ∈ U, S.expectation (fun n =>
        (if (p : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0) *
        (if (q : ℤ) ∣ (n : ℤ) + t then (1 : ℝ) else 0)) := by
    simp_rw [hpoint]
    rw [Sample.expectation_finset_sum_exact]
    apply sum_congr rfl
    intro p hp
    rw [Sample.expectation_finset_sum_exact]
  have hd : (∑ p ∈ U, ∑ q ∈ U, if p = q then 1 / (p : ℝ) else 0) =
      ∑ p ∈ U, 1 / (p : ℝ) := by
    apply sum_congr rfl
    intro p hp
    simp [eq_comm, hp]
  have hr : (∑ p ∈ U, ∑ q ∈ U, 1 / ((p * q : ℕ) : ℝ)) =
      (∑ p ∈ U, 1 / (p : ℝ)) ^ 2 := by
    rw [pow_two, sum_mul_sum]
    simp only [Nat.cast_mul, one_div, mul_inv]
  have hb : (∑ p ∈ U, ∑ q ∈ U,
      ((if p = q then 1 / (p : ℝ) else 0) +
        1 / ((p * q : ℕ) : ℝ) + 4 * Q / N)) =
      (∑ p ∈ U, 1 / (p : ℝ)) + (∑ p ∈ U, 1 / (p : ℝ)) ^ 2 +
        4 * Q * (U.card : ℝ) ^ 2 / N := by
    simp_rw [sum_add_distrib]
    rw [hd, hr]
    simp only [sum_const, nsmul_eq_mul]
    ring
  change S.expectation _ ≤ _
  rw [he]
  apply le_trans _ hb.le
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  exact realSignedPrimeIndicatorPairLe hQ hN s t
    (hprime p hp) (hprime q hq) (hcop p hp) (hcop q hq)

/-- Paper: lem:rest, lem:var (Lemma F.2), the genuinely centered
second moment on the literal real AP source, uniform in every class and
every signed shift. The deterministic center is fixed before s,t. -/
theorem realSignedPrimeCountCenteredMoment {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (U : Finset ℕ) (hprime : ∀ p ∈ U, p.Prime)
    (hcop : ∀ p ∈ U, p.Coprime Q) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) -
        (∑ p ∈ U, 1 / (p : ℝ))) ^ 2) ≤
      (∑ p ∈ U, 1 / (p : ℝ)) + 12 * Q * (U.card : ℝ) ^ 2 / N := by
  let S := realAPSample N Q s hQ hN
  let μ := reciprocalMean U
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNpos : 0 < N := by linarith
  have hμ : 0 ≤ μ := reciprocalMean_nonneg U
  have hμcard : μ ≤ (U.card : ℝ) := reciprocalMean_le_card U hprime
  have hsecond := realSignedPrimeCountSecondMoment hQ hN s t U hprime hcop
  have hmean := (abs_le.mp
    (realSignedPrimeCountMeanError hQ hN s t U hprime hcop)).1
  change S.expectation (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) ^ 2) ≤
    μ + μ ^ 2 + 4 * Q * (U.card : ℝ) ^ 2 / N at hsecond
  change -(4 * Q * (U.card : ℝ) / N) ≤
    S.expectation (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ)) - μ at hmean
  have hsmall : μ * (U.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hμcard (Nat.cast_nonneg U.card : (0 : ℝ) ≤ U.card)
    simpa only [pow_two] using h
  have hcross : 2 * μ * (μ - S.expectation
      (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ))) ≤
      8 * Q * (U.card : ℝ) ^ 2 / N := by
    calc
      _ ≤ 2 * μ * (4 * Q * (U.card : ℝ) / N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (8 * Q / N) * (μ * (U.card : ℝ)) := by ring
      _ ≤ (8 * Q / N) * (U.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  change S.expectation (fun n =>
    ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - μ) ^ 2) ≤
      μ + 12 * Q * (U.card : ℝ) ^ 2 / N
  rw [expectation_centered_square]
  ring_nf at hsecond hcross ⊢
  nlinarith only [hsecond, hcross]

end LambertDigits.Foundations.Analytic
