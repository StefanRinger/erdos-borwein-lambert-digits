import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSigned
import LambertDigits.Normality.Divergence.Exponential.PaperVariance

/-!
A signed adapter for the existing finite AP prime-counting kernel.
A common residue representative modulo the prime product replaces
only the finite divisibility tests, never the actual argument in
remainder records or size conditions. The original AP measure stays
unchanged; the prime indicators are not made independent.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical

namespace LambertDigits.Foundations.Analytic

/-- A single nonnegative representative preserving all divisibility
tests from the finite prime set. This is not a new random argument. -/
def finitePrimeShift (P : Finset ℕ) (t : ℤ) : ℕ :=
  LambertDigits.Pisot.Transfer.signedRemainderRepresentative (∏ p ∈ P, p) t

/-- Paper: lem:rest, lem:var (Lemma F.2), the existing finite prime
count accepts signed shifts on the same source through one CRT representative. -/
theorem signedPrimeCountEq (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (n : ℕ) (t : ℤ) (hn : 0 ≤ (n : ℤ) + t) :
    affinePrimeCount P 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) =
      affinePrimeCount P (finitePrimeShift P t) n := by
  have hprod : 0 < ∏ p ∈ P, p :=
    Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hmod := LambertDigits.Pisot.Transfer.signed_arithmetic_value_mod_eq hprod t hn
  unfold affinePrimeCount finitePrimeShift
  simp only [Nat.add_zero]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  exact hmod.dvd_iff (Finset.dvd_prod_of_mem id hp)

/-- Paper: lem:rest, lem:var (Lemma F.2), every function of the finite
signed count has exactly the original AP expectation, with the original weights. -/
theorem signedPrimeCountExpectation {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (s : ℕ) (t : ℤ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hnt : ∀ n ∈ apClass N Q s, 0 ≤ (n : ℤ) + t) (F : ℕ → ℝ) :
    (apSample N Q s hQ hN).expectation
      (fun n => F (affinePrimeCount P 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t))) =
    (apSample N Q s hQ hN).expectation
      (fun n => F (affinePrimeCount P (finitePrimeShift P t) n)) := by
  unfold Sample.expectation
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only
  rw [signedPrimeCountEq P hprime n t (hnt n hn)]

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual finite signed
prime-count mean has a residue- and shift-independent reciprocal-sum center. -/
theorem signedPrimeCountMeanError {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (s : ℕ) (t : ℤ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Q.Coprime p)
    (hnt : ∀ n ∈ apClass N Q s, 0 ≤ (n : ℤ) + t) :
    |(apSample N Q s hQ hN).expectation
      (fun n => (affinePrimeCount P 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ)) -
        reciprocalMean P| ≤ 2 * (P.card : ℝ) / (apClass N Q s).card := by
  rw [signedPrimeCountExpectation hQ hN s t P hprime hnt (fun k => (k : ℝ))]
  exact ap_prime_count_mean_error hQ hN s (finitePrimeShift P t) P hprime hcop

/-- Paper: lem:rest, lem:var (Lemma F.2), the original finite CRT pair
estimate applies to every signed offset, retaining the same common center. -/
theorem signedPrimeCountCenteredMoment {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (s : ℕ) (t : ℤ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Q.Coprime p)
    (hnt : ∀ n ∈ apClass N Q s, 0 ≤ (n : ℤ) + t) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((affinePrimeCount P 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ) -
        reciprocalMean P) ^ 2) ≤
      reciprocalMean P + 12 * (Q : ℝ) * (P.card : ℝ) ^ 2 / N := by
  rw [signedPrimeCountExpectation hQ hN s t P hprime hnt
    (fun k => ((k : ℝ) - reciprocalMean P) ^ 2)]
  exact ap_prime_count_centered_secondMoment_le_uniform hQ hN s
    (finitePrimeShift P t) P hprime hcop

/-- Paper: lem:rest, lem:var (Lemma F.2), the complete omitted count
at the actual signed integer has the literal common rounded-center bound.
Only the original finite truncation inequality is used after the signed CRT adapter. -/
theorem signedOutsideCenteredMoment {a N Q D C : ℕ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D) (s : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hsize : ∀ n ∈ apClass N Q s,
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperOutsideActivePrimes d D P
        (LambertDigits.Pisot.Transfer.signedArithmeticValue n t)).card -
        (roundedCenter (outsideMean d D P C) : ℝ)) ^ 2) ≤
      2 * outsideMean d D P C +
        24 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card ^ 2 / N + 25 := by
  let U := truncatedOutsidePrimes d D P C
  let S := apSample N Q s hQ hN
  have hprime : ∀ p ∈ U, p.Prime :=
    fun p hp => ((mem_truncatedOutsidePrimes d D P C p).mp hp).1
  have hcop : ∀ p ∈ U, Q.Coprime p := fun p hp =>
    large_prime_coprime_modulus hQ hmod (hprime p hp)
      ((mem_truncatedOutsidePrimes d D P C p).mp hp).2.1
  have hm := signedPrimeCountCenteredMoment hQ hN s t U hprime hcop
    (fun n hn => (hnt n hn).le)
  have hpoint (n : ℕ) (hn : n ∈ S.s) :
      ((paperOutsideActivePrimes d D P
        (LambertDigits.Pisot.Transfer.signedArithmeticValue n t)).card -
        (roundedCenter (outsideMean d D P C) : ℝ)) ^ 2 ≤
      2 * ((affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ) -
        outsideMean d D P C) ^ 2 + 25 := by
    have hn0 : 0 < LambertDigits.Pisot.Transfer.signedArithmeticValue n t := by
      have hpos := hnt n hn
      have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
      omega
    have htr := actual_count_truncation d D P C
      (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) hn0 (hsize n hn)
    exact centered_square_from_truncation (by exact_mod_cast htr.1)
      (by exact_mod_cast htr.2) (roundedCenter_error _)
  have he := Finset.sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n hn) (S.w_nonneg n hn))
  have hsum : S.expectation (fun n =>
      2 * ((affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ) -
        outsideMean d D P C) ^ 2 + 25) =
      2 * S.expectation (fun n =>
        ((affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ) -
          outsideMean d D P C) ^ 2) + 25 := by
    unfold Sample.expectation
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, S.sum_w]
    simp only [one_mul]
    congr 1
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  change S.expectation _ ≤ S.expectation _ at he
  rw [hsum] at he
  change S.expectation (fun n =>
      ((affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ) -
        outsideMean d D P C) ^ 2) ≤
      outsideMean d D P C + 12 * (Q : ℝ) * (U.card : ℝ) ^ 2 / N at hm
  dsimp only [U, S] at he hm
  calc
    _ ≤ 2 * (outsideMean d D P C +
        12 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card ^ 2 / N) + 25 :=
      he.trans (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) (le_refl (25 : ℝ)))
    _ = _ := by ring

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.signedPrimeCountEq
#print axioms LambertDigits.Foundations.Analytic.signedPrimeCountExpectation
#print axioms LambertDigits.Foundations.Analytic.signedPrimeCountMeanError
#print axioms LambertDigits.Foundations.Analytic.signedPrimeCountCenteredMoment
#print axioms LambertDigits.Foundations.Analytic.signedOutsideCenteredMoment
