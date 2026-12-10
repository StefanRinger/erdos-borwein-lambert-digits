import LambertDigits.MultiValue.Model.Exponential.PaperVariance
import LambertDigits.Foundations.Analytic.RealOutsideStatistics

/-! # The finite real-source omitted-prime statistics for each active class -/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Analytic
open LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.MultiValue.Model.Exponential.PaperVariance
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
  (roundedCenter roundedCenter_error centered_square_from_truncation)
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective

/-- `lem:rest`, the exact omitted count for
one class, evaluated at the original signed arithmetic argument.
-/
def multiValueOutsideObservable {rank : ℕ} {a : Fin rank → ℕ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (b : Fin rank) (D : ℕ)
    (P : Fin rank → Finset ℕ) (t : ℤ) (n : ℕ) : ℕ :=
  (LambertDigits.MultiValue.Model.Exponential.paperOutsideClassPrimes d D P b
    (LambertDigits.Pisot.Transfer.signedArithmeticValue n t)).card

/-- `lem:rest`, `lem:var` (the corresponding statement), the first moment includes
the at most three actual omitted prime divisors above the same cutoff.
-/
theorem multiValueRealSignedOutsideMean {rank Q D C : ℕ} {a : Fin rank → ℕ} {N : ℝ} (d : LambertDigits.MultiValue.Model.MultiValueData a) (b : Fin rank)
    (P : Fin rank → Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hsize : ∀ n ∈ probe N Q s,
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4) :
    (realAPSample N Q s hQ hN).expectation
      (fun n => (multiValueOutsideObservable d b D P t n : ℝ)) ≤
      outsideMean d b D P C +
        4 * (Q : ℝ) * (truncatedOutsidePrimes d b D P C).card / N + 3 := by
  let U := truncatedOutsidePrimes d b D P C
  let S := realAPSample N Q s hQ hN
  have hp : ∀ p ∈ U, p.Prime :=
    fun p hp => ((mem_truncatedOutsidePrimes d b D P C p).mp hp).1
  have hcop : ∀ p ∈ U, p.Coprime Q := fun p hpU =>
    (large_prime_coprime_modulus hQ hmod (hp p hpU)
      ((mem_truncatedOutsidePrimes d b D P C p).mp hpU).2.1).symm
  have hm := (abs_le.mp (realSignedPrimeCountMeanError hQ hN s t U hp hcop)).2
  have hpoint (n : ℕ) (hn : n ∈ S.s) :
      (multiValueOutsideObservable d b D P t n : ℝ) ≤
        (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) + 3 := by
    have hn' : n ∈ probe N Q s := hn
    have hn0 : 0 < LambertDigits.Pisot.Transfer.signedArithmeticValue n t := by
      have hpos := hnt n hn'
      have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
      omega
    have htr := (actual_count_truncation d b D P C
      (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) hn0 (hsize n hn')).2
    rw [← realSignedPrimeCountEqAffineCount U n t (hnt n hn').le] at htr
    exact_mod_cast htr
  have he := sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n hn) (S.w_nonneg n hn))
  change S.expectation _ ≤ S.expectation _ at he
  have hadd : S.expectation (fun n =>
      (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) + 3) =
      S.expectation (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ)) + 3 := by
    unfold Sample.expectation
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, S.sum_w, one_mul]
  rw [hadd] at he
  change S.expectation (fun n => (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ)) -
    outsideMean d b D P C ≤ 4 * Q * (U.card : ℝ) / N at hm
  change S.expectation _ ≤ _
  dsimp only [U] at he hm
  linarith

/-- `lem:rest`, `lem:var` (the corresponding statement), the centered second moment
of the full actual omitted count on the unchanged real source. The common
rounded center depends only on the finite prime set and cutoff.
-/
theorem multiValueRealSignedOutsideCenteredMoment {rank Q D C : ℕ} {a : Fin rank → ℕ} {N : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (b : Fin rank) (P : Fin rank → Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hsize : ∀ n ∈ probe N Q s,
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      ((multiValueOutsideObservable d b D P t n : ℝ) -
        (roundedCenter (outsideMean d b D P C) : ℝ)) ^ 2) ≤
      2 * outsideMean d b D P C +
        24 * (Q : ℝ) * (truncatedOutsidePrimes d b D P C).card ^ 2 / N + 25 := by
  let U := truncatedOutsidePrimes d b D P C
  let S := realAPSample N Q s hQ hN
  have hprime : ∀ p ∈ U, p.Prime :=
    fun p hp => ((mem_truncatedOutsidePrimes d b D P C p).mp hp).1
  have hcop : ∀ p ∈ U, p.Coprime Q := fun p hp =>
    (large_prime_coprime_modulus hQ hmod (hprime p hp)
      ((mem_truncatedOutsidePrimes d b D P C p).mp hp).2.1).symm
  have hm := realSignedPrimeCountCenteredMoment hQ hN s t U hprime hcop
  have hpoint (n : ℕ) (hn : n ∈ S.s) :
      ((multiValueOutsideObservable d b D P t n : ℝ) -
        (roundedCenter (outsideMean d b D P C) : ℝ)) ^ 2 ≤
      2 * ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d b D P C) ^ 2 + 25 := by
    have hn' : n ∈ probe N Q s := hn
    have hn0 : 0 < LambertDigits.Pisot.Transfer.signedArithmeticValue n t := by
      have hpos := hnt n hn'
      have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
      omega
    have htr := actual_count_truncation d b D P C
      (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) hn0 (hsize n hn')
    rw [← realSignedPrimeCountEqAffineCount U n t (hnt n hn').le] at htr
    exact centered_square_from_truncation (by exact_mod_cast htr.1)
      (by exact_mod_cast htr.2) (roundedCenter_error _)
  have he := sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n hn) (S.w_nonneg n hn))
  have hsum : S.expectation (fun n =>
      2 * ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d b D P C) ^ 2 + 25) =
      2 * S.expectation (fun n =>
        ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d b D P C) ^ 2) + 25 := by
    unfold Sample.expectation
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, S.sum_w]
    simp only [one_mul]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  change S.expectation _ ≤ S.expectation _ at he
  rw [hsum] at he
  change S.expectation (fun n =>
    ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d b D P C) ^ 2) ≤
      outsideMean d b D P C + 12 * (Q : ℝ) * (U.card : ℝ) ^ 2 / N at hm
  change S.expectation _ ≤ _
  dsimp only [U] at he hm
  apply he.trans
  convert add_le_add_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) (25 : ℝ) using 1 <;> ring

/-- `lem:rest`, `lem:var` (the corresponding statement), the five literal statistics
on a single real arithmetic frame. The center b is fixed before s,t;
this is a conclusion predicate, not an analytical assumption.
-/
def MultiValueRealOutsideStatisticsAt {rank Q D : ℕ} {a : Fin rank → ℕ} {N : ℝ} (d : LambertDigits.MultiValue.Model.MultiValueData a) (b : Fin rank)
    (P : Fin rank → Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (ν C : ℝ) (center : ℤ) : Prop :=
  ∀ s : Fin Q, ∀ t : ℤ, |(t : ℝ)| ≤ sqrt N →
    let S := realAPSample N Q s hQ hN
    let V := multiValueOutsideObservable d b D P t
    S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C ∧
    S.H V / log 2 ≤ log (5 * ν + C) / log 2 + 3 ∧
    sourceVariance S V ≤ 10 * ν + C ∧
    S.expectation (fun n => ((V n : ℝ) - (center : ℝ)) ^ 2) ≤ 10 * ν + C ∧
    (center : ℝ) ≤ 6 * ν

/-- `lem:rest`, `lem:var` (the corresponding statement), all five finite real-source
bounds with literal constants 5,10,6 and the common enlargement 2C0+30.
Every integer offset in the full square-root interval is retained.
-/
theorem multiValueRealOutsideStatisticsFinite {rank Q D C : ℕ} {a : Fin rank → ℕ} {N : ℝ} (d : LambertDigits.MultiValue.Model.MultiValueData a) (b : Fin rank)
    (P : Fin rank → Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hsize : 3 * N < ((C + 1 : ℕ) : ℝ) ^ 4) (ν C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hν : C₀ + 1 ≤ ν)
    (hσ : outsideMean d b D P C ≤ 5 * ν + C₀)
    (hboundary : 24 * (Q : ℝ) * (truncatedOutsidePrimes d b D P C).card ^ 2 / N ≤ 1)
    (s : Fin Q) (t : ℤ) (ht : |(t : ℝ)| ≤ sqrt N) :
    let S := realAPSample N Q s hQ hN
    let V := multiValueOutsideObservable d b D P t
    let center := roundedCenter (outsideMean d b D P C)
    let C₁ := 2 * C₀ + 30
    S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C₁ ∧
    S.H V / log 2 ≤ log (5 * ν + C₁) / log 2 + 3 ∧
    sourceVariance S V ≤ 10 * ν + C₁ ∧
    S.expectation (fun n => ((V n : ℝ) - (center : ℝ)) ^ 2) ≤ 10 * ν + C₁ ∧
    (center : ℝ) ≤ 6 * ν := by
  dsimp only
  let S := realAPSample N Q s hQ hN
  let V := multiValueOutsideObservable d b D P t
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hb (n : ℕ) (hn : n ∈ probe N Q s) :=
    realSignedSqrtArgumentBounds hN1 s hn t ht
  have hnt := fun n hn => (hb n hn).1
  have hcut (n : ℕ) (hn : n ∈ probe N Q s) :
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4 := by
    exact_mod_cast ((hb n hn).2).trans_lt hsize
  have hmean := multiValueRealSignedOutsideMean d b P hQ hN hmod s t hnt hcut
  have hfirst := (realFirstBoundaryLeSecondBoundary N hN0 Q
    (truncatedOutsidePrimes d b D P C).card).trans hboundary
  have hm : S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C₀ + 4 := by
    change S.expectation (fun n => (V n : ℝ)) ≤ _ at hmean
    linarith
  have hv := multiValueRealSignedOutsideCenteredMoment d b P hQ hN hmod s t hnt hcut
  have hv' : S.expectation (fun n => ((V n : ℝ) -
      (roundedCenter (outsideMean d b D P C) : ℝ)) ^ 2) ≤
      10 * ν + (2 * C₀ + 30) := by
    change S.expectation (fun n => ((V n : ℝ) -
      (roundedCenter (outsideMean d b D P C) : ℝ)) ^ 2) ≤ _ at hv
    linarith
  refine ⟨by linarith, ?_, (sourceVarianceLeCentered S V _).trans hv', hv', ?_⟩
  · have hmu : 0 < 5 * ν + C₀ + 4 := by linarith
    have he := S.H_nat_le_log_of_mean V hmu hm
    have hlog : log ((5 * ν + C₀ + 4) + 1) ≤ log (5 * ν + (2 * C₀ + 30)) :=
      log_le_log (by linarith) (by linarith)
    have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    apply (div_le_div_of_nonneg_right he hlog2.le).trans
    apply (div_le_iff₀ hlog2).mpr
    have hl2 : (1 : ℝ) ≤ 3 * log 2 := by linarith [log_two_gt_d9]
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
    linarith
  · have he := (abs_le.mp (roundedCenter_error (outsideMean d b D P C))).1
    linarith

/-- `lem:rest`, `lem:var` (the corresponding statement), the finite real frame has
one actual rounded center before all residue and signed-offset choices.
-/
theorem multiValueRealOutsideStatisticsAtOfFinite {rank Q D C : ℕ} {a : Fin rank → ℕ} {N : ℝ} (d : LambertDigits.MultiValue.Model.MultiValueData a) (b : Fin rank)
    (P : Fin rank → Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hsize : 3 * N < ((C + 1 : ℕ) : ℝ) ^ 4) (ν C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hν : C₀ + 1 ≤ ν)
    (hσ : outsideMean d b D P C ≤ 5 * ν + C₀)
    (hboundary : 24 * (Q : ℝ) * (truncatedOutsidePrimes d b D P C).card ^ 2 / N ≤ 1) :
    MultiValueRealOutsideStatisticsAt (D := D) d b P hQ hN ν (2 * C₀ + 30)
      (roundedCenter (outsideMean d b D P C)) := by
  intro s t ht
  exact multiValueRealOutsideStatisticsFinite d b P hQ hN hmod hsize ν C₀ hC₀ hν hσ hboundary s t ht

#print axioms multiValueRealSignedOutsideMean
#print axioms multiValueRealSignedOutsideCenteredMoment
#print axioms multiValueRealOutsideStatisticsFinite
#print axioms multiValueRealOutsideStatisticsAtOfFinite

end LambertDigits.Rates.Effective
