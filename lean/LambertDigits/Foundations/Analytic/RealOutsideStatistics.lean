import LambertDigits.Foundations.Analytic.RealAPPrimeVariance
import LambertDigits.Foundations.Analytic.OutsideStatistics

/-! All five finite omitted-prime statistics
on the original real AP sample. Only the finite source is changed from
the existing Nat proof; the true truncation and rounded center are reused.
No asymptotic or probabilistic hypothesis is introduced. -/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the signed prime count and
the existing actual prime-factor truncation use the same positive integer. -/
theorem realSignedPrimeCountEqAffineCount (U : Finset ℕ) (n : ℕ) (t : ℤ)
    (hpos : 0 ≤ (n : ℤ) + t) :
    LambertDigits.Pisot.Transfer.integerDivisorCount U n t =
      affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) := by
  rw [LambertDigits.Pisot.Transfer.integer_divisor_count_eq_to_nat U n t hpos]
  unfold LambertDigits.Foundations.Entropy.Remainder.divisorCount affinePrimeCount LambertDigits.Pisot.Transfer.signedArithmeticValue
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  simp only [Nat.add_zero]

/-- Paper: lem:rest, lem:var (Lemma F.2), every original source point
and every square-root signed offset give the unchanged positive integer
bounded above by 3N, with N real throughout. -/
theorem realSignedSqrtArgumentBounds {N : ℝ} {Q n : ℕ}
    (hN : 1 ≤ N) (s : Fin Q) (hn : n ∈ probe N Q s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ sqrt N) :
    0 < (n : ℤ) + t ∧ (LambertDigits.Pisot.Transfer.signedArithmeticValue n t : ℝ) ≤ 3 * N := by
  have hN0 : 0 ≤ N := by linarith
  have hsqrt : sqrt N ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hN)
  have hnlo : N < (n : ℝ) := LambertDigits.Sieve.sample_source_gt_scale hn
  have hnhi : (n : ℝ) ≤ 2 * N := by
    have hnat := (mem_Ioc.mp (mem_filter.mp hn).1).2
    have hcast : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast hnat
    exact hcast.trans (Nat.floor_le (by linarith : 0 ≤ 2 * N))
  have hposR : (0 : ℝ) < (n : ℝ) + (t : ℝ) := by
    linarith [(abs_le.mp ht).1]
  have hpos : (0 : ℤ) < (n : ℤ) + t := by exact_mod_cast hposR
  refine ⟨hpos, ?_⟩
  have hcast : (LambertDigits.Pisot.Transfer.signedArithmeticValue n t : ℝ) =
      (n : ℝ) + (t : ℝ) := by
    exact_mod_cast LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
  rw [hcast]
  linarith [(abs_le.mp ht).2]

/-- Paper: lem:rest, lem:var (Lemma F.2), the first moment includes
the at most three actual omitted prime divisors above the same cutoff. -/
theorem realSignedOutsideMean {a Q D C : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hsize : ∀ n ∈ probe N Q s,
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4) :
    (realAPSample N Q s hQ hN).expectation
      (fun n => (outsideObservable d D P t n : ℝ)) ≤
      outsideMean d D P C +
        4 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card / N + 3 := by
  let U := truncatedOutsidePrimes d D P C
  let S := realAPSample N Q s hQ hN
  have hp : ∀ p ∈ U, p.Prime :=
    fun p hp => ((mem_truncatedOutsidePrimes d D P C p).mp hp).1
  have hcop : ∀ p ∈ U, p.Coprime Q := fun p hpU =>
    (large_prime_coprime_modulus hQ hmod (hp p hpU)
      ((mem_truncatedOutsidePrimes d D P C p).mp hpU).2.1).symm
  have hm := (abs_le.mp (realSignedPrimeCountMeanError hQ hN s t U hp hcop)).2
  have hpoint (n : ℕ) (hn : n ∈ S.s) :
      (outsideObservable d D P t n : ℝ) ≤
        (LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) + 3 := by
    have hn' : n ∈ probe N Q s := hn
    have hn0 : 0 < LambertDigits.Pisot.Transfer.signedArithmeticValue n t := by
      have hpos := hnt n hn'
      have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
      omega
    have htr := (actual_count_truncation d D P C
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
    outsideMean d D P C ≤ 4 * Q * (U.card : ℝ) / N at hm
  change S.expectation _ ≤ _
  dsimp only [U] at he hm
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the centered second moment
of the full actual omitted count on the unchanged real source. The common
rounded center depends only on the finite prime set and cutoff. -/
theorem realSignedOutsideCenteredMoment {a Q D C : ℕ} {N : ℝ}
    (d : MStarDataDiv a) (P : Finset ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hsize : ∀ n ∈ probe N Q s,
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      ((outsideObservable d D P t n : ℝ) -
        (roundedCenter (outsideMean d D P C) : ℝ)) ^ 2) ≤
      2 * outsideMean d D P C +
        24 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card ^ 2 / N + 25 := by
  let U := truncatedOutsidePrimes d D P C
  let S := realAPSample N Q s hQ hN
  have hprime : ∀ p ∈ U, p.Prime :=
    fun p hp => ((mem_truncatedOutsidePrimes d D P C p).mp hp).1
  have hcop : ∀ p ∈ U, p.Coprime Q := fun p hp =>
    (large_prime_coprime_modulus hQ hmod (hprime p hp)
      ((mem_truncatedOutsidePrimes d D P C p).mp hp).2.1).symm
  have hm := realSignedPrimeCountCenteredMoment hQ hN s t U hprime hcop
  have hpoint (n : ℕ) (hn : n ∈ S.s) :
      ((outsideObservable d D P t n : ℝ) -
        (roundedCenter (outsideMean d D P C) : ℝ)) ^ 2 ≤
      2 * ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d D P C) ^ 2 + 25 := by
    have hn' : n ∈ probe N Q s := hn
    have hn0 : 0 < LambertDigits.Pisot.Transfer.signedArithmeticValue n t := by
      have hpos := hnt n hn'
      have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
      omega
    have htr := actual_count_truncation d D P C
      (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) hn0 (hsize n hn')
    rw [← realSignedPrimeCountEqAffineCount U n t (hnt n hn').le] at htr
    exact centered_square_from_truncation (by exact_mod_cast htr.1)
      (by exact_mod_cast htr.2) (roundedCenter_error _)
  have he := sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n hn) (S.w_nonneg n hn))
  have hsum : S.expectation (fun n =>
      2 * ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d D P C) ^ 2 + 25) =
      2 * S.expectation (fun n =>
        ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d D P C) ^ 2) + 25 := by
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
    ((LambertDigits.Pisot.Transfer.integerDivisorCount U n t : ℝ) - outsideMean d D P C) ^ 2) ≤
      outsideMean d D P C + 12 * (Q : ℝ) * (U.card : ℝ) ^ 2 / N at hm
  change S.expectation _ ≤ _
  dsimp only [U] at he hm
  apply he.trans
  convert add_le_add_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) (25 : ℝ) using 1 <;> ring

/-- Paper: lem:rest, lem:var (Lemma F.2), the first counting boundary
is absorbed by the second one also for an empty omitted prime set. -/
theorem realFirstBoundaryLeSecondBoundary (N : ℝ) (hN : 0 ≤ N) (Q c : ℕ) :
    4 * (Q : ℝ) * c / N ≤ 24 * (Q : ℝ) * (c : ℝ) ^ 2 / N := by
  have hc : (c : ℝ) ≤ (c : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) c
  have hpoly : 4 * (c : ℝ) ≤ 24 * (c : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (c : ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  have hd := div_le_div_of_nonneg_right hmul hN
  convert hd using 1 <;> ring

/-- Paper: lem:rest, lem:var (Lemma F.2), the five literal statistics
on a single real arithmetic frame. The center b is fixed before s,t;
this is a conclusion predicate, not an analytical assumption. -/
def RealOutsideStatisticsAt {a Q D : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (ν C : ℝ) (b : ℤ) : Prop :=
  ∀ s : Fin Q, ∀ t : ℤ, |(t : ℝ)| ≤ sqrt N →
    let S := realAPSample N Q s hQ hN
    let V := outsideObservable d D P t
    S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C ∧
    S.H V / log 2 ≤ log (5 * ν + C) / log 2 + 3 ∧
    sourceVariance S V ≤ 10 * ν + C ∧
    S.expectation (fun n => ((V n : ℝ) - (b : ℝ)) ^ 2) ≤ 10 * ν + C ∧
    (b : ℝ) ≤ 6 * ν

/-- Paper: lem:rest, lem:var (Lemma F.2), all five finite real-source
bounds with literal constants 5,10,6 and the common enlargement 2C0+30.
Every integer offset in the full square-root interval is retained. -/
theorem realOutsideStatisticsFinite {a Q D C : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hsize : 3 * N < ((C + 1 : ℕ) : ℝ) ^ 4) (ν C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hν : C₀ + 1 ≤ ν)
    (hσ : outsideMean d D P C ≤ 5 * ν + C₀)
    (hboundary : 24 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card ^ 2 / N ≤ 1)
    (s : Fin Q) (t : ℤ) (ht : |(t : ℝ)| ≤ sqrt N) :
    let S := realAPSample N Q s hQ hN
    let V := outsideObservable d D P t
    let b := roundedCenter (outsideMean d D P C)
    let C₁ := 2 * C₀ + 30
    S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C₁ ∧
    S.H V / log 2 ≤ log (5 * ν + C₁) / log 2 + 3 ∧
    sourceVariance S V ≤ 10 * ν + C₁ ∧
    S.expectation (fun n => ((V n : ℝ) - (b : ℝ)) ^ 2) ≤ 10 * ν + C₁ ∧
    (b : ℝ) ≤ 6 * ν := by
  dsimp only
  let S := realAPSample N Q s hQ hN
  let V := outsideObservable d D P t
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hb (n : ℕ) (hn : n ∈ probe N Q s) :=
    realSignedSqrtArgumentBounds hN1 s hn t ht
  have hnt := fun n hn => (hb n hn).1
  have hcut (n : ℕ) (hn : n ∈ probe N Q s) :
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4 := by
    exact_mod_cast ((hb n hn).2).trans_lt hsize
  have hmean := realSignedOutsideMean d P hQ hN hmod s t hnt hcut
  have hfirst := (realFirstBoundaryLeSecondBoundary N hN0 Q
    (truncatedOutsidePrimes d D P C).card).trans hboundary
  have hm : S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C₀ + 4 := by
    change S.expectation (fun n => (V n : ℝ)) ≤ _ at hmean
    linarith
  have hv := realSignedOutsideCenteredMoment d P hQ hN hmod s t hnt hcut
  have hv' : S.expectation (fun n => ((V n : ℝ) -
      (roundedCenter (outsideMean d D P C) : ℝ)) ^ 2) ≤
      10 * ν + (2 * C₀ + 30) := by
    change S.expectation (fun n => ((V n : ℝ) -
      (roundedCenter (outsideMean d D P C) : ℝ)) ^ 2) ≤ _ at hv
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
  · have he := (abs_le.mp (roundedCenter_error (outsideMean d D P C))).1
    linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the finite real frame has
one actual rounded center before all residue and signed-offset choices. -/
theorem realOutsideStatisticsAtOfFinite {a Q D C : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hsize : 3 * N < ((C + 1 : ℕ) : ℝ) ^ 4) (ν C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hν : C₀ + 1 ≤ ν)
    (hσ : outsideMean d D P C ≤ 5 * ν + C₀)
    (hboundary : 24 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card ^ 2 / N ≤ 1) :
    RealOutsideStatisticsAt (D := D) d P hQ hN ν (2 * C₀ + 30)
      (roundedCenter (outsideMean d D P C)) := by
  intro s t ht
  exact realOutsideStatisticsFinite d P hQ hN hmod hsize ν C₀ hC₀ hν hσ hboundary s t ht

end LambertDigits.Foundations.Analytic
