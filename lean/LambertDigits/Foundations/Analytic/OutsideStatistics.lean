import LambertDigits.Foundations.Analytic.SignedPrimeMoments
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.NatMeanEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The complete finite statistical adapter for F.2.
The source is always the original AP; sigma and the rounded center
are chosen before s,t. The five paper inequalities retain the literal
coefficients 5,10,6 and entropy in bits. The remaining scale assembly
is separate in OutsideScales.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.APVariance
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), the literal signed outside
count evaluated at the unchanged arithmetic source. -/
def outsideObservable {a : ℕ} (d : MStarDataDiv a) (D : ℕ)
    (P : Finset ℕ) (t : ℤ) (n : ℕ) : ℕ :=
  (paperOutsideActivePrimes d D P
    (LambertDigits.Pisot.Transfer.signedArithmeticValue n t)).card

/-- Paper: lem:rest, lem:var (Lemma F.2), variance around the actual
finite source mean, rather than a substituted deterministic center. -/
def sourceVariance {ι : Type*} (S : Sample ι) (X : ι → ℕ) : ℝ :=
  S.expectation (fun i => ((X i : ℝ) -
    S.expectation (fun j => (X j : ℝ))) ^ 2)

/-- Paper: lem:rest, lem:var (Lemma F.2), the five literal statistics
on one fixed arithmetic frame. The center b is an argument before s,t;
entropy is measured in bits. This is a conclusion predicate, not an input. -/
def OutsideStatisticsAt {a N Q D : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N) (ν C : ℝ) (b : ℤ) : Prop :=
  ∀ s : ℕ, ∀ t : ℤ, |(t : ℝ)| ≤ sqrt (N : ℝ) →
    let S := apSample N Q s hQ hN
    let V := outsideObservable d D P t
    S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C ∧
    S.H V / log 2 ≤ log (5 * ν + C) / log 2 + 3 ∧
    sourceVariance S V ≤ 10 * ν + C ∧
    S.expectation (fun n => ((V n : ℝ) - (b : ℝ)) ^ 2) ≤ 10 * ν + C ∧
    (b : ℝ) ≤ 6 * ν

/-- Paper: lem:rest, lem:var (Lemma F.2), the existing finite variance
minimization lemma transported with precisely the same support and weights. -/
theorem sourceVarianceLeCentered {ι : Type*} (S : Sample ι)
    (X : ι → ℕ) (b : ℝ) :
    sourceVariance S X ≤ S.expectation (fun i => ((X i : ℝ) - b) ^ 2) := by
  unfold sourceVariance
  rw [expectation_centered_square, expectation_centered_square]
  nlinarith [sq_nonneg (S.expectation (fun i => (X i : ℝ)) - b)]

/-- Paper: lem:rest, lem:var (Lemma F.2), the entire signed square-root
offset range gives positive source integers bounded by 3N. -/
theorem signedSqrtArgumentBounds {N Q s n : ℕ} (hN : 1 ≤ N)
    (hn : n ∈ apClass N Q s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ sqrt (N : ℝ)) :
    0 < (n : ℤ) + t ∧ LambertDigits.Pisot.Transfer.signedArithmeticValue n t ≤ 3 * N := by
  have hr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt : sqrt (N : ℝ) ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hr)
  have htz : |t| ≤ (N : ℤ) := by exact_mod_cast ht.trans hsqrt
  obtain ⟨hl, hu⟩ := abs_le.mp htz
  obtain ⟨hnl, hnu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have hnl' : (N : ℤ) < n := by exact_mod_cast hnl
  have hnu' : (n : ℤ) ≤ 2 * N := by exact_mod_cast hnu
  have hpos : 0 < (n : ℤ) + t := by omega
  refine ⟨hpos, ?_⟩
  have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
  have hh : (LambertDigits.Pisot.Transfer.signedArithmeticValue n t : ℤ) ≤ 3 * N := by omega
  exact_mod_cast hh

/-- Paper: lem:rest, lem:var (Lemma F.2), the actual first moment,
including the at most three omitted prime divisors above the cube-root cut. -/
theorem signedOutsideMean {a N Q D C : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D) (s : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hsize : ∀ n ∈ apClass N Q s,
      LambertDigits.Pisot.Transfer.signedArithmeticValue n t < (C + 1) ^ 4) :
    (apSample N Q s hQ hN).expectation
      (fun n => (outsideObservable d D P t n : ℝ)) ≤
      outsideMean d D P C +
        4 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card / N + 3 := by
  let U := truncatedOutsidePrimes d D P C
  let S := apSample N Q s hQ hN
  have hp : ∀ p ∈ U, p.Prime :=
    fun p hp => ((mem_truncatedOutsidePrimes d D P C p).mp hp).1
  have hcop : ∀ p ∈ U, Q.Coprime p := fun p hpU =>
    large_prime_coprime_modulus hQ hmod (hp p hpU)
      ((mem_truncatedOutsidePrimes d D P C p).mp hpU).2.1
  have hm := (abs_le.mp (signedPrimeCountMeanError hQ hN s t U hp hcop
    (fun n hn => (hnt n hn).le))).2
  have hpoint (n : ℕ) (hn : n ∈ S.s) :
      (outsideObservable d D P t n : ℝ) ≤
        (affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ) + 3 := by
    have hn0 : 0 < LambertDigits.Pisot.Transfer.signedArithmeticValue n t := by
      have hpos := hnt n hn
      have hcast := LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hpos.le
      omega
    exact_mod_cast (actual_count_truncation d D P C
      (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) hn0 (hsize n hn)).2
  have hsum := Finset.sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n hn) (S.w_nonneg n hn))
  change S.expectation _ ≤ S.expectation _ at hsum
  have hadd : S.expectation (fun n =>
      (affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ) + 3) =
      S.expectation (fun n =>
        (affinePrimeCount U 0 (LambertDigits.Pisot.Transfer.signedArithmeticValue n t) : ℝ)) + 3 := by
    unfold Sample.expectation
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul, S.sum_w, one_mul]
  rw [hadd] at hsum
  have herr := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN s)
    (show (0 : ℝ) ≤ 2 * (U.card : ℝ) by positivity)
  have herr' : 2 * (U.card : ℝ) / (apClass N Q s).card ≤
      4 * (Q : ℝ) * U.card / N := by convert herr using 1 <;> ring
  change S.expectation _ - outsideMean d D P C ≤ _ at hm
  dsimp only [U, S] at hsum hm herr'
  linarith

/-- Paper: lem:rest, lem:var (Lemma F.2), the first-moment boundary is
dominated by the already controlled pair-counting boundary, even for an
empty omitted prime set. -/
theorem firstBoundaryLeSecondBoundary (N Q c : ℕ) :
    4 * (Q : ℝ) * c / N ≤ 24 * (Q : ℝ) * (c : ℝ) ^ 2 / N := by
  have hc : (c : ℝ) ≤ (c : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) c
  have hpoly : 4 * (c : ℝ) ≤ 24 * (c : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (c : ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  have hd := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  convert hd using 1 <;> ring

/-- Paper: lem:rest, lem:var (Lemma F.2), complete finite version of all
five bounds. The single enlarged constant is 2C+30; it is independent of
the source residue and of the signed offset. -/
theorem outsideStatisticsFinite {a N Q D C : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmod : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hsize : 3 * N < (C + 1) ^ 4) (ν C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hν : C₀ + 1 ≤ ν)
    (hσ : outsideMean d D P C ≤ 5 * ν + C₀)
    (hboundary : 24 * (Q : ℝ) * (truncatedOutsidePrimes d D P C).card ^ 2 / N ≤ 1)
    (s : ℕ) (t : ℤ) (ht : |(t : ℝ)| ≤ sqrt (N : ℝ)) :
    let S := apSample N Q s hQ hN
    let V := outsideObservable d D P t
    let b := roundedCenter (outsideMean d D P C)
    let C₁ := 2 * C₀ + 30
    S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C₁ ∧
    S.H V / log 2 ≤ log (5 * ν + C₁) / log 2 + 3 ∧
    sourceVariance S V ≤ 10 * ν + C₁ ∧
    S.expectation (fun n => ((V n : ℝ) - (b : ℝ)) ^ 2) ≤ 10 * ν + C₁ ∧
    (b : ℝ) ≤ 6 * ν := by
  dsimp only
  let S := apSample N Q s hQ hN
  let V := outsideObservable d D P t
  have hN1 : 1 ≤ N := by omega
  have hb (n : ℕ) (hn : n ∈ apClass N Q s) :=
    signedSqrtArgumentBounds hN1 hn t ht
  have hnt := fun n hn => (hb n hn).1
  have hcut := fun n hn => ((hb n hn).2).trans_lt hsize
  have hmean := signedOutsideMean d P hQ hN hmod s t hnt hcut
  have hfirst := (firstBoundaryLeSecondBoundary N Q
    (truncatedOutsidePrimes d D P C).card).trans hboundary
  have hm : S.expectation (fun n => (V n : ℝ)) ≤ 5 * ν + C₀ + 4 := by
    change S.expectation (fun n => (V n : ℝ)) ≤ _ at hmean
    linarith
  have hv := signedOutsideCenteredMoment d P hQ hN hmod s t hnt hcut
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

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.sourceVarianceLeCentered

#print axioms LambertDigits.Foundations.Analytic.signedSqrtArgumentBounds

#print axioms LambertDigits.Foundations.Analytic.signedOutsideMean

#print axioms LambertDigits.Foundations.Analytic.firstBoundaryLeSecondBoundary

#print axioms LambertDigits.Foundations.Analytic.outsideStatisticsFinite
