import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticMoments
import LambertDigits.Normality.Divergence.Exponential.APRemainderBudget
import LambertDigits.Normality.Divergence.Exponential.RecordEntropy
import LambertDigits.Normality.Divergence.Exponential.CappedRecords

/-! Data-specific signed remainder adapters copied from the original
multiplicative arithmetic remainder module, with the local divergence datum. All finite
signed AP counting lemmas are reused directly. -/
noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.RecordEntropy
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence.Pisot

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
def signedPaperRemainder {a : ℕ} (d : MStarDataDiv a) (D : ℕ) (P : Finset ℕ)
    (Q s : ℕ) (t : ℤ) (n : ℕ) : PaperEcapRestRecord D :=
  paperEcapRestRecord d D P Q (s + signedRemainderRepresentative Q t) 0
    (signedArithmeticValue n t)

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem signed_paper_remainder_expand {a N Q D s n : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hn : n ∈ apClass N Q s) (t : ℤ)
    (hnt : 2 ≤ (n : ℤ) + t) :
    (signedPaperRemainder d D P Q s t n).expand Q
        (s + signedRemainderRepresentative Q t) 0 =
      paperRestRecord d D P (signedArithmeticValue n t) := by
  simpa only [signedPaperRemainder, Nat.add_zero] using
    paperEcapRestRecord_expand d (D := D) (t := 0) P hQ
      (signed_arithmetic_value_ap_class_add hQ hn t hnt)

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_paper_excess_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s : ℕ) (t : ℤ) (P : Finset ℕ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge : ℝ)) ≤
      repeatedMomentBound N Q D X := by
  have hprime : ∀ p ∈ boundedLargePrimes D X, p.Prime :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp hp).1
  have hlarge : ∀ p ∈ boundedLargePrimes D X, D < p :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp hp).2.1
  have hcop : ∀ p ∈ boundedLargePrimes D X, Nat.Coprime Q p :=
    fun p hp => large_prime_coprime_modulus hQ hmodulus (hprime p hp) (hlarge p hp)
  have h := ap_signed_excess_le hQ hN s X t (boundedLargePrimes D X)
    hprime hcop hnt hX
  have heq : (apSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge : ℝ)) =
      (apSample N Q s hQ hN).actualExcessExpectation
        (fun n => signedArithmeticValue n t) (boundedLargePrimes D X) := by
    unfold Sample.actualExcessExpectation Sample.expectation
    apply sum_congr rfl
    intro n hn
    dsimp only
    rw [excessWeight_eq_fixed_support d P (hX n hn)]
  rw [heq]
  apply h.trans
  have hrec := boundedPrimePowerPairs_reciprocal_le
    (boundedLargePrimes D X) D (Nat.log 2 X) X hD hlarge
  have herr := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN s)
    (show 0 ≤ 2 * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) by positivity)
  unfold repeatedMomentBound
  exact add_le_add (by simpa only [Nat.cast_pow] using hrec)
    (by convert herr using 1 <;> ring)

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_paper_repeated_entropy_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s : ℕ) (t : ℤ) (P : Finset ℕ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge) ≤
      natMeanEntropyBound (repeatedMomentBound N Q D X) +
        repeatedMomentBound N Q D X * log (8 * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_mstar_repeated_le_mean (apSample N Q s hQ hN) d _
    (fun n _ x hx => paperRestRecord_repeated_ge_two d D P _ hx)
    (fun n _ x hx => paperRestRecord_repeated_value_le d D P _ hS hx)
  · unfold repeatedMomentBound
    have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    positivity
  · exact ap_signed_paper_excess_le d hQ hN hD hmodulus s t P hnt hX

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_paper_outside_count_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s w : ℕ) (z : ℝ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperRestRecord d D (activePrimeWindow d.P₀ w z)
        (signedArithmeticValue n t)).outsideActiveCount : ℝ)) ≤
      outsideMomentBound D w z N Q X := by
  have hprime : ∀ p ∈ boundedActivePrimes d D X, p.Prime :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp (mem_filter.mp hp).1).1
  have hlarge : ∀ p ∈ boundedActivePrimes d D X, D < p :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp (mem_filter.mp hp).1).2.1
  have h := ap_signed_outside_count_le hQ hN s X t (boundedActivePrimes d D X)
    (activePrimeWindow d.P₀ w z) hprime
    (fun p hp _ => large_prime_coprime_modulus hQ hmodulus (hprime p hp) (hlarge p hp)) hnt hX
  have heq : (apSample N Q s hQ hN).expectation (fun n =>
      ((paperRestRecord d D (activePrimeWindow d.P₀ w z)
        (signedArithmeticValue n t)).outsideActiveCount : ℝ)) =
      (apSample N Q s hQ hN).expectation (fun n =>
        ((generalGCoefficientRecord (boundedActivePrimes d D X)
          (activePrimeWindow d.P₀ w z) (signedArithmeticValue n t).factorization).outsideCount : ℝ)) := by
    unfold Sample.expectation
    apply sum_congr rfl
    intro n hn
    dsimp only [Exponential.paperRestRecord]
    rw [paperOutside_count_eq_fixed d _ (hX n hn)]
  rw [heq]
  apply h.trans
  have hwin := outside_reciprocal_le_windows d D X w z
  have hn := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN s)
    (show 0 ≤ 2 * (Nat.sqrt X : ℝ) by positivity)
  exact add_le_add (add_le_add hwin (by convert hn using 1 <;> ring)) le_rfl

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_paper_outside_entropy_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s w : ℕ) (z : ℝ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D (activePrimeWindow d.P₀ w z)
        (signedArithmeticValue n t)).outsideActiveCount) ≤
      log (outsideMomentBound D w z N Q X + 1) + 1 :=
  (apSample N Q s hQ hN).H_nat_le_log_of_mean _ (outsideMomentBound_pos _ _ _ _ _ _)
    (ap_signed_paper_outside_count_le d hQ hN hmodulus s w z t hnt hX)

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_valuation_remainder_le_uniform {N Q p X : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hp : p.Prime) (s : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      (((signedArithmeticValue n t).factorization p - Q.factorization p : ℕ) : ℝ)) ≤
      smallResidualMomentBound N Q X := by
  have hh := ap_signed_valuation_remainder_le hQ hN hp s X t hnt hX
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hrec : 1 / ((p : ℝ) - 1) ≤ 1 :=
    (div_le_one (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN s)
    (show (0 : ℝ) ≤ 2 * (Nat.log 2 X : ℝ) by positivity)
  exact hh.trans (add_le_add hrec (by convert hbound using 1 <;> ring))

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_capped_valuation_entropy_le {N Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (s : ℕ) (t : ℤ)
    (p : ActualSmallPrimeIndex D)
    (hp : p ∈ actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t))
    (hnt : ∀ n ∈ apClass N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H (fun n => (signedArithmeticValue n t).factorization p.val) ≤
      natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  let S := apSample N Q s hQ hN
  have hc : ∀ n ∈ S.s, (signedArithmeticValue n t).factorization p.val =
      Q.factorization p.val + ((signedArithmeticValue n t).factorization p.val -
        Q.factorization p.val) := by
    intro n hn
    simpa only [Nat.add_zero, actualSmallValuationResidual] using
      actual_smallValuation_capped (offset := 0) hQ
        (signed_arithmetic_value_ap_class_add hQ hn t (hnt n hn)) p
          (by simpa only [actualCappedSmallPrimes, Nat.add_zero] using hp)
  have hdet : S.H (fun n => (signedArithmeticValue n t).factorization p.val) ≤
      S.H (fun n => (signedArithmeticValue n t).factorization p.val - Q.factorization p.val) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    rw [hc j hj, hc i hi, he]
  apply hdet.trans
  exact S.H_nat_le_of_mean _ (smallResidualMomentBound_pos _ _ _)
    (ap_signed_valuation_remainder_le_uniform hQ hN (mem_filter.mp hp).2.1 s t
      (fun n hn => by have := hnt n hn; omega) hX)

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_ecap_entropy_le {N Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (s : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      paperEcap D Q (s + signedRemainderRepresentative Q t) 0 (signedArithmeticValue n t)) ≤
      ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ) *
        natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  let S := apSample N Q s hQ hN
  let A := actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)
  have hdet : S.H (fun n => paperEcap D Q (s + signedRemainderRepresentative Q t) 0
      (signedArithmeticValue n t)) ≤
      S.H (fun n => fun p : ↥A => (signedArithmeticValue n t).factorization p.val.val) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    unfold paperEcap
    simp only [actualCappedSmallPrimes, Nat.add_zero]
    apply image_congr
    intro p hp
    exact congrArg (fun v : ℕ => (p.val, v)) (congrFun he ⟨p, hp⟩)
  apply hdet.trans
  apply (S.H_fintype_pi_le_sum _).trans
  have h := sum_le_sum (s := univ) (fun p (_ : p ∈ (univ : Finset ↥A)) =>
    ap_signed_capped_valuation_entropy_le hQ hN s t p.val p.property hnt hX)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe] using h

/-- Paper: thm:J (Theorem 7.1), the genuine signed V/Q/Ecap remainder on the original arithmetic source. -/
theorem ap_signed_paper_remainder_entropy_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s w : ℕ) (z : ℝ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ apClass N Q s, signedArithmeticValue n t ≤ X) :
    (apSample N Q s hQ hN).H
        (signedPaperRemainder d D (activePrimeWindow d.P₀ w z) Q s t) ≤
      largeRecordEntropyBudget d N Q D X w z +
        ((actualCappedSmallPrimes D Q s (signedRemainderRepresentative Q t)).card : ℝ) *
          natMeanEntropyBound (smallResidualMomentBound N Q X) := by
  have hpos : ∀ n ∈ apClass N Q s, 0 < (n : ℤ) + t :=
    fun n hn => by have := hnt n hn; omega
  have ho := ap_signed_paper_outside_entropy_le d hQ hN hmodulus s w z t hpos hX
  have hr := ap_signed_paper_repeated_entropy_le d hQ hN hD hmodulus hS s t
    (activePrimeWindow d.P₀ w z) hpos hX
  have hc := ap_signed_ecap_entropy_le (D := D) hQ hN s t hnt hX
  have hh := (entropy_paperEcapRest_le_components (apSample N Q s hQ hN)
    (signedPaperRemainder d D (activePrimeWindow d.P₀ w z) Q s t)).trans
      (add_le_add (add_le_add ho hr) hc)
  simpa only [signedPaperRemainder, paperEcapRestRecord, Nat.add_zero,
    largeRecordEntropyBudget] using hh

#print axioms signed_paper_remainder_expand
#print axioms ap_signed_paper_remainder_entropy_le

end LambertDigits.Normality.Divergence.Pisot
