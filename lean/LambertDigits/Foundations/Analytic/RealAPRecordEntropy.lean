import LambertDigits.Foundations.Analytic.RealAPValuationMoments
import LambertDigits.Normality.Divergence.Pisot.SignedRecords

/-! actual Q and Ecap entropy on the real
source. The codomains are unchanged; no finite valuation cutoff is
substituted for the true unbounded record. Entropies here are in nats.
-/
noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Exponential.APMoments
open LambertDigits.Normality.Divergence.Exponential.RecordEntropy
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), literal real-source excess budget. -/
def realRepeatedMomentBound (N : ℝ) (Q D X : ℕ) : ℝ :=
  1 / (D : ℝ) + 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N

/-- Paper: lem:Frest (Lemma F.3), the real excess budget is positive. -/
theorem realRepeatedMomentBoundPos {N : ℝ} (hN : 0 ≤ N) {D : ℕ}
    (hD : 0 < D) (Q X : ℕ) : 0 < realRepeatedMomentBound N Q D X := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  unfold realRepeatedMomentBound
  positivity

/-- Paper: lem:Frest (Lemma F.3), the genuine decorated repeated-prime record on a real AP. -/
theorem realAPRepeatedRecordMean {a Q D X : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s : Fin Q) (t : ℤ) (P : Finset ℕ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge : ℝ)) ≤
      realRepeatedMomentBound N Q D X := by
  have hprime : ∀ p ∈ boundedLargePrimes D X, p.Prime :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp hp).1
  have hlarge : ∀ p ∈ boundedLargePrimes D X, D < p :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp hp).2.1
  have hcop : ∀ p ∈ boundedLargePrimes D X, Nat.Coprime Q p :=
    fun p hp => large_prime_coprime_modulus hQ hmodulus (hprime p hp) (hlarge p hp)
  have h := realAPSignedExcessExpectationLe hQ hN s X t (boundedLargePrimes D X)
    hprime hcop hnt hX
  have heq : (realAPSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge : ℝ)) =
      (realAPSample N Q s hQ hN).actualExcessExpectation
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
  have herr := mul_le_mul_of_nonneg_left (realAPInvCardLe hQ hN s)
    (show 0 ≤ 2 * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) by positivity)
  unfold realRepeatedMomentBound
  exact add_le_add (by simpa only [Nat.cast_pow] using hrec)
    (by convert herr using 1 <;> ring)

/-- Paper: lem:Frest (Lemma F.3), the genuine decorated repeated-prime record on a real AP. -/
theorem realAPRepeatedRecordEntropy {a Q D X : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s : Fin Q) (t : ℤ) (P : Finset ℕ)
    (hnt : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).repeatedLarge) ≤
      natMeanEntropyBound (realRepeatedMomentBound N Q D X) +
        realRepeatedMomentBound N Q D X * log (8 * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_mstar_repeated_le_mean (realAPSample N Q s hQ hN) d _
    (fun n _ x hx => paperRestRecord_repeated_ge_two d D P _ hx)
    (fun n _ x hx => paperRestRecord_repeated_value_le d D P _ hS hx)
  · have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
    unfold realRepeatedMomentBound
    have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    positivity
  · exact realAPRepeatedRecordMean d hQ hN hD hmodulus s t P hnt hX

/-- Paper: lem:Frest (Lemma F.3), a congruence-only auxiliary AP witness.
This does not replace the real sampling source or its normalization. -/
theorem realSignedArgumentInAuxiliaryAP {N : ℝ} {Q n : ℕ}
    (hQ : 0 < Q) (s : Fin Q) (hn : n ∈ probe N Q s) (t : ℤ)
    (hnt : 2 ≤ (n : ℤ) + t) :
    signedArithmeticValue n t ∈
      apClass (signedArithmeticValue n t - 1) Q
        (s.val + signedRemainderRepresentative Q t) := by
  have hnon : 0 ≤ (n : ℤ) + t := by omega
  have htwo : 2 ≤ signedArithmeticValue n t := by
    have hc := signed_arithmetic_value_cast hnon
    omega
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
  exact (signed_arithmetic_value_mod_eq hQ t hnon).trans
    (((mem_filter.mp hn).2 : Nat.ModEq Q n s.val).add_right _)

/-- Paper: lem:Frest (Lemma F.3), the genuine capped valuation entropy is controlled by its actual residual. -/
theorem realAPCappedValuationEntropy {N : ℝ} {Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (p : ActualSmallPrimeIndex D)
    (hp : p ∈ actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t))
    (hnt : ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).H (fun n => (signedArithmeticValue n t).factorization p.val) ≤
      natMeanEntropyBound (realSmallResidualMomentBound N Q X) := by
  let S := realAPSample N Q s hQ hN
  have hc : ∀ n ∈ S.s, (signedArithmeticValue n t).factorization p.val =
      Q.factorization p.val + ((signedArithmeticValue n t).factorization p.val -
        Q.factorization p.val) := by
    intro n hn
    simpa only [Nat.add_zero, actualSmallValuationResidual] using
      actual_smallValuation_capped (offset := 0) hQ
        (realSignedArgumentInAuxiliaryAP hQ s hn t (hnt n hn)) p
          (by simpa only [actualCappedSmallPrimes, Nat.add_zero] using hp)
  have hdet : S.H (fun n => (signedArithmeticValue n t).factorization p.val) ≤
      S.H (fun n => (signedArithmeticValue n t).factorization p.val - Q.factorization p.val) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    rw [hc j hj, hc i hi, he]
  apply hdet.trans
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  exact S.H_nat_le_of_mean _ (realSmallResidualMomentBoundPos hN0 _ _)
    (realAPValuationResidualExpectationLeUniform hQ hN (mem_filter.mp hp).2.1 s X t
      (fun n hn => by have := hnt n hn; omega) hX)

/-- Paper: lem:Frest (Lemma F.3), the exact finite set of capped pairs incurs only its genuine residual-coordinate cost. -/
theorem realAPEcapEntropy {N : ℝ} {Q D X : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X) :
    (realAPSample N Q s hQ hN).H (fun n =>
      paperEcap D Q (s.val + signedRemainderRepresentative Q t) 0 (signedArithmeticValue n t)) ≤
      ((actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t)).card : ℝ) *
        natMeanEntropyBound (realSmallResidualMomentBound N Q X) := by
  let S := realAPSample N Q s hQ hN
  let A := actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t)
  have hdet : S.H (fun n => paperEcap D Q (s.val + signedRemainderRepresentative Q t) 0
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
    realAPCappedValuationEntropy hQ hN s t p.val p.property hnt hX)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe] using h

/-- Paper: lem:Frest (Lemma F.3), the actual V/Q/Ecap coordinate entropy.
The sole exposed component bound is the outside-count entropy supplied by F.2. -/
theorem realAPSignedRecordEntropy {a Q D X : ℕ} {N : ℝ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 2 ≤ (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, signedArithmeticValue n t ≤ X)
    (outsideH : ℝ)
    (hOutside : (realAPSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (signedArithmeticValue n t)).outsideActiveCount) ≤ outsideH) :
    (realAPSample N Q s hQ hN).H (Pisot.signedPaperRemainder d D P Q s.val t) ≤
      outsideH +
        (natMeanEntropyBound (realRepeatedMomentBound N Q D X) +
          realRepeatedMomentBound N Q D X * log (8 * d.majorantBase ^ 2 : ℕ)) +
        ((actualCappedSmallPrimes D Q s.val (signedRemainderRepresentative Q t)).card : ℝ) *
          natMeanEntropyBound (realSmallResidualMomentBound N Q X) := by
  have hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t :=
    fun n hn => by have := hnt n hn; omega
  have hr := realAPRepeatedRecordEntropy d hQ hN hD hmodulus hS s t P hpos hX
  have hc := realAPEcapEntropy (D := D) hQ hN s t hnt hX
  have hcomp := entropy_paperEcapRest_le_components (realAPSample N Q s hQ hN)
    (Pisot.signedPaperRemainder d D P Q s.val t)
  apply hcomp.trans
  exact add_le_add (add_le_add hOutside hr) hc

end LambertDigits.Foundations.Analytic
