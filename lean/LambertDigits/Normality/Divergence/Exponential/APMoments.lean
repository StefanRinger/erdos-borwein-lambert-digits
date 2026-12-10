import LambertDigits.Normality.Divergence.Exponential.RecordEntropy
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APPrimeMoments
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ArithmeticExcessTail
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APKnownSmallPrimeRecord

/-!
# Actual AP moments for the decorated paper remainder

All expectations use the original AP sample. The repeated component
contains every prime above D and keeps its prime-dependent G value.
Only the already proved first-moment identities of the original sources
are reused; no common-G coefficient reconstruction is assumed.
-/

namespace LambertDigits.Normality.Divergence.Exponential.APMoments

open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open LambertDigits.Normality.Divergence.Exponential.RecordEntropy
open scoped Classical
noncomputable section

def boundedLargePrimes (D X : ℕ) : Finset ℕ := X.primesLE.filter fun p => D < p

def boundedActivePrimes {a : ℕ} (d : MStarDataDiv a) (D X : ℕ) : Finset ℕ :=
  (boundedLargePrimes D X).filter fun p => p ∈ d.P₀

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem mem_boundedLargePrimes (D X p : ℕ) :
    p ∈ boundedLargePrimes D X ↔ p.Prime ∧ D < p ∧ p ≤ X := by
  simp only [boundedLargePrimes, mem_filter, Nat.mem_primesLE]
  tauto

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem paperLargePrimes_subset_bounded {D X n : ℕ} (hX : n ≤ X) :
    paperLargePrimes D n ⊆ boundedLargePrimes D X := by
  intro p hp
  obtain ⟨hp, hD⟩ := mem_filter.mp hp
  rw [Nat.support_factorization] at hp
  exact (mem_boundedLargePrimes D X p).mpr
    ⟨Nat.prime_of_mem_primeFactors hp, hD, (Nat.le_of_mem_primeFactors hp).trans hX⟩

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem excessWeight_eq_fixed_support {a D X n : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hX : n ≤ X) :
    excessWeight (paperRestRecord d D P n).repeatedLarge =
      ∑ p ∈ boundedLargePrimes D X, (n.factorization p - 1) := by
  rw [RecordEntropy.excessWeight_paperRestRecord]
  apply sum_subset (paperLargePrimes_subset_bounded hX)
  intro p hp hnot
  have hD := ((mem_boundedLargePrimes D X p).mp hp).2.1
  have hz : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    exact hnot (mem_filter.mpr ⟨hs, hD⟩)
  simp only [hz, Nat.zero_sub]

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem large_prime_coprime_modulus {D Q p : ℕ} (hQ : 0 < Q)
    (hmodulus : ∀ q ∈ Q.factorization.support, q ≤ D)
    (hp : p.Prime) (hDp : D < p) : Nat.Coprime Q p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hdiv
  have hs : p ∈ Q.factorization.support := by
    rw [Nat.support_factorization]
    exact (Nat.mem_primeFactors_of_ne_zero hQ.ne').mpr ⟨hp, hdiv⟩
  exact (not_le_of_gt hDp) (hmodulus p hs)

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperRepeated_expectation_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset : ℕ) (P : Finset ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (n+offset)).repeatedLarge : ℝ)) ≤
      1 / (D : ℝ) + 2 * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) /
        (apClass N Q s).card := by
  have hprime : ∀ p ∈ boundedLargePrimes D X, p.Prime :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp hp).1
  have hlarge : ∀ p ∈ boundedLargePrimes D X, D < p :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp hp).2.1
  have hcop : ∀ p ∈ boundedLargePrimes D X, Nat.Coprime Q p :=
    fun p hp => large_prime_coprime_modulus hQ hmodulus (hprime p hp) (hlarge p hp)
  have h := ap_actualExcessExpectation_le hQ hN s offset X
    (boundedLargePrimes D X) hprime hcop hX
  have heq : (apSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (n+offset)).repeatedLarge : ℝ)) =
      (apSample N Q s hQ hN).actualExcessExpectation (fun n => n+offset)
        (boundedLargePrimes D X) := by
    unfold Sample.actualExcessExpectation Sample.expectation
    apply sum_congr rfl
    intro n hn
    dsimp only
    rw [excessWeight_eq_fixed_support d P (hX n hn)]
  rw [heq]
  apply h.trans
  apply add_le_add _ le_rfl
  simpa only [Nat.cast_pow] using boundedPrimePowerPairs_reciprocal_le
    (boundedLargePrimes D X) D (Nat.log 2 X) X hD hlarge

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperRepeated_expectation_le_uniform {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset : ℕ) (P : Finset ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (n+offset)).repeatedLarge : ℝ)) ≤
      1 / (D : ℝ) + 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N := by
  apply (ap_paperRepeated_expectation_le d hQ hN hD hmodulus s offset P hX).trans
  apply add_le_add le_rfl
  have h := mul_le_mul_of_nonneg_left (apClass_inv_card_le hQ hN s)
    (show 0 ≤ 2 * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) by positivity)
  convert h using 1 <;> ring

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperRepeated_entropy_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s offset : ℕ) (P : Finset ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    let mu := 1 / (D : ℝ) + 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (n+offset)).repeatedLarge) ≤
      natMeanEntropyBound mu + mu * log (8 * d.majorantBase ^ 2 : ℕ) := by
  dsimp only
  apply RecordEntropy.entropy_mstar_repeated_le_mean (apSample N Q s hQ hN) d _
    (fun n _ x hx => paperRestRecord_repeated_ge_two d D P (n+offset) hx)
    (fun n _ x hx => paperRestRecord_repeated_value_le d D P (n+offset) hS hx)
  · have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    positivity
  · exact ap_paperRepeated_expectation_le_uniform d hQ hN hD hmodulus s offset P hX

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem paperOutside_count_eq_fixed {a D X n : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hX : n ≤ X) :
    (paperOutsideActivePrimes d D P n).card =
      (generalGCoefficientRecord (boundedActivePrimes d D X) P n.factorization).outsideCount := by
  rw [generalG_outsideCount_eq]
  congr 1
  ext p
  simp only [paperOutsideActivePrimes, boundedActivePrimes, mem_filter]
  constructor
  · rintro ⟨hp, hactive, hnotP⟩
    exact ⟨⟨paperLargePrimes_subset_bounded hX hp, hactive⟩,
      hnotP, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_filter.mp hp).1)⟩
  · rintro ⟨⟨hp, hactive⟩, hnotP, hpos⟩
    exact ⟨mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpos.ne',
      ((mem_boundedLargePrimes D X p).mp hp).2.1⟩, hactive, hnotP⟩

/-- Paper: lem:Frest (Lemma F.3), literal AP remainder moment and entropy estimate. -/
theorem ap_paperOutside_expectation_le {a N Q D X : ℕ} (d : MStarDataDiv a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset : ℕ) (P : Finset ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperRestRecord d D P (n+offset)).outsideActiveCount : ℝ)) ≤
      (∑ p ∈ (boundedActivePrimes d D X).filter
        (fun p => p ∉ P ∧ p ≤ Nat.sqrt X), 1 / (p : ℝ)) +
      2 * (Nat.sqrt X : ℝ) / (apClass N Q s).card + 1 := by
  have hprime : ∀ p ∈ boundedActivePrimes d D X, p.Prime :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp (mem_filter.mp hp).1).1
  have hlarge : ∀ p ∈ boundedActivePrimes d D X, D < p :=
    fun p hp => ((mem_boundedLargePrimes D X p).mp (mem_filter.mp hp).1).2.1
  have h := ap_actualOutsideExpectation_le hQ hN s offset X
    (boundedActivePrimes d D X) P hprime
    (fun p hp _ => large_prime_coprime_modulus hQ hmodulus (hprime p hp) (hlarge p hp)) hX
  convert h using 1
  unfold Sample.expectation
  apply sum_congr rfl
  intro n hn
  dsimp only [paperRestRecord]
  rw [paperOutside_count_eq_fixed d P (hX n hn)]

#print axioms excessWeight_eq_fixed_support
#print axioms ap_paperRepeated_expectation_le
#print axioms ap_paperRepeated_entropy_le
#print axioms paperOutside_count_eq_fixed
#print axioms ap_paperOutside_expectation_le

end
end LambertDigits.Normality.Divergence.Exponential.APMoments
