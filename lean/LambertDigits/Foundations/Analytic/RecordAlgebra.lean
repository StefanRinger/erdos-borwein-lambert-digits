import LambertDigits.Normality.Divergence.Exponential.CappedRecords
import LambertDigits.Normality.Divergence.Exponential.RecordEntropy
import LambertDigits.Profiles.Adaptive.OmegaExcessMoment

/-! The algebraic identities for the remainder coefficient. Localization is expressed through an equivalent
denominator witness, without substituting a false integrality claim
for the remainder coefficient. All local H values retain their signs.
-/

noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open scoped Classical

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:structure (Lemma F.1(c)), membership of Z[1/a] through
an integer numerator and a nonnegative power of a as denominator. -/
def IntegerPowerLocalization (a : ℕ) (x : ℝ) : Prop :=
  ∃ k : ℕ, ∃ z : ℤ, x * (a : ℝ) ^ k = (z : ℝ)

/-- Paper: lem:structure (Lemma F.1(c)), every signed integer lies in
the required localization. -/
theorem integerPowerLocalizationInt (a : ℕ) (z : ℤ) :
    IntegerPowerLocalization a (z : ℝ) := by
  exact ⟨0, z, by simp⟩

/-- Paper: lem:structure (Lemma F.1(c)), multiplying denominators adds
their exponents; no positivity of either signed numerator is required. -/
theorem integerPowerLocalizationMul {a : ℕ} {x y : ℝ}
    (hx : IntegerPowerLocalization a x) (hy : IntegerPowerLocalization a y) :
    IntegerPowerLocalization a (x * y) := by
  obtain ⟨k, z, hz⟩ := hx
  obtain ⟨l, w, hw⟩ := hy
  refine ⟨k + l, z * w, ?_⟩
  rw [pow_add]
  calc
    (x * y) * ((a : ℝ) ^ k * (a : ℝ) ^ l) =
        (x * (a : ℝ) ^ k) * (y * (a : ℝ) ^ l) := by ring
    _ = _ := by rw [hz, hw, Int.cast_mul]

/-- Paper: lem:structure (Lemma F.1(c)), every actual repeated-prime
correction has at most one factor a in its denominator. -/
theorem repeatedWeightLocalized {a : ℕ} (ha : a ≠ 0)
    (x : ℕ × Bool × ℕ) :
    IntegerPowerLocalization a (paperRepeatedWeight a x) := by
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  cases hb : x.2.1
  · refine ⟨0, (x.2.2 : ℤ), ?_⟩
    simp [paperRepeatedWeight, hb]
  · refine ⟨1, (x.2.2 : ℤ), ?_⟩
    simp [paperRepeatedWeight, hb, har]

/-- Paper: lem:structure (Lemma F.1(c)), finite repeated records keep
their complete multiset multiplicities in the denominator calculation. -/
theorem repeatedProductLocalized {a : ℕ} (ha : a ≠ 0)
    (R : Multiset (ℕ × Bool × ℕ)) :
    IntegerPowerLocalization a ((R.map (paperRepeatedWeight a)).prod) := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, 1, by simp⟩
  | @cons x R ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons] using
        integerPowerLocalizationMul (repeatedWeightLocalized ha x) ih

/-- Paper: lem:structure (Lemma F.1(c)), the full explicit record
evaluation belongs to Z[1/a], including exceptional factors at valuation zero. -/
theorem recordValueLocalized {a D : ℕ} (d : MStarDataDiv a)
    (W : PaperRestRecord D) (r : ℕ) :
    IntegerPowerLocalization a (W.value d r) := by
  have ha : a ≠ 0 := by have := d.two_le_a; omega
  have hlarge := repeatedProductLocalized ha W.repeatedLarge
  have hpow : IntegerPowerLocalization a ((a : ℝ) ^ W.outsideActiveCount) := by
    refine ⟨0, (a : ℤ) ^ W.outsideActiveCount, ?_⟩
    simp
  have hsmall : IntegerPowerLocalization a
      (∏ p ∈ D.primesLE,
        (d.localFactor p (W.smallValuation p - r.factorization p) : ℝ)) := by
    refine ⟨0, ∏ p ∈ D.primesLE,
      d.localFactor p (W.smallValuation p - r.factorization p), ?_⟩
    simp
  exact integerPowerLocalizationMul (integerPowerLocalizationMul hpow hsmall) hlarge

/-- Paper: lem:structure (Lemma F.1(b)), the small and large prime
parts of the true nonnegative excess Omega-omega. -/
theorem factorizationExcessSplit (D n : ℕ) :
    LambertDigits.Profiles.Adaptive.omegaExcess n =
      (∑ p ∈ D.primesLE, (n.factorization p - 1)) +
      ∑ p ∈ paperLargePrimes D n, (n.factorization p - 1) := by
  rw [LambertDigits.Profiles.Adaptive.omegaExcessEqualsFactorizationSum]
  have hsmall :
      (∑ p ∈ n.primeFactors.filter (fun p => p ≤ D), (n.factorization p - 1)) =
        ∑ p ∈ D.primesLE, (n.factorization p - 1) := by
    apply Finset.sum_subset
    · intro p hp
      obtain ⟨hpn, hpD⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpD, Nat.prime_of_mem_primeFactors hpn⟩
    · intro p hpD hpnot
      have hnot : p ∉ n.primeFactors := by
        intro hpn
        exact hpnot (mem_filter.mpr ⟨hpn, (Nat.mem_primesLE.mp hpD).1⟩)
      have hzero : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hnot
      simp [hzero]
  have hlarge : n.primeFactors.filter (fun p => ¬p ≤ D) = paperLargePrimes D n := by
    simp only [paperLargePrimes, Nat.support_factorization, not_le]
  have hsplit := Finset.sum_filter_add_sum_filter_not n.primeFactors
    (fun p => p ≤ D) (fun p => n.factorization p - 1)
  rw [hsmall, hlarge] at hsplit
  exact hsplit.symm

/-- Paper: lem:structure (Lemma F.1(b)), one explicit excess evaluator
using the same expanded V/Q/Ecap record as the coefficient evaluator. -/
def recordExcess {D : ℕ} (W : PaperRestRecord D) (r : ℕ) : ℕ :=
  (∑ p ∈ D.primesLE, (W.smallValuation p - r.factorization p - 1)) +
    excessWeight W.repeatedLarge

/-- Paper: lem:structure (Lemma F.1(b)), every repeated large prime,
including an inactive prime, contributes its actual valuation excess. -/
theorem recordExcessAtCofactor {a D r m : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hr : 0 < r) (hrD : r ≤ D) (hm : 0 < m) :
    recordExcess (paperRestRecord d D P (r * m)) r =
      LambertDigits.Profiles.Adaptive.omegaExcess m := by
  rw [factorizationExcessSplit D m]
  unfold recordExcess
  rw [paperRestRecord_repeatedLarge_mul d P hr hrD hm,
    RecordEntropy.excessWeight_paperRestRecord]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [paperRestRecord_smallValuation d D P (r * m) p
    (Nat.mem_primesLE.mp hp).1, valuation_mul_sub_left hr hm]

/-- Paper: lem:structure (Lemma F.1(d)), squarefree actual cofactors
have zero excess, with the original Omega and omega functions. -/
theorem squarefreeExcessZero {m : ℕ} (hm : 0 < m) (hsq : Squarefree m) :
    LambertDigits.Profiles.Adaptive.omegaExcess m = 0 := by
  have he := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hm.ne').mpr hsq
  simp only [LambertDigits.Profiles.Adaptive.omegaExcess, he, Nat.sub_self]

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.integerPowerLocalizationInt
#print axioms LambertDigits.Foundations.Analytic.integerPowerLocalizationMul
#print axioms LambertDigits.Foundations.Analytic.repeatedWeightLocalized
#print axioms LambertDigits.Foundations.Analytic.repeatedProductLocalized
#print axioms LambertDigits.Foundations.Analytic.recordValueLocalized
#print axioms LambertDigits.Foundations.Analytic.factorizationExcessSplit
#print axioms LambertDigits.Foundations.Analytic.recordExcessAtCofactor
#print axioms LambertDigits.Foundations.Analytic.squarefreeExcessZero
