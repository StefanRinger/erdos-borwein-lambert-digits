import LambertDigits.Normality.Divergence.ActiveProfileMean

/-! # The exponential moment of the excess Ω − ω

We only compare the
prime-power factors with that profile; the convolution bound is reused.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Auxiliary definition for Paper: lem:window (Lemma F.31).
-/
def omegaExcess (n : ℕ) : ℕ :=
  ArithmeticFunction.cardFactors n - ArithmeticFunction.cardDistinctFactors n

/-- Auxiliary lemma for Paper: lem:window (Lemma F.31).
-/
theorem distinctFactorsLeFactors (n : ℕ) :
    ArithmeticFunction.cardDistinctFactors n ≤ ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
  exact (List.dedup_sublist _).length_le

/-- Auxiliary lemma for Paper: lem:window (Lemma F.31).
-/
theorem omegaExcessEqualsFactorizationSum (n : ℕ) :
    omegaExcess n = ∑ p ∈ n.primeFactors, (n.factorization p - 1) := by
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    have hmem : p ∈ n.factorization.support := by
      simpa only [Nat.support_factorization] using hp
    have hne := Finsupp.mem_support_iff.mp hmem
    omega
  have hcard : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors,
      List.card_toFinset]
  simp only [omegaExcess, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, hcard]
  simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
    (Finset.sum_tsub_distrib n.primeFactors hpos).symm

/-- Auxiliary lemma for Paper: lem:window (Lemma F.31): the excess profile.
-/
theorem omegaExcessProfile (n : ℕ) (hn : 0 < n) :
    LambertDigits.Normality.Divergence.primeProfile (fun _ v => (3 / 2 : ℝ) ^ (v - 1)) n =
      (3 / 2 : ℝ) ^ omegaExcess n := by
  rw [LambertDigits.Normality.Divergence.primeProfile_apply_ne_zero _ hn.ne',
    omegaExcessEqualsFactorizationSum]
  simp only [Finsupp.prod, Nat.support_factorization]
  exact prod_pow_eq_pow_sum _ _ _

/-- Auxiliary lemma for Paper: lem:window (Lemma F.31).
-/
theorem omegaExcessPowLeInactiveProfile (n : ℕ) (hn : 0 < n) :
    (3 / 2 : ℝ) ^ omegaExcess n ≤
      LambertDigits.Normality.Divergence.primeProfile (LambertDigits.Normality.Divergence.activeWeight ∅) n := by
  rw [← omegaExcessProfile n hn,
    LambertDigits.Normality.Divergence.primeProfile_apply_ne_zero _ hn.ne',
    LambertDigits.Normality.Divergence.primeProfile_apply_ne_zero _ hn.ne']
  apply prod_le_prod₀
  · intro p _
    positivity
  · intro p _
    unfold LambertDigits.Normality.Divergence.activeWeight
    simp only [Set.mem_empty_iff_false, if_false]
    split_ifs with hv0 hv1
    · simp [hv0]
    · simp [hv1]
    · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

/-- Paper: lem:window (Lemma F.31), a uniform exponential moment for Ω − ω.
The base 3/2 is slightly stronger than the square-root-of-two base used there.
-/
theorem omegaExcessExponentialMoment (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (3 / 2 : ℝ) ^ omegaExcess n) ≤
      (N : ℝ) * Real.exp 9 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,
        LambertDigits.Normality.Divergence.primeProfile (LambertDigits.Normality.Divergence.activeWeight ∅) n :=
      sum_le_sum (fun n hn => omegaExcessPowLeInactiveProfile n (mem_Ioc.mp hn).1)
    _ ≤ _ := by
      simpa using LambertDigits.Normality.Divergence.activeProfileMeanBound ∅ N

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.distinctFactorsLeFactors
#print axioms LambertDigits.Profiles.Adaptive.omegaExcessEqualsFactorizationSum
#print axioms LambertDigits.Profiles.Adaptive.omegaExcessProfile
#print axioms LambertDigits.Profiles.Adaptive.omegaExcessPowLeInactiveProfile
#print axioms LambertDigits.Profiles.Adaptive.omegaExcessExponentialMoment
