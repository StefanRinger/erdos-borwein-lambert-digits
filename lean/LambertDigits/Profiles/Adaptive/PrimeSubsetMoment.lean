import LambertDigits.Profiles.Adaptive.OmegaExcessMoment

/-! # Exponential moment for an arbitrary omitted set of prime divisors -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Auxiliary definition for Paper: lem:window (Lemma F.31), the omitted-prime count.
-/
def restrictedPrimeCount (S : Set ℕ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => p ∈ S)).card

/-- Paper: lem:window (Lemma F.31), exact product for the omitted-prime count.
-/
theorem restrictedPrimeCountProduct (S : Set ℕ) (n : ℕ) :
    (3 / 2 : ℝ) ^ restrictedPrimeCount S n =
      ∏ p ∈ n.primeFactors, if p ∈ S then (3 / 2 : ℝ) else 1 := by
  rw [← prod_filter]
  simp only [restrictedPrimeCount, prod_const]

/-- Paper: lem:window (Lemma F.31), reuse of the active-profile majorant.
-/
theorem restrictedPrimeCountPowLeProfile (S : Set ℕ) (n : ℕ) (hn : 0 < n) :
    (3 / 2 : ℝ) ^ restrictedPrimeCount S n ≤
      LambertDigits.Normality.Divergence.primeProfile (LambertDigits.Normality.Divergence.activeWeight S) n := by
  rw [restrictedPrimeCountProduct,
    LambertDigits.Normality.Divergence.primeProfile_apply_ne_zero _ hn.ne']
  simp only [Finsupp.prod, Nat.support_factorization]
  apply prod_le_prod₀
  · intro p _
    split_ifs <;> norm_num
  · intro p hp
    have hv : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    unfold LambertDigits.Normality.Divergence.activeWeight
    rw [if_neg hv]
    by_cases hv1 : n.factorization p = 1
    · simp [hv1]
    · rw [if_neg hv1]
      by_cases hpS : p ∈ S
      · rw [if_pos hpS]
        simpa only [pow_one] using
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
            (by omega : 1 ≤ n.factorization p))
      · rw [if_neg hpS]
        exact one_le_pow₀ (by norm_num)

/-- Paper: lem:window (Lemma F.31), uniform exponential moment of the omitted primes.
The reciprocal prime mass appears with its exact coefficient 1/2.
-/
theorem restrictedPrimeCountExponentialMoment (S : Set ℕ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (3 / 2 : ℝ) ^ restrictedPrimeCount S n) ≤
      (N : ℝ) * Real.exp
        ((∑ p ∈ N.primesLE, if p ∈ S then 1 / (2 * (p : ℝ)) else 0) + 9) := by
  exact (sum_le_sum (fun n hn =>
    restrictedPrimeCountPowLeProfile S n (mem_Ioc.mp hn).1)).trans
      (LambertDigits.Normality.Divergence.activeProfileMeanBound S N)

/-- Paper: lem:window (Lemma F.31), the omitted-prime moment on a shifted block.
-/
theorem shiftedRestrictedPrimeCountMoment (S : Set ℕ) (N j : ℕ) (hj : j ≤ N) :
    (∑ n ∈ Ioc N (2 * N), (3 / 2 : ℝ) ^ restrictedPrimeCount S (n + j)) ≤
      3 * (N : ℝ) * Real.exp
        ((∑ p ∈ (3 * N).primesLE, if p ∈ S then 1 / (2 * (p : ℝ)) else 0) + 9) := by
  let T := Ioc N (2 * N)
  have hinj : ∀ a ∈ T, ∀ b ∈ T, a + j = b + j → a = b := by
    intro a _ b _ hab
    omega
  have hsub : T.image (fun n => n + j) ⊆ Ioc 0 (3 * N) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hm0, hmN⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  calc
    _ = ∑ n ∈ T.image (fun n => n + j),
        (3 / 2 : ℝ) ^ restrictedPrimeCount S n := (sum_image hinj).symm
    _ ≤ ∑ n ∈ Ioc 0 (3 * N), (3 / 2 : ℝ) ^ restrictedPrimeCount S n :=
      sum_le_sum_of_subset_of_nonneg hsub (by intro n _ _; positivity)
    _ ≤ (3 * N : ℕ) * Real.exp
        ((∑ p ∈ (3 * N).primesLE, if p ∈ S then 1 / (2 * (p : ℝ)) else 0) + 9) :=
      restrictedPrimeCountExponentialMoment S (3 * N)
    _ = _ := by push_cast; ring

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.restrictedPrimeCountProduct
#print axioms LambertDigits.Profiles.Adaptive.restrictedPrimeCountPowLeProfile
#print axioms LambertDigits.Profiles.Adaptive.restrictedPrimeCountExponentialMoment
#print axioms LambertDigits.Profiles.Adaptive.shiftedRestrictedPrimeCountMoment
