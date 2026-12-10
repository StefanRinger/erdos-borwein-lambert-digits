

import LambertDigits.Applications.Natural.MainPisot
import Mathlib.Data.Set.SymmDiff

noncomputable section

open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Averages
open scoped Classical BigOperators Topology symmDiff

namespace LambertDigits.Applications.Extensions

/-- Paper: cor:thin (Corollary 7.4), the two-sided transfer for the actual
consecutive-power orbit, without an additivity assumption on the perturbation.
Pure source: LambertDigits.Pisot.Transfer.haarGeneric_betaSeries_thin_iff.
-/
theorem thinPisotHaarTransfer {β : ℝ} (hβ : IsPisot β)
    (f c : ℕ → ℤ)
    (hf : Summable (fun n : ℕ => (f (n + 1) : ℝ) / β ^ (n + 1)))
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    HaarGeneric (torusPowerOrbit β
      (betaSeries β (fun n => f n + fullDivisorSum c n)) (pisotDegree β)) ↔
      HaarGeneric (torusPowerOrbit β (betaSeries β f) (pisotDegree β)) := by
  rw [betaSeries_add hf (hasSum_betaSeries_fullDivisorSum hβ.1 hc).summable]
  exact haarGeneric_torusPowerOrbit_add_iff hβ
    (meanPeriodicApproximation_fullDivisorSum hβ hc)

/-- Paper: cor:thin (Corollary 7.4), transport of full greedy-Parry normality
along the same thin perturbation, using the closed all-Pisot equivalence. -/
theorem thinPisotNormalTransfer {β : ℝ} (hβ : IsPisot β)
    (f c : ℕ → ℤ)
    (hf : Summable (fun n : ℕ => (f (n + 1) : ℝ) / β ^ (n + 1)))
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    IsBetaNormal β (betaSeries β (fun n => f n + fullDivisorSum c n)) ↔
      IsBetaNormal β (betaSeries β f) :=
  (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).trans
    ((thinPisotHaarTransfer hβ f c hf hc).trans
      (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).symm)

/-- Paper: cor:thin (Corollary 7.4), the full Haar criterion for the actual
perturbed real number, with the direct entropy theorem already discharged. -/
theorem thinPisotHaarCriterion
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    HaarGeneric (torusPowerOrbit β
      (betaSeries β (fun n => f n + fullDivisorSum c n)) (pisotDegree β)) ↔
        ActivePrimeDivergence f :=
  (thinPisotHaarTransfer hβ f c
    (hasSum_betaSeries_of_additive_growth hβ.1 hf hgrowth).summable hc).trans
      (LambertDigits.Entropy.theorem_9_5_torus β hβ f hf hgrowth)

/-- Paper: cor:thin (Corollary 7.4), the exact normality criterion. The last
step uses the closed additive-Pisot endpoint.
-/
theorem thinPisotNormalCriterion
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    IsBetaNormal β (betaSeries β (fun n => f n + fullDivisorSum c n)) ↔
      ActivePrimeDivergence f :=
  (thinPisotNormalTransfer hβ f c
    (hasSum_betaSeries_of_additive_growth hβ.1 hf hgrowth).summable hc).trans
      (LambertDigits.Applications.Natural.additivePisotCriterion β hβ f hf hgrowth)

/-- Paper: cor:thin (Corollary 7.4), exclusion of the same perturbed real
number from Q(beta) under the stated active-prime divergence condition. -/
theorem thinPisotNotMemField
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (hdiv : ActivePrimeDivergence f) :
    betaSeries β (fun n => f n + fullDivisorSum c n) ∉
      IntermediateField.adjoin ℚ ({β} : Set ℝ) :=
  not_mem_adjoin_of_powerOrbit_haar hβ
    ((thinPisotHaarCriterion β hβ f hf hgrowth c hc).mpr hdiv)

/-- Paper: cor:thin (Corollary 7.4), the first assertion with its literal
positive-index series and the reciprocal-prime divergence displayed. -/
theorem thinPisot
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    (IsBetaNormal β
      (∑' n : ℕ+, ((f (n : ℕ) + fullDivisorSum c (n : ℕ) : ℤ) : ℝ) /
        β ^ (n : ℕ)) ↔
      ¬ Summable (fun p : Nat.Primes =>
        if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)) ∧
    ((¬ Summable (fun p : Nat.Primes =>
        if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)) →
      (∑' n : ℕ+, ((f (n : ℕ) + fullDivisorSum c (n : ℕ) : ℤ) : ℝ) /
        β ^ (n : ℕ)) ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :=
  ⟨thinPisotNormalCriterion β hβ f hf hgrowth c hc,
    thinPisotNotMemField β hβ f hf hgrowth c hc⟩

/-- Integer coefficients of a set, retaining its possible element one. -/
def integerSetIndicator (A : Set ℕ) (n : ℕ) : ℤ := if n ∈ A then 1 else 0

/-- The actual number of distinct prime divisors belonging to P. -/
def primeSetDivisorCount (P : Set ℕ) : ℕ → ℤ :=
  stronglyAdditiveCompanion (integerSetIndicator P)

theorem integerSetIndicator_abs_le_one (A : Set ℕ) (n : ℕ) :
    |(integerSetIndicator A n : ℝ)| ≤ 1 := by
  by_cases hn : n ∈ A <;> simp [integerSetIndicator, hn]

theorem primeSetDivisorCount_additive (P : Set ℕ) :
    IsArithmeticAdditive (primeSetDivisorCount P) :=
  stronglyAdditiveCompanion_isArithmeticAdditive _

theorem primeSetDivisorCount_primePowerBound (P : Set ℕ) :
    PrimePowerBound (primeSetDivisorCount P) 1 := by
  intro p j hp hj
  rw [primeSetDivisorCount, stronglyAdditiveCompanion_prime_pow _ hp hj]
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact (integerSetIndicator_abs_le_one P p).trans (by simpa using hjR)

theorem primeSetDivisorCount_prime (P : Set ℕ) {p : ℕ} (hp : p.Prime) :
    primeSetDivisorCount P p = integerSetIndicator P p :=
  stronglyAdditiveCompanion_prime _ hp

/-- Paper: cor:thin (Corollary 7.4), the active-prime series is exactly the
reciprocal sum over the actual comparison prime set. -/
theorem primeSetDivisorCount_active_iff (P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ActivePrimeDivergence (primeSetDivisorCount P) ↔
      ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0) := by
  have he : activePrimeReciprocals (primeSetDivisorCount P) =
      (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0) := by
    funext p
    by_cases hpP : p ∈ P
    · have hp := hP p hpP
      simp [activePrimeReciprocals, primeSetDivisorCount_prime P hp,
        integerSetIndicator, hpP, hp, one_div]
    · by_cases hp : p.Prime
      · simp [activePrimeReciprocals, primeSetDivisorCount_prime P hp,
          integerSetIndicator, hpP, hp]
      · simp [activePrimeReciprocals, hpP, hp]
  rw [active_prime_divergence_iff_preparation, HasDivergentActivePrimes, he]

/-- The absolute difference of the genuine integer indicators is exactly
the indicator of their symmetric difference. -/
theorem integerSetIndicator_sub_abs (A P : Set ℕ) (n : ℕ) :
    |((integerSetIndicator A n - integerSetIndicator P n : ℤ) : ℝ)| =
      if n ∈ A ∆ P then (1 : ℝ) else 0 := by
  by_cases hA : n ∈ A <;> by_cases hP : n ∈ P <;>
    simp [integerSetIndicator, Set.mem_symmDiff, hA, hP]

/-- Paper: cor:thin (Corollary 7.4), thinness of the symmetric difference
gives precisely the signed coefficient hypothesis consumed above. -/
theorem summable_integerSetIndicator_sub_of_thin_symmDiff (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    Summable (fun n : ℕ =>
      |((integerSetIndicator A n - integerSetIndicator P n : ℤ) : ℝ)| / n) := by
  apply hthin.congr
  intro n
  rw [integerSetIndicator_sub_abs]
  split_ifs <;> simp [one_div]

/-- Paper: cor:thin (Corollary 7.4), the actual prime-set counting function
is the full divisor sum of the prime-supported indicator. -/
theorem fullDivisorSum_primeSetIndicator (P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    fullDivisorSum (integerSetIndicator P) n = primeSetDivisorCount P n := by
  have hcoeff : primePartCoefficients (integerSetIndicator P) = integerSetIndicator P := by
    funext p
    by_cases hp : p.Prime
    · simp [primePartCoefficients, hp]
    · have hpP : p ∉ P := fun h => hp (hP p h)
      simp [primePartCoefficients, integerSetIndicator, hp, hpP]
  by_cases hn : n = 0
  · subst n
    simp [fullDivisorSum, primeSetDivisorCount, stronglyAdditiveCompanion]
  have h1 : 1 ∉ P := fun h => Nat.not_prime_one (hP 1 h)
  rw [fullDivisorSum_eq_c1_add_lambertDivisorSum _ hn]
  simp only [integerSetIndicator, if_neg h1, zero_add]
  rw [← hcoeff]
  exact lambertDivisorSum_primePartCoefficients _ n

/-- Paper: cor:thin (Corollary 7.4), the exact coefficient identity f + e,
with no additivity condition imposed on the left-hand side. -/
theorem fullDivisorSum_set_decomposition (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    fullDivisorSum (integerSetIndicator A) n =
      primeSetDivisorCount P n +
        fullDivisorSum (fun a => integerSetIndicator A a - integerSetIndicator P a) n := by
  rw [← fullDivisorSum_primeSetIndicator P hP n]
  simp only [fullDivisorSum, sum_sub_distrib]
  ring

/-- Paper: cor:thin (Corollary 7.4), the Haar criterion for the actual
coefficient series associated with A, before the exact Lambert rewrite. -/
theorem thinSetCoefficientHaarCriterion
    (β : ℝ) (hβ : IsPisot β) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    HaarGeneric (torusPowerOrbit β
      (betaSeries β (fullDivisorSum (integerSetIndicator A))) (pisotDegree β)) ↔
      ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0) := by
  have he : fullDivisorSum (integerSetIndicator A) =
      (fun n => primeSetDivisorCount P n +
        fullDivisorSum (fun a => integerSetIndicator A a - integerSetIndicator P a) n) :=
    funext (fullDivisorSum_set_decomposition A P hP)
  rw [he]
  exact (thinPisotHaarCriterion β hβ (primeSetDivisorCount P)
    (primeSetDivisorCount_additive P) ⟨1, primeSetDivisorCount_primePowerBound P⟩
    (fun a => integerSetIndicator A a - integerSetIndicator P a)
    (summable_integerSetIndicator_sub_of_thin_symmDiff A P hthin)).trans
      (primeSetDivisorCount_active_iff P hP)

/-- The positive-index Lambert number belonging to the actual set A. -/
def thinSetLambertSeries (β : ℝ) (A : Set ℕ) : ℝ :=
  ∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / (β ^ (a : ℕ) - 1) else 0

/-- Paper: cor:thin (Corollary 7.4), the exact positive-index Lambert
identity, retaining a possible summand with a = 1.
Pure source: LambertDigits.Pisot.Transfer.betaSeries_setIndicator_eq_lambert.
-/
theorem betaSeries_setIndicator_eq_thinSetLambert {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    betaSeries β (fullDivisorSum (integerSetIndicator A)) = thinSetLambertSeries β A := by
  rw [LambertDigits.Pisot.Transfer.betaSeries_fullDivisorSum_eq_lambert_of_bounded hβ
    (C := 1) (fun n _ => integerSetIndicator_abs_le_one A n)]
  unfold thinSetLambertSeries
  apply tsum_congr
  intro a
  by_cases ha : (a : ℕ) ∈ A <;> simp [integerSetIndicator, ha]

/-- Paper: cor:thin (Corollary 7.4), the full Haar criterion for the literal
Lambert number under the thin symmetric-difference hypothesis. -/
theorem thinSetPisotHaarCriterion
    (β : ℝ) (hβ : IsPisot β) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    HaarGeneric (torusPowerOrbit β (thinSetLambertSeries β A) (pisotDegree β)) ↔
      ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0) := by
  rw [← betaSeries_setIndicator_eq_thinSetLambert hβ.1 A]
  exact thinSetCoefficientHaarCriterion β hβ A P hP hthin

/-- Paper: cor:thin (Corollary 7.4), the precise set-Lambert assertion with
full greedy-Parry normality and no entropy or Bertrand--Mathis parameter. -/
theorem thinSetPisotNormalCriterion
    (β : ℝ) (hβ : IsPisot β) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    IsBetaNormal β (thinSetLambertSeries β A) ↔
      ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0) :=
  (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).trans
    (thinSetPisotHaarCriterion β hβ A P hP hthin)

/-- Paper: cor:thin (Corollary 7.4), the field exclusion for the same
Lambert number follows from the same trace obstruction. -/
theorem thinSetPisotNotMemField
    (β : ℝ) (hβ : IsPisot β) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0))
    (hdiv : ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) :
    thinSetLambertSeries β A ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ) :=
  not_mem_adjoin_of_powerOrbit_haar hβ
    ((thinSetPisotHaarCriterion β hβ A P hP hthin).mpr hdiv)

/-- Paper: cor:thin (Corollary 7.4), the literal positive-index set sum,
its normality criterion, and the consequent field exclusion. -/
theorem thinSetPisot
    (β : ℝ) (hβ : IsPisot β) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    (IsBetaNormal β
      (∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / (β ^ (a : ℕ) - 1) else 0) ↔
      ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) ∧
    ((¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) →
      (∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / (β ^ (a : ℕ) - 1) else 0) ∉
        IntermediateField.adjoin ℚ ({β} : Set ℝ)) :=
  ⟨thinSetPisotNormalCriterion β hβ A P hP hthin,
    thinSetPisotNotMemField β hβ A P hP hthin⟩

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.thinPisotHaarTransfer
#print axioms LambertDigits.Applications.Extensions.thinPisotNormalTransfer
#print axioms LambertDigits.Applications.Extensions.thinPisotHaarCriterion
#print axioms LambertDigits.Applications.Extensions.thinPisotNormalCriterion
#print axioms LambertDigits.Applications.Extensions.thinPisotNotMemField
#print axioms LambertDigits.Applications.Extensions.thinPisot
#print axioms LambertDigits.Applications.Extensions.integerSetIndicator_abs_le_one
#print axioms LambertDigits.Applications.Extensions.primeSetDivisorCount_additive
#print axioms LambertDigits.Applications.Extensions.primeSetDivisorCount_primePowerBound
#print axioms LambertDigits.Applications.Extensions.primeSetDivisorCount_prime
#print axioms LambertDigits.Applications.Extensions.primeSetDivisorCount_active_iff
#print axioms LambertDigits.Applications.Extensions.integerSetIndicator_sub_abs
#print axioms LambertDigits.Applications.Extensions.summable_integerSetIndicator_sub_of_thin_symmDiff
#print axioms LambertDigits.Applications.Extensions.fullDivisorSum_primeSetIndicator
#print axioms LambertDigits.Applications.Extensions.fullDivisorSum_set_decomposition
#print axioms LambertDigits.Applications.Extensions.thinSetCoefficientHaarCriterion
#print axioms LambertDigits.Applications.Extensions.betaSeries_setIndicator_eq_thinSetLambert
#print axioms LambertDigits.Applications.Extensions.thinSetPisotHaarCriterion
#print axioms LambertDigits.Applications.Extensions.thinSetPisotNormalCriterion
#print axioms LambertDigits.Applications.Extensions.thinSetPisotNotMemField
#print axioms LambertDigits.Applications.Extensions.thinSetPisot
