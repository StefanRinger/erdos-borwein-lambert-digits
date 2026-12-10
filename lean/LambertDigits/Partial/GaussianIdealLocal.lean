import LambertDigits.Applications.Extensions.GaussianPrimeAlgebra
import LambertDigits.Applications.Classical.IdealsMStar
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-! # The literal local ideal-divisor counts of the Gaussian field

The ramified prime is handled by the actual prime-ideal theorem for the
fourth cyclotomic field. The odd cases use the already identified split
prime set and the genuine Galois degree formula.
-/

noncomputable section
open Finset LambertDigits.Applications.Classical LambertDigits.Applications.Extensions
open scoped Classical BigOperators NumberField
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), there is exactly one
actual prime ideal above the ramified rational prime two in Q(i).
-/
theorem gaussianPrimeNumberTwo : idealPrimeNumber GaussianNumberField 2 = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [idealPrimeNumber, ← Nat.card_eq_fintype_card]
  exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow 2 1 GaussianNumberField

/-- Paper: cor:galois-ternary (Corollary G.6), the actual residue
degree of every prime ideal above two is one.
-/
theorem gaussianPrimeWeightsTwo (i : Fin (idealPrimeNumber GaussianNumberField 2)) :
    idealPrimeWeights GaussianNumberField 2 i = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow 2 1 GaussianNumberField
    (idealPrimeEnumeration GaussianNumberField 2 i).1

/-- Paper: cor:galois-ternary (Corollary G.6), the ramified local
factor is the literal count g_{Q(i)}(2^v)=v+1.
-/
theorem gaussianIdealDivisorCountTwoPow (v : ℕ) :
    idealDivisorCount GaussianNumberField (2 ^ v) = v + 1 := by
  rw [idealDivisorCount_prime_pow_of_normEquivalences GaussianNumberField
    (actualIdealPrimeNormEquivalences GaussianNumberField) Nat.prime_two v]
  have hw : idealPrimeWeights GaussianNumberField 2 = fun _ => 1 :=
    funext gaussianPrimeWeightsTwo
  rw [hw, weightedVectorCount_const _ 1 v (by norm_num), gaussianPrimeNumberTwo]
  simp

/-- Paper: cor:galois-ternary (Corollary G.6), a split odd rational
prime has two actual prime ideals, both of residue degree one.
-/
theorem gaussianSplitPrimeWeights {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    idealPrimeNumber GaussianNumberField p = 2 ∧
      ∀ i, idealPrimeWeights GaussianNumberField p i = 1 := by
  have hsplit : p ∈ idealCompletelySplitPrimes GaussianNumberField := by
    rw [gaussianCompletelySplitPrimes]
    exact ⟨hp, hmod⟩
  have hweights := (idealCompletelySplitPrimes_iff_weights GaussianNumberField
    hp hsplit.2.1).mp hsplit
  refine ⟨?_, hweights⟩
  have hsum := idealPrimeWeights_sum_eq_of_unramified GaussianNumberField hp hsplit.2.1
  simpa only [hweights, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, mul_one, gaussianNumberField_finrank] using hsum

/-- Paper: cor:galois-ternary (Corollary G.6), an inert odd rational
prime has one actual prime ideal of residue degree two.
-/
theorem gaussianInertPrimeWeights {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    idealPrimeNumber GaussianNumberField p = 1 ∧
      ∀ i, idealPrimeWeights GaussianNumberField p i = 2 := by
  have hnot : p ∉ idealRamifiedPrimes GaussianNumberField := by
    rw [gaussianRamifiedPrimes, mem_singleton]
    omega
  obtain ⟨f, hf, heq, hdegree⟩ :=
    idealPrimeWeights_galois_unramified GaussianNumberField hp hnot
  rw [gaussianNumberField_finrank] at hdegree
  have hfne : f ≠ 1 := by
    intro hf1
    have hsplit : p ∈ idealCompletelySplitPrimes GaussianNumberField :=
      (idealCompletelySplitPrimes_iff_weights GaussianNumberField hp hnot).mpr
        (fun i => (heq i).trans hf1)
    rw [gaussianCompletelySplitPrimes] at hsplit
    have := hsplit.2
    omega
  have hf2 : 2 ≤ f := by omega
  have hpos := idealPrimeNumber_pos GaussianNumberField hp
  have hcount : idealPrimeNumber GaussianNumberField p = 1 := by
    nlinarith
  have hftwo : f = 2 := by simpa only [hcount, one_mul] using hdegree
  exact ⟨hcount, fun i => (heq i).trans hftwo⟩

/-- Paper: cor:galois-ternary (Corollary G.6), the split local
factor is the literal ideal-divisor count binomial(v+2,2).
-/
theorem gaussianIdealDivisorCountSplitPow {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 1) (v : ℕ) :
    idealDivisorCount GaussianNumberField (p ^ v) = (v + 2).choose 2 := by
  rw [idealDivisorCount_prime_pow_of_normEquivalences GaussianNumberField
    (actualIdealPrimeNormEquivalences GaussianNumberField) hp v]
  obtain ⟨hc, hw⟩ := gaussianSplitPrimeWeights hp hmod
  rw [funext hw, weightedVectorCount_const _ 1 v (by norm_num), hc]
  simp

/-- Paper: cor:galois-ternary (Corollary G.6), the inert local
factor is the literal ideal-divisor count floor(v/2)+1.
-/
theorem gaussianIdealDivisorCountInertPow {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (v : ℕ) :
    idealDivisorCount GaussianNumberField (p ^ v) = v / 2 + 1 := by
  rw [idealDivisorCount_prime_pow_of_normEquivalences GaussianNumberField
    (actualIdealPrimeNormEquivalences GaussianNumberField) hp v]
  obtain ⟨hc, hw⟩ := gaussianInertPrimeWeights hp hmod
  rw [funext hw, weightedVectorCount_const _ 2 v (by norm_num), hc]
  simp

end LambertDigits.Partial
