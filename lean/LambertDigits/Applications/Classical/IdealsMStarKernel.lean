import LambertDigits.Applications.Classical.IdealsMStarDefinitions
import LambertDigits.Applications.Classical.WeightedVectors
import LambertDigits.Resonance.ZeroBlocks.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Assembly of the actual ideal-divisor coefficients

This generic transfer core receives actual norm-fiber equivalences as
data. The concrete file `IdealsMStar` then supplies the proved ideal
equivalences. The only analytic input is the exact Mertens law for the
actual completely split primes.
-/

noncomputable section
open Finset
open scoped BigOperators NumberField Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

@[simp] theorem idealDivisorCoefficients_zero : idealDivisorCoefficients K 0 = 0 := by
  simp [idealDivisorCoefficients]

@[simp] theorem idealDivisorCoefficients_one : idealDivisorCoefficients K 1 = 1 := by
  simp [idealDivisorCoefficients]

theorem idealCompletelySplitPrimes_iff_weights {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ idealRamifiedPrimes K) :
    p ∈ idealCompletelySplitPrimes K ↔ ∀ i, idealPrimeWeights K p i = 1 := by
  constructor
  · intro hs i
    exact hs.2.2 (idealPrimeEnumeration K p i)
  · intro hs
    refine ⟨hp, hnot, ?_⟩
    intro P
    obtain ⟨i, rfl⟩ := (idealPrimeEnumeration K p).surjective P
    exact hs i

variable (hNorm : IdealPrimeNormEquivalences K)
include hNorm

theorem idealNormCount_prime_pow_of_normEquivalences {p : ℕ} (hp : p.Prime) (v : ℕ) :
    idealNormCount K (p ^ v) = weightedExactVectorCount (idealPrimeWeights K p) v :=
  Nat.card_congr (hNorm p hp v)

theorem idealDivisorCount_prime_pow_of_normEquivalences {p : ℕ} (hp : p.Prime) (v : ℕ) :
    idealDivisorCount K (p ^ v) = weightedVectorCount (idealPrimeWeights K p) v := by
  rw [idealDivisorCount_prime_pow K hp]
  calc
    (∑ j ∈ range (v + 1), idealNormCount K (p ^ j)) =
        ∑ j ∈ range (v + 1), weightedExactVectorCount (idealPrimeWeights K p) j := by
      apply Finset.sum_congr rfl
      intro j _
      exact idealNormCount_prime_pow_of_normEquivalences K hNorm hp j
    _ = _ := sum_weightedExactVectorCount (idealPrimeWeights K p)
      (idealPrimeWeights_pos K p) v

theorem idealDivisorCount_prime_pow_bounds_of_normEquivalences {p : ℕ}
    (hp : p.Prime) (v : ℕ) :
    1 ≤ idealDivisorCount K (p ^ v) ∧
      idealDivisorCount K (p ^ v) ≤ (v + Module.finrank ℚ K).choose (Module.finrank ℚ K) ∧
      idealDivisorCount K (p ^ v) ≤
        min ((Module.finrank ℚ K + 1) ^ v) (2 ^ (v + Module.finrank ℚ K)) := by
  rw [idealDivisorCount_prime_pow_of_normEquivalences K hNorm hp v]
  exact weightedVectorCount_bounds_of_sum_le (idealPrimeWeights K p)
    (idealPrimeWeights_pos K p) (idealPrimeWeights_sum_le K hp) v

theorem idealDivisorCount_prime_pow_le_of_normEquivalences {p : ℕ}
    (hp : p.Prime) (v : ℕ) :
    idealDivisorCount K (p ^ v) ≤ (Module.finrank ℚ K + 1) ^ v :=
  (idealDivisorCount_prime_pow_bounds_of_normEquivalences K hNorm hp v).2.2.trans
    (min_le_left _ _)

/-- A genuinely arithmetic polynomial bound, independent of Galois and Mertens hypotheses. -/
theorem idealDivisorCount_polynomial_le_of_normEquivalences {n : ℕ} (hn : 0 < n) :
    idealDivisorCount K n ≤ n ^ (Module.finrank ℚ K + 1) := by
  rw [idealDivisorCount_prod_primeFactors K (Nat.ne_of_gt hn)]
  have hfactor : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  calc
    (∏ p ∈ n.primeFactors, idealDivisorCount K (p ^ n.factorization p)) ≤
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p) ^ (Module.finrank ℚ K + 1) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      apply (idealDivisorCount_prime_pow_le_of_normEquivalences K hNorm hprime _).trans
      have hbase : Module.finrank ℚ K + 1 ≤ p ^ (Module.finrank ℚ K + 1) :=
        (Nat.le_of_lt (Nat.lt_two_pow_self (n := Module.finrank ℚ K + 1))).trans
          (Nat.pow_le_pow_left hprime.two_le _)
      calc
        (Module.finrank ℚ K + 1) ^ n.factorization p ≤
            (p ^ (Module.finrank ℚ K + 1)) ^ n.factorization p := Nat.pow_le_pow_left hbase _
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = _ := by rw [Finset.prod_pow, hfactor]

theorem idealNormCount_polynomial_le_of_normEquivalences {n : ℕ} (hn : 0 < n) :
    idealNormCount K n ≤ n ^ (Module.finrank ℚ K + 1) :=
  (idealDivisorCount_ge_norm K n).trans
    (idealDivisorCount_polynomial_le_of_normEquivalences K hNorm hn)

theorem idealDivisorCoefficients_polynomial_le_of_normEquivalences {n : ℕ} (hn : 0 < n) :
    |(idealDivisorCoefficients K n : ℝ)| ≤ (n : ℝ) ^ (Module.finrank ℚ K + 1) := by
  have hb : (idealDivisorCount K n : ℝ) ≤ (n : ℝ) ^ (Module.finrank ℚ K + 1) := by
    exact_mod_cast idealDivisorCount_polynomial_le_of_normEquivalences K hNorm hn
  simpa only [idealDivisorCoefficients, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (idealDivisorCount K n))] using hb

variable [IsGalois ℚ K]

theorem idealDivisorCount_prime_dichotomy_of_normEquivalences {p : ℕ}
    (hp : p.Prime) (hnot : p ∉ idealRamifiedPrimes K) :
    idealDivisorCount K p =
      if p ∈ idealCompletelySplitPrimes K then Module.finrank ℚ K + 1 else 1 := by
  obtain ⟨f, hf, hweights, hdeg⟩ := idealPrimeWeights_galois_unramified K hp hnot
  have hlocal := idealDivisorCount_prime_pow_of_normEquivalences K hNorm hp 1
  simp only [pow_one] at hlocal
  rw [show idealPrimeWeights K p = (fun _ => f) from funext hweights,
    weightedVectorCount_const_one_degree hf hdeg] at hlocal
  have hmem : p ∈ idealCompletelySplitPrimes K ↔ f = 1 := by
    rw [idealCompletelySplitPrimes_iff_weights K hp hnot]
    constructor
    · intro hs
      let i : Fin (idealPrimeNumber K p) := ⟨0, idealPrimeNumber_pos K hp⟩
      exact (hweights i).symm.trans (hs i)
    · intro hf1 i
      simpa only [hf1] using hweights i
  simpa only [hmem] using hlocal

/-- Full local M-star data for the actual divisor coefficients. -/
def idealMStarData_of_normEquivalences
    (hMertens : LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealCompletelySplitPrimes K)
      (1 / (Module.finrank ℚ K : ℝ))) :
    LambertDigits.Resonance.ZeroBlocks.MStarData (Module.finrank ℚ K + 1) where
  two_le_a := by have hd := Module.finrank_pos (R := ℚ) (M := K); omega
  S₀ := idealRamifiedPrimes K
  S₀_prime := fun _ hp => idealRamifiedPrimes_prime K hp
  P₀ := idealCompletelySplitPrimes K
  P₀_prime := fun _ hp => hp.1
  P₀_disjoint := fun _ hp => hp.2.1
  G := fun p v => idealDivisorCount K (p ^ v)
  H := fun p v => (idealDivisorCount K (p ^ v) : ℤ)
  G_zero := by intros; simp
  G_one_active := by
    intro p hp
    simpa only [pow_one, if_pos hp] using
      idealDivisorCount_prime_dichotomy_of_normEquivalences K hNorm hp.1 hp.2.1
  G_one_inactive := by
    intro p hp hnot hnotactive
    simpa only [pow_one, if_neg hnotactive] using
      idealDivisorCount_prime_dichotomy_of_normEquivalences K hNorm hp hnot
  H_zero := by intros; simp
  K := ((Module.finrank ℚ K + 1 : ℕ) : ℝ)
  two_le_K := by
    exact_mod_cast (show 2 ≤ Module.finrank ℚ K + 1 from by
      have hd := Module.finrank_pos (R := ℚ) (M := K)
      omega)
  C := fun _ => 1
  one_le_C := by intros; rfl
  G_growth := by
    intro p hp _ v
    exact_mod_cast idealDivisorCount_prime_pow_le_of_normEquivalences K hNorm hp v
  H_growth := by
    intro p hp v
    have hb : (idealDivisorCount K (p ^ v) : ℝ) ≤
        ((Module.finrank ℚ K + 1 : ℕ) : ℝ) ^ v := by
      exact_mod_cast idealDivisorCount_prime_pow_le_of_normEquivalences K hNorm
        (idealRamifiedPrimes_prime K hp) v
    simpa only [Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (idealDivisorCount K (p ^ v))), one_mul] using hb
  κ₀ := 1 / (Module.finrank ℚ K : ℝ)
  κ₀_pos := one_div_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  active_mertens := hMertens

theorem idealMStarData_coeff_of_normEquivalences
    (hMertens : LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealCompletelySplitPrimes K)
      (1 / (Module.finrank ℚ K : ℝ))) {n : ℕ} (hn : 0 < n) :
    (idealMStarData_of_normEquivalences K hNorm hMertens).coeff n =
      idealDivisorCoefficients K n := by
  let F : ℕ → ℤ := fun p => (idealDivisorCount K (p ^ n.factorization p) : ℤ)
  have hsmall : (∏ p ∈ idealRamifiedPrimes K ∩ n.factorization.support, F p) =
      ∏ p ∈ idealRamifiedPrimes K, F p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have hnotsupport : p ∉ n.factorization.support := by
      intro hs
      exact hnot (Finset.mem_inter.mpr ⟨hp, hs⟩)
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnotsupport
    simp [F, hz]
  have hproduct : (idealMStarData_of_normEquivalences K hNorm hMertens).coeff n =
      ∏ p ∈ n.factorization.support, F p := by
    change (∏ p ∈ idealRamifiedPrimes K, F p) *
      (∏ p ∈ n.factorization.support \ idealRamifiedPrimes K, F p) = _
    rw [← hsmall, Finset.inter_comm]
    exact Finset.prod_inter_mul_prod_sdiff _ _ _
  rw [hproduct]
  change (∏ p ∈ n.factorization.support, (idealDivisorCount K (p ^ n.factorization p) : ℤ)) =
    (idealDivisorCount K n : ℤ)
  rw [← Nat.cast_prod]
  congr 1
  simpa only [Nat.support_factorization] using
    (idealDivisorCount_prod_primeFactors K (Nat.ne_of_gt hn)).symm

/-- Generic assembly; the concrete wrapper supplies actual proved norm-fiber equivalences. -/
theorem idealDivisorCoefficients_isMStar_of_normEquivalences
    (hMertens : LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealCompletelySplitPrimes K)
      (1 / (Module.finrank ℚ K : ℝ))) :
    LambertDigits.Resonance.ZeroBlocks.IsMStar (Module.finrank ℚ K + 1) (idealDivisorCoefficients K) := by
  refine ⟨idealMStarData_of_normEquivalences K hNorm hMertens, ?_⟩
  intro n hn
  exact (idealMStarData_coeff_of_normEquivalences K hNorm hMertens hn).symm

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.idealDivisorCount_prime_pow_bounds_of_normEquivalences
#print axioms LambertDigits.Applications.Classical.idealDivisorCount_polynomial_le_of_normEquivalences
#print axioms LambertDigits.Applications.Classical.idealDivisorCount_prime_dichotomy_of_normEquivalences
#print axioms LambertDigits.Applications.Classical.idealDivisorCoefficients_isMStar_of_normEquivalences
