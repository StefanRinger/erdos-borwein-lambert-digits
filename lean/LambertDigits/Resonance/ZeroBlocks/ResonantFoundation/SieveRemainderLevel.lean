import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveWeightTransfer

/-! # The actual CRT remainder from bounded sieve weights of finite level -/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry

variable (G : PrimePatternGeometry)

theorem sieveDensity_nonneg (S : Finset ℕ) : 0 ≤ G.sieveDensity S := by
  unfold sieveDensity
  exact prod_nonneg fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sieveDensity_eq_div (S : Finset ℕ) :
    G.sieveDensity S = ((∏ p ∈ S, G.localMultiplicity p : ℕ) : ℝ) / (∏ p ∈ S, p : ℕ) := by
  unfold sieveDensity
  rw [prod_div_distrib]
  simp only [Nat.cast_prod]

theorem sieveRemainderSum_le_level (w : Finset ℕ → ℝ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hbound : ∀ S ⊆ G.primes, |w S| ≤ 1)
    (hsupport : ∀ S ⊆ G.primes, Z < (∏ p ∈ S, p : ℕ) → w S = 0) :
    G.sieveRemainderSum w ≤ Z * ∏ p ∈ G.primes, (1 + (G.localMultiplicity p : ℝ) / p) := by
  have ht (S : Finset ℕ) (hS : S ⊆ G.primes) :
      |w S| * (∏ p ∈ S, G.localMultiplicity p : ℕ) ≤ Z * G.sieveDensity S := by
    by_cases hz : Z < (∏ p ∈ S, p : ℕ)
    · rw [hsupport S hS hz, abs_zero, zero_mul]
      exact mul_nonneg hZ (G.sieveDensity_nonneg S)
    · have hprod : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by
        exact_mod_cast (prod_pos fun p hp => (G.prime p (hS hp)).pos)
      have hZprod : (∏ p ∈ S, p : ℕ) ≤ Z := le_of_not_gt hz
      have hdiv : (1 : ℝ) ≤ Z / (∏ p ∈ S, p : ℕ) := (le_div_iff₀ hprod).mpr (by simpa using hZprod)
      calc
        _ ≤ ((∏ p ∈ S, G.localMultiplicity p : ℕ) : ℝ) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound S hS) (Nat.cast_nonneg _)
        _ ≤ (Z / (∏ p ∈ S, p : ℕ)) * (∏ p ∈ S, G.localMultiplicity p : ℕ) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
        _ = _ := by rw [G.sieveDensity_eq_div]; ring
  calc
    _ ≤ ∑ S ∈ G.primes.powerset, Z * G.sieveDensity S :=
      sum_le_sum fun S hS => ht S (mem_powerset.mp hS)
    _ = _ := by
      rw [← mul_sum]
      congr 1
      exact (prod_one_add (f := fun p => (G.localMultiplicity p : ℝ) / p) G.primes).symm

theorem sieveRemainderSum_le_exp (w : Finset ℕ → ℝ) {Z r : ℝ} (hZ : 0 ≤ Z)
    (hbound : ∀ S ⊆ G.primes, |w S| ≤ 1)
    (hsupport : ∀ S ⊆ G.primes, Z < (∏ p ∈ S, p : ℕ) → w S = 0)
    (hr : ∀ p ∈ G.primes, (G.localMultiplicity p : ℝ) ≤ r) :
    G.sieveRemainderSum w ≤ Z * Real.exp (r * ∑ p ∈ G.primes, (p : ℝ)⁻¹) := by
  have hp : (∏ p ∈ G.primes, (1 + (G.localMultiplicity p : ℝ) / p)) ≤
      ∏ p ∈ G.primes, Real.exp ((G.localMultiplicity p : ℝ) / p) := by
    apply prod_le_prod₀
    · intro p _hp
      positivity
    · intro p _hp
      linarith [Real.add_one_le_exp ((G.localMultiplicity p : ℝ) / p)]
  rw [← Real.exp_sum] at hp
  have hs : (∑ p ∈ G.primes, (G.localMultiplicity p : ℝ) / p) ≤
      r * ∑ p ∈ G.primes, (p : ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    simpa only [div_eq_mul_inv] using
      div_le_div_of_nonneg_right (hr p hp) (Nat.cast_nonneg p)
  exact (G.sieveRemainderSum_le_level w hZ hbound hsupport).trans
    (mul_le_mul_of_nonneg_left (hp.trans (Real.exp_le_exp.mpr hs)) hZ)

end LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry
