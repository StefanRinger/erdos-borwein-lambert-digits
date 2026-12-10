import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedDivisibility
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RemainderCounts
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Elementary
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FiniteProbability
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Weighted overflow bounds from literal prime divisibility

A large prime count supplies a genuine square-free divisor. Summing the
exact floor bounds over its prime subsets gives the factorial tail. No
independence model or sieve estimate enters this finite arithmetic lemma.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem primeProduct_dvd_iff {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (m : ℕ) :
    primeProduct P ∣ m ↔ ∀ p ∈ P, p ∣ m := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p : ℕ => p) hp).trans h
  · intro h
    by_cases hm : m = 0
    · simp [hm]
    · have hsub : P ⊆ m.primeFactors := by
        intro p hp
        exact (Nat.mem_primeFactors_of_ne_zero hm).mpr ⟨hP p hp, h p hp⟩
      exact (prod_dvd_prod_of_subset P m.primeFactors (fun p => p) hsub).trans
        (Nat.prod_primeFactors_dvd m)

theorem prime_count_ge_iff_exists_divisor {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (m r : ℕ) :
    r ≤ (P.filter (fun p => p ∣ m)).card ↔
      ∃ D ∈ P.powersetCard r, primeProduct D ∣ m := by
  constructor
  · intro h
    obtain ⟨D, hD, hc⟩ := exists_subset_card_eq h
    have hDP : D ⊆ P := hD.trans (filter_subset _ _)
    refine ⟨D, mem_powersetCard.mpr ⟨hDP, hc⟩, ?_⟩
    exact (primeProduct_dvd_iff (fun p hp => hP p (hDP hp)) m).mpr
      (fun p hp => (mem_filter.mp (hD hp)).2)
  · rintro ⟨D, hD, hdiv⟩
    rcases mem_powersetCard.mp hD with ⟨hDP, hc⟩
    have hsub : D ⊆ P.filter (fun p => p ∣ m) := by
      intro p hp
      exact mem_filter.mpr ⟨hDP hp,
        (primeProduct_dvd_iff (fun q hq => hP q (hDP hq)) m).mp hdiv p hp⟩
    rw [← hc]
    exact card_le_card hsub

theorem inv_primeProduct_eq_prod (D : Finset ℕ) :
    (1 : ℝ) / (primeProduct D : ℝ) = ∏ p ∈ D, (1 : ℝ) / p := by
  simp [primeProduct, Nat.cast_prod, one_div, prod_inv_distrib]

theorem weighted_prime_overflow_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hd : ∀ i ∈ I, 0 < d i) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcop : ∀ p ∈ P, ∀ i ∈ I, Nat.Coprime p (d i)) (X r : ℕ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => r ≤ (P.filter (fun p => p ∣ m)).card),
      (1 + divisorWeight I d c m)) ≤
      (X : ℝ) * (1 + divisorWeightMass I d c) *
        (∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ) := by
  have heq : (Ioc 0 X).filter (fun m => r ≤ (P.filter (fun p => p ∣ m)).card) =
      (Ioc 0 X).filter (fun m => ∃ D ∈ P.powersetCard r, primeProduct D ∣ m) := by
    apply filter_congr
    intro m hm
    exact prime_count_ge_iff_exists_divisor hP m r
  rw [heq]
  have hnonneg (m : ℕ) : 0 ≤ 1 + divisorWeight I d c m := by
    have h := divisorWeight_nonneg I d c hc m
    linarith
  have hu := weighted_union_bound (Ioc 0 X) (P.powersetCard r)
    (fun m => 1 + divisorWeight I d c m) (fun D m => primeProduct D ∣ m)
    (fun m hm => hnonneg m)
  have hmul : 0 ≤ (X : ℝ) * (1 + divisorWeightMass I d c) := by
    have h := divisorWeightMass_nonneg I d c hc
    positivity
  calc
    _ ≤ ∑ D ∈ P.powersetCard r,
        ∑ m ∈ (Ioc 0 X).filter (fun m => primeProduct D ∣ m),
          (1 + divisorWeight I d c m) := hu
    _ ≤ ∑ D ∈ P.powersetCard r,
        (X : ℝ) / primeProduct D * (1 + divisorWeightMass I d c) := by
      apply sum_le_sum
      intro D hD
      have hDP := (mem_powersetCard.mp hD).1
      apply weighted_multiples_le I d c hc (primeProduct_pos hP hDP) hd
      intro i hi
      exact Nat.coprime_prod_left_iff.mpr (fun p hp => hcop p (hDP hp) i hi)
    _ = (X : ℝ) * (1 + divisorWeightMass I d c) *
        elementarySum P (fun p => (1 : ℝ) / p) r := by
      unfold elementarySum
      rw [mul_sum]
      apply sum_congr rfl
      intro D hD
      rw [← inv_primeProduct_eq_prod]
      ring
    _ ≤ (X : ℝ) * (1 + divisorWeightMass I d c) *
        ((∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (elementarySum_le_pow_div_factorial P _ (fun p hp => by positivity) r) hmul
    _ = _ := by ring

theorem weighted_prime_overflow_fraction_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hd : ∀ i ∈ I, 0 < d i) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hcop : ∀ p ∈ P, ∀ i ∈ I, Nat.Coprime p (d i))
    {X : ℕ} (hX : 0 < X) (r : ℕ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => r ≤ (P.filter (fun p => p ∣ m)).card),
      (1 + divisorWeight I d c m)) / X ≤
      (1 + divisorWeightMass I d c) * (∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ) := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ ≤ ((X : ℝ) * (1 + divisorWeightMass I d c) *
        (∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ)) / X :=
      div_le_div_of_nonneg_right (weighted_prime_overflow_le I d c hc hd P hP hcop X r) hXr.le
    _ = _ := by field_simp

end LambertDigits.Digits.Foundation.Resonant
