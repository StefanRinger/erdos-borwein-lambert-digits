import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.GeometricBands
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimeBandVariance

/-! # Reciprocal masses of the geometric prime bands

The disjoint bands in Lemma satisfy the same absolute Mertens bound. This file
transports the finite prime-subset mass estimate to arbitrary injectively indexed
prime coordinates and handles the final primes at most four explicitly.
-/

open Finset

namespace LambertDigits.Averages

open Classical in
/-- An injectively indexed prime subset has reciprocal mass at most the complete
prime mass below its cutoff.
-/
theorem sum_indexed_prime_reciprocal_le_mass {ι : Type*} (I : Finset ι) (q : ι → ℕ)
    (hq : Function.Injective q) (hprime : ∀ i ∈ I, (q i).Prime)
    {x : ℝ} (hbound : ∀ i ∈ I, (q i : ℝ) ≤ x) :
    (∑ i ∈ I, (1 : ℝ) / q i) ≤ primeReciprocalMass x := by
  have heq : (∑ p ∈ I.image q, (1 : ℝ) / p) = ∑ i ∈ I, (1 : ℝ) / q i :=
    sum_image (fun _ _ _ _ h => hq h)
  rw [← heq, primeReciprocalMass_eq_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hbound i hi), hprime i hi⟩
  · intro p _ _
    positivity

open Classical in
/-- The Mertens band comparison for injectively indexed prime coordinates.
-/
theorem sum_indexed_prime_reciprocal_le_mass_sub {ι : Type*}
    (I : Finset ι) (q : ι → ℕ) (hq : Function.Injective q)
    (hprime : ∀ i ∈ I, (q i).Prime) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hlower : ∀ i ∈ I, a < q i) (hupper : ∀ i ∈ I, (q i : ℝ) ≤ b) :
    (∑ i ∈ I, (1 : ℝ) / q i) ≤ primeReciprocalMass b - primeReciprocalMass a := by
  have heq : (∑ p ∈ I.image q, (1 : ℝ) / p) = ∑ i ∈ I, (1 : ℝ) / q i :=
    sum_image (fun _ _ _ _ h => hq h)
  rw [← heq]
  apply sum_prime_reciprocal_le_mass_sub ha hab
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hprime i hi
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hlower i hi
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hupper i hi

/-- The terminal band contains only the primes two and three.
-/
theorem primeReciprocalMass_four : primeReciprocalMass 4 = 5 / 6 := by
  have h₁ : ¬Nat.Prime 1 := by decide
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  have h₄ : ¬Nat.Prime 4 := by decide
  norm_num [primeReciprocalMass_eq_sum, Nat.primesLE_eq_filter_range, Finset.sum_filter,
    Finset.sum_range_succ, h₁, h₂, h₃, h₄]

open Classical in
/-- Every concrete geometric band has the absolute reciprocal mass `B₀` from
Mertens' theorem, uniformly in its index and in any removed primes.
-/
theorem sum_reciprocal_geometricBand_le {κ : Type*} [Fintype κ]
    (q : κ → ℕ) (hq : Function.Injective q) (hprime : ∀ p, (q p).Prime)
    {y B₀ : ℝ} (hB₀ : 2 ≤ B₀)
    (hband : ∀ t : ℝ, 2 ≤ t →
      primeReciprocalMass (t ^ 2) - primeReciprocalMass t ≤ B₀)
    (j : Fin (bandStop y + 1)) :
    (∑ p ∈ geometricBand q y (bandStop y) j, (1 : ℝ) / q p) ≤ B₀ := by
  by_cases hj : (j : ℕ) < bandStop y
  · have ht := two_le_bandHeight_succ hj
    have hsq := bandHeight_succ_sq y j
    have hmass := sum_indexed_prime_reciprocal_le_mass_sub
      (geometricBand q y (bandStop y) j) q hq (fun p _ => hprime p)
      (by linarith : 0 ≤ bandHeight y (j + 1))
      (by nlinarith : bandHeight y (j + 1) ≤ (bandHeight y (j + 1)) ^ 2)
      (fun p hp => ((mem_geometricBand q y (bandStop y) j p).mp hp).2 hj)
      (fun p hp => by
        rw [hsq]
        exact ((mem_geometricBand q y (bandStop y) j p).mp hp).1)
    exact hmass.trans (hband _ ht)
  · have hj' : (j : ℕ) = bandStop y := by omega
    have hmass := sum_indexed_prime_reciprocal_le_mass
      (geometricBand q y (bandStop y) j) q hq (fun p _ => hprime p)
      (fun p hp => (((mem_geometricBand q y (bandStop y) j p).mp hp).1).trans
        (by simpa only [hj'] using bandHeight_stop_le_four y))
    rw [primeReciprocalMass_four] at hmass
    linarith

end LambertDigits.Averages
