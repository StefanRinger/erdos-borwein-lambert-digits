import LambertDigits.Pisot.Twist.PeriodicFactors

/-! # Literal prime sets, their additive counts, and the divergence criterion -/

noncomputable section
open Filter LambertDigits.Pisot.Geometry LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Pisot.Twist

theorem oddPrimes_are_prime {A : Set ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ∀ p ∈ oddPrimes A, p.Prime := fun p hp => hA p hp.1

theorem oddPrimes_are_odd {A : Set ℕ} (hA : ∀ p ∈ A, p.Prime)
    {p : ℕ} (hp : p ∈ oddPrimes A) : Odd p :=
  (hA p hp.1).odd_of_ne_two (by simpa using hp.2)

theorem primeReciprocalDivergence_oddPrimes (A : Set ℕ) :
    PrimeReciprocalDivergence (oddPrimes A) ↔ PrimeReciprocalDivergence A := by
  unfold PrimeReciprocalDivergence
  apply not_congr
  apply summable_congr_atTop
  filter_upwards [eventually_ge_atTop 3] with p hp
  have hp2 : p ≠ 2 := by omega
  simp [oddPrimes, Set.mem_diff, Set.mem_singleton_iff, hp2]

theorem primeOddCount_additive (A : Set ℕ) : IsArithmeticAdditive (primeOddCount A) :=
  stronglyAdditiveCompanion_isArithmeticAdditive _

theorem primeFourFunction_additive (A : Set ℕ) :
    IsArithmeticAdditive (primeFourFunction A) :=
  stronglyAdditiveCompanion_isArithmeticAdditive _

theorem primeOddCount_prime (A : Set ℕ) {p : ℕ} (hp : p.Prime) :
    primeOddCount A p = if p ∈ oddPrimes A then 1 else 0 :=
  stronglyAdditiveCompanion_prime _ hp

theorem primeFourFunction_prime (A : Set ℕ) {p : ℕ} (hp : p.Prime) :
    primeFourFunction A p =
      if p ∈ oddPrimes A then LambertDigits.NumberFields.Quadratic.chi4AF p else 0 :=
  stronglyAdditiveCompanion_prime _ hp

theorem primeOddCount_primePowerBound (A : Set ℕ) :
    PrimePowerBound (primeOddCount A) 1 := by
  intro p j hp hj
  rw [primeOddCount, stronglyAdditiveCompanion_prime_pow _ hp hj]
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs <;> simp only [Int.cast_one, Int.cast_zero, abs_one, abs_zero, one_mul]
  · exact hjR
  · positivity

theorem primeFourFunction_primePowerBound (A : Set ℕ) :
    PrimePowerBound (primeFourFunction A) 1 := by
  intro p j hp hj
  rw [primeFourFunction, stronglyAdditiveCompanion_prime_pow _ hp hj]
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs
  · have hc : |(LambertDigits.NumberFields.Quadratic.chi4AF p : ℝ)| ≤ 1 := by
      simpa only [chiFour_nat] using chiFour_abs_le_one (p : ℤ)
    exact hc.trans (by simpa using hjR)
  · simp

theorem activePrimeDivergence_iff_prime_set (f : ℕ → ℤ) (A : Set ℕ)
    (hA : ∀ p ∈ A, p.Prime)
    (hf : ∀ p : ℕ, p.Prime → (f p ≠ 0 ↔ p ∈ A)) :
    ActivePrimeDivergence f ↔ PrimeReciprocalDivergence A := by
  have he : activePrimeReciprocals f =
      (fun p : ℕ => if p ∈ A then (p : ℝ)⁻¹ else 0) := by
    funext p
    simp only [activePrimeReciprocals, Set.indicator_apply]
    by_cases hp : p.Prime
    · simp [activePrimeReciprocals, hp, hf p hp, one_div]
    · have hpa : p ∉ A := fun ha => hp (hA p ha)
      simp [activePrimeReciprocals, hp, hpa]
  rw [active_prime_divergence_iff_preparation, HasDivergentActivePrimes, he]
  rfl

theorem primeOddCount_active_iff (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ActivePrimeDivergence (primeOddCount A) ↔ PrimeReciprocalDivergence A := by
  rw [activePrimeDivergence_iff_prime_set (primeOddCount A) (oddPrimes A)
    (oddPrimes_are_prime hA) (by
      intro p hp
      rw [primeOddCount_prime A hp]
      split_ifs <;> simp_all)]
  exact primeReciprocalDivergence_oddPrimes A

theorem primeFourFunction_active_iff (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ActivePrimeDivergence (primeFourFunction A) ↔ PrimeReciprocalDivergence A := by
  rw [activePrimeDivergence_iff_prime_set (primeFourFunction A) (oddPrimes A)
    (oddPrimes_are_prime hA) (by
      intro p hp
      rw [primeFourFunction_prime A hp]
      by_cases ha : p ∈ oddPrimes A
      · have ho : Odd (p : ℤ) := by exact_mod_cast oddPrimes_are_odd hA ha
        have hn := chiFour_nonzero_of_odd ho
        simpa [chiFour_nat, ha] using hn
      · simp [ha])]
  exact primeReciprocalDivergence_oddPrimes A

theorem primeReciprocalDivergence_all :
    PrimeReciprocalDivergence {p : ℕ | p.Prime} := by
  change ¬ Summable ({p : ℕ | p.Prime}.indicator (fun p => (p : ℝ)⁻¹))
  simpa only [one_div] using not_summable_one_div_on_primes

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.primeOddCount_active_iff
#print axioms LambertDigits.Pisot.Twist.primeFourFunction_active_iff
#print axioms LambertDigits.Pisot.Twist.primeReciprocalDivergence_all
