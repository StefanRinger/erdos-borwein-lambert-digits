import LambertDigits.Pisot.Twist.ThinTwist

/-! # Block A of Theorem

The endpoints retain the paper's additive hypotheses and use no condition
on the values of the periodic multiplier on reduced residue classes.
The original divisor representation removes prime powers; the new analytic
input is the proved periodic multiplier adapter in LambertDigits.Pisot.Twist.ThinTwist.
-/

noncomputable section

open LambertDigits.Pisot.Geometry LambertDigits.Averages
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

/-- The additive divisor representation remains an exact series identity
after multiplication by any integer function. Only positive indices occur. -/
theorem betaSeries_mul_fullDivisorSum_additive (β : ℝ) (χ : ℤ → ℤ)
    {f : ℕ → ℤ} (hf : IsArithmeticAdditive f) :
    betaSeries β (fun n => χ (n : ℤ) * f n) =
      betaSeries β (fun n => χ (n : ℤ) *
        fullDivisorSum (additiveDivisorCoefficients f) n) := by
  rw [betaSeries_eq_tsum_succ, betaSeries_eq_tsum_succ]
  apply tsum_congr
  intro n
  rw [fullDivisorSum_eq_c1_add_lambertDivisorSum _ (by omega : n + 1 ≠ 0),
    additiveDivisorCoefficients_eq_zero_of_lt_two f (by decide : 1 < 2),
    zero_add,
    lambertDivisorSum_additiveDivisorCoefficients hf (by omega : n + 1 ≠ 0)]

theorem summable_twist_coefficients {β : ℝ} (hβ : 1 < β)
    (f : ℕ → ℤ) (hf : IsArithmeticAdditive f)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ))
    (hπ : Function.Periodic π (k₀ : ℤ)) :
    Summable (fun n : ℕ =>
      ((χ (n + 1 : ℕ) * f (n + 1) + fullDivisorSum c (n + 1) +
        π (n + 1 : ℕ) : ℤ) : ℝ) / β ^ (n + 1)) := by
  have hχf := summable_betaSeries_mul_periodic χ k₀ hk hχ f
    (hasSum_betaSeries_of_additive_growth hβ hf hgrowth).summable
  have he := (hasSum_betaSeries_fullDivisorSum hβ hc).summable
  have hp := (hasSum_betaSeries_periodic hβ π k₀ hk hπ).summable
  simpa only [Int.cast_add, add_div] using (hχf.add he).add hp

/-- The periodically weighted higher-prime-power correction is mean-periodic. -/
theorem meanPeriodicApproximation_periodic_mul_primePowerRemainder
    {β : ℝ} (hβ : IsPisot β) {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : PrimePowerBound f C)
    (χ : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ)) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (betaSeries β (fun n => χ (n : ℤ) * primePowerRemainder f n))
      (pisotDegree β)) := by
  rw [betaSeries_mul_fullDivisorSum_additive β χ
    (primePowerRemainder_isArithmeticAdditive hf)]
  exact meanPeriodicApproximation_periodic_mul_fullDivisorSum hβ χ k₀ hk hχ
    (primePowerRemainderCoefficients f)
    (summable_primePowerRemainderCoefficients hC0 hC)

/-- All terms removed in block A preserve Haar genericity in both directions.
There is no assumption that χ is nonzero on any residue class. -/
theorem haarGeneric_twist_iff_stronglyAdditive
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ))
    (hπ : Function.Periodic π (k₀ : ℤ)) :
    (HaarGeneric (torusPowerOrbit β
      (betaSeries β (fun n => χ (n : ℤ) * f n + fullDivisorSum c n + π (n : ℤ)))
      (pisotDegree β)) ↔
    HaarGeneric (torusPowerOrbit β
      (betaSeries β (fun n => χ (n : ℤ) * stronglyAdditiveCompanion f n))
      (pisotDegree β))) := by
  obtain ⟨C, hC⟩ := hgrowth
  have hC0 : 0 ≤ C := by
    have htwo := hC 2 1 Nat.prime_two le_rfl
    simp only [pow_one, Nat.cast_one, mul_one] at htwo
    exact (abs_nonneg _).trans htwo
  have hχf := summable_betaSeries_mul_periodic χ k₀ hk hχ f
    (hasSum_betaSeries_of_primePowerBound hβ.1 hf hC).summable
  have hχF := summable_betaSeries_mul_periodic χ k₀ hk hχ
    (stronglyAdditiveCompanion f)
    (hasSum_betaSeries_of_primePowerBound hβ.1
      (stronglyAdditiveCompanion_isArithmeticAdditive f)
      (stronglyAdditiveCompanion_primePowerBound hC0 hC)).summable
  have hχR := summable_betaSeries_mul_periodic χ k₀ hk hχ
    (primePowerRemainder f)
    (hasSum_betaSeries_of_primePowerBound hβ.1
      (primePowerRemainder_isArithmeticAdditive hf)
      (primePowerRemainder_primePowerBound hC0 hC)).summable
  have he := (hasSum_betaSeries_fullDivisorSum hβ.1 hc).summable
  have hp := (hasSum_betaSeries_periodic hβ.1 π k₀ hk hπ).summable
  have hχfe : Summable (fun n : ℕ =>
      ((χ (n + 1 : ℕ) * f (n + 1) + fullDivisorSum c (n + 1) : ℤ) : ℝ) /
        β ^ (n + 1)) := by
    simpa only [Int.cast_add, add_div] using hχf.add he
  have hsplit : betaSeries β (fun n => χ (n : ℤ) * f n) =
      betaSeries β (fun n => χ (n : ℤ) * stronglyAdditiveCompanion f n) +
      betaSeries β (fun n => χ (n : ℤ) * primePowerRemainder f n) := by
    have hcoef : (fun n : ℕ => χ (n : ℤ) * stronglyAdditiveCompanion f n +
        χ (n : ℤ) * primePowerRemainder f n) = (fun n : ℕ => χ (n : ℤ) * f n) := by
      funext n
      dsimp only [primePowerRemainder]
      ring
    have hadd := betaSeries_add (β := β)
      (u := fun n : ℕ => χ (n : ℤ) * stronglyAdditiveCompanion f n)
      (e := fun n : ℕ => χ (n : ℤ) * primePowerRemainder f n) hχF hχR
    rwa [hcoef] at hadd
  have hsplitπ := betaSeries_add (β := β)
    (u := fun n : ℕ => χ (n : ℤ) * f n + fullDivisorSum c n)
    (e := fun n : ℕ => π (n : ℤ)) hχfe hp
  have hsplite := betaSeries_add (β := β)
    (u := fun n : ℕ => χ (n : ℤ) * f n) (e := fullDivisorSum c) hχf he
  rw [hsplitπ, hsplite, hsplit]
  exact (haarGeneric_torusPowerOrbit_add_iff hβ
      (meanPeriodicApproximation_periodic hβ π k₀ hk hπ)).trans
    ((haarGeneric_torusPowerOrbit_add_iff hβ
      (meanPeriodicApproximation_fullDivisorSum hβ hc)).trans
    (haarGeneric_torusPowerOrbit_add_iff hβ
      (meanPeriodicApproximation_periodic_mul_primePowerRemainder
        hβ hf hC0 hC χ k₀ hk hχ)))

/-- Failure of active-prime divergence makes the entire twisted orbit
mean-periodic, for every periodic multiplier including χ=0. -/
theorem meanPeriodicApproximation_twist_of_not_active
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ))
    (hπ : Function.Periodic π (k₀ : ℤ))
    (hdiv : ¬ ActivePrimeDivergence f) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (betaSeries β (fun n => χ (n : ℤ) * f n + fullDivisorSum c n + π (n : ℤ)))
      (pisotDegree β)) := by
  have hnot : ¬ HasDivergentActivePrimes f :=
    fun h => hdiv ((active_prime_divergence_iff_preparation f).mpr h)
  change ¬ ¬ Summable (activePrimeReciprocals f) at hnot
  have hsum := not_not.mp hnot
  obtain ⟨C, hC⟩ := hgrowth
  have hC0 : 0 ≤ C := by
    have htwo := hC 2 1 Nat.prime_two le_rfl
    simp only [pow_one, Nat.cast_one, mul_one] at htwo
    exact (abs_nonneg _).trans htwo
  have hcf := summable_additiveDivisorCoefficients hC0 hC hsum
  have hχf := summable_betaSeries_mul_periodic χ k₀ hk hχ f
    (hasSum_betaSeries_of_primePowerBound hβ.1 hf hC).summable
  have he := (hasSum_betaSeries_fullDivisorSum hβ.1 hc).summable
  have hp := (hasSum_betaSeries_periodic hβ.1 π k₀ hk hπ).summable
  have hχfe : Summable (fun n : ℕ =>
      ((χ (n + 1 : ℕ) * f (n + 1) + fullDivisorSum c (n + 1) : ℤ) : ℝ) /
        β ^ (n + 1)) := by
    simpa only [Int.cast_add, add_div] using hχf.add he
  have hχfMean : MeanPeriodicApproximation (torusPowerOrbit β
      (betaSeries β (fun n => χ (n : ℤ) * f n)) (pisotDegree β)) := by
    rw [betaSeries_mul_fullDivisorSum_additive β χ hf]
    exact meanPeriodicApproximation_periodic_mul_fullDivisorSum
      hβ χ k₀ hk hχ (additiveDivisorCoefficients f) hcf
  exact meanPeriodicApproximation_betaSeries_add _ _ hχfe hp
    (meanPeriodicApproximation_betaSeries_add _ _ hχf he hχfMean
      (meanPeriodicApproximation_fullDivisorSum hβ hc))
    (meanPeriodicApproximation_periodic hβ π k₀ hk hπ)

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.haarGeneric_twist_iff_stronglyAdditive
#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_twist_of_not_active
#print axioms LambertDigits.Pisot.Twist.summable_twist_coefficients
