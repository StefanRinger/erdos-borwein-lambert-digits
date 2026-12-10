import LambertDigits.Pisot.Twist.PeriodicApproximation

/-! # Periodic multiples of thin divisor sums

The finite divisor approximants and their exact positive-prefix bound are
the existing LambertDigits.Pisot.Geometry theorems. Multiplication by a bounded periodic weight
only multiplies the error bound by a fixed constant.
-/

noncomputable section

open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Averages
open scoped Topology BigOperators

namespace LambertDigits.Pisot.Twist

theorem summable_betaSeries_mul_periodic {β : ℝ}
    (χ : ℤ → ℤ) (k : ℕ) (hk : 0 < k)
    (hχ : Function.Periodic χ (k : ℤ)) (u : ℕ → ℤ)
    (hu : Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1))) :
    Summable (fun n : ℕ => ((χ (n + 1 : ℕ) * u (n + 1) : ℤ) : ℝ) /
      β ^ (n + 1)) := by
  obtain ⟨K, _, hbound⟩ := periodic_integer_bounded χ k hk hχ
  exact summable_betaSeries_mul_bounded χ u hbound hu

theorem hasSum_betaSeries_periodic {β : ℝ} (hβ : 1 < β)
    (π : ℤ → ℤ) (k : ℕ) (hk : 0 < k)
    (hπ : Function.Periodic π (k : ℤ)) :
    HasSum (fun n : ℕ => (π (n + 1 : ℕ) : ℝ) / β ^ (n + 1))
      (betaSeries β (fun n : ℕ => π n)) := by
  obtain ⟨K, hK, hbound⟩ := periodic_integer_bounded π k hk hπ
  exact hasSum_betaSeries_bounded (β := β) hβ (fun n : ℕ => π (n : ℤ)) hK
    (fun n : ℕ => hbound (n : ℤ))

/-- Block A: a periodic multiplier times a thin divisor sum has a
Cesàro approximation by periodic torus sequences, in every Pisot base. -/
theorem meanPeriodicApproximation_periodic_mul_fullDivisorSum
    {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ) (k : ℕ) (hk : 0 < k)
    (hχ : Function.Periodic χ (k : ℤ)) (c : ℕ → ℤ)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (betaSeries β (fun n => χ (n : ℤ) * fullDivisorSum c n)) (pisotDegree β)) := by
  obtain ⟨K, hK, hχbound⟩ := periodic_integer_bounded χ k hk hχ
  have hu := summable_betaSeries_mul_bounded (β := β) χ (fullDivisorSum c) hχbound
    (hasSum_betaSeries_fullDivisorSum hβ.1 hc).summable
  apply meanPeriodicApproximation_of_periodic_prefix_approximation hβ
    (fun n : ℕ => χ (n : ℤ) * fullDivisorSum c n) hu
  intro δ hδ
  have hK1 : 0 < K + 1 := by linarith
  have hsmall : ∀ᶠ Q : ℕ in atTop,
      reciprocalCoeffMass (divisorCoeffTail c Q) < δ / (K + 1) :=
    (tendsto_reciprocalCoeffMass_tail hc).eventually_lt_const (div_pos hδ hK1)
  obtain ⟨Q, hQ, hsmallQ⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  let p : ℤ → ℤ := fun z => χ z * periodicDivisorCutoff c Q z
  have hχperiod : Function.Periodic χ ((k * Q.factorial : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, mul_comm] using hχ.nat_mul Q.factorial
  have hcutperiod : Function.Periodic (periodicDivisorCutoff c Q)
      ((k * Q.factorial : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul] using (periodicDivisorCutoff_periodic c Q).nat_mul k
  have hp : Function.Periodic p ((k * Q.factorial : ℕ) : ℤ) := by
    intro n
    simp only [p, hχperiod n, hcutperiod n]
  refine ⟨k * Q.factorial, Nat.mul_pos hk (Nat.factorial_pos Q), p, hp, ?_⟩
  intro X
  let d := reciprocalCoeffMass (divisorCoeffTail c Q)
  have hd : 0 ≤ d := reciprocalCoeffMass_nonneg _
  have hKd : K * d ≤ δ := by
    apply le_of_lt
    calc
      K * d ≤ (K + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd
      _ = d * (K + 1) := mul_comm _ _
      _ < δ := (lt_div_iff₀ hK1).mp hsmallQ
  calc
    _ ≤ ∑ n ∈ Icc 1 X,
        K * |((fullDivisorSum c n - periodicDivisorCutoff c Q (n : ℤ) : ℤ) : ℝ)| := by
      apply sum_le_sum
      intro n _
      change |((χ (n : ℤ) * fullDivisorSum c n -
        χ (n : ℤ) * periodicDivisorCutoff c Q (n : ℤ) : ℤ) : ℝ)| ≤ _
      rw [← mul_sub, Int.cast_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hχbound n) (abs_nonneg _)
    _ = K * ∑ n ∈ Icc 1 X,
        |((fullDivisorSum c n - periodicDivisorCutoff c Q (n : ℤ) : ℤ) : ℝ)| := by
      rw [mul_sum]
    _ ≤ K * ((X : ℝ) * d) :=
      mul_le_mul_of_nonneg_left
        (sum_abs_fullDivisorSum_sub_periodicDivisorCutoff_le hc hQ X) hK
    _ = (K * d) * X := by ring
    _ ≤ δ * X := mul_le_mul_of_nonneg_right hKd (Nat.cast_nonneg X)

/-- Coefficientwise sums preserve the mean-periodicity of the corresponding
convergent Pisot series. -/
theorem meanPeriodicApproximation_betaSeries_add {β : ℝ} (u v : ℕ → ℤ)
    (hu : Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)))
    (hv : Summable (fun n : ℕ => (v (n + 1) : ℝ) / β ^ (n + 1)))
    (hpu : MeanPeriodicApproximation
      (torusPowerOrbit β (betaSeries β u) (pisotDegree β)))
    (hpv : MeanPeriodicApproximation
      (torusPowerOrbit β (betaSeries β v) (pisotDegree β))) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (betaSeries β (fun n => u n + v n)) (pisotDegree β)) := by
  rw [betaSeries_add hu hv, torusPowerOrbit_add]
  exact hpu.add hpv

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_periodic_mul_fullDivisorSum
#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_betaSeries_add
