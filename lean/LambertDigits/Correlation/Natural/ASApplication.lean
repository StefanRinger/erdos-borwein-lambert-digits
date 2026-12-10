import LambertDigits.Correlation.Natural.Definitions
import LambertDigits.Foundations.Canonical.Collision.ImportApplication

/-! # Pointwise Correlation application to the binary collision functions

Constants are chosen before frequencies, characters, displacements and
the inner scale. The modulus in the Correlation call is one; the character modulus
of the small-prime model stays arbitrary. There is no exceptional scale set.
-/

noncomputable section
open Filter Real LambertDigits.Collision
open scoped Classical Topology

namespace LambertDigits.Correlation.Natural

/-- Weakening the existing high-frequency distance to the Correlation half-threshold.
-/
theorem distance_half_from_high {X θ : ℝ} (hl : 0 ≤ lambda X)
    (hθ : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ) :
    LambertDigits.Correlation.Interface.DistanceAtLeast ((1 / 2 : ℝ) *
      LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ := by
  intro k
  have hnonneg : 0 ≤ (lambda X) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hl _
  have hk := hθ k
  change (1 / 2 : ℝ) * (lambda X) ^ (-(1 / 4 : ℝ)) ≤ |θ - (k : ℝ)|
  rw [← neg_div]
  linarith

/-- Ordinary omega correlation simultaneously at every inner scale. -/
theorem correlation_omega_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ H X →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖omegaCorrelation θ b u‖ ≤ C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hA⟩ := hAS
  obtain ⟨X₀, hX₀⟩ := hA 1 le_rfl
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_H_le_importRange ha,
    lambda_tendsto.eventually_ge_atTop 0] with X hX hH hl
  intro θ hθ b hb hbH u hu huX
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  have hbound := (hX₀ X hX (omegaTest (-θ)) (omegaTest θ) (-θ)
    (omegaTest_oneBoundedMultiplicative (-θ))
    (omegaTest_oneBoundedMultiplicative θ)
    (fun p hp _ _ => omegaTest_prime (-θ) hp)
    (distance_half_from_high hl hθ.neg) 0 0 b 1 le_rfl
    (by simpa using hone) (Ne.symm hb) hzero (hbH.trans hH) u hu huX).2
  calc
    ‖omegaCorrelation θ b u‖ = (1 : ℝ) / u *
        ‖LambertDigits.Correlation.Interface.progressionCorrelationSum (omegaTest (-θ)) (omegaTest θ) 0 b 0 1
          ⌊u⌋₊ ⌊2 * u⌋₊‖ := by
      simpa only [omegaCorrelation, Nat.cast_one] using
        norm_normalized_correlation_eq_prog_sum (omegaTest (-θ)) (omegaTest θ) 1 0 0 b
          ((Real.sqrt_nonneg X).trans hu)
    _ ≤ C * Real.exp (-a * Real.sqrt (lambda X)) := by
      simpa only [Nat.cast_one, LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda, neg_mul] using hbound

/-- Ordinary marked character correlation; the same threshold holds
for every modulus and both characters of the small-prime model. -/
theorem correlation_tau_character_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (q : ℕ) (χ ψ : DirichletCharacter ℂ q) (θ : ℝ),
          distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ H X →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              ‖tauCharacterCorrelation χ ψ θ b u‖ ≤
                C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hA⟩ := hAS
  obtain ⟨X₀, hX₀⟩ := hA 1 le_rfl
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_H_le_importRange ha,
    lambda_tendsto.eventually_ge_atTop 0] with X hX hH hl
  intro q χ ψ θ hθ b hb hbH u hu huX
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  have hbound := (hX₀ X hX (tauCharacterTest χ (-θ)) (tauCharacterTest ψ θ) (-θ)
    (tauCharacterTest_oneBoundedMultiplicative χ (-θ))
    (tauCharacterTest_oneBoundedMultiplicative ψ θ)
    (fun p hp _ _ => tauCharacterTest_prime χ (-θ) hp)
    (distance_half_from_high hl hθ.neg) 0 0 b 1 le_rfl
    (by simpa using hone) (Ne.symm hb) hzero (hbH.trans hH) u hu huX).2
  calc
    ‖tauCharacterCorrelation χ ψ θ b u‖ = (1 : ℝ) / u *
        ‖LambertDigits.Correlation.Interface.progressionCorrelationSum (tauCharacterTest χ (-θ)) (tauCharacterTest ψ θ) 0 b 0 1
          ⌊u⌋₊ ⌊2 * u⌋₊‖ := by
      simpa only [tauCharacterCorrelation, Nat.cast_one] using
        norm_normalized_correlation_eq_prog_sum
          (tauCharacterTest χ (-θ)) (tauCharacterTest ψ θ) 1 0 0 b
          ((Real.sqrt_nonneg X).trans hu)
    _ ≤ C * Real.exp (-a * Real.sqrt (lambda X)) := by
      simpa only [Nat.cast_one, LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda, neg_mul] using hbound

#check @correlation_omega_from_theorem_as
#check @correlation_tau_character_from_theorem_as
#print axioms norm_normalized_correlation_eq_prog_sum
#print axioms distance_half_from_high
#print axioms correlation_omega_from_theorem_as
#print axioms correlation_tau_character_from_theorem_as

end LambertDigits.Correlation.Natural
