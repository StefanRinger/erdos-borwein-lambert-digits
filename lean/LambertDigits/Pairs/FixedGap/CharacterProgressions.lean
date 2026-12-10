import LambertDigits.Pairs.FixedGap.ExponentCharacter
import LambertDigits.Pairs.FixedGap.ClassFactor

/-! # The genuine exponent character on every signed progression -/
noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: lem:sg-progressions (Lemma C.2), the actual finite Fourier sum. -/
def phaseProgressionSum {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) (W : ℕ) (u θ : ℝ) : ℂ :=
  ∑ n ∈ initialClass u W (naturalResidue W s),
    LambertDigits.Correlation.Interface.ePhase (θ * ((exponentDifference d b n : ℝ) - (m : ℝ)))

/-- Paper: lem:sg-progressions (Lemma C.2), no zero extension changes a positive source. -/
theorem phaseProgressionSumEq {c t W : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) (u θ : ℝ) (hW : 0 < W) :
    phaseProgressionSum d b m s W u θ = LambertDigits.Correlation.Interface.ePhase (-θ * (m : ℝ)) *
      LambertDigits.Correlation.Interface.progressionCorrelationSum (exponentCharacter d θ) (exponentCharacter d (-θ))
        (b : ℤ) 0 s W ⌊u⌋₊ ⌊2 * u⌋₊ := by
  have hS : initialClass u W (naturalResidue W s) =
      ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n : ℕ =>
        (n : ℤ) % (W : ℤ) = s % (W : ℤ))) := by
    ext n
    simp only [initialClass, sample, mem_filter, integerResidueIff hW]
  rw [phaseProgressionSum, LambertDigits.Correlation.Interface.progressionCorrelationSum, ← hS, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hnN : 0 < n := lt_of_le_of_lt (Nat.zero_le _)
    (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hnN
  have hnb : (0 : ℤ) < (n : ℤ) + (b : ℤ) := by omega
  have hfort0 : LambertDigits.Correlation.Interface.extendByZero (exponentCharacter d (-θ)) ((n : ℤ) + 0) =
      exponentCharacter d (-θ) n := by
    rw [add_zero, LambertDigits.Correlation.Interface.extendByZero, if_pos hnZ]
    rfl
  have hfortb : LambertDigits.Correlation.Interface.extendByZero (exponentCharacter d θ) ((n : ℤ) + (b : ℤ)) =
      exponentCharacter d θ (n + b) := by
    rw [LambertDigits.Correlation.Interface.extendByZero, if_pos hnb]
    exact congrArg (exponentCharacter d θ) (show ((n : ℤ) + (b : ℤ)).toNat = n + b by omega)
  rw [hfort0, hfortb]
  simpa only [mul_assoc] using exponentCharacterPair d θ b n m

/-- Paper: lem:sg-progressions (Lemma C.2), a continuous frequency integrand. -/
theorem phaseProgressionSumContinuous {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m s : ℤ) (W : ℕ) (u : ℝ) :
    Continuous (phaseProgressionSum d b m s W u) := by
  unfold phaseProgressionSum
  apply continuous_finsetSum
  intro n _
  exact LambertDigits.Collision.continuous_ePhase.comp (continuous_id.mul continuous_const)

/-- Paper: lem:sg-progressions (Lemma C.2), absolute AS constants for the actual exponent sum. -/
theorem phaseProgressionEstimate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
        (b : ℕ), 1 ≤ b → ∀ m : ℤ, ∀ᶠ u : ℝ in atTop,
          ∀ θ : ℝ, LambertDigits.Correlation.Interface.DistanceAtLeast
            (LambertDigits.Correlation.Interface.lam u ^ (-(1 / 4 : ℝ))) ((t : ℝ) * θ) →
            ∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ (25 : ℕ) →
              ∀ s : ℤ, (W : ℝ) / u * ‖phaseProgressionSum d b m s W u θ‖ ≤
                C * Real.exp (-(a * Real.sqrt (LambertDigits.Correlation.Interface.lam u))) := by
  obtain ⟨a, C, ha, hC, hbound⟩ := fullyActiveProgressionEstimate hAS
  refine ⟨a, C, ha, hC, ?_⟩
  intro c t d b hb m
  filter_upwards [hbound b hb, exponentCharacterFullyActiveEventually d] with u hu hactive
  intro θ haway W hW hWbound s
  have he := hu (exponentCharacter d θ) (exponentCharacter d (-θ)) ((t : ℝ) * θ)
    (exponentCharacterMultiplicative d θ) (exponentCharacterMultiplicative d (-θ))
    (hactive θ) haway W s hW hWbound
  rw [phaseProgressionSumEq d b m s u θ (by omega), norm_mul,
    show ‖LambertDigits.Correlation.Interface.ePhase (-θ * (m : ℝ))‖ = 1 from LambertDigits.Collision.norm_ePhase _, one_mul]
  exact he

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.phaseProgressionEstimate
