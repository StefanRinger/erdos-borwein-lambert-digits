import LambertDigits.NumberFields.Binary.Law.HighFrequencyTests
import LambertDigits.Correlation.Interface.PartiallyActive

/-! # Exact original-character normalization for the weighted classes

both exceptional initial factors are retained.
-/
noncomputable section
open LambertDigits.Correlation.Interface LambertDigits.Collision
open scoped Classical
namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the unnormalized test of
the original exponent and original mark.
-/
def rawPhaseTest {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (n : ℕ) : ℂ :=
  χ (d.unitMark n : ZMod (c ^ R)) * LambertDigits.Collision.ePhase (θ * d.exponent n)

/-- the exact constant removed
by normalization, including both exceptional zero-valuation contributions.
-/
def phaseInitialFactor {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) : ℂ :=
  χ (d.unitMark 1 : ZMod (c ^ R)) * LambertDigits.Collision.ePhase (θ * d.initialExponent)

/-- restoring the original
unnormalized test uses a fixed factor of modulus exactly one.
-/
theorem phaseInitialFactorNorm {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) :
    ‖phaseInitialFactor d χ θ‖ = 1 := by
  simp only [phaseInitialFactor, norm_mul, d.character_initial_norm R χ,
    LambertDigits.Collision.norm_ePhase, mul_one]

/-- exact recovery of the
original test, without assuming E(1)=0 or U(1)=1.
-/
theorem rawPhaseTestEq {R : ℕ}
    (χ : DirichletCharacter ℂ (c ^ R)) (θ : ℝ) (n : ℕ) :
    rawPhaseTest d χ θ n = phaseInitialFactor d χ θ * d.phasesTest χ θ n := by
  unfold rawPhaseTest phaseInitialFactor LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.phasesTest
  have hcancel : χ (d.unitMark 1 : ZMod (c ^ R)) *
      (χ (d.unitMark n : ZMod (c ^ R)) / χ (d.unitMark 1 : ZMod (c ^ R))) =
      χ (d.unitMark n : ZMod (c ^ R)) := by
    rw [mul_comm, div_mul_cancel₀ _ (d.character_initial_ne_zero R χ)]
  symm
  calc
    _ = (χ (d.unitMark 1 : ZMod (c ^ R)) *
        (χ (d.unitMark n : ZMod (c ^ R)) / χ (d.unitMark 1 : ZMod (c ^ R)))) *
        (LambertDigits.Collision.ePhase (θ * d.initialExponent) *
          LambertDigits.Collision.ePhase (θ * ((d.exponent n : ℝ) - d.initialExponent))) := by ring
    _ = _ := by
      rw [hcancel, ← LambertDigits.Collision.ePhase_add]
      congr 2
      ring

/-- zero extension and the
literal interval sums preserve exact restoration of the initial factor.
-/
theorem rawPhaseSumEq {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (g : ℕ → ℂ) (h₁ h₂ r : ℤ) (ℓ U V : ℕ) :
    progressionCorrelationSum (rawPhaseTest d χ θ) g h₁ h₂ r ℓ U V =
      phaseInitialFactor d χ θ * progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r ℓ U V := by
  have hf (n : ℤ) : extendByZero (rawPhaseTest d χ θ) n =
      phaseInitialFactor d χ θ * extendByZero (d.phasesTest χ θ) n := by
    unfold extendByZero
    split_ifs with hn
    · exact rawPhaseTestEq d χ θ n.toNat
    · simp
  unfold progressionCorrelationSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hf]
  ring

/-- normalized and original
character-test sums have identical norms on every literal interval.
-/
theorem rawPhaseSumNorm {R : ℕ} (χ : DirichletCharacter ℂ (c ^ R))
    (θ : ℝ) (g : ℕ → ℂ) (h₁ h₂ r : ℤ) (ℓ U V : ℕ) :
    ‖progressionCorrelationSum (rawPhaseTest d χ θ) g h₁ h₂ r ℓ U V‖ =
      ‖progressionCorrelationSum (d.phasesTest χ θ) g h₁ h₂ r ℓ U V‖ := by
  rw [rawPhaseSumEq d χ θ g h₁ h₂ r ℓ U V, norm_mul,
    phaseInitialFactorNorm d χ θ, one_mul]

end LambertDigits.NumberFields.Binary.Law
