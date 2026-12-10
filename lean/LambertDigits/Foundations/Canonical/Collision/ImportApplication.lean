import LambertDigits.Foundations.Canonical.Collision.Assumptions
import LambertDigits.Collision.TestFunctions
import LambertDigits.Collision.FrequencyRates

/-!
# The actual import with W=1

The frequency is chosen before the u integral.
The subsequent estimates hold simultaneously for all admissible frequencies
and distances; no frequency-dependent exceptional sets are formed.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Collision

theorem distanceOfIntegers.neg {δ θ : ℝ} (hθ : distanceOfIntegers δ θ) :
    distanceOfIntegers δ (-θ) := by
  intro k
  have he : -θ - (k : ℝ) = -(θ - ((-k : ℤ) : ℝ)) := by push_cast; ring
  rw [he, abs_neg]
  exact hθ (-k)

/-- The correlation function of the unmarked minus case. The scalar factor
`e(-θb)` from the Fourier representation is inserted only outside this
correlation; its absolute value is one. -/
def omegaCorrelation (θ : ℝ) (b : ℤ) (u : ℝ) : ℂ :=
  normalizedCorrelation (omegaTest (-θ)) (omegaTest θ) 1 0 0 b u

/-- Direct specialization of Prop.3.19 to the entire source-distance range.
The factor `H·exp(-a√λ)` was treated separately in `H_mul_exp_sqrt_tendsto`. -/
theorem correlation_import_omega (hImport : correlationImport) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ H X →
            logarithmicMean (fun u => ‖omegaCorrelation θ b u‖) X ≤
              C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hA⟩ := hImport
  obtain ⟨X₀, _, hX₀⟩ := hA 1 le_rfl
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_H_le_importRange ha] with X hX hH
  intro θ hθ b hb hbH
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  exact hX₀ X hX (omegaTest (-θ)) (omegaTest θ) (-θ)
    (omegaTest_oneBoundedMultiplicative (-θ)) (omegaTest_oneBoundedMultiplicative θ)
    (fun p hp _ _ => omegaTest_prime (-θ) hp) hθ.neg 1 0 0 b
    le_rfl (by simpa using hone) hzero hzero (hbH.trans hH) (Ne.symm hb)

/-- Marked character pairs are treated using exactly the same import.
For τ, all prime values equal `e(θ)`, including the prime 2. -/
def tauCharacterCorrelation {q : ℕ} (χ ψ : DirichletCharacter ℂ q)
    (θ : ℝ) (b : ℤ) (u : ℝ) : ℂ :=
  normalizedCorrelation (tauCharacterTest χ (-θ)) (tauCharacterTest ψ θ) 1 0 0 b u

theorem correlation_import_tau_character (hImport : correlationImport) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (q : ℕ) (χ ψ : DirichletCharacter ℂ q) (θ : ℝ),
          distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
          ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ H X →
            logarithmicMean (fun u => ‖tauCharacterCorrelation χ ψ θ b u‖) X ≤
              C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hA⟩ := hImport
  obtain ⟨X₀, _, hX₀⟩ := hA 1 le_rfl
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_H_le_importRange ha] with X hX hH
  intro q χ ψ θ hθ b hb hbH
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  exact hX₀ X hX (tauCharacterTest χ (-θ)) (tauCharacterTest ψ θ) (-θ)
    (tauCharacterTest_oneBoundedMultiplicative χ (-θ))
    (tauCharacterTest_oneBoundedMultiplicative ψ θ)
    (fun p hp _ _ => tauCharacterTest_prime χ (-θ) hp) hθ.neg 1 0 0 b
    le_rfl (by simpa using hone) hzero hzero (hbH.trans hH) (Ne.symm hb)

end LambertDigits.Collision
