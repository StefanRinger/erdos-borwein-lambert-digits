import LambertDigits.Correlation.Interface.Basic
import LambertDigits.PrimeInputs.PrimeFoundations

/-! # Identical basic notions at the correlation interface

The correlation module's mathematical definitions remain unchanged. This module
only identifies already explicit definitions: phases, scales, boundedness,
multiplicativity, distance, zero extension and the prime-distance sum.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Natural

@[simp] theorem lam_eq_lambda (X : ℝ) :
    LambertDigits.Correlation.Interface.lam X = LambertDigits.Collision.lambda X := rfl

@[simp] theorem ePhase_eq_ePhase (t : ℝ) :
    LambertDigits.Correlation.Interface.ePhase t = LambertDigits.Collision.ePhase t := rfl

@[simp] theorem one_bounded_multiplicative_iff (g : ℕ → ℂ) :
    LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g ↔
      LambertDigits.Collision.OneBoundedMultiplicative g := Iff.rfl

@[simp] theorem distance_at_least_iff (δ ϑ : ℝ) :
    LambertDigits.Correlation.Interface.DistanceAtLeast δ ϑ ↔
      LambertDigits.Collision.distanceOfIntegers δ ϑ := Iff.rfl

@[simp] theorem extend_eq_integer_valued_extension (g : ℕ → ℂ) (n : ℤ) :
    LambertDigits.Correlation.Interface.extendByZero g n = LambertDigits.Collision.integerValuedExtension g n := rfl

/-- The higher prime-value cutoff has the same meaning on both sides. -/
theorem full_active_iff (A X : ℝ) (g : ℕ → ℂ) (ϑ : ℝ) :
    LambertDigits.Correlation.Interface.FullyActive A X g ϑ ↔
      ∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ A < (p : ℝ) →
        (p : ℝ) ≤ X ^ (2 : ℕ) → g p = LambertDigits.Collision.ePhase ϑ := Iff.rfl

/-- Both prime sets are equal; conjugation and the sign of `t` are
already definitionally equal. No `t ↦ -t` is needed. -/
theorem dist_q_eq_distance_square (g : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t Z : ℝ) :
    LambertDigits.Correlation.Interface.distQ g χ t Z = LambertDigits.PrimeInputs.distanceSquare g χ t Z := by
  have hP : (Finset.range (⌊Z⌋₊ + 1)).filter Nat.Prime = (⌊Z⌋₊).primesLE := rfl
  unfold LambertDigits.Correlation.Interface.distQ LambertDigits.PrimeInputs.distanceSquare
  rw [hP]
  rfl

/-- The original complex normalization and the real Correlation normalization agree
exactly at nonnegative scales, including both zero extensions.
-/
theorem norm_normalized_correlation_eq_prog_sum (g₁ g₂ : ℕ → ℂ)
    (ℓ : ℕ) (b h₁ h₂ : ℤ) {u : ℝ} (hu : 0 ≤ u) :
    ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ ℓ b h₁ h₂ u‖ =
      (ℓ : ℝ) / u * ‖LambertDigits.Correlation.Interface.progressionCorrelationSum g₁ g₂ h₁ h₂ b ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ := by
  change ‖((ℓ : ℂ) / (u : ℂ)) *
    LambertDigits.Correlation.Interface.progressionCorrelationSum g₁ g₂ h₁ h₂ b ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ = _
  simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hu]

#print axioms dist_q_eq_distance_square
#print axioms norm_normalized_correlation_eq_prog_sum

end LambertDigits.Correlation.Natural
