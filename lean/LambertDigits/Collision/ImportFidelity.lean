import LambertDigits.Collision.Foundations
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Checking the conventions in Proposition

The expanded distance condition agrees with the printed circle distance.
Natural floor endpoints and extension by zero do not change the printed
correlation on positive sources.
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical

namespace LambertDigits.Collision

/-- The quantifier over integers is exactly the norm on ℝ/ℤ, not a
stronger Diophantine assumption. Paper 2092. -/
theorem distance_of_integers_iff_circle_norm (δ θ : ℝ) :
    distanceOfIntegers δ θ ↔ δ ≤ ‖(θ : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  constructor
  · intro h
    exact h (round θ)
  · intro h k
    exact h.trans (round_le θ k)

@[simp] theorem integer_valued_extension_nat {g : ℕ → ℂ} {n : ℕ} (hn : 0 < n) :
    integerValuedExtension g (n : ℤ) = g n := by
  have hni : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  simp only [integerValuedExtension, if_pos hni, Int.toNat_natCast]

/-- The natural Ioc convention counts exactly the positive integer sources
satisfying the printed real inequality, provided u≥0. -/
theorem mem_source_interval_iff {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊ ↔ u < (n : ℝ) ∧ (n : ℝ) ≤ 2 * u := by
  rw [mem_Ioc, Nat.floor_lt hu, Nat.le_floor_iff (by positivity : 0 ≤ 2 * u)]

/-- In the case W=1 actually used, there is no hidden residue class
weighting and no large sieve modulus. -/
theorem normalized_correlation_w1 (g₁ g₂ : ℕ → ℂ) (h₁ h₂ : ℤ) (u : ℝ) :
    normalizedCorrelation g₁ g₂ 1 0 h₁ h₂ u =
      (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        integerValuedExtension g₁ ((n : ℤ) + h₁) *
          integerValuedExtension g₂ ((n : ℤ) + h₂) := by
  simp [normalizedCorrelation]

end LambertDigits.Collision
