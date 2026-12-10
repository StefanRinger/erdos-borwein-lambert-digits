import Mathlib.Basic.Real.Basic

/-! # Trimmed bands for lattice cards -/

noncomputable section
namespace LambertDigits.Resonance.Lattice

/-- The exponent of the common base in the geometric factor. -/
def cardSize (t r : ℕ) (v : ℤ) (j z : ℕ) : ℤ :=
  (t : ℤ) * ((z : ℤ) + v) - (j : ℤ) * r

/-- The central strip of a bottom, leaving a margin for both counts. -/
def modelBottom (b k : ℝ) (t L₀ i : ℕ) : Set (Option ℤ) :=
  {y | ∃ n : ℤ, y = some n ∧
    b + (i : ℝ) * (k + (4 * (t : ℝ) + 1) * L₀) + 2 * (t : ℝ) * L₀ ≤ (n : ℝ) ∧
    (n : ℝ) < b + (i : ℝ) * (k + (4 * (t : ℝ) + 1) * L₀) + 2 * (t : ℝ) * L₀ + L₀}

/-- The reserve lies below the cell in this orientation. -/
def modelReserve (b H : ℝ) (t L₀ : ℕ) : Set (Option ℤ) :=
  {y | ∃ n : ℤ, y = some n ∧
    b - 2 * H + 2 * (t : ℝ) * L₀ ≤ (n : ℝ) ∧ (n : ℝ) < b - H - 2 * (t : ℝ) * L₀}

end LambertDigits.Resonance.Lattice
