import LambertDigits.PrimeInputs.LargeHeightGammaIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pure exponential Gamma decay and integral tails

The quadratic factor is absorbed by the exponential series.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- Explicit absorption of the quadratic factor; one positive exponential
series suffices, with no further asymptotic theorem. -/
theorem quadratic_le_exp {c u : ℝ} (hc : 0 < c) (hu : 1 ≤ u) :
    (1 + u) ^ (2 : ℕ) ≤ (8 / c ^ (2 : ℕ)) * Real.exp (c * u) := by
  have hp := Real.pow_div_factorial_le_exp (c * u) (mul_nonneg hc.le (by linarith : 0 ≤ u)) 2
  norm_num [Nat.factorial] at hp
  have hq : (1 + u) ^ (2 : ℕ) ≤ 4 * u ^ (2 : ℕ) := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hq (sq_nonneg c)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  nlinarith

/-- The pure exponential decay useful for T=4λ is fully established;
the constant is simultaneously uniform in σ and t. -/
theorem exists_Gamma_strip_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
      -(1 / 8 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ |t| →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Real.exp (-|t|) := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_strip_bound
  let c : ℝ := Real.pi / 2 - 1
  have hc : 0 < c := by dsimp [c]; linarith [Real.pi_gt_three]
  refine ⟨C * (8 / c ^ (2 : ℕ)), by positivity, ?_⟩
  intro σ t hσlo hσhi ht
  calc
    _ ≤ C * (1 + |t|) ^ (2 : ℕ) * Real.exp (-Real.pi * |t| / 2) :=
      hbound σ t hσlo hσhi ht
    _ ≤ C * ((8 / c ^ (2 : ℕ)) * Real.exp (c * |t|)) *
        Real.exp (-Real.pi * |t| / 2) := by
      gcongr
      exact quadratic_le_exp hc ht
    _ = C * (8 / c ^ (2 : ℕ)) *
        (Real.exp (c * |t|) * Real.exp (-Real.pi * |t| / 2)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      dsimp [c]
      ring

#print axioms exists_Gamma_strip_exp_bound

end LambertDigits.PrimeInputs
