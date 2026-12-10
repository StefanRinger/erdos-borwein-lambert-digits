import LambertDigits.NumberFields.Binary.TwistedIdeals.EulerTerms
import Mathlib.Topology.Order.LiminfLimsup

/-! # A fixed linear majorant for every actual character twist -/
noncomputable section
open LambertDigits.Applications.Classical Finset
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

theorem idealNormCount_prefix_linear_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 0 < N →
      (∑ n ∈ Icc 1 N, (idealNormCount K n : ℝ)) ≤ D * N := by
  obtain ⟨D, hD⟩ := (idealNormCount_prefix_asymptotic K).bddAbove_range
  refine ⟨max 0 D, le_max_left _ _, ?_⟩
  intro N hN
  have h := hD (Set.mem_range_self N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact (div_le_iff₀ hNr).mp (h.trans (le_max_right _ _))

theorem twistedCoefficient_prefix_linear_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, ∀ N : ℕ, 0 < N →
      ‖∑ n ∈ Icc 1 N, twistedCoefficient K χ n‖ ≤ D * N := by
  obtain ⟨D, hD, h⟩ := idealNormCount_prefix_linear_bound K
  refine ⟨D, hD, ?_⟩
  intro q χ N hN
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖twistedCoefficient K χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (idealNormCount K n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [twistedCoefficient, norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (χ.norm_le_one _)
    _ ≤ D * N := h N hN

end LambertDigits.NumberFields.Binary.TwistedIdeals
