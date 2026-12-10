import LambertDigits.Correlation.Natural.Definitions
import LambertDigits.Correlation.Logarithmic.Assumptions

/-! # Equivalent prime-distance formulations at the interface

This purely definitional adapter does not yet need the three analytic
prime blocks. Their unconditional connection is in `LambertDigits.Correlation.Natural.PrimeDistance`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Natural

/-- The infimum is at most every admissible value. The required lower
boundedness comes from nonnegativity of all distance summands. -/
theorem prime_distance_input_from_factor
    (h : LambertDigits.Correlation.Logarithmic.primeDistanceFactor) : LambertDigits.Correlation.Interface.PrimeDistanceInput := by
  intro ρ hρ
  obtain ⟨c₁, hc₁, hA⟩ := h ρ hρ
  refine ⟨c₁, hc₁, ?_⟩
  intro A hA1
  obtain ⟨X₀, _hX₀, hX⟩ := hA A hA1
  refine ⟨X₀, ?_⟩
  intro X hXX g ϑ hg hprime hgap q hq hqQ χ t ht
  rw [dist_q_eq_distance_square]
  have hgap' : LambertDigits.Collision.distanceOfIntegers
      (ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ := by
    simpa only [LambertDigits.Correlation.Interface.DistanceAtLeast, LambertDigits.Collision.distanceOfIntegers,
      LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda, neg_div] using hgap
  have hlo := hX X hXX g ϑ hg hprime hgap'
  exact hlo.trans (LambertDigits.PrimeInputs.m_le_distance_square hg.1 hq hqQ χ t ht)

/-- For the reverse direction, the threshold is only increased.
The modulus range then contains the principal character modulo one,
so the distance-value set is nonempty and `le_M` applies to the actual
real infimum. -/
theorem prime_distance_factor_from_input
    (h : LambertDigits.Correlation.Interface.PrimeDistanceInput) : LambertDigits.Correlation.Logarithmic.primeDistanceFactor := by
  intro ρ hρ
  obtain ⟨c₁, hc₁, hA⟩ := h ρ hρ
  refine ⟨c₁, hc₁, ?_⟩
  intro A hA1
  obtain ⟨X₀, hX⟩ := hA A hA1
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hXX g ϑ hg hprime hgap
  have hbase : Real.exp (Real.exp 1) ≤ X := (le_max_left _ _).trans hXX
  have hlog : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ Real.log X := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp 1)) hbase
    exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans he
  have hQ : 1 ≤ LambertDigits.PrimeInputs.modulusBound X :=
    Real.one_le_rpow hlog (by norm_num)
  apply LambertDigits.PrimeInputs.le_M (sq_nonneg X) hQ
  intro q hq hqQ χ t ht
  rw [← dist_q_eq_distance_square]
  have hgap' : LambertDigits.Correlation.Interface.DistanceAtLeast
      (ρ * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) ϑ := by
    simpa only [LambertDigits.Correlation.Interface.DistanceAtLeast, LambertDigits.Collision.distanceOfIntegers,
      LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda, neg_div] using hgap
  exact hX X ((le_max_right _ _).trans hXX) g ϑ hg hprime hgap' q hq hqQ χ t ht

/-- No analytic strengthening or weakening at the interface. -/
theorem prime_distance_input_iff_factor :
    LambertDigits.Correlation.Interface.PrimeDistanceInput ↔ LambertDigits.Correlation.Logarithmic.primeDistanceFactor :=
  ⟨prime_distance_factor_from_input, prime_distance_input_from_factor⟩

#check @prime_distance_input_iff_factor
#print axioms prime_distance_input_from_factor
#print axioms prime_distance_factor_from_input
#print axioms prime_distance_input_iff_factor

end LambertDigits.Correlation.Natural
