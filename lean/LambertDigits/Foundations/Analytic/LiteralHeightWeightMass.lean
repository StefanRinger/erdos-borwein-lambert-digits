import LambertDigits.Foundations.Analytic.LiteralHeightWeight
import LambertDigits.Foundations.Analytic.LiteralPrimePowerMass

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic.LiteralHeightWeight
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks

/-- Paper: zero:onepoint, the full exponent-weighted divisor mass has the exact printed H budget.
-/
theorem mass_le {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c) (w E : ℕ) :
    mass d c w E ≤ d.residueHeightMeanBound c - 1 := by
  have hk : 0 ≤ Real.log d.K / Real.log (c : ℝ) := div_nonneg
    (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
  have he := sum_le_sum (fun p hp => LambertDigits.Normality.Divergence.WeightedHeight.prime_cap_mass_le (d.S₀_prime p hp) E)
  have ho := literalOrdinaryPrimePowerMass w E
  rw [mass_eq]
  calc
    _ ≤ Real.log d.growthConstant / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) *
          ((∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1)) + 3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add he ho) hk)
    _ = _ := by unfold MStarDataDiv.residueHeightMeanBound; ring

end LambertDigits.Foundations.Analytic.LiteralHeightWeight
#print axioms LambertDigits.Foundations.Analytic.LiteralHeightWeight.mass_le
