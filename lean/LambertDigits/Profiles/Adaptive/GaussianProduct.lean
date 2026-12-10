import LambertDigits.Profiles.Adaptive.GaussianFactors

/-! # One nonzero Gaussian product shift for all integer bases

The integrable profile is the final paper's exponentially bounded limit
profile. No linear growth assumption is retained.
-/
noncomputable section
open Filter Set MeasureTheory Complex ProbabilityTheory
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
def gaussianBaseAngle (B j : ℕ) : ℝ := 2 * Real.pi / (B : ℝ) ^ (j + 1)

/-- Paper: prop:bounded (Proposition F.33), Step 4.
-/
theorem gaussianBaseAngleSummable {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun j : ℕ => |gaussianBaseAngle B j|) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hB)
  have hgeo := summable_geometric_of_lt_one
    (inv_nonneg.mpr (zero_lt_one.trans hBr).le) (inv_lt_one_of_one_lt₀ hBr)
  have heq : (fun j : ℕ => |gaussianBaseAngle B j|) =
      (fun j : ℕ => (2 * Real.pi / (B : ℝ)) * ((B : ℝ)⁻¹) ^ j) := by
    funext j
    unfold gaussianBaseAngle
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv, ← inv_pow, pow_succ, div_eq_mul_inv]
    ring
  rw [heq]
  exact Summable.mul_left _ hgeo

/-- Paper: prop:bounded (Proposition F.33), Step 4.
A single real shift makes every factor nonzero and the full norm product
positive for every base B≥2, under the actual exponential envelope.
-/
theorem gaussianFactorsAllBasesProduct {g : ℝ → ℤ} {C M : ℝ}
    (hg : ExponentialLimitProfile g C M) (hC : 0 ≤ C) (hM : 1 ≤ M) :
    ∃ t : ℝ, ∀ B : ℕ, 2 ≤ B →
      (∀ j : ℕ, gaussianFactor g (gaussianBaseAngle B j) t ≠ 0) ∧
      Multipliable (fun j : ℕ => gaussianFactor g (gaussianBaseAngle B j) t) ∧
      0 < ∏' j : ℕ, ‖gaussianFactor g (gaussianBaseAngle B j) t‖ := by
  obtain ⟨t, ht⟩ := gaussianFactorsCommonShift hg.monotone
    (fun k : ℕ × ℕ => gaussianBaseAngle k.1 k.2)
  refine ⟨t, fun B hB => ?_⟩
  have hn : ∀ j : ℕ, gaussianFactor g (gaussianBaseAngle B j) t ≠ 0 := fun j => ht (B, j)
  exact ⟨hn, gaussianFactorProductPositive hg.monotone _ (gaussianBaseAngleSummable hB) t
    (hg.shiftedGaussianIntegrable hC hM t) hn⟩

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.gaussianBaseAngleSummable
#print axioms LambertDigits.Profiles.Adaptive.gaussianFactorsAllBasesProduct
