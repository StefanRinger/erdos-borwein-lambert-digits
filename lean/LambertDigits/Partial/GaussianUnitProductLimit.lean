import LambertDigits.Partial.GaussianUnitFiniteProduct
import LambertDigits.Partial.BaselNaturalProduct

/-! # The limit of the actual finite Gaussian local products -/
noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the actual finite local probabilities converge to the literal full analytic product.
The factor 4/pi² is derived from the genuine Basel product with prime two removed.
-/
theorem gaussianUnitFiniteProductTendsto :
    Tendsto gaussianUnitFiniteProduct atTop (𝓝 gaussianUnitEulerProduct) := by
  have h := (baselOddFiniteProductsTendsto.const_mul
    ((1/2:ℝ) * gaussianUnitLocalSeries 2 1)).mul gaussianInertPrimeProductTendsto
  have he : ((1/2:ℝ) * gaussianUnitLocalSeries 2 1) * (8 / Real.pi^2) *
      (∏' p : ℕ, gaussianInertEulerFactor p) = gaussianUnitEulerProduct := by
    unfold gaussianUnitEulerProduct
    ring
  rw [he] at h
  exact h.congr' ((eventually_ge_atTop 2).mono (fun P hP =>
    (gaussianUnitFiniteProductEq hP).symm))

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitFiniteProductTendsto
