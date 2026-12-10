import LambertDigits.Partial.GaussianUnitDensityProduct

/-! # The proved literal Gaussian unit-one mass -/
namespace LambertDigits.Distribution

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the actual natural unit-one density equals its convergent full Euler product.
-/
alias gaussianUnitDensityOneEqProduct := LambertDigits.Partial.gaussianUnitDensityOneEqProduct

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact displayed formula, including the ramified factor and the actual inert-prime subtype.
-/
alias gaussianUnitDensityOneFormula := LambertDigits.Partial.gaussianUnitDensityOneFormula

/-- Paper: cor:galois-ternary (Corollary G.6), the certified strict
interval for the actual original Gaussian unit density, with no numerical assumption.
-/
alias gaussianUnitDensityOneInterval := LambertDigits.Partial.gaussianUnitDensityOneInterval

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the literal positive-prefix proportions converge naturally to the exact full product.
-/
alias gaussianOriginalUnitOneNatural := LambertDigits.Partial.gaussianOriginalUnitOneNatural

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.gaussianUnitDensityOneEqProduct
#print axioms LambertDigits.Distribution.gaussianUnitDensityOneFormula
#print axioms LambertDigits.Distribution.gaussianUnitDensityOneInterval
#print axioms LambertDigits.Distribution.gaussianOriginalUnitOneNatural
