import LambertDigits.Additive.PowerNonvalues
import LambertDigits.Additive.NonlinearOrderedCollisions

/-! # Closed correlation-free bounds for the nonlinear omega shift -/
noncomputable section
open Filter LambertDigits.Additive.Model LambertDigits.Additive
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
original nonlinear nonvalue bounds on all dyadic and natural scales.
Source: LambertDigits.Additive.powerDyadicNonvalues / powerGlobalNonvalues /
powerNonvalueLowerDensity. No AS input.
-/
theorem nonlinearNonvalues {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    dyadicLowerBound (powerOmegaShift alpha) (Real.exp (-1)) ∧
    globalLowerBound (powerOmegaShift alpha) (Real.exp (-1)) ∧
    Real.exp (-1) ≤ LambertDigits.Arithmetic.Model.lowerNaturalDensity
      (LambertDigits.Arithmetic.Model.positiveImage (shift (powerOmegaShift alpha)))ᶜ :=
  ⟨powerDyadicNonvalues ha ha3,powerGlobalNonvalues ha ha3,powerNonvalueLowerDensity ha ha3⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
original nonlinear sources with a smaller source of equal image have the
claimed all-scale lower coefficient exp(-1). Source:
LambertDigits.Additive.powerRepeatedSourcesLower. No AS input.
-/
theorem nonlinearRepeatedSources {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (Real.exp (-1)-ε)*X ≤ (repeatedSources (powerOmegaShift alpha) X : ℝ) :=
  powerRepeatedSourcesLower ha ha3

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
original ordered distinct-source collisions have lower coefficient one.
Source: LambertDigits.Additive.powerOrderedCollisionsLowerThreshold. The grouped field proof uses no AS input.
-/
theorem nonlinearOrderedCollisions {alpha : ℝ} (ha : 1/2 < alpha) (ha3 : alpha < 3) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (1-ε)*X ≤ (G (powerOmegaShift alpha) ⌊X⌋₊ : ℝ) :=
  powerOrderedCollisionsLowerThreshold ha ha3

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.nonlinearNonvalues
#print axioms LambertDigits.Distribution.nonlinearRepeatedSources
#print axioms LambertDigits.Distribution.nonlinearOrderedCollisions
