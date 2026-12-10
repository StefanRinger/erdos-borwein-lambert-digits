import LambertDigits.Normality.Divergence.Exponential.ConcretePivots
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-! Only the model-specific adapter is copied. The full class-free
fiberwise marginalization theorem is reused, including summability. -/
namespace LambertDigits.Normality.Divergence.Exponential
noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace ModelData
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: X:atom, exact marginalization of the full actual raw protocol.
-/
theorem actual_pivots_marginal_of_raw_atoms {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (word : JointWordAlphabet B (C.L Y) (C.D Y))
    (hraw : ∀ x₀ : C.Source Y,
      weightedEventMass (C.reference Y)
        {x | C.actualRawProtocol Y s w angle vbar L0 x =
          C.actualRawProtocol Y s w angle vbar L0 x₀ ∧ C.code hB Y s w x = word} ≤
        weightedEventMass (C.reference Y)
          {x | C.actualRawProtocol Y s w angle vbar L0 x =
            C.actualRawProtocol Y s w angle vbar L0 x₀} *
          Real.exp (-C.score Y (C.actualPivotCounts Y s w angle vbar L0 k τ x₀)))
    (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {x | C.code hB Y s w x = word ∧ C.actualPivotCounts Y s w angle vbar L0 k τ x = e} ≤
      weightedEventMass (C.reference Y)
        {x | C.actualPivotCounts Y s w angle vbar L0 k τ x = e} * Real.exp (-C.score Y e) := by
  exact raw_fiber_marginal_le (C.reference_hasSum Y).summable
    (C.actualRawProtocol Y s w angle vbar L0) (C.code hB Y s w)
    (C.actualPivotCounts Y s w angle vbar L0 k τ)
    (fun x y he => C.actualPivotCounts_eq_of_rawProtocol Y s w angle vbar L0 k τ he)
    (fun e => Real.exp (-C.score Y e)) word hraw e

#print axioms actual_pivots_marginal_of_raw_atoms

end ModelData
end
end LambertDigits.Normality.Divergence.Exponential
