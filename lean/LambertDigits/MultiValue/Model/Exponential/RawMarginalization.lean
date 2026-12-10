import LambertDigits.MultiValue.Model.Exponential.ConcretePivots
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-! Only the model-specific adapter is copied. The full class-free
fiberwise marginalization theorem is reused, including summability. -/
namespace LambertDigits.MultiValue.Model.Exponential
noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- Exact marginalization of the full actual raw protocol.
-/
theorem actual_pivots_marginal_of_raw_atoms {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank) (word : JointWordAlphabet B (C.L Y) (C.D Y))
    (hraw : ∀ x₀ : C.Source Y,
      weightedEventMass (C.reference Y)
        {x | C.actualRawProtocol Y s w P x =
          C.actualRawProtocol Y s w P x₀ ∧ C.code hB Y s w x = word} ≤
        weightedEventMass (C.reference Y)
          {x | C.actualRawProtocol Y s w P x =
            C.actualRawProtocol Y s w P x₀} *
          Real.exp (-C.score Y (C.actualPivotCounts Y s w P x₀)))
    (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {x | C.code hB Y s w x = word ∧ C.actualPivotCounts Y s w P x = e} ≤
      weightedEventMass (C.reference Y)
        {x | C.actualPivotCounts Y s w P x = e} * Real.exp (-C.score Y e) := by
  exact raw_fiber_marginal_le (C.reference_hasSum Y).summable
    (C.actualRawProtocol Y s w P) (C.code hB Y s w)
    (C.actualPivotCounts Y s w P)
    (fun x y he => C.actualPivotCounts_eq_of_rawProtocol Y s w P he)
    (fun e => Real.exp (-C.score Y e)) word hraw e

#print axioms actual_pivots_marginal_of_raw_atoms

end ModelData
end
end LambertDigits.MultiValue.Model.Exponential
