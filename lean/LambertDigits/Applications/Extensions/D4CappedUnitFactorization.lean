import LambertDigits.Applications.Extensions.CarryPhaseTypeLabels
import LambertDigits.Partial.CappedPrimeProducts

noncomputable section
open Finset Filter LambertDigits.Binary LambertDigits.Partial
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the original
capped type mark is exactly the product of its capped local odd parts. -/
theorem d4CappedTypeUnitProduct (P k n : ℕ) :
    d4TypeUnit (cappedSourceType d4Data 2 P k n) =
      ∏ p ∈ P.primesLE, d4LocalUnit (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) := by
  unfold d4TypeUnit cappedSourceType cappedSourceValuations
  rw [Finsupp.onFinset_prod _ (by intro p; simp [d4LocalUnit])]
  apply prod_congr rfl
  intro p hp
  simp only [hp, if_pos, d4Data, generalDataOfM, Finset.notMem_empty, false_or]
  by_cases hv : 2 ≤ LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n
  · simp [hv]
  · have hsmall : LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n = 0 ∨
        LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n = 1 := by omega
    rcases hsmall with hsmall | hsmall
    · simp [hsmall]
    · have hz : d4LocalUnit 0 = 1 := by simp [d4LocalUnit]
      simp only [hsmall, show ¬2 ≤ (1 : ℕ) by decide, if_false, hz, d4LocalUnitOne]

end LambertDigits.Applications.Extensions
