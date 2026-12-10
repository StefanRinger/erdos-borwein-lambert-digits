

import LambertDigits.Applications.Classical.OrderedFactorizations
import LambertDigits.Binary.Classes

noncomputable section
open scoped BigOperators
namespace LambertDigits.Applications.Extensions
open LambertDigits.Binary LambertDigits.Applications.Classical

/-- Paper: prop:carry-phase-d4 (Proposition D.2), literal d4 local factors. -/
def d4Data : GeneralLocalData (2 ^ 2) :=
  generalDataOfM (orderedDivisorData 4 (by norm_num))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), agreement with the actual
number of ordered positive four-factor factorizations. -/
theorem d4Coefficient (n : ℕ) (hn : 0 < n) :
    d4Data.coeff n = orderedDivisorCoefficients 4 n := by
  rw [d4Data, generalDataOfM_coeff]
  simp only [LambertDigits.Resonance.ZeroBlocks.MData.coeff, orderedDivisorData,
    orderedDivisorCoefficients]
  rw [orderedDivisorCount_factorization (by norm_num : 1 ≤ 4) hn,
    Nat.cast_prod]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual binary value. -/
def d4Value : ℝ :=
  ∑' n : ℕ+, (orderedDivisorCount 4 (n : ℕ) : ℝ) / (2 : ℝ) ^ (n : ℕ)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact series identification. -/
theorem d4SeriesValue : LambertDigits.Resonance.ZeroBlocks.seriesValue 2 d4Data.coeff = d4Value := by
  rw [LambertDigits.Resonance.ZeroBlocks.seriesValue_congr 2 d4Coefficient,
    seriesValue_orderedDivisorCoefficients]
  rfl

/-- Paper: prop:carry-phase-d4 (Proposition D.2), no reflection is needed. -/
theorem d4ValueNonnegative : 0 ≤ d4Value :=
  tsum_nonneg (fun _ => by positivity)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual extracted exponent. -/
def d4Exponent (n : ℕ) : ℕ := (orderedDivisorCount 4 n).factorization 2

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual unsigned odd part. -/
def d4UnitMark (n : ℕ) : ℕ := orderedDivisorCount 4 n / 2 ^ d4Exponent n

/-- Paper: prop:carry-phase-d4 (Proposition D.2), natural lower density of
the exact mark and exact source phase E(n)-n modulo two. The ordinary-density transfer is proved separately by
actual type aggregation; its numerical Euler evaluation is not established by this declaration.
-/
def d4MarkDensity (u a : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity (fun n =>
    if d4UnitMark n = u ∧
      ((d4Exponent n : ℤ) - (n : ℤ)) % 2 = (a : ℤ) % 2 then 1 else 0)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), total source-parity mass. -/
def d4ParityMass (a : ℕ) : ℝ := ∑' u : ℕ, d4MarkDensity u a

/-- Paper: prop:carry-phase-d4 (Proposition D.2), full first unit-mark moment. -/
def d4MarkMoment : ℝ :=
  ∑' u : ℕ, (u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1)

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.d4Coefficient
#print axioms LambertDigits.Applications.Extensions.d4SeriesValue
#print axioms LambertDigits.Applications.Extensions.d4ValueNonnegative
