import LambertDigits.Certificates.E2CertificateFineCarryValues
import LambertDigits.Certificates.E2CertificateFinePackBasis

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def packedInput_e2FineCarryStep001 : ℕ := 0x10000000000000000000000000

private abbrev packedInput := packedInput_e2FineCarryStep001

private theorem packedInput_eq : e2Pack e2FinePackBase 512 e2FineCarryRow000 = packedInput := by decide +kernel

private theorem input_le : ∀ i, e2FineCarryRow000 i ≤ e2FineGridScale := by decide +kernel

private theorem digits_checked : ∀ q : Fin 512, ((e2FinePackedColumn * packedInput / e2FinePackBase^(2*q.val)) % e2FinePackBase + (e2FinePackedColumn * packedInput / e2FinePackBase^(2*q.val+1)) % e2FinePackBase) / e2FineGridScale = e2FineCarryRow001 q := by decide +kernel

theorem e2FineCarryStep001 : e2RoundedCarry e2FineGridScale 511 e2FineColumnGrid e2FineCarryRow000 = e2FineCarryRow001 := by
  rw [← e2PackedCarry_eq e2FinePackBase e2FineGridScale 511 e2FineColumnGrid e2FineCarryRow000
    e2FinePackBase_pos e2FineColumnGrid_le_scale input_le e2FinePackCapacity]
  funext q
  unfold e2PackedCarry
  rw [e2FinePackedColumn_eq, packedInput_eq]
  exact digits_checked q

#print axioms e2FineCarryStep001

end LambertDigits.Certificates
