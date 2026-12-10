import LambertDigits.Certificates.E2CertificateFineAddValues
import LambertDigits.Certificates.E2CertificateFinePackBasis

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def packedInput_e2FineAddStep001 : ℕ := 0x10000000000000000000000000

private abbrev packedInput := packedInput_e2FineAddStep001

private theorem packedInput_eq : e2Pack e2FinePackBase 512 e2FineAddRow000 = packedInput := by decide +kernel

private theorem input_le : ∀ i, e2FineAddRow000 i ≤ e2FineGridScale := by decide +kernel

private theorem digits_checked : ∀ q : Fin 512, ((e2FinePackedMark * packedInput / e2FinePackBase^q.val) % e2FinePackBase) / e2FineGridScale = e2FineAddRow001 q := by decide +kernel

theorem e2FineAddStep001 : e2RoundedAdd e2FineGridScale 511 e2FineMarkGrid e2FineAddRow000 = e2FineAddRow001 := by
  rw [← e2PackedAdd_eq e2FinePackBase e2FineGridScale 511 e2FineMarkGrid e2FineAddRow000
    e2FinePackBase_pos e2FineMarkGrid_le_scale input_le e2FinePackCapacity]
  funext q
  unfold e2PackedAdd
  rw [e2FinePackedMark_eq, packedInput_eq]
  exact digits_checked q

#print axioms e2FineAddStep001

end LambertDigits.Certificates
