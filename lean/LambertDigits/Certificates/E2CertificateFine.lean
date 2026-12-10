import LambertDigits.Certificates.E2CertificateFineMarks
import LambertDigits.Certificates.E2CertificateFineColumns
import LambertDigits.Certificates.E2CertificateFineCarry

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

#check @e2FineMarkGrid_fold
#print axioms e2FineMarkGrid_fold
#check @e2FineColumnGrid_lower
#print axioms e2FineColumnGrid_lower
#check @e2FineCarryEven_lower
#print axioms e2FineCarryEven_lower
#check @e2FineCarryOdd_lower
#print axioms e2FineCarryOdd_lower

end LambertDigits.Certificates
