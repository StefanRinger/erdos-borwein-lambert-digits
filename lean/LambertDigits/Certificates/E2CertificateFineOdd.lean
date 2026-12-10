import LambertDigits.Certificates.E2CertificateFineBasis
import LambertDigits.Certificates.E2CalculationMarksTable

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2FineOddFast : Fin 64 → ℕ := fun i => (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then 1 else (if i.val < 3 then 3 else 1)) else (if i.val < 6 then (if i.val < 5 then 5 else 3) else (if i.val < 7 then 7 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 9 else 5) else (if i.val < 11 then 11 else 3)) else (if i.val < 14 then (if i.val < 13 then 13 else 7) else (if i.val < 15 then 15 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 17 else 9) else (if i.val < 19 then 19 else 5)) else (if i.val < 22 then (if i.val < 21 then 21 else 11) else (if i.val < 23 then 23 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 25 else 13) else (if i.val < 27 then 27 else 7)) else (if i.val < 30 then (if i.val < 29 then 29 else 15) else (if i.val < 31 then 31 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 33 else 17) else (if i.val < 35 then 35 else 9)) else (if i.val < 38 then (if i.val < 37 then 37 else 19) else (if i.val < 39 then 39 else 5))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 41 else 21) else (if i.val < 43 then 43 else 11)) else (if i.val < 46 then (if i.val < 45 then 45 else 23) else (if i.val < 47 then 47 else 3)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 49 else 25) else (if i.val < 51 then 51 else 13)) else (if i.val < 54 then (if i.val < 53 then 53 else 27) else (if i.val < 55 then 55 else 7))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 57 else 29) else (if i.val < 59 then 59 else 15)) else (if i.val < 62 then (if i.val < 61 then 61 else 31) else (if i.val < 63 then 63 else 1))))))

theorem e2FineOddFast_eq : e2OddMarkTable = e2FineOddFast := by decide +kernel

end LambertDigits.Certificates
