import LambertDigits.Certificates.Q2CertificateData
import LambertDigits.Certificates.ExpConstants

namespace LambertDigits.Certificates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2_retained_rational_lower :
    (5140071734829825 : ℚ) / 10^16 ≤
      expNegOneLower^120 * (q2Numerator120 : ℚ) / (Nat.factorial 20 : ℚ)^120 := by
  norm_num [expNegOneLower, q2Numerator120, Nat.factorial]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2_retained_rational_upper :
    expNegOneUpper^120 * (q2Numerator120 : ℚ) / (Nat.factorial 20 : ℚ)^120 ≤
      (5140071734829827 : ℚ) / 10^16 := by
  norm_num [expNegOneUpper, q2Numerator120, Nat.factorial]

end LambertDigits.Certificates
