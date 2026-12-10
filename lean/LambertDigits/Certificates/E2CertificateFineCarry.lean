import LambertDigits.Certificates.E2CertificateFineCarryStep001
import LambertDigits.Certificates.E2CertificateFineCarryStep002
import LambertDigits.Certificates.E2CertificateFineCarryStep003
import LambertDigits.Certificates.E2CertificateFineCarryStep004
import LambertDigits.Certificates.E2CertificateFineCarryStep005
import LambertDigits.Certificates.E2CertificateFineCarryStep006
import LambertDigits.Certificates.E2CertificateFineCarryStep007
import LambertDigits.Certificates.E2CertificateFineCarryStep008
import LambertDigits.Certificates.E2CertificateFineCarryStep009
import LambertDigits.Certificates.E2CertificateFineCarryStep010
import LambertDigits.Certificates.E2CertificateFineCarryStep011
import LambertDigits.Certificates.E2CertificateFineCarryStep012
import LambertDigits.Certificates.E2CertificateFineCarryStep013
import LambertDigits.Certificates.E2CertificateFineCarryStep014
import LambertDigits.Certificates.E2CertificateFineCarryStep015
import LambertDigits.Certificates.E2CertificateFineCarryStep016
import LambertDigits.Certificates.E2CertificateFineCarryStep017
import LambertDigits.Certificates.E2CertificateFineCarryStep018
import LambertDigits.Certificates.E2CertificateFineCarryStep019
import LambertDigits.Certificates.E2CertificateFineCarryStep020
import LambertDigits.Certificates.E2CertificateFineCarryStep021
import LambertDigits.Certificates.E2CertificateFineCarryStep022
import LambertDigits.Certificates.E2CertificateFineCarryStep023
import LambertDigits.Certificates.E2CertificateFineCarryStep024
import LambertDigits.Certificates.E2CertificateFineCarryStep025
import LambertDigits.Certificates.E2CertificateFineCarryStep026
import LambertDigits.Certificates.E2CertificateFineCarryStep027
import LambertDigits.Certificates.E2CertificateFineCarryStep028
import LambertDigits.Certificates.E2CertificateFineCarryInvariant
import LambertDigits.Certificates.E2CarryInvariant
import LambertDigits.Certificates.E2FineEndpointValues

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

theorem e2FineCarryRow000_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 0 = e2FineCarryRow000 := by decide +kernel

theorem e2FineCarryRow001_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 1 = e2FineCarryRow001 := by
  rw [e2CarryGrid, e2FineCarryRow000_exact, e2FineCarryStep001]

theorem e2FineCarryRow002_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 2 = e2FineCarryRow002 := by
  rw [e2CarryGrid, e2FineCarryRow001_exact, e2FineCarryStep002]

theorem e2FineCarryRow003_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 3 = e2FineCarryRow003 := by
  rw [e2CarryGrid, e2FineCarryRow002_exact, e2FineCarryStep003]

theorem e2FineCarryRow004_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 4 = e2FineCarryRow004 := by
  rw [e2CarryGrid, e2FineCarryRow003_exact, e2FineCarryStep004]

theorem e2FineCarryRow005_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 5 = e2FineCarryRow005 := by
  rw [e2CarryGrid, e2FineCarryRow004_exact, e2FineCarryStep005]

theorem e2FineCarryRow006_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 6 = e2FineCarryRow006 := by
  rw [e2CarryGrid, e2FineCarryRow005_exact, e2FineCarryStep006]

theorem e2FineCarryRow007_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 7 = e2FineCarryRow007 := by
  rw [e2CarryGrid, e2FineCarryRow006_exact, e2FineCarryStep007]

theorem e2FineCarryRow008_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 8 = e2FineCarryRow008 := by
  rw [e2CarryGrid, e2FineCarryRow007_exact, e2FineCarryStep008]

theorem e2FineCarryRow009_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 9 = e2FineCarryRow009 := by
  rw [e2CarryGrid, e2FineCarryRow008_exact, e2FineCarryStep009]

theorem e2FineCarryRow010_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 10 = e2FineCarryRow010 := by
  rw [e2CarryGrid, e2FineCarryRow009_exact, e2FineCarryStep010]

theorem e2FineCarryRow011_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 11 = e2FineCarryRow011 := by
  rw [e2CarryGrid, e2FineCarryRow010_exact, e2FineCarryStep011]

theorem e2FineCarryRow012_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 12 = e2FineCarryRow012 := by
  rw [e2CarryGrid, e2FineCarryRow011_exact, e2FineCarryStep012]

theorem e2FineCarryRow013_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 13 = e2FineCarryRow013 := by
  rw [e2CarryGrid, e2FineCarryRow012_exact, e2FineCarryStep013]

theorem e2FineCarryRow014_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 14 = e2FineCarryRow014 := by
  rw [e2CarryGrid, e2FineCarryRow013_exact, e2FineCarryStep014]

theorem e2FineCarryRow015_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 15 = e2FineCarryRow015 := by
  rw [e2CarryGrid, e2FineCarryRow014_exact, e2FineCarryStep015]

theorem e2FineCarryRow016_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 16 = e2FineCarryRow016 := by
  rw [e2CarryGrid, e2FineCarryRow015_exact, e2FineCarryStep016]

theorem e2FineCarryRow017_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 17 = e2FineCarryRow017 := by
  rw [e2CarryGrid, e2FineCarryRow016_exact, e2FineCarryStep017]

theorem e2FineCarryRow018_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 18 = e2FineCarryRow018 := by
  rw [e2CarryGrid, e2FineCarryRow017_exact, e2FineCarryStep018]

theorem e2FineCarryRow019_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 19 = e2FineCarryRow019 := by
  rw [e2CarryGrid, e2FineCarryRow018_exact, e2FineCarryStep019]

theorem e2FineCarryRow020_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 20 = e2FineCarryRow020 := by
  rw [e2CarryGrid, e2FineCarryRow019_exact, e2FineCarryStep020]

theorem e2FineCarryRow021_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 21 = e2FineCarryRow021 := by
  rw [e2CarryGrid, e2FineCarryRow020_exact, e2FineCarryStep021]

theorem e2FineCarryRow022_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 22 = e2FineCarryRow022 := by
  rw [e2CarryGrid, e2FineCarryRow021_exact, e2FineCarryStep022]

theorem e2FineCarryRow023_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 23 = e2FineCarryRow023 := by
  rw [e2CarryGrid, e2FineCarryRow022_exact, e2FineCarryStep023]

theorem e2FineCarryRow024_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 24 = e2FineCarryRow024 := by
  rw [e2CarryGrid, e2FineCarryRow023_exact, e2FineCarryStep024]

theorem e2FineCarryRow025_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 25 = e2FineCarryRow025 := by
  rw [e2CarryGrid, e2FineCarryRow024_exact, e2FineCarryStep025]

theorem e2FineCarryRow026_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 26 = e2FineCarryRow026 := by
  rw [e2CarryGrid, e2FineCarryRow025_exact, e2FineCarryStep026]

theorem e2FineCarryRow027_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 27 = e2FineCarryRow027 := by
  rw [e2CarryGrid, e2FineCarryRow026_exact, e2FineCarryStep027]

theorem e2FineCarryRow028_exact : e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 28 = e2FineCarryRow028 := by
  rw [e2CarryGrid, e2FineCarryRow027_exact, e2FineCarryStep028]

theorem e2FineCarryEven_lower :
    e2FineCarryEvenLower ≤ e2FiniteCarryEvenCoefficient 511 56
      (e2GridWeight e2FineGridScale 511 e2FineColumnGrid) := by
  apply e2InvariantEven56_le.trans
  have hstart (c : Fin 512) : e2FineCarryInvariantVec c ≤
      e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 28 c := by
    rw [e2FineCarryRow028_exact]
    exact e2FineCarryInvariant_start c
  have h := e2CarryGrid_subinvariant_test_lower e2FineGridScale 511 999999629 1000000000
    e2FineGridScale_pos (by decide) e2FineColumnGrid e2FineCarryInvariantVec 28 28
    hstart e2FineCarryInvariant_step (fun n => n % 2 = 0)
  rw [e2FineCarryInvariantEven_sum_eq] at h
  have he : ((999999629 : ℕ) : ℚ) / ((1000000000 : ℕ) : ℚ) = e2InvariantFactor := by
    norm_num [e2InvariantFactor]
  rw [he] at h
  simpa only [e2FiniteCarryEvenCoefficient, e2FineGridScale, Nat.cast_pow, Nat.cast_ofNat, show 28 + 28 = 56 by decide] using h

theorem e2FineCarryOdd_lower :
    e2FineCarryOddLower ≤ e2FiniteCarryOddCoefficient 511 56
      (e2GridWeight e2FineGridScale 511 e2FineColumnGrid) := by
  apply e2InvariantOdd56_le.trans
  have hstart (c : Fin 512) : e2FineCarryInvariantVec c ≤
      e2CarryGrid e2FineGridScale 511 e2FineColumnGrid 28 c := by
    rw [e2FineCarryRow028_exact]
    exact e2FineCarryInvariant_start c
  have h := e2CarryGrid_subinvariant_test_lower e2FineGridScale 511 999999629 1000000000
    e2FineGridScale_pos (by decide) e2FineColumnGrid e2FineCarryInvariantVec 28 28
    hstart e2FineCarryInvariant_step (fun n => n % 2 ≠ 0)
  rw [e2FineCarryInvariantOdd_sum_eq] at h
  have he : ((999999629 : ℕ) : ℚ) / ((1000000000 : ℕ) : ℚ) = e2InvariantFactor := by
    norm_num [e2InvariantFactor]
  rw [he] at h
  simpa only [e2FiniteCarryOddCoefficient, e2FineGridScale, Nat.cast_pow, Nat.cast_ofNat, show 28 + 28 = 56 by decide] using h

#print axioms e2FineCarryEven_lower
#print axioms e2FineCarryOdd_lower

end LambertDigits.Certificates
