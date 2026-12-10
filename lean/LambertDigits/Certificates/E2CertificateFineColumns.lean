import LambertDigits.Certificates.E2CertificateFineAddStep001
import LambertDigits.Certificates.E2CertificateFineAddStep002
import LambertDigits.Certificates.E2CertificateFineAddStep003
import LambertDigits.Certificates.E2CertificateFineAddStep004
import LambertDigits.Certificates.E2CertificateFineAddStep005
import LambertDigits.Certificates.E2CertificateFineAddStep006
import LambertDigits.Certificates.E2CertificateFineAddStep007
import LambertDigits.Certificates.E2CertificateFineAddStep008
import LambertDigits.Certificates.E2CertificateFineAddStep009
import LambertDigits.Certificates.E2CertificateFineAddStep010
import LambertDigits.Certificates.E2CertificateFineAddStep011
import LambertDigits.Certificates.E2CertificateFineAddStep012
import LambertDigits.Certificates.E2CertificateFineAddStep013
import LambertDigits.Certificates.E2CertificateFineAddStep014

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

theorem e2FineAddRow000_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 0 = e2FineAddRow000 := by decide +kernel

theorem e2FineAddRow001_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 1 = e2FineAddRow001 := by
  rw [e2AddGrid, e2FineAddRow000_exact, e2FineAddStep001]

theorem e2FineAddRow002_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 2 = e2FineAddRow002 := by
  rw [e2AddGrid, e2FineAddRow001_exact, e2FineAddStep002]

theorem e2FineAddRow003_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 3 = e2FineAddRow003 := by
  rw [e2AddGrid, e2FineAddRow002_exact, e2FineAddStep003]

theorem e2FineAddRow004_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 4 = e2FineAddRow004 := by
  rw [e2AddGrid, e2FineAddRow003_exact, e2FineAddStep004]

theorem e2FineAddRow005_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 5 = e2FineAddRow005 := by
  rw [e2AddGrid, e2FineAddRow004_exact, e2FineAddStep005]

theorem e2FineAddRow006_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 6 = e2FineAddRow006 := by
  rw [e2AddGrid, e2FineAddRow005_exact, e2FineAddStep006]

theorem e2FineAddRow007_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 7 = e2FineAddRow007 := by
  rw [e2AddGrid, e2FineAddRow006_exact, e2FineAddStep007]

theorem e2FineAddRow008_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 8 = e2FineAddRow008 := by
  rw [e2AddGrid, e2FineAddRow007_exact, e2FineAddStep008]

theorem e2FineAddRow009_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 9 = e2FineAddRow009 := by
  rw [e2AddGrid, e2FineAddRow008_exact, e2FineAddStep009]

theorem e2FineAddRow010_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 10 = e2FineAddRow010 := by
  rw [e2AddGrid, e2FineAddRow009_exact, e2FineAddStep010]

theorem e2FineAddRow011_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 11 = e2FineAddRow011 := by
  rw [e2AddGrid, e2FineAddRow010_exact, e2FineAddStep011]

theorem e2FineAddRow012_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 12 = e2FineAddRow012 := by
  rw [e2AddGrid, e2FineAddRow011_exact, e2FineAddStep012]

theorem e2FineAddRow013_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 13 = e2FineAddRow013 := by
  rw [e2AddGrid, e2FineAddRow012_exact, e2FineAddStep013]

theorem e2FineAddRow014_exact : e2AddGrid e2FineGridScale 511 e2FineMarkGrid 14 = e2FineAddRow014 := by
  rw [e2AddGrid, e2FineAddRow013_exact, e2FineAddStep014]

def e2FinePoissonNumerator : ℕ := 367879441171442321595523

def e2FinePoissonDenominator : ℕ := 10^24

theorem e2FineColumnGrid_mix :
    e2ColumnMixGrid e2FineGridScale 511 14 e2FinePoissonNumerator e2FinePoissonDenominator e2FineMarkGrid = e2FineColumnGrid := by
  funext n
  unfold e2ColumnMixGrid
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e2FineAddRow000_exact, e2FineAddRow001_exact, e2FineAddRow002_exact, e2FineAddRow003_exact, e2FineAddRow004_exact, e2FineAddRow005_exact, e2FineAddRow006_exact, e2FineAddRow007_exact, e2FineAddRow008_exact, e2FineAddRow009_exact, e2FineAddRow010_exact, e2FineAddRow011_exact, e2FineAddRow012_exact, e2FineAddRow013_exact, e2FineAddRow014_exact]
  revert n
  decide +kernel

theorem e2FineColumnGrid_lower (u : Fin 512) :
    e2GridWeight e2FineGridScale 511 e2FineColumnGrid u ≤
      e2FinitePoissonCoefficient 511 14 expNegOneLower
        (e2GridWeight e2FineGridScale 511 e2FineMarkGrid) u.val := by
  have h := e2ColumnMixGrid_lower e2FineGridScale 511 14
    e2FinePoissonNumerator e2FinePoissonDenominator e2FineGridScale_pos e2FineMarkGrid u
  rw [e2FineColumnGrid_mix] at h
  have he : (e2FinePoissonNumerator : ℚ) / (e2FinePoissonDenominator : ℚ) = expNegOneLower := by
    norm_num [e2FinePoissonNumerator, e2FinePoissonDenominator, expNegOneLower]
  rw [he] at h
  exact h

#print axioms e2FineColumnGrid_lower

end LambertDigits.Certificates
