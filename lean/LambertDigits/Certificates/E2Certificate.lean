import LambertDigits.Certificates.E2CertificateCarry
import LambertDigits.Certificates.E2CertificatePrimeComplete

/-! Certified lower masses for the finite marked model.  All numerical rows
are checked by ordinary kernel reduction in the imported certificate modules. -/

namespace LambertDigits.Certificates

theorem e2MarkGrid_lower (u : Fin 48) :
    e2GridWeight e2GridScale 47 e2MarkGrid u ≤
      e2LowerMarkMass (Nat.primesLE 2048) 64 u.val := by
  have h := e2PrimeGridFold_le e2GridScale 47 e2GridScale_pos e2PrimeList
    e2PrimeList_nodup e2PrimeList_pos u
  rw [e2MarkGrid_fold, e2PrimeList_set] at h
  exact h

theorem e2ColumnGrid_lower (u : Fin 48) :
    e2GridWeight e2GridScale 47 e2ColumnGrid u ≤
      e2FinitePoissonCoefficient 47 8 expNegOneLower
        (e2GridWeight e2GridScale 47 e2MarkGrid) u.val := by
  have h := e2ColumnMixGrid_lower e2GridScale 47 8
    e2PoissonExpNumerator e2PoissonExpDenominator e2GridScale_pos e2MarkGrid u
  rw [e2ColumnGrid_mix] at h
  have he : (e2PoissonExpNumerator : ℚ) / (e2PoissonExpDenominator : ℚ) =
      expNegOneLower := by
    norm_num [e2PoissonExpNumerator, e2PoissonExpDenominator, expNegOneLower]
  rw [he] at h
  exact h

theorem e2CarryEven_lower :
    (27 : ℚ) / 50 ≤ e2FiniteCarryEvenCoefficient 47 56
      (e2GridWeight e2GridScale 47 e2ColumnGrid) := by
  apply le_trans _ (e2CarryGrid_even_lower e2GridScale 47 e2GridScale_pos e2ColumnGrid 56)
  rw [e2CarryEven_sum_eq]
  norm_num [e2GridScale]

theorem e2CarryOdd_lower :
    (2 : ℚ) / 5 ≤ e2FiniteCarryOddCoefficient 47 56
      (e2GridWeight e2GridScale 47 e2ColumnGrid) := by
  apply le_trans _ (e2CarryGrid_odd_lower e2GridScale 47 e2GridScale_pos e2ColumnGrid 56)
  rw [e2CarryOdd_sum_eq]
  norm_num [e2GridScale]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.e2MarkGrid_lower
#print axioms LambertDigits.Certificates.e2ColumnGrid_lower
#print axioms LambertDigits.Certificates.e2CarryEven_lower
#print axioms LambertDigits.Certificates.e2CarryOdd_lower
