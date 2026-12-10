import LambertDigits.Certificates.E2CertificatePrimesList
import LambertDigits.Certificates.PrimeListsBlock

namespace LambertDigits.Certificates

/-- Every prime up to 2048 occurs exactly in the list used by the finite
mark calculation.  The large part is checked by proper divisors and modular
inverses; no primality fact is supplied as an assumption. -/
theorem e2PrimeList_set : e2PrimeList.toFinset = Nat.primesLE 2048 := by
  apply primeList_of_inverseBlock (Nat.factorial 45) 46 45 2048
    e2PrimeWitnesses e2SmallPrimeList e2PrimeList
  · decide
  · rw [e2PrimeWitnesses_length]
  · exact e2SmallPrimeList_set
  · intro p hp hp45
    exact Nat.dvd_factorial hp.pos hp45
  · intro n hn
    have hnlt := (Finset.mem_Ico.mp hn).2
    rw [e2PrimeWitnesses_length] at hnlt
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    omega
  · exact e2PrimeWitnesses_valid
  · exact e2PrimeList_fromWitnesses

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.e2PrimeList_set
