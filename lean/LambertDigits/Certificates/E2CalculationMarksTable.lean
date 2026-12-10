import LambertDigits.Certificates.E2PrimeModelData
import Mathlib.Data.Fin.Tuple.Basic

/-! A small ordinary-kernel table of the odd parts of 1,...,64.
No evaluation of a well-founded factorization algorithm is required. -/

namespace LambertDigits.Certificates

/-- Odd parts of the first 64 positive integers. -/
def e2OddMarkTable : Fin 64 → ℕ :=
  ![1, 1, 3, 1, 5, 3, 7, 1, 9, 5, 11, 3, 13, 7, 15, 1, 17, 9, 19, 5, 21, 11, 23, 3, 25, 13, 27, 7, 29, 15, 31, 1, 33, 17, 35, 9, 37, 19, 39, 5, 41, 21, 43, 11, 45, 23, 47, 3, 49, 25, 51, 13, 53, 27, 55, 7, 57, 29, 59, 15, 61, 31, 63, 1]

private def e2TwoValTable : Fin 64 → ℕ :=
  ![0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 6]

private theorem e2OddMarkTable_certificate :
    ∀ v : Fin 64, v.val + 1 = 2 ^ e2TwoValTable v * e2OddMarkTable v ∧
      ¬ 2 ∣ e2OddMarkTable v := by decide

/-- The literal odd-part table agrees with the mathematical mark definition. -/
theorem e2OddMarkTable_eq (v : Fin 64) :
    ordCompl[2] (v.val + 1) = e2OddMarkTable v := by
  obtain ⟨hdecomp, hodd⟩ := e2OddMarkTable_certificate v
  rw [hdecomp]
  exact Nat.ordCompl_pow_mul_of_not_dvd (e2TwoValTable v) Nat.prime_two hodd

theorem e2OddMarkTable_nat_eq (n : ℕ) (hn : n < 64) :
    ordCompl[2] (n + 1) = e2OddMarkTable ⟨n, hn⟩ :=
  e2OddMarkTable_eq ⟨n, hn⟩

#print axioms e2OddMarkTable_eq
#print axioms e2OddMarkTable_nat_eq

end LambertDigits.Certificates
