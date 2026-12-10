import LambertDigits.Certificates.E2PrimeModelData
import Mathlib.NumberTheory.PrimeCounting

/-! A finite-prime tail bound from the already proved telescoping square tail. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

theorem e2PrimeTail_sum_le (K L : ℕ) (hK : 1 ≤ K) :
    (∑ p ∈ L.primesLE \ K.primesLE, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hsub : L.primesLE \ K.primesLE ⊆ Finset.Ioc K L := by
    intro p hp
    obtain ⟨hpL, hpK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpL, hprime⟩ := Nat.mem_primesLE.mp hpL
    apply Finset.mem_Ioc.mpr
    refine ⟨?_, hpL⟩
    by_contra h
    exact hpK (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_gt h, hprime⟩)
  calc
    _ ≤ ∑ p ∈ Finset.Ioc K L, (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := LambertDigits.Digits.Laws.sum_inv_sq_Ioc_le_inv hK L

end LambertDigits.Certificates

#check @LambertDigits.Certificates.e2PrimeTail_sum_le
#print axioms LambertDigits.Certificates.e2PrimeTail_sum_le
