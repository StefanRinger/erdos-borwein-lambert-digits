

import LambertDigits.Additive.Model.Definitions
import Mathlib.NumberTheory.PrimeCounting

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

def negativeSquareShift (n : ℕ) : ℤ :=
  n.factorization.sum fun p v =>
    if v = 2 then (Nat.primeCounting' p : ℤ) + 1 - (p : ℤ) ^ 2 else 1

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftAdditive :
    LambertDigits.Averages.IsArithmeticAdditive negativeSquareShift := by
  intro m n _ _ hmn
  unfold negativeSquareShift
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.sum_add_index_of_disjoint
    (show Disjoint m.factorization.support n.factorization.support from
      hmn.disjoint_primeFactors) _

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftPrimePower {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    negativeSquareShift (p ^ v) =
      if v = 2 then (Nat.primeCounting' p : ℤ) + 1 - (p : ℤ) ^ 2 else 1 := by
  simp only [negativeSquareShift, Finsupp.sum, Nat.support_factorization,
    Nat.primeFactors_prime_pow (by omega : v ≠ 0) hp,
    sum_singleton, Nat.factorization_pow_self hp]

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftPrime (p : ℕ) (hp : p.Prime) : negativeSquareShift p = 1 := by
  have h := negativeSquareShiftPrimePower hp (v := 1) le_rfl
  simpa using h

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftNthPrimeSquare (k : ℕ) :
    negativeSquareShift ((Nat.nth Nat.Prime k) ^ 2) =
      (k : ℤ) + 1 - (Nat.nth Nat.Prime k : ℤ) ^ 2 := by
  rw [negativeSquareShiftPrimePower (Nat.prime_nth_prime k) (by norm_num : 1 ≤ 2)]
  simp only [ite_true, Nat.primeCounting'_nth_eq]

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftNthPrimeHeight (k : ℕ) :
    (((Nat.nth Nat.Prime k) ^ 2 : ℕ) : ℤ) +
      negativeSquareShift ((Nat.nth Nat.Prime k) ^ 2) = (k : ℤ) + 1 := by
  rw [negativeSquareShiftNthPrimeSquare]
  push_cast
  ring

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftHitsPositive {i : ℕ} (hi : 1 ≤ i) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) + negativeSquareShift n = (i : ℤ) := by
  refine ⟨(Nat.nth Nat.Prime (i - 1)) ^ 2, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero 2 (Nat.prime_nth_prime (i - 1)).ne_zero)
  · rw [negativeSquareShiftNthPrimeHeight]
    exact_mod_cast Nat.sub_add_cancel hi

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftNthPrimeSquareLe (k : ℕ) :
    negativeSquareShift ((Nat.nth Nat.Prime k) ^ 2) ≤ -(k : ℤ) - 3 := by
  rw [negativeSquareShiftNthPrimeSquare]
  have hp : (k : ℤ) + 2 ≤ (Nat.nth Nat.Prime k : ℤ) := by
    exact_mod_cast Nat.add_two_le_nth_prime k
  have hk : (0 : ℤ) ≤ k := by positivity
  have hprod : (0 : ℤ) ≤
      (Nat.nth Nat.Prime k : ℤ) * ((Nat.nth Nat.Prime k : ℤ) - 2) :=
    mul_nonneg (by positivity) (by omega)
  nlinarith

/-- Paper: rem:additive-shift-scope (Remark 4.3), the existing negative-value example. -/
theorem negativeSquareShiftUnboundedBelow (M : ℤ) :
    ∃ n : ℕ, 0 < n ∧ negativeSquareShift n < M := by
  refine ⟨(Nat.nth Nat.Prime M.natAbs) ^ 2,
    pow_pos (Nat.prime_nth_prime M.natAbs).pos 2, ?_⟩
  have hw := negativeSquareShiftNthPrimeSquareLe M.natAbs
  have hM : -(M.natAbs : ℤ) ≤ M := by
    simpa only [Int.natCast_natAbs] using neg_abs_le M
  omega

/-- Paper: rem:additive-shift-scope (Remark 4.3), the complete negative
counterexample, with constant prime value one and every positive height hit. -/
theorem negativeAdditiveScopeCounterexample :
    ∃ w : ℕ → ℤ, LambertDigits.Averages.IsArithmeticAdditive w ∧
      (∀ p : ℕ, p.Prime → w p = 1) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) + w n = (i : ℤ)) ∧
      (∀ M : ℤ, ∃ n : ℕ, 0 < n ∧ w n < M) :=
  ⟨negativeSquareShift, negativeSquareShiftAdditive, negativeSquareShiftPrime,
    fun _ hi => negativeSquareShiftHitsPositive hi, negativeSquareShiftUnboundedBelow⟩

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftAdditive
#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftPrimePower
#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftPrime
#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftNthPrimeSquare
#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftNthPrimeHeight
#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftHitsPositive
#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftNthPrimeSquareLe
#print axioms LambertDigits.Applications.Extensions.negativeSquareShiftUnboundedBelow
#print axioms LambertDigits.Applications.Extensions.negativeAdditiveScopeCounterexample
