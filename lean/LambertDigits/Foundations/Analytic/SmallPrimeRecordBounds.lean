import LambertDigits.Foundations.Analytic.PaperSmallPrimeRecord
import LambertDigits.NumberFields.Galois.ResonanceArithmetic

/-! # The uniform exponent bound for the literal capped record -/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-capped-decomposition (Equation C.10), the common
local exponent bound includes exceptional valuation-zero factors. -/
theorem localExponentInitialBound {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    {p : ℕ} (hp : p.Prime) (v : ℕ) :
    (d.e p v : ℝ) ≤ d.e p 0 + d.C * v := by
  by_cases hs : p ∈ d.factors.S₀
  · exact d.exponent_exceptional p hs v
  · simpa only [(d.ordinary_zero p hp hs).1, Nat.cast_zero, zero_add] using
      d.exponent_ordinary p hp hs v

/-- Paper: eq:res-capped-decomposition (Equation C.10), all constant
small-prime contributions sum to exactly the printed A₀. -/
theorem smallInitialExponentEq {c t P : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) :
    (∑ p ∈ P.primesLE, d.e p 0) = d.initialExponent := by
  symm
  apply sum_subset
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨hS p hp, d.factors.S₀_prime p hp⟩
  · intro p hp hs
    exact (d.ordinary_zero p (Nat.prime_of_mem_primesLE hp) hs).1

/-- Paper: eq:res-capped-decomposition (Equation C.10), before the
simultaneous overflow reset the true bound is A₀ plus C times the cap sum. -/
theorem rawCappedSmallExponentBound {c t P : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (k : ℕ → ℕ) (m : ℕ)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) :
    ((rawCappedSmallRecord d P k m).1 : ℝ) ≤
      d.initialExponent + d.C * cappedSmallValuationCount P k m := by
  change ((∑ p ∈ P.primesLE, d.e p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k p + 1) m) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ ∑ p ∈ P.primesLE,
        ((d.e p 0 : ℝ) + d.C * LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k p + 1) m) := by
      apply sum_le_sum
      intro p hp
      exact localExponentInitialBound d (Nat.prime_of_mem_primesLE hp) _
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, smallInitialExponentEq d hS]
      simp only [cappedSmallValuationCount, Nat.cast_sum]

/-- Paper: eq:res-capped-decomposition (Equation C.10), the periodic
exponent lies in [0,A₀+Cw], including every overflow residue. -/
theorem cappedSmallExponentBounds {c t P : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (k : ℕ → ℕ) (w m : ℕ)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) :
    0 ≤ ((cappedSmallRecord d P k w m).1 : ℝ) ∧
      ((cappedSmallRecord d P k w m).1 : ℝ) ≤ d.initialExponent + d.C * w := by
  have hC : (0 : ℝ) ≤ d.C := le_trans zero_le_one d.one_le_C
  constructor
  · positivity
  · unfold cappedSmallRecord
    split_ifs with hc
    · exact (rawCappedSmallExponentBound d k m hS).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hC))
    · simpa using add_nonneg (Nat.cast_nonneg d.initialExponent)
        (mul_nonneg hC (Nat.cast_nonneg w))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.localExponentInitialBound
#print axioms LambertDigits.Foundations.Analytic.smallInitialExponentEq
#print axioms LambertDigits.Foundations.Analytic.rawCappedSmallExponentBound
#print axioms LambertDigits.Foundations.Analytic.cappedSmallExponentBounds
